use crate::direct::{Unit, Units};
use nanorust_front::collect::SourceFile;
use nanorust_front::import::map_file;
use nanorust_front::patch;
use nanorust_front::splice::{DiskSources, Target, compile_bodies_with_upstream, splice_crate_with_upstream};
use nanorust_index::DenseBitSet;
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

pub fn enabled() -> bool {
    std::env::var("NANORUST_FASTPATH").map_or(true, |value| value != "0")
}

fn strict_mode() -> bool {
    std::env::var("NANORUST_STRICT_FASTPATH").is_ok_and(|value| value == "1")
}

enum UnitKind {
    BuildScript,
    ProcMacro,
    Rlib,
    Elf,
    Staticlib,
    Mixed,
}

fn classify_unit_fast(unit: &Unit) -> UnitKind {
    if unit.is_build_script() {
        return UnitKind::BuildScript;
    }
    let args = &unit.argv[1..];
    let mut has_test = false;
    let mut saw_crate_type = false;
    let mut has_rlib = false;
    let mut has_bin = false;
    let mut has_cdylib = false;
    let mut has_dylib = false;
    let mut has_staticlib = false;
    let mut has_proc_macro = false;
    let mut has_optimized = false;
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--test" {
            has_test = true;
        } else if arg == "--crate-type" {
            if let Some(next) = args.get(i + 1) {
                for ct in next.split(',') {
                    saw_crate_type = true;
                    match ct {
                        "lib" | "rlib" => has_rlib = true,
                        "bin" => has_bin = true,
                        "cdylib" => has_cdylib = true,
                        "dylib" => has_dylib = true,
                        "staticlib" => has_staticlib = true,
                        "proc-macro" => has_proc_macro = true,
                        _ => {}
                    }
                }
                i += 2;
                continue;
            }
        } else if let Some(rest) = arg.strip_prefix("--crate-type=") {
            for ct in rest.split(',') {
                saw_crate_type = true;
                match ct {
                    "lib" | "rlib" => has_rlib = true,
                    "bin" => has_bin = true,
                    "cdylib" => has_cdylib = true,
                    "dylib" => has_dylib = true,
                    "staticlib" => has_staticlib = true,
                    "proc-macro" => has_proc_macro = true,
                    _ => {}
                }
            }
        } else if arg == "-C" {
            if let Some(next) = args.get(i + 1) {
                if let Some(val) = next.strip_prefix("opt-level=")
                    && !val.is_empty()
                    && val != "0"
                {
                    has_optimized = true;
                }
                i += 2;
                continue;
            }
        } else if let Some(val) = arg.strip_prefix("-Copt-level=")
            && !val.is_empty()
            && val != "0"
        {
            has_optimized = true;
        }
        i += 1;
    }
    if has_proc_macro {
        return UnitKind::ProcMacro;
    }
    if has_test || has_bin || has_cdylib || has_dylib {
        if has_rlib || has_staticlib {
            return UnitKind::Mixed;
        }
        return UnitKind::Elf;
    }
    if has_staticlib {
        return UnitKind::Staticlib;
    }
    if has_rlib || (saw_crate_type && !has_bin && !has_cdylib && !has_dylib) {
        if has_optimized {
            return UnitKind::Mixed;
        }
        return UnitKind::Rlib;
    }
    if !saw_crate_type {
        return UnitKind::Elf;
    }
    UnitKind::Mixed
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

struct RefuseCtx<'a> {
    strict: bool,
    trace: bool,
    start: Instant,
    crate_name: &'a str,
    target_desc: &'a str,
    changes: &'a [String],
}

impl RefuseCtx<'_> {
    fn refuse_with(&self, stages: &StageTrace, target_desc: &str, only: &HashSet<String>, reason: &str) {
        let mut fns: Vec<&str> = only.iter().map(String::as_str).collect();
        fns.sort_unstable();
        if self.trace {
            stages.emit(self.start.elapsed().as_micros());
            eprintln!(
                "nanorust-fastpath: refused crate={} target={target_desc} files={:?} fns={fns:?} reason={reason}",
                self.crate_name, self.changes
            );
        }
        if self.strict {
            panic!(
                "NANORUST_STRICT_FASTPATH: refused live-patch: crate={} target={target_desc} files={:?} fns={fns:?} reason={reason}",
                self.crate_name, self.changes
            );
        }
    }

    fn refuse(&self, stages: &StageTrace, only: &HashSet<String>, reason: &str) {
        self.refuse_with(stages, self.target_desc, only, reason);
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

fn dir_has_core_and_std_nrx(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };
    let mut has_core = false;
    let mut has_std = false;
    for entry in entries.flatten() {
        let name = entry.file_name();
        let s = name.to_string_lossy();
        if s.ends_with(".nrx") {
            if s.starts_with("core-") {
                has_core = true;
            } else if s.starts_with("std-") {
                has_std = true;
            }
            if has_core && has_std {
                return true;
            }
        }
    }
    false
}

fn sysroot_export_subdir(version: &str) -> String {
    let mut hasher = nanorust::sha256::Sha256::new();
    hasher.update(version.as_bytes());
    let digest = hasher.finish().hex();
    digest[..16].to_string()
}

fn discover_sysroot_export_dir(rustc_exe: &str) -> Option<PathBuf> {
    if let Ok(env_dir) = std::env::var("NANORUST_SYSROOT_EXPORT")
        && !env_dir.is_empty()
    {
        let p = PathBuf::from(env_dir);
        if dir_has_core_and_std_nrx(&p) {
            return Some(p);
        }
    }
    let config = crate::config::Config::from_env();
    let base = config.home.join("sysroot-export");
    if let Ok(tc) = crate::toolchain::identify(&config.home, Path::new(rustc_exe)) {
        let exact = base.join(sysroot_export_subdir(&tc.version));
        if dir_has_core_and_std_nrx(&exact) {
            return Some(exact);
        }
    }
    let entries = fs::read_dir(&base).ok()?;
    let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
    dirs.sort();
    dirs.into_iter().find(|d| dir_has_core_and_std_nrx(d))
}

fn has_sysroot_core_and_std(paths: &[PathBuf]) -> bool {
    let mut has_core = false;
    let mut has_std = false;
    for p in paths {
        if let Some(prefix) = nrx_crate_prefix(p) {
            if prefix == "core" {
                has_core = true;
            } else if prefix == "std" {
                has_std = true;
            }
            if has_core && has_std {
                return true;
            }
        }
    }
    false
}

fn collect_nrx_from_dir(dir: &Path, overwrite: bool, by_prefix: &mut BTreeMap<String, PathBuf>, unnamed: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("nrx"))
        .collect();
    paths.sort();
    for path in paths {
        if let Some(prefix) = nrx_crate_prefix(&path) {
            if overwrite || !by_prefix.contains_key(prefix) {
                by_prefix.insert(prefix.to_string(), path);
            }
        } else {
            unnamed.push(path);
        }
    }
}

fn collect_export_nrx_paths(export_dir: &Path, rustc_exe: &str) -> Vec<PathBuf> {
    let mut by_prefix: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut unnamed: Vec<PathBuf> = Vec::new();
    collect_nrx_from_dir(export_dir, true, &mut by_prefix, &mut unnamed);
    if (!by_prefix.contains_key("core") || !by_prefix.contains_key("std"))
        && let Some(sys_dir) = discover_sysroot_export_dir(rustc_exe)
    {
        collect_nrx_from_dir(&sys_dir, false, &mut by_prefix, &mut unnamed);
    }
    let mut out: Vec<PathBuf> = by_prefix.into_values().collect();
    out.extend(unnamed);
    out.sort();
    out
}

fn seed_sysroot_export(rustc_exe: &str) -> Option<Vec<PathBuf>> {
    let config = crate::config::Config::from_env();
    let backend = config.backend.filter(|p| p.is_file())?;
    let tc = crate::toolchain::identify(&config.home, Path::new(rustc_exe)).ok()?;
    let dest = config.home.join("sysroot-export").join(sysroot_export_subdir(&tc.version));
    if dir_has_core_and_std_nrx(&dest) {
        return Some(collect_export_nrx_paths(&dest, rustc_exe));
    }
    fs::create_dir_all(&dest).ok()?;
    let unique = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
    let tmp = config
        .home
        .join("sysroot-export")
        .join(format!(".seed-{}-{unique}", std::process::id()));
    fs::create_dir_all(&tmp).ok()?;
    let src_path = tmp.join("seed.rs");
    let _ = fs::write(
        &src_path,
        "fn main() {}
",
    );
    let store = config
        .store
        .as_deref()
        .and_then(|root| crate::store::Store::open_existing(root).ok());
    let backend_arg = crate::toolchain::backend_argument(store.as_ref(), Some(&tc), &backend);
    let mut cmd = std::process::Command::new(rustc_exe);
    cmd.arg("--crate-name")
        .arg("nanorust_sysroot_seed")
        .arg("--edition=2024")
        .arg("--crate-type=bin")
        .arg("--emit=obj")
        .arg("-C")
        .arg("opt-level=0")
        .arg(format!("-Zcodegen-backend={backend_arg}"))
        .arg("--out-dir")
        .arg(&tmp)
        .arg(&src_path)
        .env("NANORUST_EXPORT", &dest)
        .env("NANORUST_EXPORT_EXTERN", "missing")
        .env_remove("RUSTC_WRAPPER")
        .env_remove("RUSTC_WORKSPACE_WRAPPER")
        .env_remove("NANORUST_WRAPPER");
    let ok = cmd.output().ok().is_some_and(|o| o.status.success());
    let _ = fs::remove_dir_all(&tmp);
    if let Ok(entries) = fs::read_dir(&dest) {
        for entry in entries.flatten() {
            if entry.file_name().to_string_lossy().starts_with("nanorust_sysroot_seed-") {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
    if ok && dir_has_core_and_std_nrx(&dest) {
        Some(collect_export_nrx_paths(&dest, rustc_exe))
    } else {
        None
    }
}

pub struct LivePatchReport {
    pub units: usize,
    pub symbols: usize,
    pub bytes: usize,
    pub elapsed_ms: f64,
    pub patched_paths: Vec<PathBuf>,
}

fn panics(session: &Path) -> std::collections::BTreeMap<String, (String, Signature)> {
    let path = session.join(PANICS_FILE);
    let Ok(text) = fs::read_to_string(&path) else {
        return std::collections::BTreeMap::new();
    };
    let mut table = std::collections::BTreeMap::new();
    for line in text.lines() {
        let mut parts = line.splitn(3, '\t');
        let (Some(name), Some(symbol), Some(sig)) = (parts.next(), parts.next(), parts.next()) else {
            return std::collections::BTreeMap::new();
        };
        let Some(sig) = nanorust_front::import::parse_sig(sig) else {
            return std::collections::BTreeMap::new();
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
    all_sessions: HashMap<(PathBuf, String), Vec<PathBuf>>,
}

impl IncDirCache {
    fn new() -> IncDirCache {
        IncDirCache {
            dirs: HashMap::new(),
            sessions: HashMap::new(),
            all_sessions: HashMap::new(),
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

fn path_ends_with_rel(full: &str, rel: &str) -> bool {
    let rel = rel.strip_prefix("./").unwrap_or(rel);
    if rel.is_empty() {
        return false;
    }
    if full == rel {
        return true;
    }
    full.ends_with(rel) && full.as_bytes().get(full.len().saturating_sub(rel.len() + 1)) == Some(&b'/')
}

fn path_matches_root(syn_root: &str, want: &str) -> bool {
    let syn_root = syn_root.strip_prefix("./").unwrap_or(syn_root);
    let want = want.strip_prefix("./").unwrap_or(want);
    if syn_root.is_empty() || want.is_empty() {
        return false;
    }
    if syn_root == want {
        return true;
    }
    if strip_ws_alias(syn_root).is_some_and(|tail| path_ends_with_rel(want, tail)) {
        return true;
    }
    if syn_root
        .strip_prefix("/nanorust/ws/")
        .is_some_and(|tail| path_ends_with_rel(want, tail))
    {
        return true;
    }
    if strip_ws_alias(want).is_some_and(|tail| path_ends_with_rel(syn_root, tail)) {
        return true;
    }
    if want
        .strip_prefix("/nanorust/ws/")
        .is_some_and(|tail| path_ends_with_rel(syn_root, tail))
    {
        return true;
    }
    if !syn_root.starts_with('/') && path_ends_with_rel(want, syn_root) {
        return true;
    }
    if !want.starts_with('/') && path_ends_with_rel(syn_root, want) {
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
    let Some(want) = norm_root else {
        return candidates.into_iter().max_by_key(|(time, _)| *time).map(|(_, dir)| dir);
    };
    let mut best_match: Option<(SystemTime, PathBuf)> = None;
    let mut best_unknown: Option<(SystemTime, PathBuf)> = None;
    for (modified, dir) in candidates {
        if let Some(syn_bytes) = map_file(&dir.join(SYNTAX_TABLE))
            && let Ok(syn_rec) = crate_table::Record::parse(syn_bytes)
        {
            let syn_root = syn_rec.root();
            if !syn_root.is_empty() {
                if path_matches_root(syn_root, want) && best_match.as_ref().is_none_or(|(best_time, _)| modified > *best_time) {
                    best_match = Some((modified, dir.clone()));
                }
                continue;
            }
        }
        if best_unknown.as_ref().is_none_or(|(best_time, _)| modified > *best_time) {
            best_unknown = Some((modified, dir));
        }
    }
    best_match.or(best_unknown).map(|(_, dir)| dir)
}

fn find_latest_sessions_per_dir(crate_dirs: &[PathBuf]) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for crate_dir in crate_dirs {
        let Ok(sessions) = fs::read_dir(crate_dir) else { continue };
        let mut best: Option<(SystemTime, PathBuf)> = None;
        for session in sessions.flatten() {
            let dir = session.path();
            let record = dir.join(SESSION_RECORD);
            let Ok(meta) = fs::metadata(&record) else { continue };
            let modified = meta.modified().unwrap_or(SystemTime::UNIX_EPOCH);
            if best.as_ref().is_none_or(|(best_time, _)| modified > *best_time) {
                best = Some((modified, dir));
            }
        }
        if let Some((_, dir)) = best {
            out.push(dir);
        }
    }
    out
}

fn find_latest_rustc_session(crate_dirs: &[PathBuf]) -> Option<PathBuf> {
    let mut best: Option<(SystemTime, PathBuf)> = None;
    for crate_dir in crate_dirs {
        let Ok(sessions) = fs::read_dir(crate_dir) else { continue };
        for session in sessions.flatten() {
            let dir = session.path();
            let dep_graph = dir.join("dep-graph.bin");
            let work_products = dir.join("work-products.bin");
            let Ok(meta) = fs::metadata(&dep_graph) else { continue };
            if !work_products.is_file() {
                continue;
            }
            let modified = meta.modified().unwrap_or(SystemTime::UNIX_EPOCH);
            if best.as_ref().is_none_or(|(best_time, _)| modified > *best_time) {
                best = Some((modified, dir));
            }
        }
    }
    best.map(|(_, dir)| dir)
}

fn latest_rustc_session_cached(cache: &mut IncDirCache, incremental: &Path, crate_name: &str) -> Option<PathBuf> {
    cached_inc_dirs(cache, incremental)
        .get(crate_name)
        .and_then(|dirs| find_latest_rustc_session(dirs))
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

const BIN_IDX_MAGIC: &[u8; 8] = b"NRBI0001";

fn stable_directory_for(path: &Path) -> PathBuf {
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    match parent.file_name() {
        Some(name) if name == "out" => parent.parent().unwrap_or(parent).to_path_buf(),
        _ => parent.to_path_buf(),
    }
}

fn direct_state_for_binary(binary: &Path) -> Option<(String, String)> {
    let name = binary
        .file_name()
        .map_or_else(|| "a.out".to_string(), |n| n.to_string_lossy().into_owned());
    let dir = stable_directory_for(binary);
    let state = dir.join(format!("{name}.nanorust-link"));
    let image = dir.join(format!("{name}.nanorust-image"));
    if state.is_file() && image.is_file() {
        Some((state.to_string_lossy().into_owned(), image.to_string_lossy().into_owned()))
    } else {
        None
    }
}

struct BinStateEntry {
    stem: String,
    state_path: String,
    image_path: String,
    ino: u64,
    mtime_ns: i64,
}

struct DirBinIndex {
    entries: Vec<BinStateEntry>,
    by_ino: HashMap<u64, usize>,
}

impl DirBinIndex {
    fn from_entries(entries: Vec<BinStateEntry>) -> Self {
        let mut by_ino = HashMap::with_capacity(entries.len());
        for (idx, e) in entries.iter().enumerate() {
            if e.ino != 0 {
                by_ino.insert(e.ino, idx);
            }
        }
        Self { entries, by_ino }
    }

    fn resolve(&self, binary: &Path) -> Option<(String, String)> {
        use std::os::unix::fs::MetadataExt;
        let bin_name = binary.file_name()?.to_str()?;
        let bin_ino = fs::metadata(binary).ok().map(|m| m.ino()).unwrap_or(0);
        if bin_ino != 0
            && let Some(&idx) = self.by_ino.get(&bin_ino)
        {
            let e = &self.entries[idx];
            if Path::new(&e.state_path).is_file() && Path::new(&e.image_path).is_file() {
                return Some((e.state_path.clone(), e.image_path.clone()));
            }
        }
        let stem_no_ext = bin_name
            .strip_suffix(".so")
            .or_else(|| bin_name.strip_suffix(".dylib"))
            .unwrap_or(bin_name);
        let prefix = format!("{stem_no_ext}-");
        let mut best: Option<&BinStateEntry> = None;
        for e in &self.entries {
            let matches_name = e.stem == bin_name || e.stem.starts_with(&prefix);
            if matches_name && best.is_none_or(|cur| e.mtime_ns > cur.mtime_ns) {
                best = Some(e);
            }
        }
        let e = best?;
        if Path::new(&e.state_path).is_file() && Path::new(&e.image_path).is_file() {
            Some((e.state_path.clone(), e.image_path.clone()))
        } else {
            None
        }
    }
}

fn bin_index_cache_path(profile_dir: &Path) -> PathBuf {
    profile_dir.join(".nanorust-bin-idx.bin")
}

fn load_dir_bin_index(cache_path: &Path, expected_mtime: i64, expected_ctime: i64) -> Option<DirBinIndex> {
    let bytes = fs::read(cache_path).ok()?;
    if bytes.len() < 28 || !bytes.starts_with(BIN_IDX_MAGIC) {
        return None;
    }
    let rec_mtime = i64::from_le_bytes(bytes[8..16].try_into().ok()?);
    let rec_ctime = i64::from_le_bytes(bytes[16..24].try_into().ok()?);
    if rec_mtime != expected_mtime || rec_ctime != expected_ctime {
        return None;
    }
    let count = u32::from_le_bytes(bytes[24..28].try_into().ok()?) as usize;
    let mut pos = 28usize;
    let take_u32 = |pos: &mut usize| -> Option<u32> {
        let s = bytes.get(*pos..*pos + 4)?;
        *pos += 4;
        Some(u32::from_le_bytes(s.try_into().ok()?))
    };
    let take_u64 = |pos: &mut usize| -> Option<u64> {
        let s = bytes.get(*pos..*pos + 8)?;
        *pos += 8;
        Some(u64::from_le_bytes(s.try_into().ok()?))
    };
    let take_i64 = |pos: &mut usize| -> Option<i64> {
        let s = bytes.get(*pos..*pos + 8)?;
        *pos += 8;
        Some(i64::from_le_bytes(s.try_into().ok()?))
    };
    let take_str = |pos: &mut usize| -> Option<String> {
        let len = take_u32(pos)? as usize;
        let s = bytes.get(*pos..*pos + len)?;
        *pos += len;
        std::str::from_utf8(s).ok().map(str::to_string)
    };
    let mut entries = Vec::with_capacity(count);
    for _ in 0..count {
        let stem = take_str(&mut pos)?;
        let state_path = take_str(&mut pos)?;
        let image_path = take_str(&mut pos)?;
        let ino = take_u64(&mut pos)?;
        let mtime_ns = take_i64(&mut pos)?;
        entries.push(BinStateEntry {
            stem,
            state_path,
            image_path,
            ino,
            mtime_ns,
        });
    }
    Some(DirBinIndex::from_entries(entries))
}

fn build_dir_bin_index(deps_dir: &Path, cache_path: &Path, mtime: i64, ctime: i64) -> DirBinIndex {
    use std::os::unix::fs::MetadataExt;
    let mut link_stems: Vec<(String, PathBuf, PathBuf)> = Vec::new();
    if let Ok(entries) = fs::read_dir(deps_dir) {
        for entry in entries.flatten() {
            let name_os = entry.file_name();
            let Some(name) = name_os.to_str() else {
                continue;
            };
            let Some(stem) = name.strip_suffix(".nanorust-link") else {
                continue;
            };
            let state_path = entry.path();
            let image_path = deps_dir.join(format!("{stem}.nanorust-image"));
            link_stems.push((stem.to_string(), state_path, image_path));
        }
    }
    link_stems.sort_by(|a, b| a.0.cmp(&b.0));
    let workers = crate::noop::max_workers().min(link_stems.len().max(1));
    let mut entries: Vec<BinStateEntry> = if workers <= 1 || link_stems.len() <= 8 {
        link_stems
            .into_iter()
            .filter_map(|(stem, state_path, image_path)| {
                let meta = fs::metadata(&image_path).ok()?;
                if !meta.is_file() {
                    return None;
                }
                let mtime_ns = meta.mtime().wrapping_mul(1_000_000_000).wrapping_add(meta.mtime_nsec());
                Some(BinStateEntry {
                    stem,
                    state_path: state_path.to_string_lossy().into_owned(),
                    image_path: image_path.to_string_lossy().into_owned(),
                    ino: meta.ino(),
                    mtime_ns,
                })
            })
            .collect()
    } else {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let mut slots: Vec<Option<BinStateEntry>> = (0..link_stems.len()).map(|_| None).collect();
        let parts: Vec<Vec<(usize, BinStateEntry)>> = std::thread::scope(|scope| {
            let stems_ref = &link_stems;
            let next_ref = &next;
            let handles: Vec<_> = (0..workers)
                .map(|_| {
                    scope.spawn(move || {
                        let mut local = Vec::new();
                        loop {
                            let pos = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some((stem, state_path, image_path)) = stems_ref.get(pos) else {
                                return local;
                            };
                            let Ok(meta) = fs::metadata(image_path) else {
                                continue;
                            };
                            if !meta.is_file() {
                                continue;
                            }
                            let mtime_ns = meta.mtime().wrapping_mul(1_000_000_000).wrapping_add(meta.mtime_nsec());
                            local.push((
                                pos,
                                BinStateEntry {
                                    stem: stem.clone(),
                                    state_path: state_path.to_string_lossy().into_owned(),
                                    image_path: image_path.to_string_lossy().into_owned(),
                                    ino: meta.ino(),
                                    mtime_ns,
                                },
                            ));
                        }
                    })
                })
                .collect();
            handles.into_iter().filter_map(|h| h.join().ok()).collect()
        });
        for part in parts {
            for (pos, entry) in part {
                slots[pos] = Some(entry);
            }
        }
        slots.into_iter().flatten().collect()
    };
    entries.sort_by(|a, b| a.stem.cmp(&b.stem));
    let mut buf = Vec::with_capacity(28 + entries.len() * 160);
    buf.extend_from_slice(BIN_IDX_MAGIC);
    buf.extend_from_slice(&mtime.to_le_bytes());
    buf.extend_from_slice(&ctime.to_le_bytes());
    buf.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for e in &entries {
        let sb = e.stem.as_bytes();
        buf.extend_from_slice(&(sb.len() as u32).to_le_bytes());
        buf.extend_from_slice(sb);
        let st = e.state_path.as_bytes();
        buf.extend_from_slice(&(st.len() as u32).to_le_bytes());
        buf.extend_from_slice(st);
        let im = e.image_path.as_bytes();
        buf.extend_from_slice(&(im.len() as u32).to_le_bytes());
        buf.extend_from_slice(im);
        buf.extend_from_slice(&e.ino.to_le_bytes());
        buf.extend_from_slice(&e.mtime_ns.to_le_bytes());
    }
    let _ = crate::store::write_atomic(cache_path, &buf, 0o644);
    DirBinIndex::from_entries(entries)
}

struct BinaryStateIndex {
    dirs: HashMap<PathBuf, DirBinIndex>,
}

impl BinaryStateIndex {
    fn new() -> Self {
        Self { dirs: HashMap::new() }
    }

    fn resolve(&mut self, binary: &Path) -> Option<(String, String)> {
        if let Some(hit) = direct_state_for_binary(binary) {
            return Some(hit);
        }
        let parent = binary.parent()?;
        let deps_dir = parent.join("deps");
        if deps_dir.is_dir() {
            let idx = self.dirs.entry(parent.to_path_buf()).or_insert_with(|| {
                let cache_path = bin_index_cache_path(parent);
                if let Some((mtime, ctime)) = dir_mtime_pair(&deps_dir) {
                    if let Some(loaded) = load_dir_bin_index(&cache_path, mtime, ctime) {
                        return loaded;
                    }
                    return build_dir_bin_index(&deps_dir, &cache_path, mtime, ctime);
                }
                DirBinIndex::from_entries(Vec::new())
            });
            if let Some(hit) = idx.resolve(binary) {
                return Some(hit);
            }
        }
        patch::find_state_for_binary(binary).ok()
    }
}

fn is_non_elf_output(path: &str) -> bool {
    path.ends_with(".d") || path.ends_with(".rlib") || path.ends_with(".rmeta") || path.ends_with(".o") || path.ends_with(".a")
}

fn binary_outputs_for_unit_indexed(unit: &Unit, bin_index: &mut BinaryStateIndex) -> Vec<(PathBuf, String, String)> {
    let mut out = Vec::new();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    for output in &unit.outputs {
        if is_non_elf_output(output) {
            continue;
        }
        let path = PathBuf::from(output);
        if let Some((state, image)) = direct_state_for_binary(&path)
            && seen.insert(path.clone())
        {
            out.push((path, state, image));
        }
    }
    if out.is_empty() {
        for (from, to) in &unit.uplifts {
            if is_non_elf_output(from) {
                continue;
            }
            let from_path = PathBuf::from(from);
            if let Some((state, image)) = direct_state_for_binary(&from_path)
                && seen.insert(from_path.clone())
            {
                out.push((from_path, state, image));
                continue;
            }
            if !is_non_elf_output(to) {
                let to_path = PathBuf::from(to);
                if let Some((state, image)) = direct_state_for_binary(&to_path)
                    && seen.insert(to_path.clone())
                {
                    out.push((to_path, state, image));
                }
            }
        }
    }
    if out.is_empty() {
        for output in &unit.outputs {
            if is_non_elf_output(output) {
                continue;
            }
            let path = PathBuf::from(output);
            if seen.insert(path.clone())
                && let Some((state, image)) = bin_index.resolve(&path)
            {
                out.push((path, state, image));
            }
        }
    }
    if out.is_empty() {
        for (from, to) in &unit.uplifts {
            for candidate in [from, to] {
                if is_non_elf_output(candidate) {
                    continue;
                }
                let path = PathBuf::from(candidate);
                if seen.insert(path.clone())
                    && let Some((state, image)) = bin_index.resolve(&path)
                {
                    out.push((path, state, image));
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

const SHARD_IDX_MAGIC: [u8; 8] = *b"NRSI0011";
const SHARD_PRUNE_MIN: usize = 4;
const SHARD_SEED_FANOUT_MAX: usize = 12;
const LOCAL_SHARD_SEED_FANOUT_MAX: usize = 64;
const STD_TAG_FANOUT_CAP: usize = 2;
const MISSING_TAG_FANOUT_CAP: usize = 4;
const MAX_UPSTREAM_SHARD_CRATES: usize = 128;
const MAX_UPSTREAM_SHARDS: usize = 64;
const MAX_UPSTREAM_FALLBACK_DIRS: usize = 2;
const MAX_FALLBACK_DIR_SHARDS: usize = 24;

fn scan_idents_into(text: &str, idents: &mut HashSet<String>) {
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

fn collect_edited_idents(
    changed_files: &[String],
    parsed_cache: &HashMap<String, SourceFile>,
    only_names: &std::collections::BTreeSet<&str>,
) -> HashSet<String> {
    let mut idents: HashSet<String> = HashSet::with_capacity(64);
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
        let mut matched_any = false;
        for line in text.lines() {
            let trimmed = line.trim_start();
            if trimmed.starts_with("use ")
                || trimmed.starts_with("pub use ")
                || (trimmed.starts_with("pub(") && trimmed.contains(" use "))
                || trimmed.contains("fn ")
                || trimmed.contains("-> ")
                || trimmed.starts_with("type ")
                || trimmed.starts_with("pub type ")
            {
                scan_idents_into(trimmed, &mut idents);
            }
        }
        let bytes = text.as_bytes();
        for name in only_names {
            if name.is_empty() {
                continue;
            }
            let needle = format!("fn {name}");
            let mut search_from = 0usize;
            while let Some(rel) = text[search_from..].find(&needle) {
                let hit = search_from + rel;
                let after = hit + needle.len();
                let prev_ok = hit == 0 || !(bytes[hit - 1].is_ascii_alphanumeric() || bytes[hit - 1] == b'_');
                let next_ok = after >= bytes.len() || !(bytes[after].is_ascii_alphanumeric() || bytes[after] == b'_');
                search_from = after;
                if !prev_ok || !next_ok {
                    continue;
                }
                let Some(brace_rel) = text[after..].find('{') else {
                    continue;
                };
                let brace_pos = after + brace_rel;
                let mut depth = 0i32;
                let mut pos = brace_pos;
                while pos < bytes.len() {
                    match bytes[pos] {
                        b'{' => depth += 1,
                        b'}' => {
                            depth -= 1;
                            if depth == 0 {
                                pos += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    pos += 1;
                }
                scan_idents_into(&text[hit..pos.min(bytes.len())], &mut idents);
                matched_any = true;
            }
        }
        if !matched_any {
            scan_idents_into(text, &mut idents);
        }
    }
    idents
}

fn is_core_std_crate(name: &str, include_test: bool) -> bool {
    matches!(
        name,
        "core" | "alloc" | "std" | "rustc_std_workspace_core" | "rustc_std_workspace_alloc" | "rustc_std_workspace_std"
    ) || (include_test && name == "test")
}

fn prune_nrx_tier0(pruned_paths: &[PathBuf], file_idents: &HashSet<String>, include_test: bool) -> Option<Vec<PathBuf>> {
    if pruned_paths.len() <= 4 || file_idents.is_empty() {
        return None;
    }
    let filtered: Vec<PathBuf> = pruned_paths
        .iter()
        .filter(|path| {
            let Some(name) = nrx_crate_prefix(path) else {
                return true;
            };
            is_core_std_crate(name, include_test) || file_idents.contains(name)
        })
        .cloned()
        .collect();
    (filtered.len() < pruned_paths.len() && !filtered.is_empty()).then_some(filtered)
}

const FNV1A_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV1A_PRIME: u64 = 0x0000_0100_0000_01b3;

fn fnv1a_update(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(FNV1A_PRIME);
    }
    h
}

fn fnv1a_bytes(bytes: &[u8]) -> u64 {
    fnv1a_update(FNV1A_OFFSET_BASIS, bytes)
}

fn fnv1a_lower_tagged(tag: u8, bytes: &[u8]) -> u64 {
    let mut h = fnv1a_update(FNV1A_OFFSET_BASIS, &[tag]);
    for &b in bytes {
        h ^= u64::from(b.to_ascii_lowercase());
        h = h.wrapping_mul(FNV1A_PRIME);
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
    only_names: &std::collections::BTreeSet<&str>,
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
                if snippet.contains("String")
                    || snippet.contains("to_string")
                    || snippet.contains("to_owned")
                    || snippet.contains("PathBuf")
                {
                    let h = fnv1a_bytes(b"__drop_string");
                    hashes.push(h);
                    std_tags.push(h);
                }
                if snippet.contains("Vec") || snippet.contains("vec!") || snippet.contains("collect") {
                    let h = fnv1a_bytes(b"__drop_vec");
                    hashes.push(h);
                    std_tags.push(h);
                }
            }
        }
        if !found_any && bytes.len() <= 65_536 {
            push_ident_tokens(text, &mut hashes);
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
    let h = fnv1a_update(FNV1A_OFFSET_BASIS, a);
    let h = fnv1a_update(h, &[0xff]);
    fnv1a_update(h, b)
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

struct ShardQuery<'a> {
    only_hashes: &'a [u64],
    capped_tags: &'a [u64],
    tag_cap: usize,
    seed_hashes: &'a [u64],
    fanout_cap: usize,
}

fn query_shard_index_v9(session_dir: &Path, data: &[u8], expected_stamp: (i64, i64), query: &ShardQuery<'_>) -> Option<ShardQueryResult> {
    let (expected_mtime, expected_ctime) = expected_stamp;
    let ShardQuery {
        only_hashes,
        capped_tags,
        tag_cap,
        seed_hashes,
        fanout_cap,
    } = *query;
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
    let mut selected = DenseBitSet::new_empty(count);
    let mut only_hit = false;
    for &key in only_hashes {
        let (lo, end) = shard_idx_lookup(pairs, pairs_n, key);
        if lo < end {
            only_hit = true;
            for pos in lo..end {
                let off = pos * 10;
                let idx = u16::from_le_bytes([pairs[off + 8], pairs[off + 9]]) as usize;
                if idx < count {
                    selected.insert(idx);
                }
            }
        }
    }
    let mut missed_tags = Vec::new();
    let mut high_fanout_hits: Vec<u16> = Vec::new();
    let mut high_fanout_ranges: Vec<(usize, usize)> = Vec::new();
    for &tag in capped_tags {
        let (lo, end) = shard_idx_lookup(pairs, pairs_n, tag);
        if lo == end {
            missed_tags.push(tag);
            continue;
        }
        if tag_cap == 0 || end - lo <= tag_cap {
            for pos in lo..end {
                let off = pos * 10;
                let idx = u16::from_le_bytes([pairs[off + 8], pairs[off + 9]]) as usize;
                if idx < count {
                    selected.insert(idx);
                }
            }
        } else {
            if high_fanout_hits.is_empty() {
                high_fanout_hits.resize(count, 0);
            }
            for pos in lo..end {
                let off = pos * 10;
                let idx = u16::from_le_bytes([pairs[off + 8], pairs[off + 9]]) as usize;
                if idx < count {
                    high_fanout_hits[idx] = high_fanout_hits[idx].saturating_add(1);
                }
            }
            high_fanout_ranges.push((lo, end));
        }
    }
    if !high_fanout_ranges.is_empty() {
        let mut ranked: Vec<(u16, usize)> = high_fanout_hits
            .iter()
            .enumerate()
            .filter_map(|(idx, &hits)| (hits >= 2 && !selected.contains(idx)).then_some((hits, idx)))
            .collect();
        ranked.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let multi_budget = (tag_cap.saturating_mul(2)).max(4);
        for &(_, idx) in ranked.iter().take(multi_budget) {
            selected.insert(idx);
        }
        for (lo, end) in high_fanout_ranges {
            let limit = (lo + tag_cap).min(end);
            for pos in lo..limit {
                let off = pos * 10;
                let idx = u16::from_le_bytes([pairs[off + 8], pairs[off + 9]]) as usize;
                if idx < count {
                    selected.insert(idx);
                }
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
                selected.insert(idx);
            }
        }
    }
    let mut paths = Vec::new();
    let mut cur = 0usize;
    let mut idx = 0usize;
    while idx < count && cur < names_blob.len() {
        let rel = names_blob[cur..].iter().position(|&b| b == 0)?;
        if selected.contains(idx)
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

fn build_shard_index_v9(session_dir: &Path, mtime: i64, ctime: i64, idx_path: &Path, allow_parallel: bool) -> Option<Vec<u8>> {
    use nanorust_export::section::S;
    let names = list_sorted_shard_names(session_dir)?;
    if names.len() > u16::MAX as usize {
        return None;
    }
    let paths: Vec<PathBuf> = names.iter().map(|n| session_dir.join(n)).collect();
    let workers = if allow_parallel {
        crate::noop::max_workers().min(paths.len().max(1))
    } else {
        1
    };
    let next = std::sync::atomic::AtomicUsize::new(0);
    let parts: Vec<Vec<(u64, u16)>> = std::thread::scope(|scope| {
        let paths_ref = &paths;
        let next_ref = &next;
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            handles.push(scope.spawn(move || {
                let mut local: Vec<(u64, u16)> = Vec::new();
                loop {
                    let pos = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(path) = paths_ref.get(pos) else {
                        break;
                    };
                    let shard_idx = pos as u16;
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
                                    if sym.contains("5boxed3Box") || sym.contains("3Box") {
                                        local.push((fnv1a_bytes(b"__fmt_disp_box"), shard_idx));
                                        if sym.contains("5Error") {
                                            local.push((fnv1a_bytes(b"__fmt_disp_box_error"), shard_idx));
                                        }
                                    }
                                    if sym.contains("5Error") {
                                        local.push((fnv1a_bytes(b"__fmt_disp_error"), shard_idx));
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
                                    if sym.contains("5boxed3Box") || sym.contains("3Box") {
                                        local.push((fnv1a_bytes(b"__fmt_dbg_box"), shard_idx));
                                    }
                                    if sym.contains("5Error") {
                                        local.push((fnv1a_bytes(b"__fmt_dbg_error"), shard_idx));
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

fn query_existing_session_index(session_dir: &Path, query: &ShardQuery<'_>) -> Option<ShardQueryResult> {
    let stamp = session_stamp(session_dir)?;
    let idx_path = shard_index_path(session_dir)?;
    let mapped = map_file(&idx_path)?;
    query_shard_index_v9(session_dir, mapped, stamp, query)
}

fn query_session_index_ex(session_dir: &Path, query: &ShardQuery<'_>, allow_parallel: bool) -> Option<ShardQueryResult> {
    let stamp = session_stamp(session_dir)?;
    let idx_path = shard_index_path(session_dir)?;
    if let Some(mapped) = map_file(&idx_path)
        && let Some(hit) = query_shard_index_v9(session_dir, mapped, stamp, query)
    {
        return Some(hit);
    }
    let built = build_shard_index_v9(session_dir, stamp.0, stamp.1, &idx_path, allow_parallel)?;
    query_shard_index_v9(session_dir, &built, stamp, query)
}

fn map_shards_pruned_inner(
    session_dir: &Path,
    only_hashes: &[u64],
    std_tags: &[u64],
    seed_hashes: &[u64],
    fanout_cap: usize,
    allow_parallel: bool,
) -> (Vec<&'static [u8]>, bool, bool, Vec<u64>) {
    if seed_hashes.is_empty() && only_hashes.is_empty() && std_tags.is_empty() {
        return (map_shards(session_dir), false, true, Vec::new());
    }
    let query = ShardQuery {
        only_hashes,
        capped_tags: std_tags,
        tag_cap: STD_TAG_FANOUT_CAP,
        seed_hashes,
        fanout_cap,
    };
    if let Some(res) = query_existing_session_index(session_dir, &query) {
        if res.total_shards <= SHARD_PRUNE_MIN {
            let all = map_shards(session_dir);
            return (all, false, res.only_hit, res.missed_tags);
        }
        let pruned = res.paths.len() < res.total_shards;
        let mapped = map_nrx_paths(&res.paths).into_iter().flatten().collect();
        return (mapped, pruned, res.only_hit, res.missed_tags);
    }
    if let Some(names) = list_sorted_shard_names(session_dir)
        && names.len() <= SHARD_PRUNE_MIN
    {
        let paths: Vec<PathBuf> = names.into_iter().map(|n| session_dir.join(n)).collect();
        let mapped = map_nrx_paths(&paths).into_iter().flatten().collect();
        return (mapped, false, true, Vec::new());
    }
    if let Some(res) = query_session_index_ex(session_dir, &query, allow_parallel) {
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

fn map_shards_pruned_ex(
    session_dir: &Path,
    only_hashes: &[u64],
    std_tags: &[u64],
    seed_hashes: &[u64],
    fanout_cap: usize,
) -> (Vec<&'static [u8]>, bool, bool, Vec<u64>) {
    map_shards_pruned_inner(session_dir, only_hashes, std_tags, seed_hashes, fanout_cap, true)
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
    let mut visited = DenseBitSet::new_empty(units.units.len());
    if root_idx < visited.domain_size() {
        visited.insert(root_idx);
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
        if dep < visited.domain_size() && visited.insert(dep) {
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
            if dep < visited.domain_size() && visited.insert(dep) {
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
    let mut resolved: Vec<Vec<PathBuf>> = vec![Vec::new(); pending_lookups.len()];
    for (pos, (inc_path, name)) in pending_lookups.iter().enumerate() {
        let key = (inc_path.clone(), name.clone());
        if let Some(cached) = inc_cache.all_sessions.get(&key) {
            resolved[pos] = cached.clone();
        } else if let Some(crate_dirs) = cached_inc_dirs(inc_cache, inc_path).get(name) {
            to_resolve.push((pos, crate_dirs.clone()));
        } else {
            inc_cache.all_sessions.insert(key, Vec::new());
        }
    }
    if to_resolve.len() < 2 {
        for (pos, crate_dirs) in to_resolve {
            let found = find_latest_sessions_per_dir(&crate_dirs);
            inc_cache.all_sessions.insert(pending_lookups[pos].clone(), found.clone());
            resolved[pos] = found;
        }
    } else {
        let threads = crate::noop::max_workers().min(to_resolve.len().div_ceil(4)).max(1);
        let next = std::sync::atomic::AtomicUsize::new(0);
        let parts: Vec<Vec<(usize, Vec<PathBuf>)>> = std::thread::scope(|scope| {
            let to_resolve_ref = &to_resolve;
            let next_ref = &next;
            let mut handles = Vec::with_capacity(threads);
            for _ in 0..threads {
                handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some((pos, crate_dirs)) = to_resolve_ref.get(idx) else {
                            return local;
                        };
                        local.push((*pos, find_latest_sessions_per_dir(crate_dirs)));
                    }
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap_or_default()).collect()
        });
        for part in parts {
            for (pos, found) in part {
                inc_cache.all_sessions.insert(pending_lookups[pos].clone(), found.clone());
                resolved[pos] = found;
            }
        }
    }
    let mut dirs = Vec::new();
    let mut seen_dirs = BTreeSet::new();
    for list in resolved {
        for sess in list {
            if seen_dirs.insert(sess.clone()) {
                dirs.push(sess);
            }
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
            if target.contains("boxed") || target.contains("Box") {
                if !target.contains("Debug") {
                    hashes.push(fnv1a_bytes(b"__fmt_disp_box"));
                    if target.contains("Error") {
                        hashes.push(fnv1a_bytes(b"__fmt_disp_box_error"));
                    }
                }
                if !target.contains("Display") {
                    hashes.push(fnv1a_bytes(b"__fmt_dbg_box"));
                }
            }
            if target.contains("Error") {
                if !target.contains("Debug") {
                    hashes.push(fnv1a_bytes(b"__fmt_disp_error"));
                }
                if !target.contains("Display") {
                    hashes.push(fnv1a_bytes(b"__fmt_dbg_error"));
                }
            }
            if target.contains("alloc") || target.contains("core") || target.contains("std") {
                hashes.push(fnv1a_bytes(b"__fmt_std"));
            }
            if target.contains("Display") {
                hashes.push(fnv1a_bytes(b"__fmt_display"));
            } else if target.contains("Debug") {
                hashes.push(fnv1a_bytes(b"__fmt_debug"));
            } else {
                hashes.push(fnv1a_bytes(b"__fmt_display"));
                hashes.push(fnv1a_bytes(b"__fmt_debug"));
            }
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
        let q = ShardQuery {
            only_hashes: &[],
            capped_tags: &remaining,
            tag_cap: 1,
            seed_hashes: &[],
            fanout_cap: 0,
        };
        if let Some(res) = query_existing_session_index(dir, &q) {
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

struct UpstreamQuery<'a> {
    pending_lookups: &'a [(PathBuf, String)],
    direct_externs: &'a HashSet<String>,
    file_idents: &'a HashSet<String>,
    only_hashes: &'a [u64],
    std_tags: &'a [u64],
    seed_hashes: &'a [u64],
}

fn resolve_upstream_bounded(query: &UpstreamQuery<'_>, missing_msgs: &[String], inc_cache: &mut IncDirCache) -> ResolvedUpstream {
    let UpstreamQuery {
        pending_lookups,
        direct_externs,
        file_idents,
        only_hashes,
        std_tags,
        seed_hashes,
    } = *query;
    if pending_lookups.is_empty() {
        return ResolvedUpstream {
            shards: Vec::new(),
            fallback_dirs: Vec::new(),
        };
    }
    let (missing_crates, missing_hashes) = extract_missing_callee_hints(missing_msgs);
    let mut prioritized: Vec<(PathBuf, String)> = Vec::with_capacity(pending_lookups.len().min(MAX_UPSTREAM_SHARD_CRATES));
    let mut used = DenseBitSet::new_empty(pending_lookups.len());
    for (idx, item) in pending_lookups.iter().enumerate() {
        if prioritized.len() >= MAX_UPSTREAM_SHARD_CRATES {
            break;
        }
        if missing_crates.contains(&item.1) {
            used.insert(idx);
            prioritized.push(item.clone());
        }
    }
    for (idx, item) in pending_lookups.iter().enumerate() {
        if prioritized.len() >= MAX_UPSTREAM_SHARD_CRATES {
            break;
        }
        if !used.contains(idx) && direct_externs.contains(&item.1) {
            used.insert(idx);
            prioritized.push(item.clone());
        }
    }
    for (idx, item) in pending_lookups.iter().enumerate() {
        if prioritized.len() >= MAX_UPSTREAM_SHARD_CRATES {
            break;
        }
        if !used.contains(idx) && file_idents.contains(&item.1) {
            used.insert(idx);
            prioritized.push(item.clone());
        }
    }
    for (idx, item) in pending_lookups.iter().enumerate() {
        if prioritized.len() >= MAX_UPSTREAM_SHARD_CRATES {
            break;
        }
        if used.insert(idx) {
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
    let workers = crate::noop::max_workers().min(dirs.len()).max(1);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let per_dir: Vec<(usize, Vec<PathBuf>, usize)> = std::thread::scope(|scope| {
        let dirs_ref = &dirs;
        let next_ref = &next;
        let tags_ref = combined_tags.as_slice();
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            handles.push(scope.spawn(move || {
                let mut local = Vec::new();
                loop {
                    let pos = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(dir) = dirs_ref.get(pos) else {
                        return local;
                    };
                    let q = ShardQuery {
                        only_hashes: use_only,
                        capped_tags: tags_ref,
                        tag_cap,
                        seed_hashes: use_seeds,
                        fanout_cap: SHARD_SEED_FANOUT_MAX,
                    };
                    if let Some(res) = query_session_index_ex(dir, &q, false) {
                        local.push((pos, res.paths, res.total_shards));
                    }
                }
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
    let threads = crate::noop::max_workers().min(nrx_paths.len().div_ceil(4)).max(1);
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
    Unsupported(String),
}

impl DeltaResult {
    fn reason(&self) -> String {
        match self {
            Self::Compiled(_, _) => "compiled".to_string(),
            Self::NoInstances => "no instances in export".to_string(),
            Self::MissingCallee(msgs) => format!("missing callee: {}", msgs.join("; ")),
            Self::Failed(msg) | Self::HardRefused(msg) | Self::Unsupported(msg) => msg.clone(),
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
    let mut visited = DenseBitSet::new_empty(deps.len());
    let mut stack = Vec::with_capacity(16);
    if start < visited.domain_size() {
        visited.insert(start);
        stack.push(start);
    }
    let mut out = Vec::new();
    while let Some(idx) = stack.pop() {
        if idx != start && idx != root_idx && all_dirty.contains(&idx) {
            out.push(idx);
        }
        for &dep in &deps[idx] {
            if dep < visited.domain_size() && visited.insert(dep) {
                stack.push(dep);
            }
        }
    }
    out.sort_unstable();
    out
}

fn build_prefix_to_path(old_rec: &crate_table::Record<'_>, cwd: &str) -> HashMap<String, String> {
    let mut map = HashMap::new();
    for ei in 0..old_rec.entry_count() {
        let e = old_rec.entry(ei);
        if let Some(prefix) = e.key.strip_suffix(crate_table::FILE_KEY) {
            let (p, _, present) = old_rec.file(e.file as usize);
            if present {
                let resolved = if let Some(stripped) = p.strip_prefix("/nanorust/ws/") {
                    resolve_path(stripped, cwd)
                } else if let Some(stripped) = strip_ws_alias(p) {
                    resolve_path(stripped, cwd)
                } else {
                    resolve_path(p, cwd)
                };
                map.insert(prefix.to_string(), crate_table::normalize(&resolved));
            }
        }
    }
    map
}

struct DeltaCompileCtx<'a> {
    full_table: Option<&'a crate_table::Table>,
    prefix_to_path: &'a HashMap<String, String>,
    changed_paths: &'a HashSet<String>,
    root_file: &'a str,
    edition: Edition,
    local_static: &'static [u8],
    panic_symbols: &'a BTreeMap<String, (String, Signature)>,
    cfg: &'a [(String, Option<String>)],
    overflow_checks: bool,
    only_sorted: BTreeSet<String>,
    only_fn_names: BTreeSet<&'a str>,
    trace: bool,
    start: Instant,
}

impl<'a> DeltaCompileCtx<'a> {
    fn compile(
        &self,
        parsed_cache: &mut HashMap<String, SourceFile>,
        deps_static: Vec<&'static [u8]>,
        upstream_shard_dirs: Vec<PathBuf>,
        allow_no_instances: bool,
    ) -> DeltaResult {
        let DeltaCompileCtx {
            full_table,
            prefix_to_path,
            changed_paths,
            root_file,
            edition,
            local_static,
            panic_symbols,
            cfg,
            overflow_checks,
            ref only_sorted,
            ref only_fn_names,
            trace,
            start,
        } = *self;
        let cfg_ref = cfg;
        let target_cfg = Target {
            record: local_static,
            deps: deps_static,
            panic_symbols: panic_symbols.clone(),
            cfg: Some(cfg.to_vec()),
            overflow_checks,
        };
        let splice = match full_table {
            Some(table) => compile_bodies_with_upstream(table, &mut DiskSources, target_cfg, upstream_shard_dirs, Some(only_sorted)),
            None => {
                let need_macro_lib = !only_fn_names.is_empty()
                    && changed_paths.iter().any(|cp| {
                        let check =
                            |text: &str| text.contains("macro_rules!") || text.contains("macro_use") || source_has_custom_macro_call(text);
                        if let Some(sf) = parsed_cache.get(cp) {
                            check(&sf.source)
                        } else {
                            fs::read_to_string(cp).is_ok_and(|s| check(&s))
                        }
                    });
                let macro_lib = if need_macro_lib {
                    build_local_macro_library(root_file, prefix_to_path, parsed_cache, edition)
                } else {
                    None
                };
                let macro_lib_ref = macro_lib.as_ref();
                let cfg_pairs: Vec<(&str, Option<&str>)> = cfg_ref.iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect();
                let expand_sf = |sf: SourceFile| -> SourceFile {
                    if only_fn_names.is_empty()
                        || (!changed_paths.is_empty() && !changed_paths.contains(&sf.path))
                        || !sf.source.contains('!')
                        || !only_fn_names.iter().any(|name| sf.source.contains(*name))
                    {
                        return sf;
                    }
                    let (src_in, file_in) =
                        if sf.source.contains("macro_rules!") || macro_lib_ref.is_some_and(|lib| lib.any_invoked_in(&sf.source)) {
                            let options = nanorust_syntax::expand::Options {
                                edition,
                                file_name: &sf.path,
                                crate_name: "",
                                cfg: &cfg_pairs,
                                env: None,
                                library: macro_lib_ref,
                                read: None,
                            };
                            match nanorust_syntax::expand::expand_with(&sf.source, &options) {
                                Ok(exp) => {
                                    let expanded = if exp.source.contains("__nanorust_format_args__") {
                                        exp.source.replace("__nanorust_format_args__", "format_args!")
                                    } else {
                                        exp.source
                                    };
                                    let mut parsed = nanorust_syntax::File::default();
                                    if parsed.parse(&expanded, edition).is_none() {
                                        (expanded, parsed)
                                    } else {
                                        (sf.source, sf.file)
                                    }
                                }
                                _ => (sf.source, sf.file),
                            }
                        } else {
                            (sf.source, sf.file)
                        };
                    let (source, file) = nanorust_front::macros::expand_only_parsed(
                        src_in,
                        file_in,
                        &sf.path,
                        edition,
                        overflow_checks,
                        Some(cfg_ref),
                        only_fn_names,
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
                let mut load = |parent_path: &str, name: &str, prefix: &str| -> Option<SourceFile> {
                    if let Some(norm) = prefix_to_path.get(prefix) {
                        if let Some(sf) = parsed_cache.remove(norm) {
                            return Some(expand_sf(sf));
                        }
                        if let Ok(source) = fs::read_to_string(norm) {
                            let mut file = nanorust_syntax::File::default();
                            if file.parse(&source, edition).is_some() {
                                return None;
                            }
                            return Some(expand_sf(SourceFile {
                                path: norm.clone(),
                                source,
                                file,
                            }));
                        }
                    }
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
                splice_crate_with_upstream(root_sf, &mut load, target_cfg, upstream_shard_dirs, Some(only_sorted))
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
                let any_unsupported = splice
                    .refused
                    .iter()
                    .any(|(_, err)| !matches!(err, nanorust_front::Error::Missing(_)));
                if any_unsupported {
                    return DeltaResult::Unsupported(summary);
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
}

fn nrx_crate_prefix(path: &Path) -> Option<&str> {
    let stem = path.file_stem()?.to_str()?;
    let (name, _) = stem.rsplit_once('-')?;
    Some(name)
}

const LOCAL_MACRO_FILES_MAX: usize = 256;
const LOCAL_MACRO_FILE_BYTES_MAX: u64 = 256 * 1024;

fn is_builtin_macro_name(name: &str) -> bool {
    matches!(
        name,
        "println"
            | "eprintln"
            | "print"
            | "eprint"
            | "format"
            | "format_args"
            | "write"
            | "writeln"
            | "vec"
            | "assert"
            | "assert_eq"
            | "assert_ne"
            | "debug_assert"
            | "debug_assert_eq"
            | "debug_assert_ne"
            | "panic"
            | "todo"
            | "unimplemented"
            | "unreachable"
            | "matches"
            | "dbg"
            | "cfg"
            | "concat"
            | "stringify"
            | "file"
            | "line"
            | "column"
            | "module_path"
            | "env"
            | "option_env"
            | "include"
            | "include_str"
            | "include_bytes"
            | "compile_error"
    )
}

fn source_has_custom_macro_call(source: &str) -> bool {
    let bytes = source.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'!' && i > 0 {
            let mut k = i;
            while k > 0 && (bytes[k - 1].is_ascii_alphanumeric() || bytes[k - 1] == b'_') {
                k -= 1;
            }
            if k < i
                && (bytes[k].is_ascii_alphabetic() || bytes[k] == b'_')
                && let Ok(name) = std::str::from_utf8(&bytes[k..i])
                && !is_builtin_macro_name(name)
            {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && matches!(bytes[j], b'(' | b'[' | b'{') {
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

fn build_local_macro_library(
    root_file: &str,
    prefix_to_path: &HashMap<String, String>,
    parsed_cache: &HashMap<String, SourceFile>,
    edition: Edition,
) -> Option<nanorust_syntax::expand::Library> {
    let norm_root = crate_table::normalize(root_file);
    let root_dir = Path::new(&norm_root).parent().map(Path::to_path_buf);
    let mut paths: BTreeSet<String> = BTreeSet::new();
    paths.insert(norm_root);
    for p in prefix_to_path.values() {
        paths.insert(p.clone());
    }
    let mut lib = nanorust_syntax::expand::Library::default();
    for path in paths.into_iter().take(LOCAL_MACRO_FILES_MAX) {
        let owned: String;
        let text: &str = if let Some(sf) = parsed_cache.get(&path) {
            sf.source.as_str()
        } else {
            let Ok(meta) = fs::metadata(&path) else {
                continue;
            };
            if meta.len() > LOCAL_MACRO_FILE_BYTES_MAX {
                continue;
            }
            let Ok(s) = fs::read_to_string(&path) else {
                continue;
            };
            owned = s;
            owned.as_str()
        };
        if !text.contains("macro_rules!") {
            continue;
        }
        let rel = root_dir
            .as_deref()
            .and_then(|dir| Path::new(&path).strip_prefix(dir).ok())
            .and_then(|p| p.to_str())
            .unwrap_or(&path);
        let module = nanorust_syntax::expand::module_of(rel);
        lib.add_crate_source_edition("crate", &module, text, edition);
    }
    (!lib.is_empty()).then_some(lib)
}

fn has_line_sensitive_tokens(source: &str) -> bool {
    source.contains("line!")
        || source.contains("column!")
        || source.contains("dbg!")
        || source.contains("Location::caller")
        || source.contains("track_caller")
        || source.contains("include!")
        || source.contains("include_str!")
        || source.contains("include_bytes!")
}

fn unsupported_needs_more_records(msg: &str) -> bool {
    msg.contains("did not lower")
        || msg.contains("layout")
        || msg.contains("unresolved")
        || msg.contains("unknown")
        || msg.contains("missing")
        || msg.contains("not found")
        || msg.contains("Deref")
        || msg.contains("deref")
        || msg.contains("trait")
        || msg.contains("receiver")
        || msg.contains("signature")
        || msg.contains("field")
        || msg.contains("callee")
        || msg.contains("vtable")
        || msg.contains("impl")
}

fn line_has_fn_decl(line: &str, needle: &str) -> bool {
    let bytes = line.as_bytes();
    let mut pos = 0usize;
    while let Some(rel) = line[pos..].find(needle) {
        let start = pos + rel;
        let end = start + needle.len();
        let before_ok = start == 0 || !(bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_');
        let after_ok = end == bytes.len() || !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
        if before_ok && after_ok {
            return true;
        }
        pos = start + 1;
    }
    false
}

fn has_inline_always_in_text(text: &str, fn_name: &str) -> bool {
    let needle = format!("fn {fn_name}");
    let lines: Vec<&str> = text.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        if line_has_fn_decl(line, &needle) {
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

fn extract_only_fn_names(only: &HashSet<String>) -> std::collections::BTreeSet<&str> {
    only.iter()
        .filter_map(|key| {
            let name = last_segment(key).strip_prefix("fn ")?;
            Some(name.split_once('#').map_or(name, |(n, _)| n))
        })
        .collect()
}

fn matching_mono_symbols(bufs: &[&[u8]], local_krate: &[u8], only_names: &std::collections::BTreeSet<&str>) -> BTreeSet<String> {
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

fn rustc_delta_enabled() -> bool {
    std::env::var("NANORUST_FASTPATH_RUSTC_DELTA").map_or(true, |value| value != "0")
}

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

type ObjMeta = (u64, u64, u64, i64, i64);

const DELTA_DATA_SEC_HASH_MAX: u64 = 1024 * 1024;

fn hash_object_file(path: &Path) -> Option<u64> {
    let file = fs::File::open(path).ok()?;
    let mapped = MappedArchive::open(&file).ok()?;
    Some(elf_patch::alloc_content_hash(mapped.as_slice()))
}

fn snapshot_session_objects(session_dir: &Path, hash_contents: bool) -> (HashMap<std::ffi::OsString, (ObjMeta, Option<u64>)>, u64) {
    use std::os::unix::fs::MetadataExt;
    let mut out = HashMap::new();
    let mut total_bytes = 0u64;
    let Ok(entries) = fs::read_dir(session_dir) else {
        return (out, 0);
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        if Path::new(&name).extension().is_none_or(|ext| ext != "o") {
            continue;
        }
        let Ok(meta) = entry.metadata() else {
            continue;
        };
        if !meta.is_file() {
            continue;
        }
        let size = meta.size();
        total_bytes = total_bytes.saturating_add(size);
        let digest = if hash_contents { hash_object_file(&entry.path()) } else { None };
        out.insert(name, ((meta.dev(), meta.ino(), size, meta.mtime(), meta.mtime_nsec()), digest));
    }
    (out, total_bytes)
}

fn newest_other_session_dir(crate_inc_dir: &Path, old_name: &std::ffi::OsStr) -> Option<PathBuf> {
    let entries = fs::read_dir(crate_inc_dir).ok()?;
    let mut best: Option<(SystemTime, PathBuf)> = None;
    for entry in entries.flatten() {
        let name = entry.file_name();
        if name == old_name {
            continue;
        }
        let name_str = name.to_string_lossy();
        if !name_str.starts_with("s-") || name_str.ends_with("-working") {
            continue;
        }
        let path = entry.path();
        let Ok(meta) = fs::metadata(&path) else {
            continue;
        };
        if !meta.is_dir() {
            continue;
        }
        let modified = meta.modified().unwrap_or(SystemTime::UNIX_EPOCH);
        if best.as_ref().is_none_or(|(prev, _)| modified > *prev) {
            best = Some((modified, path));
        }
    }
    best.map(|(_, path)| path)
}

fn path_is_under(path: &str, prefix: &str) -> bool {
    if !path.starts_with(prefix) {
        return false;
    }
    path.len() == prefix.len() || path.as_bytes()[prefix.len()] == b'/'
}

const DELTA_BASE_MARKER: &str = "nanorust-delta-base";
const TIER1_PATCHED_MARKER: &str = "nanorust-tier1-patched";
const TIER0_HINTS_FILE: &str = "nanorust-tier0-hints.txt";
const TIER0_HINTS_MAX: usize = 16;

fn session_lock_name(session_name: &std::ffi::OsStr) -> Option<String> {
    let name = session_name.to_str()?;
    let (prefix, _) = name.rsplit_once('-')?;
    if !prefix.starts_with("s-") {
        return None;
    }
    Some(format!("{prefix}.lock"))
}

fn is_rustc_incremental_file(name: &str) -> bool {
    name.ends_with(".o") || name == "dep-graph.bin" || name == "query-cache.bin" || name == "work-products.bin" || name == "metadata.rmeta"
}

fn stage_and_snapshot_session_dir(
    src: &Path,
    dst: &Path,
    max_objs: Option<usize>,
) -> Option<HashMap<std::ffi::OsString, (ObjMeta, Option<u64>)>> {
    use std::os::unix::fs::MetadataExt;
    let lock_name = dst.file_name().and_then(session_lock_name)?;
    let parent = dst.parent()?;
    let entries = fs::read_dir(src).ok()?;
    let mut files: Vec<(std::ffi::OsString, PathBuf, ObjMeta, bool)> = Vec::new();
    let mut obj_count = 0usize;
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if !is_rustc_incremental_file(&name_str) {
            continue;
        }
        let path = entry.path();
        let Ok(meta) = fs::metadata(&path) else {
            continue;
        };
        if !meta.is_file() {
            continue;
        }
        let is_obj = name_str.ends_with(".o");
        if is_obj {
            obj_count += 1;
            if max_objs.is_some_and(|limit| obj_count > limit) {
                return None;
            }
        }
        let key = (meta.dev(), meta.ino(), meta.len(), meta.mtime(), meta.mtime_nsec());
        files.push((name, path, key, is_obj));
    }
    if obj_count == 0 {
        return None;
    }
    if fs::create_dir_all(dst).is_err() {
        return None;
    }
    if fs::File::create(parent.join(&lock_name)).is_err() {
        return None;
    }
    let mut old_objs = HashMap::with_capacity(obj_count);
    for (name, path, key, is_obj) in files {
        let target_path = dst.join(&name);
        if fs::hard_link(&path, &target_path).is_err() && fs::copy(&path, &target_path).is_err() {
            return None;
        }
        if is_obj {
            old_objs.insert(name, (key, None));
        }
    }
    Some(old_objs)
}

fn find_delta_base_session(delta_store_dir: &Path, old_session_name: &std::ffi::OsStr) -> Option<PathBuf> {
    let base = fs::read_to_string(delta_store_dir.join(DELTA_BASE_MARKER)).ok()?;
    if base.as_str() != old_session_name.to_string_lossy().as_ref() {
        return None;
    }
    newest_other_session_dir(delta_store_dir, std::ffi::OsStr::new(""))
}

fn commit_delta_session(delta_store_dir: &Path, session_dir_new: &Path, old_session_name: &std::ffi::OsStr) {
    let Some(new_name) = session_dir_new.file_name() else {
        return;
    };
    let _ = fs::remove_dir_all(delta_store_dir);
    if fs::create_dir_all(delta_store_dir).is_err() {
        return;
    }
    let dst = delta_store_dir.join(new_name);
    if fs::rename(session_dir_new, &dst).is_ok() {
        let marker = old_session_name.to_string_lossy();
        let _ = crate::store::write_atomic(&delta_store_dir.join(DELTA_BASE_MARKER), marker.as_bytes(), 0o644);
    }
}

fn append_delta_ws_remaps(args: &mut Vec<String>, ws: Option<&str>, cwd: &str, target: Option<&str>) {
    let mut canonical_ws: Option<String> = None;
    if let Some(ws) = ws {
        args.push(format!("--remap-path-prefix={ws}={}", crate::wrapper::REMAPPED_WS));
        if let Ok(canon) = fs::canonicalize(ws)
            && let Some(canon_str) = canon.to_str()
        {
            let plain = nanorust::roots::plain(canon_str);
            if plain != ws {
                args.push(format!("--remap-path-prefix={plain}={}", crate::wrapper::REMAPPED_WS));
                canonical_ws = Some(plain);
            }
        }
        let plain_cwd = nanorust::roots::plain(cwd);
        if Path::new(ws) == Path::new(&plain_cwd) {
            args.push(crate::incremental::ws_remap(ws, &plain_cwd, crate::wrapper::REMAPPED_WS));
        } else if path_is_under(&plain_cwd, ws) {
            let tail = plain_cwd[ws.len()..].trim_start_matches('/');
            if tail.is_empty() {
                args.push(format!("-Zremap-cwd-prefix={}", crate::wrapper::REMAPPED_WS));
            } else {
                args.push(format!("-Zremap-cwd-prefix={}/{tail}", crate::wrapper::REMAPPED_WS));
            }
        } else if let Some(canon) = &canonical_ws {
            if Path::new(canon) == Path::new(&plain_cwd) {
                args.push(format!("-Zremap-cwd-prefix={}", crate::wrapper::REMAPPED_WS));
            } else if path_is_under(&plain_cwd, canon) {
                let tail = plain_cwd[canon.len()..].trim_start_matches('/');
                if tail.is_empty() {
                    args.push(format!("-Zremap-cwd-prefix={}", crate::wrapper::REMAPPED_WS));
                } else {
                    args.push(format!("-Zremap-cwd-prefix={}/{tail}", crate::wrapper::REMAPPED_WS));
                }
            }
        }
    }
    if let Some(target) = target
        && !ws.is_some_and(|w| path_is_under(target, w))
        && !canonical_ws.as_deref().is_some_and(|w| path_is_under(target, w))
    {
        args.push(format!("--remap-path-prefix={target}={}", crate::wrapper::REMAPPED_TARGET));
        if let Ok(canon) = fs::canonicalize(target)
            && let Some(canon_str) = canon.to_str()
        {
            let plain = nanorust::roots::plain(canon_str);
            if plain != target
                && !ws.is_some_and(|w| path_is_under(&plain, w))
                && !canonical_ws.as_deref().is_some_and(|w| path_is_under(&plain, w))
            {
                args.push(format!("--remap-path-prefix={plain}={}", crate::wrapper::REMAPPED_TARGET));
            }
        }
    }
}

struct RustcDeltaPaths<'a> {
    target: &'a Path,
    tmp_out: &'a Path,
    delta_inc_root: &'a Path,
    export_dir_opt: Option<&'a Path>,
}

fn build_rustc_delta_command(
    root_unit: &Unit,
    driver_env: &[(String, String)],
    paths: &RustcDeltaPaths<'_>,
    links_elf: bool,
    no_link: bool,
) -> Option<std::process::Command> {
    let RustcDeltaPaths {
        target,
        tmp_out,
        delta_inc_root,
        export_dir_opt,
    } = *paths;
    let rustc_exe = root_unit.argv.first()?;
    let config = crate::config::Config::from_env();
    let backend = config.backend.filter(|p| p.is_file())?;
    let cached_rustc = driver_env
        .iter()
        .find(|(k, _)| k == "NANORUST_CACHED_RUSTC")
        .map(|(_, v)| v.as_str())
        .filter(|v| !v.is_empty() && Path::new(v).is_file());
    let cached_version = driver_env
        .iter()
        .find(|(k, _)| k == "NANORUST_CACHED_VERSION")
        .map(|(_, v)| v.as_str())
        .filter(|v| !v.is_empty());
    let cached_sysroot = driver_env
        .iter()
        .find(|(k, _)| k == "NANORUST_CACHED_SYSROOT")
        .map(|(_, v)| v.as_str())
        .filter(|v| !v.is_empty());
    let store = config
        .store
        .as_deref()
        .and_then(|root| crate::store::Store::open_existing(root).ok());
    let toolchain = if let (Some(version), Some(sysroot)) = (cached_version, cached_sysroot) {
        Some(crate::toolchain::Toolchain {
            version: version.to_string(),
            sysroot: sysroot.to_string(),
        })
    } else {
        crate::toolchain::identify(&config.home, Path::new(cached_rustc.unwrap_or(rustc_exe))).ok()
    };
    let backend_arg = crate::toolchain::backend_argument(store.as_ref(), toolchain.as_ref(), &backend);
    let mut cmd = std::process::Command::new(cached_rustc.unwrap_or(rustc_exe));
    let mut args = Vec::with_capacity(root_unit.argv.len() + 12);
    let mut i = 1usize;
    let mut has_threads = false;
    let mut has_binary_dep = false;
    while i < root_unit.argv.len() {
        let arg = &root_unit.argv[i];
        if arg == "--out-dir" || arg == "-o" {
            i += 2;
            continue;
        }
        if arg == "-C" && root_unit.argv.get(i + 1).is_some_and(|next| next.starts_with("incremental=")) {
            i += 2;
            continue;
        }
        if links_elf && !no_link && arg == "-C" && root_unit.argv.get(i + 1).is_some_and(|next| next.starts_with("linker=")) {
            i += 2;
            continue;
        }
        if arg.starts_with("--out-dir=")
            || arg.starts_with("-Zcodegen-backend=")
            || arg.starts_with("-Cincremental=")
            || (links_elf && !no_link && arg.starts_with("-Clinker="))
        {
            i += 1;
            continue;
        }
        if arg == "-Z" && root_unit.argv.get(i + 1).is_some_and(|next| next.starts_with("codegen-backend=")) {
            i += 2;
            continue;
        }
        if arg.starts_with("-Zthreads=") || (arg == "-Z" && root_unit.argv.get(i + 1).is_some_and(|next| next.starts_with("threads="))) {
            has_threads = true;
        }
        if arg == "-Zbinary-dep-depinfo" || (arg == "-Z" && root_unit.argv.get(i + 1).is_some_and(|next| next == "binary-dep-depinfo")) {
            has_binary_dep = true;
        }
        args.push(arg.clone());
        i += 1;
    }
    args.push("--out-dir".to_string());
    args.push(tmp_out.to_string_lossy().into_owned());
    args.push(format!("-Cincremental={}", delta_inc_root.display()));
    args.push(format!("-Zcodegen-backend={backend_arg}"));
    if no_link {
        args.push("-Zno-link".to_string());
    } else if links_elf && Path::new("/bin/true").is_file() {
        args.push("-C".to_string());
        args.push("linker=/bin/true".to_string());
    }
    if !has_binary_dep {
        args.push("-Zbinary-dep-depinfo".to_string());
    }
    if !has_threads {
        let cap = if links_elf {
            crate::wrapper::FRONTEND_THREADS_MAX
        } else {
            crate::wrapper::LIBRARY_FRONTEND_THREADS_MAX
        };
        let threads = std::env::var("NANORUST_THREADS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .filter(|n| *n >= 1)
            .unwrap_or_else(|| crate::noop::max_workers().min(cap));
        if threads > 1 {
            args.push(format!("-Zthreads={threads}"));
        }
    }
    if let Ok(extra) = std::env::var("NANORUST_RUSTC_FLAGS") {
        args.extend(extra.split_whitespace().map(str::to_string));
    }
    let cargo_home = nanorust::roots::plain(&crate::wrapper::cargo_home());
    let ws = root_unit
        .env
        .iter()
        .chain(driver_env.iter())
        .find_map(|(k, v)| (k == "NANORUST_WS" && !v.is_empty()).then_some(v.clone()))
        .or_else(|| std::env::var("NANORUST_WS").ok().filter(|v| !v.is_empty()))
        .or_else(|| crate::wrapper::workspace_root(Path::new(&root_unit.cwd), &cargo_home))
        .map(|v| nanorust::roots::plain(&v));
    let target_str = nanorust::roots::plain(&target.to_string_lossy());
    let target_opt = (!target_str.is_empty()).then_some(target_str.as_str());
    append_delta_ws_remaps(&mut args, ws.as_deref(), &root_unit.cwd, target_opt);
    let is_test = root_unit.argv.iter().any(|a| a == "--test");
    let ws_alias = (!is_test)
        .then(|| {
            store.as_ref().and_then(|store| {
                ws.as_deref()
                    .filter(|ws| store.ws_alias_allowed(ws, target_opt))
                    .and_then(|ws| store.ensure_ws_alias(ws).ok().map(|alias| (ws.to_string(), alias)))
            })
        })
        .flatten();
    if let Some((_, alias)) = &ws_alias {
        args.push(format!("--remap-path-prefix={alias}={}", crate::wrapper::REMAPPED_WS));
    }
    cmd.args(&args);
    cmd.current_dir(&root_unit.cwd);
    cmd.env_remove("RUSTC_WRAPPER");
    cmd.env_remove("RUSTC_WORKSPACE_WRAPPER");
    cmd.env_remove("NANORUST_WRAPPER");
    for (k, v) in driver_env.iter().chain(root_unit.env.iter()) {
        if k == "RUSTC_WRAPPER" || k == "RUSTC_WORKSPACE_WRAPPER" || k == "NANORUST_WRAPPER" {
            continue;
        }
        if (k == "CARGO_MANIFEST_DIR" || k == "CARGO_MANIFEST_PATH")
            && let Some((ws_dir, alias)) = &ws_alias
            && path_is_under(v, ws_dir)
        {
            cmd.env(k, format!("{alias}{}", &v[ws_dir.len()..]));
            continue;
        }
        cmd.env(k, v);
    }
    if let Some(store_root) = config.store.as_deref()
        && crate::fnstore::enabled()
    {
        if std::env::var_os(crate::fnstore::ENV_ROOT).is_none() {
            cmd.env(crate::fnstore::ENV_ROOT, crate::fnstore::root(store_root));
        }
        if std::env::var_os(crate::fnstore::ENV_IDENTITIES).is_none() && crate::fnstore::identities_supported(None) {
            cmd.env(crate::fnstore::ENV_IDENTITIES, "1");
        }
    }
    if let Some(export_dir) = export_dir_opt
        && fs::create_dir_all(export_dir).is_ok()
    {
        cmd.env("NANORUST_EXPORT", export_dir);
        cmd.env("NANORUST_EXPORT_EXTERN", "missing");
    } else {
        cmd.env_remove("NANORUST_EXPORT");
        cmd.env_remove("NANORUST_EXPORT_EXTERN");
    }
    Some(cmd)
}

type BinSessionKey = (PathBuf, String, String);

struct BinTarget {
    unit_idx: usize,
    bin_out: PathBuf,
    uplifts: Vec<PathBuf>,
    sess_key: Option<BinSessionKey>,
    state_path: String,
    image_path: String,
}

const RUSTC_DELTA_CANDIDATE_OBJS_MAX: usize = 1024;
const RUSTC_DELTA_CHANGED_OBJS_MAX: usize = 32;
const RUSTC_DELTA_SINGLE_BIN_OBJS_MAX: usize = 512;

struct RustcDeltaCtx<'a> {
    root_unit: &'a Unit,
    driver_env: &'a [(String, String)],
    target: &'a Path,
    crate_name: &'a str,
    session_dir: &'a Path,
    bin_targets: &'a [BinTarget],
    archive_targets: &'a [(PathBuf, Vec<PathBuf>)],
    all_dirty_len: usize,
    is_root_bin: bool,
    root_is_elf: bool,
    only_fn_names: Option<&'a BTreeSet<&'a str>>,
    start: Instant,
    trace: bool,
    strict: bool,
}

fn sym_matches_fn_name(sym: &[u8], name: &str) -> bool {
    let len_prefix = format!("{}{name}", name.len());
    let needle = len_prefix.as_bytes();
    let mut pos = 0usize;
    while pos + needle.len() <= sym.len() {
        if &sym[pos..pos + needle.len()] == needle {
            let prev_digit = pos > 0 && sym[pos - 1].is_ascii_digit();
            let after = pos + needle.len();
            let next_ident = after < sym.len() && (sym[after].is_ascii_lowercase() || sym[after] == b'_');
            if !prev_digit && !next_ident {
                return true;
            }
        }
        pos += 1;
    }
    false
}

fn filter_cgu_syms_by_fn_names(obj: &[u8], names: &BTreeSet<&str>) -> Option<HashSet<Vec<u8>>> {
    let info = parse_elf64_sym_info(obj)?;
    let symtab = &obj[info.symtab_off..info.symtab_off + info.symtab_size];
    let strtab = &obj[info.strtab_off..info.strtab_off + info.strtab_size];
    let sym_count = info.symtab_size / info.symtab_entsize;
    let mut out = HashSet::new();
    for idx in 1..sym_count {
        let base = idx * info.symtab_entsize;
        let shndx = read_u16_le(symtab, base + 6)?;
        if shndx == 0 || shndx >= 0xff00 {
            continue;
        }
        let st_info = symtab[base + 4];
        let st_type = st_info & 0x0f;
        let st_size = read_u64_le(symtab, base + 16)?;
        if st_type != 2 && st_size == 0 {
            continue;
        }
        let st_name = read_u32_le(symtab, base)? as usize;
        let Some(sym_name) = cstr_at(strtab, st_name) else {
            continue;
        };
        if !sym_name.is_empty() && names.iter().any(|n| sym_matches_fn_name(sym_name, n)) {
            out.insert(sym_name.to_vec());
        }
    }
    Some(out)
}

fn try_rustc_delta_live_patch(
    ctx: &RustcDeltaCtx<'_>,
    new_syntax: Option<&[u8]>,
    stages: &mut StageTrace,
) -> Option<(LivePatchReport, bool)> {
    let RustcDeltaCtx {
        root_unit,
        driver_env,
        target,
        crate_name,
        session_dir,
        bin_targets,
        archive_targets,
        all_dirty_len,
        is_root_bin,
        root_is_elf,
        only_fn_names,
        start,
        trace,
        strict,
    } = *ctx;
    if strict
        || !rustc_delta_enabled()
        || (bin_targets.is_empty() && archive_targets.is_empty())
        || (new_syntax.is_none() && (!is_root_bin || all_dirty_len != 1 || !archive_targets.is_empty()))
        || session_dir.join(TIER1_PATCHED_MARKER).exists()
    {
        return None;
    }
    if !bin_targets
        .iter()
        .all(|bt| Path::new(&bt.state_path).is_file() && Path::new(&bt.image_path).is_file())
    {
        return None;
    }
    let crate_inc_dir = session_dir.parent()?;
    let crate_inc_name = crate_inc_dir.file_name()?;
    let old_session_name = session_dir.file_name()?;
    let delta_store_dir = target.join(".nanorust-delta-inc").join(crate_inc_name);
    let base_session_dir = find_delta_base_session(&delta_store_dir, old_session_name).unwrap_or_else(|| session_dir.to_path_buf());
    let base_session_name = base_session_dir.file_name()?;
    if session_lock_name(base_session_name).is_none()
        || !base_session_dir.join("dep-graph.bin").is_file()
        || !base_session_dir.join("work-products.bin").is_file()
    {
        return None;
    }
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let tmp_inc_root = target.join(format!(".nanorust-delta-tmp-{}-{unique}", std::process::id()));
    let _inc_guard = TempDirGuard(tmp_inc_root.clone());
    let staged_crate_inc = tmp_inc_root.join(crate_inc_name);
    let staged_base = staged_crate_inc.join(base_session_name);
    let single_bin_limit = (is_root_bin && all_dirty_len == 1).then_some(RUSTC_DELTA_SINGLE_BIN_OBJS_MAX);
    let Some(old_objs) = stage_and_snapshot_session_dir(&base_session_dir, &staged_base, single_bin_limit) else {
        if trace && single_bin_limit.is_some() {
            eprintln!("nanorust-fastpath: rustc-delta skipped crate={crate_name}: staging failed or exceeded single-bin obj limit");
        }
        return None;
    };
    let tmp_out = std::env::temp_dir().join(format!("nanorust-delta-{}-{unique}", std::process::id()));
    if fs::create_dir_all(&tmp_out).is_err() {
        return None;
    }
    let _guard = TempDirGuard(tmp_out.clone());
    let needs_session_export = !session_dir.join(SESSION_RECORD).is_file();
    let export_dir_buf = target.join(EXPORT_DIRECTORY);
    let export_dir_opt = needs_session_export.then_some(export_dir_buf.as_path());
    let root_is_staticlib = archive_targets
        .iter()
        .any(|(path, _)| path.extension().is_some_and(|ext| ext == "a"));
    let mut cmd = build_rustc_delta_command(
        root_unit,
        driver_env,
        &RustcDeltaPaths {
            target,
            tmp_out: &tmp_out,
            delta_inc_root: &tmp_inc_root,
            export_dir_opt,
        },
        root_is_elf,
        root_is_staticlib,
    )?;
    let compile_t0 = Instant::now();
    let output = cmd.output().ok()?;
    stages.compile_us += compile_t0.elapsed().as_micros();
    if !output.status.success() {
        if trace {
            let stderr = String::from_utf8_lossy(&output.stderr);
            let first = stderr.lines().next().unwrap_or("non-zero exit");
            eprintln!("nanorust-fastpath: rustc-delta failed crate={crate_name}: {first}");
        }
        return None;
    }
    let dep_info = tmp_out.join(Path::new(root_unit.dep_info()?).file_name()?);
    let deps = nanorust::depinfo::parse(&fs::read_to_string(dep_info).ok()?).ok()?;
    if deps.env.iter().any(|(name, _)| crate::noop::volatile(name)) {
        return None;
    }
    let session_dir_new = newest_other_session_dir(&staged_crate_inc, base_session_name)?;
    let (new_objs, _) = snapshot_session_objects(&session_dir_new, false);
    if new_objs.len() < old_objs.len() {
        if trace {
            eprintln!(
                "nanorust-fastpath: rustc-delta declined crate={crate_name}: obj count shrank {} -> {}",
                old_objs.len(),
                new_objs.len()
            );
        }
        return None;
    }
    let mut candidate_paths: Vec<(&std::ffi::OsString, PathBuf, bool)> = Vec::new();
    for (name, (new_meta, _)) in &new_objs {
        match old_objs.get(name) {
            Some((old_meta, _)) => {
                if old_meta.0 == new_meta.0 && old_meta.1 == new_meta.1 && old_meta.2 == new_meta.2 {
                    continue;
                }
                candidate_paths.push((name, session_dir_new.join(name), true));
            }
            None => candidate_paths.push((name, session_dir_new.join(name), false)),
        }
    }
    if candidate_paths.len() > RUSTC_DELTA_CANDIDATE_OBJS_MAX {
        if trace {
            let same_names = new_objs.keys().filter(|k| old_objs.contains_key(*k)).count();
            let same_inos = new_objs
                .iter()
                .filter(|(k, (nm, _))| old_objs.get(*k).is_some_and(|(om, _)| om.1 == nm.1))
                .count();
            eprintln!(
                "nanorust-fastpath: rustc-delta declined crate={crate_name}: {} candidate objs (same_names={same_names}/{} same_inos={same_inos})",
                candidate_paths.len(),
                new_objs.len()
            );
        }
        return None;
    }
    candidate_paths.sort_by(|a, b| a.1.cmp(&b.1));
    let syntax_verified = new_syntax.is_some();
    let need_archive = !archive_targets.is_empty();
    let mut delta_objs: Vec<Vec<u8>> = Vec::new();
    let mut only_per_obj: Vec<Option<HashSet<Vec<u8>>>> = Vec::new();
    let mut old_globals_per_obj: Vec<Option<HashSet<Vec<u8>>>> = Vec::new();
    let mut included_names: HashSet<std::ffi::OsString> = HashSet::new();
    for (name, path, had_old) in candidate_paths {
        let Ok(bytes) = fs::read(&path) else {
            return None;
        };
        let (only_syms, old_globals) = if had_old {
            let old_path = base_session_dir.join(name);
            let Ok(old_bytes) = fs::read(&old_path) else {
                return None;
            };
            if bytes == old_bytes {
                continue;
            }
            if elf_patch::alloc_content_hash(&old_bytes) == elf_patch::alloc_content_hash(&bytes) {
                continue;
            }
            let Some((changed_funcs, data_changed)) = elf_patch::diff_changed_symbols(&bytes, &old_bytes) else {
                if !syntax_verified {
                    if trace {
                        eprintln!("nanorust-fastpath: rustc-delta rejected crate={crate_name}: undiffable cgu without syntax table");
                    }
                    return None;
                }
                let og = if need_archive {
                    collect_elf64_defined_globals(&old_bytes).map(|v| v.into_iter().collect())
                } else {
                    None
                };
                let undiff_only = only_fn_names
                    .filter(|names| !names.is_empty())
                    .and_then(|names| filter_cgu_syms_by_fn_names(&bytes, names));
                delta_objs.push(bytes);
                only_per_obj.push(undiff_only);
                old_globals_per_obj.push(og);
                included_names.insert(name.clone());
                if delta_objs.len() > RUSTC_DELTA_CHANGED_OBJS_MAX {
                    return None;
                }
                continue;
            };
            if !syntax_verified && data_changed {
                if trace {
                    eprintln!("nanorust-fastpath: rustc-delta rejected crate={crate_name}: data section changed without syntax table");
                }
                return None;
            }
            if changed_funcs.is_empty() && !data_changed {
                continue;
            }
            let og = if need_archive {
                collect_elf64_defined_globals(&old_bytes).map(|v| v.into_iter().collect())
            } else {
                None
            };
            let filtered_funcs = if let Some(names) = only_fn_names.filter(|n| !n.is_empty()) {
                changed_funcs
                    .into_iter()
                    .filter(|sym| names.iter().any(|n| sym_matches_fn_name(sym, n)))
                    .collect()
            } else {
                changed_funcs
            };
            (Some(filtered_funcs), og)
        } else {
            if !syntax_verified {
                if trace {
                    eprintln!("nanorust-fastpath: rustc-delta rejected crate={crate_name}: new cgu without syntax table");
                }
                return None;
            }
            let new_only = only_fn_names
                .filter(|names| !names.is_empty())
                .and_then(|names| filter_cgu_syms_by_fn_names(&bytes, names));
            (new_only, None)
        };
        delta_objs.push(bytes);
        only_per_obj.push(only_syms);
        old_globals_per_obj.push(old_globals);
        included_names.insert(name.clone());
        if delta_objs.len() > RUSTC_DELTA_CHANGED_OBJS_MAX {
            if trace {
                eprintln!("nanorust-fastpath: rustc-delta declined crate={crate_name}: >{RUSTC_DELTA_CHANGED_OBJS_MAX} changed objs");
            }
            return None;
        }
    }
    if delta_objs.is_empty() {
        if needs_session_export {
            let src_rec = session_dir_new.join(SESSION_RECORD);
            if src_rec.is_file() {
                let _ = fs::copy(&src_rec, session_dir.join(SESSION_RECORD));
            }
            for aux in ["nanorust-mono.bin", "nanorust-panics.txt"] {
                let src_aux = session_dir_new.join(aux);
                if src_aux.is_file() {
                    let _ = fs::copy(&src_aux, session_dir.join(aux));
                }
            }
            if let Ok(entries) = fs::read_dir(&session_dir_new) {
                for entry in entries.flatten() {
                    let path = entry.path();
                    if path.extension().and_then(|e| e.to_str()) == Some("nrm")
                        && let Some(name) = path.file_name()
                    {
                        let _ = fs::copy(&path, session_dir.join(name));
                    }
                }
            }
        }
        commit_delta_session(&delta_store_dir, &session_dir_new, old_session_name);
        if let Some(syn) = new_syntax {
            let _ = crate::store::write_atomic(&session_dir.join(SYNTAX_TABLE), syn, 0o644);
        }
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        if trace {
            stages.emit(start.elapsed().as_micros());
            eprintln!("nanorust-fastpath: rustc-delta crate={crate_name} objs=0 syms=0 total={elapsed_ms:.1}ms");
        }
        return Some((
            LivePatchReport {
                units: all_dirty_len,
                symbols: 0,
                bytes: 0,
                elapsed_ms,
                patched_paths: Vec::new(),
            },
            !is_root_bin,
        ));
    }
    let orig_delta_len = delta_objs.len();
    let target_states: Vec<(&Path, &str)> = bin_targets
        .iter()
        .map(|bt| (Path::new(bt.state_path.as_str()), bt.image_path.as_str()))
        .collect();
    let mut prepared_targets = match elf_patch::validate_rustc_delta_objects(
        &mut delta_objs,
        &mut only_per_obj,
        &session_dir_new,
        &included_names,
        &target_states,
    ) {
        Ok(prepared) => prepared,
        Err(err) => {
            if trace {
                eprintln!("nanorust-fastpath: rustc-delta rejected crate={crate_name}: {err}");
            }
            return None;
        }
    };
    let patch_t0 = Instant::now();
    let require_all = !syntax_verified;
    let mut total_bin_symbols = 0usize;
    let mut total_arch_symbols = 0usize;
    let mut total_bytes = 0usize;
    let mut patched_set: HashSet<PathBuf> = HashSet::new();
    let delta_inputs: Vec<elf_patch::DeltaInput<'_>> = delta_objs
        .iter()
        .zip(only_per_obj.iter())
        .map(|(obj, only)| (obj.as_slice(), only.as_ref()))
        .collect();
    let (bin_results, arch_results) = std::thread::scope(|scope| {
        let arch_h = (!archive_targets.is_empty()).then(|| {
            let arch_objs = &delta_objs[..orig_delta_len];
            let arch_only = &only_per_obj[..orig_delta_len];
            let arch_old_globals = &old_globals_per_obj[..orig_delta_len];
            scope.spawn(move || {
                type ArchivePatchItem = Result<(usize, usize, Vec<PathBuf>), String>;
                let mut out: Vec<ArchivePatchItem> = Vec::with_capacity(orig_delta_len);
                for ((delta_obj, only_syms), old_globals_opt) in arch_objs.iter().zip(arch_only.iter()).zip(arch_old_globals.iter()) {
                    let only_ref = only_syms.as_ref();
                    let old_globals_ref = old_globals_opt.as_ref();
                    let arch_delta_owned: Option<Vec<u8>> = if let Some(only_set) = only_ref
                        && collect_elf64_defined_globals(delta_obj).is_none_or(|g| g.is_empty())
                    {
                        let mut cloned = delta_obj.clone();
                        match promote_elf64_locals_to_global(&mut cloned, only_set) {
                            Ok(n) if n > 0 => Some(cloned),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    let arch_delta_ref: &[u8] = arch_delta_owned.as_deref().unwrap_or(delta_obj.as_slice());
                    out.push(patch_archive_targets_cgu(
                        arch_delta_ref,
                        archive_targets,
                        Some(crate_name),
                        old_globals_ref,
                    ));
                }
                out
            })
        });
        let delta_inputs_ref = &delta_inputs;
        let bin_out: Vec<Result<(usize, usize, usize), String>> = if bin_targets.len() <= 1 {
            bin_targets
                .iter()
                .zip(prepared_targets.iter_mut())
                .enumerate()
                .map(|(pos, (bt, prep))| {
                    let extra_refs: Vec<&Path> = bt.uplifts.iter().map(PathBuf::as_path).collect();
                    elf_patch::patch_binary_multi_with_prepared(
                        prep,
                        true,
                        (&bt.state_path, &bt.image_path),
                        delta_inputs_ref,
                        &bt.bin_out,
                        &extra_refs,
                        require_all,
                        true,
                    )
                    .map(|r| (pos, r.patched_symbols, r.bytes_written))
                })
                .collect()
        } else {
            let workers = crate::noop::max_workers().min(bin_targets.len());
            let next = std::sync::atomic::AtomicUsize::new(0);
            let prep_slots: Vec<std::sync::Mutex<&mut _>> = prepared_targets.iter_mut().map(std::sync::Mutex::new).collect();
            type PreparedPatchOutcome = Result<(usize, usize, usize), String>;
            let mut ordered: Vec<Option<PreparedPatchOutcome>> = (0..bin_targets.len()).map(|_| None).collect();
            let mut panicked = false;
            std::thread::scope(|inner| {
                let mut handles = Vec::with_capacity(workers);
                for _ in 0..workers {
                    let (next_ref, prep_ref) = (&next, &prep_slots);
                    handles.push(inner.spawn(move || {
                        let mut part = Vec::new();
                        loop {
                            let pos = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(bt) = bin_targets.get(pos) else {
                                return part;
                            };
                            let mut prep = prep_ref[pos].lock().expect("unique prepared target slot");
                            let extra_refs: Vec<&Path> = bt.uplifts.iter().map(PathBuf::as_path).collect();
                            let r = elf_patch::patch_binary_multi_with_prepared(
                                *prep,
                                true,
                                (&bt.state_path, &bt.image_path),
                                delta_inputs_ref,
                                &bt.bin_out,
                                &extra_refs,
                                require_all,
                                true,
                            )
                            .map(|rep| (pos, rep.patched_symbols, rep.bytes_written));
                            part.push((pos, r));
                        }
                    }));
                }
                for h in handles {
                    match h.join() {
                        Ok(part) => {
                            for (pos, r) in part {
                                ordered[pos] = Some(r);
                            }
                        }
                        Err(_) => {
                            panicked = true;
                        }
                    }
                }
            });
            let mut merged = Vec::with_capacity(bin_targets.len());
            for slot in ordered {
                if let Some(r) = slot {
                    merged.push(r);
                } else if panicked {
                    merged.push(Err("binary patch thread panicked".to_string()));
                }
            }
            merged
        };
        let arch_out = arch_h.map(|h| h.join().unwrap_or_else(|_| vec![Err("archive patch panicked".to_string())]));
        (bin_out, arch_out)
    });
    for res in bin_results {
        match res {
            Ok((pos, syms, bytes)) => {
                total_bin_symbols += syms;
                total_bytes += bytes;
                if syms > 0 {
                    let bt = &bin_targets[pos];
                    patched_set.insert(bt.bin_out.clone());
                    for u in &bt.uplifts {
                        patched_set.insert(u.clone());
                    }
                }
            }
            Err(err) => {
                stages.patch_us += patch_t0.elapsed().as_micros();
                if trace {
                    eprintln!("nanorust-fastpath: rustc-delta bin patch err crate={crate_name}: {err}");
                }
                return None;
            }
        }
    }
    if let Some(arch_list) = arch_results {
        for arch in arch_list {
            match arch {
                Ok((syms, bytes, paths)) => {
                    total_arch_symbols += syms;
                    total_bytes += bytes;
                    for p in paths {
                        patched_set.insert(p);
                    }
                }
                Err(err) => {
                    stages.patch_us += patch_t0.elapsed().as_micros();
                    if trace {
                        eprintln!("nanorust-fastpath: rustc-delta archive patch err crate={crate_name}: {err}");
                    }
                    return None;
                }
            }
        }
    }
    stages.patch_us += patch_t0.elapsed().as_micros();
    if !bin_targets.is_empty() && total_bin_symbols == 0 {
        if trace {
            eprintln!("nanorust-fastpath: rustc-delta matched 0 binary symbols crate={crate_name}");
        }
        return None;
    }
    if needs_session_export {
        let src_rec = session_dir_new.join(SESSION_RECORD);
        if src_rec.is_file() {
            let _ = fs::copy(&src_rec, session_dir.join(SESSION_RECORD));
        }
        for aux in ["nanorust-mono.bin", "nanorust-panics.txt"] {
            let src_aux = session_dir_new.join(aux);
            if src_aux.is_file() {
                let _ = fs::copy(&src_aux, session_dir.join(aux));
            }
        }
        if let Ok(entries) = fs::read_dir(&session_dir_new) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.extension().and_then(|e| e.to_str()) == Some("nrm")
                    && let Some(name) = path.file_name()
                {
                    let _ = fs::copy(&path, session_dir.join(name));
                }
            }
        }
    }
    commit_delta_session(&delta_store_dir, &session_dir_new, old_session_name);
    if let Some(syn) = new_syntax {
        let _ = crate::store::write_atomic(&session_dir.join(SYNTAX_TABLE), syn, 0o644);
    }
    let total_symbols = total_bin_symbols + total_arch_symbols;
    let patched_paths: Vec<PathBuf> = patched_set.into_iter().collect();
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    if trace {
        stages.emit(start.elapsed().as_micros());
        eprintln!(
            "nanorust-fastpath: rustc-delta crate={crate_name} objs={} syms={total_symbols} bytes={total_bytes} total={elapsed_ms:.1}ms",
            delta_objs.len()
        );
    }
    Some((
        LivePatchReport {
            units: all_dirty_len,
            symbols: total_symbols,
            bytes: total_bytes,
            elapsed_ms,
            patched_paths,
        },
        !is_root_bin,
    ))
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
    if !enabled() || root_dirty.is_empty() || root_dirty.len() > 32 || changes.is_empty() {
        return None;
    }
    if !changes.iter().all(|path| path.ends_with(".rs")) {
        return None;
    }
    let mut inc_cache = IncDirCache::new();
    let env = LivePatchEnv {
        units,
        deps,
        changes,
        target,
        start,
        trace,
        strict,
    };
    if root_dirty.len() == 1 {
        let root_idx = *root_dirty.iter().next()?;
        return try_live_patch_root(&env, root_idx, all_dirty, &mut inc_cache);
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
    let mut visited = DenseBitSet::new_empty(deps.len());
    let mut stack = Vec::with_capacity(32);
    for &root_idx in root_dirty {
        visited.clear();
        stack.clear();
        let mut sub_dirty = BTreeSet::new();
        if root_idx < visited.domain_size() {
            visited.insert(root_idx);
            stack.push(root_idx);
            sub_dirty.insert(root_idx);
        }
        while let Some(node) = stack.pop() {
            for &next in &dependents[node] {
                if !visited.contains(next) {
                    visited.insert(next);
                    if all_dirty.contains(&next) {
                        sub_dirty.insert(next);
                    }
                    stack.push(next);
                }
            }
        }
        let (report, is_lib) = try_live_patch_root(&env, root_idx, &sub_dirty, &mut inc_cache)?;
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

struct LivePatchEnv<'a> {
    units: &'a Units,
    deps: &'a [Vec<usize>],
    changes: &'a [String],
    target: &'a Path,
    start: Instant,
    trace: bool,
    strict: bool,
}

fn try_live_patch_root(
    env: &LivePatchEnv<'_>,
    root_idx: usize,
    all_dirty: &BTreeSet<usize>,
    inc_cache: &mut IncDirCache,
) -> Option<(LivePatchReport, bool)> {
    let LivePatchEnv {
        units,
        deps,
        changes,
        target,
        start,
        trace,
        strict,
    } = *env;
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
    let refuse = RefuseCtx {
        strict,
        trace,
        start,
        crate_name: &root_inv.crate_name,
        target_desc: &target_desc,
        changes,
    };
    let edition = crate::neutral::edition_of(&root_inv.args);
    let root_file = resolve_path(&root_inv.source, &root_unit.cwd);
    let Some(incremental) = root_inv.incremental.as_deref() else {
        refuse.refuse(&stages, &empty_only, "incremental compilation disabled");
        return None;
    };
    let inc_path = PathBuf::from(resolve_path(incremental, &root_unit.cwd));
    let root_is_test = is_test_build(&root_inv.args);
    let root_is_elf = root_is_test || root_types.iter().any(|ct| ct == "bin" || ct == "cdylib" || ct == "dylib");
    let root_is_staticlib = !root_is_test && root_types.iter().any(|ct| ct == "staticlib");
    let root_is_rlib = !root_is_test && root_types.iter().any(|ct| ct == "lib" || ct == "rlib");
    let is_root_bin = root_is_elf && !root_is_staticlib && !root_is_rlib && all_dirty.len() == 1;
    let has_non_elf = root_is_rlib || root_is_staticlib;
    let is_lib_edit = !is_root_bin || has_non_elf;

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
            }
            match latest_session_cached(inc_cache, &inc_path, &root_inv.crate_name, Some(&root_file))
                .or_else(|| latest_rustc_session_cached(inc_cache, &inc_path, &root_inv.crate_name))
            {
                Some(dir) => dir,
                None => {
                    let reason = if seeded {
                        "no incremental session after seed"
                    } else {
                        "no incremental session"
                    };
                    refuse.refuse(&stages, &empty_only, reason);
                    return None;
                }
            }
        }
    };
    let syntax_path = session_dir.join(SYNTAX_TABLE);
    let Some(old_syntax) = map_file(&syntax_path) else {
        stages.session_us = stage_t0.elapsed().as_micros();
        if !strict && rustc_delta_enabled() && is_root_bin && all_dirty.len() == 1 && root_is_elf && !root_is_staticlib {
            let targets_t0 = Instant::now();
            let mut idx = BinaryStateIndex::new();
            let mut bin_targets: Vec<BinTarget> = Vec::new();
            let mut archive_targets: Vec<(PathBuf, Vec<PathBuf>)> = Vec::new();
            let mut targets_ok = true;
            if root_is_elf {
                let root_bin_outs = binary_outputs_for_unit_indexed(root_unit, &mut idx);
                if root_bin_outs.is_empty() {
                    targets_ok = false;
                }
                for (bin_out, state_path, image_path) in root_bin_outs {
                    let uplifts = matching_uplifts(root_unit, &bin_out);
                    bin_targets.push(BinTarget {
                        unit_idx: root_idx,
                        bin_out,
                        uplifts,
                        sess_key: None,
                        state_path,
                        image_path,
                    });
                }
            }
            if root_is_staticlib {
                let outs = archive_outputs_for_unit(root_unit, ".a");
                if outs.is_empty() {
                    targets_ok = false;
                }
                archive_targets.extend(outs);
            }
            if targets_ok && !is_root_bin {
                let mut dep_full_parse: Vec<(usize, &crate::direct::Unit)> = Vec::new();
                for &dep_idx in all_dirty {
                    if dep_idx == root_idx {
                        continue;
                    }
                    let unit = &units.units[dep_idx];
                    match classify_unit_fast(unit) {
                        UnitKind::BuildScript | UnitKind::ProcMacro => {
                            targets_ok = false;
                            break;
                        }
                        UnitKind::Rlib => {}
                        UnitKind::Elf | UnitKind::Staticlib | UnitKind::Mixed => {
                            dep_full_parse.push((dep_idx, unit));
                        }
                    }
                }
                if targets_ok {
                    for (dep_idx, unit) in dep_full_parse {
                        let Ok(inv) = nanorust::invocation::parse(&unit.argv[1..]) else {
                            targets_ok = false;
                            break;
                        };
                        if is_optimized(&inv.args) {
                            targets_ok = false;
                            break;
                        }
                        let cts = crate_types(&inv.args);
                        let is_elf_dep = is_test_build(&inv.args) || cts.iter().any(|ct| ct == "bin" || ct == "cdylib" || ct == "dylib");
                        let is_static_dep = !is_test_build(&inv.args) && cts.iter().any(|ct| ct == "staticlib");
                        if is_elf_dep {
                            let outs = binary_outputs_for_unit_indexed(unit, &mut idx);
                            if outs.is_empty() {
                                targets_ok = false;
                                break;
                            }
                            for (bin_out, state_path, image_path) in outs {
                                let uplifts = matching_uplifts(unit, &bin_out);
                                bin_targets.push(BinTarget {
                                    unit_idx: dep_idx,
                                    bin_out,
                                    uplifts,
                                    sess_key: None,
                                    state_path,
                                    image_path,
                                });
                            }
                        }
                        if is_static_dep {
                            let outs = archive_outputs_for_unit(unit, ".a");
                            if outs.is_empty() {
                                targets_ok = false;
                                break;
                            }
                            archive_targets.extend(outs);
                        }
                    }
                }
            }
            if targets_ok && root_is_rlib && !root_is_elf && !root_is_staticlib {
                archive_targets.extend(archive_outputs_for_unit(root_unit, ".rlib"));
            }
            stages.targets_us = targets_t0.elapsed().as_micros();
            if targets_ok
                && (!bin_targets.is_empty() || !archive_targets.is_empty())
                && let Some(res) = try_rustc_delta_live_patch(
                    &RustcDeltaCtx {
                        root_unit,
                        driver_env: &units.driver_env,
                        target,
                        crate_name: &root_inv.crate_name,
                        session_dir: &session_dir,
                        bin_targets: &bin_targets,
                        archive_targets: &archive_targets,
                        all_dirty_len: all_dirty.len(),
                        is_root_bin,
                        root_is_elf,
                        only_fn_names: None,
                        start,
                        trace,
                        strict,
                    },
                    None,
                    &mut stages,
                )
            {
                if let Ok(table) = crate_table::build(&root_file, edition, "", &mut DiskSources) {
                    let mut syn_bytes = Vec::new();
                    crate_table::encode(&table, &mut syn_bytes);
                    let _ = crate::store::write_atomic(&syntax_path, &syn_bytes, 0o644);
                }
                return Some(res);
            }
        }
        refuse.refuse(&stages, &empty_only, "missing nanorust-syntax.bin");
        return None;
    };
    let Ok(old_rec) = crate_table::Record::parse(old_syntax) else {
        refuse.refuse(&stages, &empty_only, "corrupt nanorust-syntax.bin");
        return None;
    };
    stages.session_us = stage_t0.elapsed().as_micros();
    let diff_t0 = Instant::now();
    let cfg = cfg_from_args(&root_inv.args);
    let overflow_checks = overflow_checks_from_args(&root_inv.args);

    enum FastDiff {
        BodyOnly(HashSet<String>, Vec<u8>, HashMap<String, SourceFile>, bool, bool),
        Neutral(Vec<u8>),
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
            || strip_ws_alias(rec_root).is_some_and(|tail| norm_root.ends_with(tail))
            || rec_root.strip_prefix("/nanorust/ws/").is_some_and(|tail| norm_root.ends_with(tail));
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
        let root_dir = Path::new(&norm_root).parent().unwrap_or(Path::new(""));
        let mut change_specs: Vec<(String, Option<String>, Option<&str>)> = Vec::with_capacity(changes.len());
        for changed_path in changes {
            let norm = crate_table::normalize(&resolve_path(changed_path, &root_unit.cwd));
            let rel = Path::new(&norm)
                .strip_prefix(&root_unit.cwd)
                .ok()
                .map(|p| crate_table::normalize(&p.to_string_lossy()));
            let fname = Path::new(changed_path).file_name().and_then(|s| s.to_str());
            change_specs.push((norm, rel, fname));
        }
        let mut matched_fi: Vec<Option<usize>> = vec![None; change_specs.len()];
        let mut remaining = change_specs.len();
        for fi in 0..files_n {
            if remaining == 0 {
                break;
            }
            let (p, _, present) = old_rec.file(fi);
            if !present {
                continue;
            }
            let p_fname = Path::new(p).file_name().and_then(|s| s.to_str());
            if !change_specs
                .iter()
                .enumerate()
                .any(|(ci, (_, _, fname))| matched_fi[ci].is_none() && *fname == p_fname)
            {
                continue;
            }
            let abs = crate_table::normalize(&resolve_path(p, &root_unit.cwd));
            let ws_strip = p.strip_prefix("/nanorust/ws/");
            let ws_abs = ws_strip.map(|st| crate_table::normalize(&resolve_path(st, &root_unit.cwd)));
            let alias_strip = strip_ws_alias(p);
            let alias_abs = alias_strip.map(|st| crate_table::normalize(&resolve_path(st, &root_unit.cwd)));
            for (ci, (norm, rel, _)) in change_specs.iter().enumerate() {
                if matched_fi[ci].is_some() {
                    continue;
                }
                let matches_key = |key: &str| -> bool {
                    key == abs
                        || key == p
                        || ws_strip == Some(key)
                        || ws_abs.as_deref() == Some(key)
                        || alias_strip == Some(key)
                        || alias_abs.as_deref() == Some(key)
                };
                if matches_key(norm) || rel.as_deref().is_some_and(matches_key) {
                    matched_fi[ci] = Some(fi);
                    remaining -= 1;
                }
            }
        }
        let mut changed_fis: Vec<(usize, String)> = Vec::new();
        let mut seen_fi: BTreeSet<usize> = BTreeSet::new();
        for ((norm, _, _), found) in change_specs.into_iter().zip(matched_fi) {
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
        let mut any_pos_changed = false;
        let mut any_line_sensitive = false;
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
            let mut anchor_moved = DenseBitSet::new_empty(items.len());
            for ((ei, old_e), (key, kind, anchor, interface, body, layout, item_idx)) in old_entries.iter().zip(new_entries) {
                if old_e.key != key || old_e.kind != kind || old_e.interface != interface {
                    return FastDiff::NotBodyOnly;
                }
                if old_e.anchor != anchor {
                    anchor_moved.insert(item_idx);
                    any_pos_changed = true;
                }
                if old_e.layout != layout {
                    any_pos_changed = true;
                }
                if old_e.body != body {
                    if old_e.key.ends_with(crate_table::FILE_KEY) {
                        return FastDiff::NotBodyOnly;
                    }
                    let Some(fn_name) = last_segment(&key).strip_prefix("fn ") else {
                        return FastDiff::NotBodyOnly;
                    };
                    let base_fn_name = fn_name.split_once('#').map_or(fn_name, |(name, _)| name);
                    if has_inline_always_in_text(&source, base_fn_name)
                        || ((root_is_rlib || all_dirty.len() > 1) && has_inline_attr(&source, &file.tokens, &items[item_idx]))
                    {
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
                let mut disabled = DenseBitSet::new_empty(items.len());
                for (i, item) in items.iter().enumerate() {
                    let parent_off = item.parent != nanorust_syntax::identity::ROOT && disabled.contains(item.parent as usize);
                    let self_off = !item.key.is_empty() && item_cfg_off(&src, &cfg, item.node);
                    disabled.set(i, parent_off || self_off);
                }
                let min_changed_tok = changed_item_indices
                    .iter()
                    .map(|&idx| items[idx].token_lo)
                    .min()
                    .unwrap_or(u32::MAX);
                let all_changed_disabled = changed_item_indices.iter().all(|&idx| disabled.contains(idx));
                let no_active_shifted = items.iter().enumerate().all(|(j, item)| {
                    item.key.is_empty() || disabled.contains(j) || item.token_lo <= min_changed_tok || !anchor_moved.contains(j)
                });
                if !all_changed_disabled || !no_active_shifted {
                    all_cfg_off = false;
                }
            }
            if !any_line_sensitive && has_line_sensitive_tokens(&sf.source) {
                any_line_sensitive = true;
            }
            parsed_cache.insert(path, sf);
        }
        if only.is_empty() {
            if !any_pos_changed || (!strict && !any_line_sensitive) {
                return FastDiff::Neutral(new_syntax);
            }
            return FastDiff::NotBodyOnly;
        }
        FastDiff::BodyOnly(only, new_syntax, parsed_cache, all_cfg_off, rlib_safe)
    })();

    let (only, new_syntax, mut parsed_cache, full_table, all_cfg_off, rlib_safe) = match fast_diff {
        FastDiff::BodyOnly(only, new_syntax, cache, cfg_off_only, rlib_ok) => (only, new_syntax, cache, None, cfg_off_only, rlib_ok),
        FastDiff::Neutral(new_syntax) => {
            stages.diff_us = diff_t0.elapsed().as_micros();
            let _ = crate::store::write_atomic(&syntax_path, &new_syntax, 0o644);
            let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
            if trace {
                stages.emit(start.elapsed().as_micros());
                eprintln!("nanorust-fastpath: neutral no-op ({elapsed_ms:.1} ms)");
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
                    let sample: Vec<String> = diff_changes
                        .iter()
                        .filter(|(k, c)| {
                            !matches!(c, Change::Unchanged | Change::Moved | Change::Layout)
                                && !(*c == Change::Body && !k.ends_with(crate_table::FILE_KEY))
                        })
                        .take(5)
                        .map(|(k, c)| format!("{c:?}:{k}"))
                        .collect();
                    eprintln!(
                        "nanorust-fastpath: decline: not body_only (session={} old_root={} root={} changes={:?} diff=[{}])",
                        session_dir.display(),
                        old_rec.root(),
                        root_file,
                        changes,
                        sample.join(", ")
                    );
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
                let pos_changed = diff_changes.iter().any(|(_, c)| matches!(c, Change::Moved | Change::Layout));
                let line_sensitive = pos_changed
                    && changes.iter().any(|path| {
                        let norm = crate_table::normalize(&resolve_path(path, &root_unit.cwd));
                        fs::read_to_string(&norm).is_ok_and(|s| has_line_sensitive_tokens(&s))
                    });
                if !pos_changed || (!strict && !line_sensitive) {
                    stages.diff_us = diff_t0.elapsed().as_micros();
                    let _ = crate::store::write_atomic(&syntax_path, &new_syntax, 0o644);
                    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
                    if trace {
                        stages.emit(start.elapsed().as_micros());
                        eprintln!("nanorust-fastpath: neutral no-op ({elapsed_ms:.1} ms)");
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
                return None;
            }
            let mut fb_cache: HashMap<String, SourceFile> = HashMap::new();
            let mut changed_fn_names: HashSet<&str> = HashSet::new();
            for key in &only {
                if let Some(fn_name) = last_segment(key).strip_prefix("fn ") {
                    let base = fn_name.split_once('#').map_or(fn_name, |(name, _)| name);
                    changed_fn_names.insert(base);
                }
            }
            let forbid_inline = root_is_rlib || all_dirty.len() > 1;
            let mut fb_rlib_safe = !changed_fn_names.is_empty();
            let mut matched_any_item = false;
            for path in changes {
                let norm = crate_table::normalize(&resolve_path(path, &root_unit.cwd));
                let Ok(source) = fs::read_to_string(&norm) else {
                    fb_rlib_safe = false;
                    continue;
                };
                let mut file = nanorust_syntax::File::default();
                if file.parse(&source, edition).is_some() {
                    fb_rlib_safe = false;
                    continue;
                }
                let mut items = Vec::new();
                nanorust_syntax::identity::items(&source, &file.tokens, &file.ast, &mut items);
                for (item_idx, item) in items.iter().enumerate() {
                    if let Some(fn_name) = last_segment(&item.key).strip_prefix("fn ") {
                        let base_name = fn_name.split_once('#').map_or(fn_name, |(name, _)| name);
                        if changed_fn_names.contains(base_name) {
                            matched_any_item = true;
                            if has_inline_always_in_text(&source, base_name)
                                || (forbid_inline && has_inline_attr(&source, &file.tokens, item))
                            {
                                return None;
                            }
                            if fb_rlib_safe && !is_rlib_safe_fn(&source, &file.tokens, &items, item_idx) {
                                fb_rlib_safe = false;
                            }
                        }
                    }
                }
                fb_cache.insert(norm.clone(), SourceFile { path: norm, source, file });
            }
            if !matched_any_item {
                fb_rlib_safe = false;
            }
            (only, new_syntax, fb_cache, Some(table), false, fb_rlib_safe)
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

    let mut bin_targets: Vec<BinTarget> = Vec::new();
    let mut elf_candidates: Vec<(usize, &crate::direct::Unit, Option<BinSessionKey>)> = Vec::new();
    let mut archive_targets: Vec<(PathBuf, Vec<PathBuf>)> = Vec::new();
    if root_is_staticlib {
        if (root_is_rlib || all_dirty.len() > 1) && !rlib_safe {
            refuse.refuse(&stages, &only, "staticlib edit is not rlib-safe");
            return None;
        }
        let outs = archive_outputs_for_unit(root_unit, ".a");
        if outs.is_empty() {
            refuse.refuse(&stages, &only, "staticlib archive output missing");
            return None;
        }
        archive_targets.extend(outs);
    }
    if root_is_rlib && (root_is_elf || root_is_staticlib) {
        if !rlib_safe {
            refuse.refuse(&stages, &only, "rlib+elf/staticlib edit is not rlib-safe");
            return None;
        }
        archive_targets.extend(archive_outputs_for_unit(root_unit, ".rlib"));
    }
    if !is_root_bin {
        let mut needs_full_parse: Vec<(usize, &crate::direct::Unit)> = Vec::new();
        for &idx in all_dirty {
            if idx == root_idx {
                continue;
            }
            let unit = &units.units[idx];
            match classify_unit_fast(unit) {
                UnitKind::BuildScript => {
                    refuse.refuse(&stages, &only, "dependent unit is a build script");
                    return None;
                }
                UnitKind::ProcMacro => {
                    refuse.refuse(&stages, &only, "dependent unit is proc-macro");
                    return None;
                }
                UnitKind::Rlib => {}
                UnitKind::Elf | UnitKind::Staticlib | UnitKind::Mixed => {
                    needs_full_parse.push((idx, unit));
                }
            }
        }
        for (idx, unit) in needs_full_parse {
            let Ok(inv) = nanorust::invocation::parse(&unit.argv[1..]) else {
                refuse.refuse(&stages, &only, "failed to parse dependent unit invocation");
                return None;
            };
            if is_optimized(&inv.args) {
                refuse.refuse(&stages, &only, "dependent unit is optimized");
                return None;
            }
            let cts = crate_types(&inv.args);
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
                    refuse.refuse(&stages, &only, "dependent staticlib edit is not rlib-safe");
                    return None;
                }
                let outs = archive_outputs_for_unit(unit, ".a");
                if outs.is_empty() {
                    refuse.refuse(&stages, &only, "dependent staticlib archive output missing");
                    return None;
                }
                archive_targets.extend(outs);
            }
        }
    }

    let export_dir = target.join(EXPORT_DIRECTORY);
    let Some(local_static) = map_file(&session_dir.join(SESSION_RECORD)) else {
        let mut idx = BinaryStateIndex::new();
        if root_is_elf {
            let root_bin_outs = binary_outputs_for_unit_indexed(root_unit, &mut idx);
            for (bin_out, state_path, image_path) in root_bin_outs {
                let uplifts = matching_uplifts(root_unit, &bin_out);
                bin_targets.push(BinTarget {
                    unit_idx: root_idx,
                    bin_out,
                    uplifts,
                    sess_key: None,
                    state_path,
                    image_path,
                });
            }
        }
        if !is_root_bin {
            for (cidx, unit, sess_key) in &elf_candidates {
                let outs = binary_outputs_for_unit_indexed(unit, &mut idx);
                for (bin_out, state_path, image_path) in outs {
                    let uplifts = matching_uplifts(unit, &bin_out);
                    bin_targets.push(BinTarget {
                        unit_idx: *cidx,
                        bin_out,
                        uplifts,
                        sess_key: sess_key.clone(),
                        state_path,
                        image_path,
                    });
                }
            }
        }
        if root_is_rlib && !root_is_elf && !root_is_staticlib && rlib_safe && !bin_targets.is_empty() {
            archive_targets.extend(archive_outputs_for_unit(root_unit, ".rlib"));
        }
        if !root_is_elf && bin_targets.is_empty() && archive_targets.is_empty() && rlib_safe {
            archive_targets.extend(archive_outputs_for_unit(root_unit, ".rlib"));
        }
        stages.targets_us = targets_t0.elapsed().as_micros();
        if let Some(res) = try_rustc_delta_live_patch(
            &RustcDeltaCtx {
                root_unit,
                driver_env: &units.driver_env,
                target,
                crate_name: &root_inv.crate_name,
                session_dir: &session_dir,
                bin_targets: &bin_targets,
                archive_targets: &archive_targets,
                all_dirty_len: all_dirty.len(),
                is_root_bin,
                root_is_elf,
                only_fn_names: None,
                start,
                trace,
                strict,
            },
            Some(&new_syntax),
            &mut stages,
        ) {
            return Some(res);
        }
        refuse.refuse(&stages, &only, "missing nanorust-export.bin");
        return None;
    };
    let Ok(local_meta) = nanorust_export::Record::open(local_static) else {
        refuse.refuse(&stages, &only, "corrupt nanorust-export.bin");
        return None;
    };
    let local_krate = local_meta.krate().to_string();
    let local_stable = local_meta.stable_crate_id();
    let only_names = extract_only_fn_names(&only);
    let prefix_to_path = build_prefix_to_path(&old_rec, &root_unit.cwd);
    if full_table.is_none()
        && !only_names.is_empty()
        && changes.iter().any(|path| {
            let norm = crate_table::normalize(&resolve_path(path, &root_unit.cwd));
            parsed_cache.get(&norm).is_some_and(|sf| {
                sf.source.contains("macro_rules!") || sf.source.contains("macro_use") || source_has_custom_macro_call(&sf.source)
            })
        })
        && let Some(macro_lib) = build_local_macro_library(&root_file, &prefix_to_path, &parsed_cache, edition)
    {
        let cfg_pairs: Vec<(&str, Option<&str>)> = cfg.iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect();
        for path in changes {
            let norm = crate_table::normalize(&resolve_path(path, &root_unit.cwd));
            if let Some(sf) = parsed_cache.get_mut(&norm)
                && (sf.source.contains("macro_rules!") || macro_lib.any_invoked_in(&sf.source))
            {
                let options = nanorust_syntax::expand::Options {
                    edition,
                    file_name: &sf.path,
                    crate_name: "",
                    cfg: &cfg_pairs,
                    env: None,
                    library: Some(&macro_lib),
                    read: None,
                };
                if let Ok(exp) = nanorust_syntax::expand::expand_with(&sf.source, &options) {
                    let expanded = if exp.source.contains("__nanorust_format_args__") {
                        exp.source.replace("__nanorust_format_args__", "format_args!")
                    } else {
                        exp.source
                    };
                    let mut parsed = nanorust_syntax::File::default();
                    if parsed.parse(&expanded, edition).is_none() {
                        sf.source = expanded;
                        sf.file = parsed;
                    }
                }
            }
        }
    }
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
    let mut file_idents = collect_edited_idents(changes, &parsed_cache, &only_names);
    if let Ok(hints_txt) = fs::read_to_string(session_dir.join(TIER0_HINTS_FILE)) {
        for line in hints_txt.lines().take(TIER0_HINTS_MAX) {
            let trimmed = line.trim();
            if !trimmed.is_empty() {
                file_idents.insert(trimmed.to_string());
            }
        }
    }

    let norm_root_path = crate_table::normalize(&root_file);
    let files_to_preparse: Vec<String> = if full_table.is_none() && old_rec.file_count() <= 1024 {
        let selective = old_rec.file_count() > 4;
        let preparse_cap = if only.len() <= 2 { 16usize } else { 64 };
        let preparse_size_limit = if only.len() <= 2 { 32 * 1024 } else { 64 * 1024 };
        let mut out = Vec::with_capacity(old_rec.file_count().min(preparse_cap));
        for fi in 0..old_rec.file_count() {
            if out.len() >= preparse_cap {
                break;
            }
            let (p, _, present) = old_rec.file(fi);
            if present {
                let abs = crate_table::normalize(&resolve_path(p, &root_unit.cwd));
                if parsed_cache.contains_key(&abs) {
                    continue;
                }
                if abs != norm_root_path {
                    if selective {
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
                    if fs::metadata(&abs).is_ok_and(|m| m.len() > preparse_size_limit as u64) {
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
            let threads = crate::noop::max_workers().min(files_to_preparse.len());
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
                let mut idx = BinaryStateIndex::new();
                binary_outputs_for_unit_indexed(root_unit, &mut idx)
            } else {
                Vec::new()
            }
        });
        let cand_h = scope.spawn(|| {
            let mut idx = BinaryStateIndex::new();
            elf_candidates
                .iter()
                .map(|(_, u, _)| binary_outputs_for_unit_indexed(u, &mut idx))
                .collect::<Vec<_>>()
        });
        let rustc_exe_ref = root_unit.argv.first().map(String::as_str).unwrap_or("rustc");
        let export_dir_h = scope.spawn(|| collect_export_nrx_paths(&export_dir, rustc_exe_ref));
        let only_ref = &only_hashes;
        let tags_ref = &std_tags;
        let seed_ref = &seed_hashes;
        let shards_h = scope.spawn(|| map_shards_pruned_ex(&session_dir, only_ref, tags_ref, seed_ref, LOCAL_SHARD_SEED_FANOUT_MAX));
        let panics_h = scope.spawn(|| panics(&session_dir));
        let reachable_and_upstream = collect_reachable(units, deps, root_idx);
        let root_bin_outs = root_bin_h.join().unwrap_or_default();
        let cand_bin_outs = cand_h.join().unwrap_or_default();
        let all_export_paths = export_dir_h.join().unwrap_or_default();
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
            refuse.refuse(&stages, &only, "root binary output or link state missing");
            return None;
        }
        for (bin_out, state_path, image_path) in root_bin_outs {
            let uplifts = matching_uplifts(root_unit, &bin_out);
            bin_targets.push(BinTarget {
                unit_idx: root_idx,
                bin_out,
                uplifts,
                sess_key: None,
                state_path,
                image_path,
            });
        }
    }
    if !is_root_bin {
        for ((idx, unit, sess_key), outs) in elf_candidates.into_iter().zip(cand_bin_outs) {
            if outs.is_empty() {
                refuse.refuse(&stages, &only, "dependent binary output or link state missing");
                return None;
            }
            for (bin_out, state_path, image_path) in outs {
                let uplifts = matching_uplifts(unit, &bin_out);
                bin_targets.push(BinTarget {
                    unit_idx: idx,
                    bin_out,
                    uplifts,
                    sess_key: sess_key.clone(),
                    state_path,
                    image_path,
                });
            }
        }
    }
    if root_is_rlib && !root_is_elf && !root_is_staticlib && rlib_safe && !bin_targets.is_empty() {
        archive_targets.extend(archive_outputs_for_unit(root_unit, ".rlib"));
    }
    if !root_is_elf && bin_targets.is_empty() && archive_targets.is_empty() {
        if !rlib_safe {
            refuse.refuse(&stages, &only, "rlib-only edit is not rlib-safe");
            return None;
        }
        let outs = archive_outputs_for_unit(root_unit, ".rlib");
        if outs.is_empty() {
            refuse.refuse(&stages, &only, "rlib output missing");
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
    let mut nrx_paths: Vec<PathBuf> = all_export_paths
        .into_iter()
        .filter(|path| nrx_crate_prefix(path).is_none_or(|name| reachable.contains(name)))
        .collect();
    let rustc_exe_for_seed = root_unit.argv.first().map(String::as_str).unwrap_or("rustc");
    if !has_sysroot_core_and_std(&nrx_paths)
        && let Some(seeded_paths) = seed_sysroot_export(rustc_exe_for_seed)
    {
        let existing: HashSet<String> = nrx_paths.iter().filter_map(|p| nrx_crate_prefix(p).map(str::to_string)).collect();
        for p in seeded_paths {
            if let Some(prefix) = nrx_crate_prefix(&p)
                && !existing.contains(prefix)
                && reachable.contains(prefix)
            {
                nrx_paths.push(p);
            }
        }
        nrx_paths.sort();
    }
    let local_check_end = local_shards.len();
    let mut all_deps_static: Vec<&'static [u8]> = Vec::with_capacity(local_shards.len() + nrx_paths.len());
    all_deps_static.extend(local_shards);

    let mut seen_crates: HashSet<u64> = HashSet::with_capacity(nrx_paths.len() + 8);
    seen_crates.insert(local_stable);
    let mut all_seen_crates: HashSet<u64> = HashSet::with_capacity(nrx_paths.len() + 8);
    all_seen_crates.insert(local_stable);
    let mut nrx_tier0_pruned = false;
    let mut deps_static = if let Some(tier0_paths) = prune_nrx_tier0(&nrx_paths, &file_idents, root_is_test) {
        nrx_tier0_pruned = true;
        let mut out = Vec::with_capacity(local_check_end + tier0_paths.len());
        out.extend_from_slice(&all_deps_static[..local_check_end]);
        append_unique_nrx(&mut out, &tier0_paths, &mut seen_crates);
        out
    } else if nrx_paths.len() <= 8 {
        let mut out = Vec::with_capacity(local_check_end + nrx_paths.len());
        out.extend_from_slice(&all_deps_static[..local_check_end]);
        append_unique_nrx(&mut out, &nrx_paths, &mut seen_crates);
        all_seen_crates = seen_crates.clone();
        all_deps_static = out.clone();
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
    let upstream_query = UpstreamQuery {
        pending_lookups: &pending_upstream,
        direct_externs: &direct_extern_set,
        file_idents: &file_idents,
        only_hashes: &only_hashes,
        std_tags: &std_tags,
        seed_hashes: &seed_hashes,
    };
    let delta_ctx = DeltaCompileCtx {
        full_table: full_table.as_ref(),
        prefix_to_path: &prefix_to_path,
        changed_paths: &changed_paths,
        root_file: &root_file,
        edition,
        local_static,
        panic_symbols: &panic_map,
        cfg: &cfg,
        overflow_checks,
        only_sorted: only.iter().cloned().collect(),
        only_fn_names: extract_only_fn_names(&only),
        trace,
        start,
    };
    let rustc_delta_ctx = RustcDeltaCtx {
        root_unit,
        driver_env: &units.driver_env,
        target,
        crate_name: &root_inv.crate_name,
        session_dir: &session_dir,
        bin_targets: &bin_targets,
        archive_targets: &archive_targets,
        all_dirty_len: all_dirty.len(),
        is_root_bin,
        root_is_elf,
        only_fn_names: Some(&only_names),
        start,
        trace,
        strict,
    };
    let try_rustc_fallback = |stages: &mut StageTrace| try_rustc_delta_live_patch(&rustc_delta_ctx, Some(&new_syntax), stages);
    if bin_targets.is_empty() && !archive_targets.is_empty() {
        let arch_pruned = shards_pruned || !all_deps_loaded || deps_static.len() < all_deps_static.len();
        let compile_t0 = Instant::now();
        let mut res = delta_ctx.compile(&mut parsed_cache, deps_static, fast_upstream_dirs, false);
        let retry_missing = match &res {
            DeltaResult::MissingCallee(msgs) if arch_pruned => Some(msgs.clone()),
            DeltaResult::Failed(_) | DeltaResult::HardRefused(_) if local_shards_pruned || nrx_tier0_pruned || !all_deps_loaded => {
                Some(Vec::new())
            }
            DeltaResult::Unsupported(msg)
                if (local_shards_pruned || nrx_tier0_pruned || !all_deps_loaded) && unsupported_needs_more_records(msg) =>
            {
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
            }
            if !all_deps_loaded {
                append_unique_nrx(&mut all_deps_static, &nrx_paths, &mut all_seen_crates);
            }
            let up_dirs = if !missing_msgs.is_empty() {
                let up = resolve_upstream_bounded(&upstream_query, &missing_msgs, inc_cache);
                all_deps_static.extend(up.shards.iter().copied());
                up.fallback_dirs
            } else {
                Vec::new()
            };
            res = delta_ctx.compile(&mut parsed_cache, all_deps_static, up_dirs, false);
        }
        let delta_obj = match res {
            DeltaResult::Compiled(bytes, obj_us) => {
                stages.obj_us += obj_us;
                bytes
            }
            other => {
                stages.compile_us += compile_t0.elapsed().as_micros();
                if let Some(res) = try_rustc_fallback(&mut stages) {
                    return Some(res);
                }
                refuse.refuse(&stages, &only, &other.reason());
                return None;
            }
        };
        stages.compile_us += compile_t0.elapsed().as_micros();
        let patch_t0 = Instant::now();
        let (syms, bytes, archive_patched_paths) = match patch_archive_targets(&delta_obj, &archive_targets, Some(&root_inv.crate_name)) {
            Ok(v) => v,
            Err(e) => {
                stages.patch_us += patch_t0.elapsed().as_micros();
                refuse.refuse(&stages, &only, &format!("archive patch err: {e}"));
                return None;
            }
        };
        let _ = crate::store::write_atomic(&syntax_path, &new_syntax, 0o644);
        let _ = crate::store::write_atomic(&session_dir.join(TIER1_PATCHED_MARKER), b"", 0o644);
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
            && let Some((inc_dir, cn, bin_root)) = bin_targets[0].sess_key.as_ref()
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
        let mut res = delta_ctx.compile(&mut parsed_cache, deps_static.clone(), fast_upstream_dirs, false);
        if let DeltaResult::MissingCallee(ref missing_msgs) = res
            && nrx_tier0_pruned
            && !all_deps_loaded
            && !missing_msgs.is_empty()
        {
            let (_, hint_hashes) = extract_missing_callee_hints(missing_msgs);
            let mut msg_idents: HashSet<String> = HashSet::new();
            for msg in missing_msgs {
                let target = msg.split_once("dependencies: ").map_or(msg.as_str(), |(_, r)| r);
                scan_idents_into(target, &mut msg_idents);
            }
            let mut needles: Vec<&[u8]> = msg_idents
                .iter()
                .filter(|s| s.len() >= 6 && s.as_bytes()[0].is_ascii_uppercase() && !is_common_std_type(s.as_bytes()))
                .map(String::as_bytes)
                .collect();
            needles.sort_unstable();
            needles.dedup();
            let mut targeted_deps = deps_static.clone();
            let mut targeted_crates = seen_crates.clone();
            let before_len = targeted_deps.len();
            if local_shards_pruned && !hint_hashes.is_empty() {
                let (extra_local, _, _, _) =
                    map_shards_pruned_ex(&session_dir, &hint_hashes, &hint_hashes, &hint_hashes, LOCAL_SHARD_SEED_FANOUT_MAX);
                let existing_ptrs: HashSet<usize> = targeted_deps.iter().map(|b| b.as_ptr() as usize).collect();
                for sh in extra_local {
                    if !existing_ptrs.contains(&(sh.as_ptr() as usize)) {
                        targeted_deps.push(sh);
                    }
                }
            }
            if !needles.is_empty() {
                let primary = needles.iter().max_by_key(|n| n.len()).copied().unwrap_or(needles[0]);
                let mut matched_all: Vec<(u64, &'static [u8])> = Vec::new();
                let mut matched_any: Vec<(u64, &'static [u8])> = Vec::new();
                for path in &nrx_paths {
                    if let Some(buf) = map_file(path)
                        && let Ok(rec) = nanorust_export::Record::open(buf)
                        && !targeted_crates.contains(&rec.stable_crate_id())
                    {
                        let id = rec.stable_crate_id();
                        let contains_bytes = |hay: &[u8], needle: &[u8]| -> bool {
                            let Some((&first, rest)) = needle.split_first() else {
                                return true;
                            };
                            let mut pos = 0usize;
                            while pos + needle.len() <= hay.len() {
                                let Some(rel) = hay[pos..hay.len() - rest.len()].iter().position(|&b| b == first) else {
                                    return false;
                                };
                                let at = pos + rel;
                                if &hay[at + 1..at + needle.len()] == rest {
                                    return true;
                                }
                                pos = at + 1;
                            }
                            false
                        };
                        if contains_bytes(buf, primary) {
                            if needles.iter().all(|n| *n == primary || contains_bytes(buf, n)) {
                                matched_all.push((id, buf));
                            } else {
                                matched_any.push((id, buf));
                            }
                        }
                    }
                }
                let picks = if !matched_all.is_empty() { matched_all } else { matched_any };
                let mut picked_names: BTreeSet<String> = BTreeSet::new();
                for (id, buf) in picks {
                    if targeted_crates.insert(id) {
                        if let Ok(rec) = nanorust_export::Record::open(buf) {
                            picked_names.insert(rec.krate().to_string());
                        }
                        targeted_deps.push(buf);
                    }
                }
                let up = resolve_upstream_bounded(&upstream_query, missing_msgs, inc_cache);
                targeted_deps.extend(up.shards.iter().copied());
                if targeted_deps.len() > before_len {
                    res = delta_ctx.compile(&mut parsed_cache, targeted_deps, up.fallback_dirs, false);
                    if matches!(res, DeltaResult::Compiled(_, _)) && !picked_names.is_empty() {
                        let hints_path = session_dir.join(TIER0_HINTS_FILE);
                        let mut merged: BTreeSet<String> = fs::read_to_string(&hints_path)
                            .ok()
                            .map(|s| s.lines().map(str::trim).filter(|l| !l.is_empty()).map(str::to_string).collect())
                            .unwrap_or_default();
                        merged.extend(picked_names);
                        let body: String = merged
                            .into_iter()
                            .take(TIER0_HINTS_MAX)
                            .map(|s| {
                                format!(
                                    "{s}
"
                                )
                            })
                            .collect();
                        let _ = crate::store::write_atomic(&hints_path, body.as_bytes(), 0o644);
                    }
                }
            } else {
                let up = resolve_upstream_bounded(&upstream_query, missing_msgs, inc_cache);
                targeted_deps.extend(up.shards.iter().copied());
                if targeted_deps.len() > before_len {
                    res = delta_ctx.compile(&mut parsed_cache, targeted_deps, up.fallback_dirs, false);
                }
            }
        }
        let retry_missing = match &res {
            DeltaResult::MissingCallee(msgs) if pruned_was_smaller => Some(msgs.clone()),
            DeltaResult::Failed(_) | DeltaResult::HardRefused(_) if local_pruned_any => Some(Vec::new()),
            DeltaResult::Unsupported(msg) if local_pruned_any && unsupported_needs_more_records(msg) => Some(Vec::new()),
            _ => None,
        };
        if let Some(missing_msgs) = retry_missing {
            if local_shards_pruned {
                let full_local = map_shards(&session_dir);
                let rest = all_deps_static.split_off(local_check_end);
                all_deps_static = full_local;
                all_deps_static.extend(rest);
            }
            if !all_deps_loaded {
                append_unique_nrx(&mut all_deps_static, &nrx_paths, &mut all_seen_crates);
            }
            let mut full_deps = all_deps_static;
            let mut full_crates = all_seen_crates;
            if !is_root_bin
                && let Some((inc_dir, cn, bin_root)) = bin_targets[0].sess_key.as_ref()
                && let Some(sess) = latest_session_cached(inc_cache, inc_dir, cn, Some(bin_root))
            {
                full_deps.extend(map_shards(&sess));
                if let Some(bin_rec) = map_file(&sess.join(SESSION_RECORD)) {
                    push_unique_record(&mut full_deps, bin_rec, &mut full_crates);
                }
            }
            let up_dirs = if !missing_msgs.is_empty() {
                let up = resolve_upstream_bounded(&upstream_query, &missing_msgs, inc_cache);
                full_deps.extend(up.shards.iter().copied());
                up.fallback_dirs
            } else {
                Vec::new()
            };
            res = delta_ctx.compile(&mut parsed_cache, full_deps, up_dirs, false);
        }
        let delta_obj = match res {
            DeltaResult::Compiled(bytes, obj_us) => {
                stages.obj_us += obj_us;
                bytes
            }
            other => {
                stages.compile_us += compile_t0.elapsed().as_micros();
                if let Some(res) = try_rustc_fallback(&mut stages) {
                    return Some(res);
                }
                refuse.refuse(&stages, &only, &other.reason());
                return None;
            }
        };
        stages.compile_us += compile_t0.elapsed().as_micros();
        let patch_t0 = Instant::now();
        let bt = &bin_targets[0];
        let extra_refs: Vec<&Path> = bt.uplifts.iter().map(PathBuf::as_path).collect();
        let require_all = is_root_bin && archive_targets.is_empty();
        let skip_v0 = rlib_safe || is_root_bin;
        let (bin_res, arch_res) = if archive_targets.is_empty() {
            (
                elf_patch::patch_binary_with(
                    &delta_obj,
                    &bt.bin_out,
                    &extra_refs,
                    require_all,
                    Some((&bt.state_path, &bt.image_path)),
                    skip_v0,
                    None,
                ),
                None,
            )
        } else {
            std::thread::scope(|scope| {
                let arch_h = scope.spawn(|| patch_archive_targets(&delta_obj, &archive_targets, Some(&root_inv.crate_name)));
                let bin_r = elf_patch::patch_binary_with(
                    &delta_obj,
                    &bt.bin_out,
                    &extra_refs,
                    require_all,
                    Some((&bt.state_path, &bt.image_path)),
                    skip_v0,
                    None,
                );
                let arch_r = arch_h.join().unwrap_or_else(|_| Err("archive patch panic".to_string()));
                (bin_r, Some(arch_r))
            })
        };
        let report = match bin_res {
            Ok(r) => r,
            Err(e) => {
                stages.patch_us += patch_t0.elapsed().as_micros();
                refuse.refuse_with(&stages, &bt.bin_out.display().to_string(), &only, &format!("patch err: {e}"));
                return None;
            }
        };
        total_symbols += report.patched_symbols;
        total_bytes += report.bytes_written;
        if report.patched_symbols > 0 {
            patched_paths.push(bt.bin_out.clone());
            patched_paths.extend(bt.uplifts.iter().cloned());
        }
        if let Some(arch) = arch_res {
            let (syms, bytes, arch_paths) = match arch {
                Ok(v) => v,
                Err(e) => {
                    stages.patch_us += patch_t0.elapsed().as_micros();
                    refuse.refuse(&stages, &only, &format!("archive patch err: {e}"));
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
            let mut shared_delta = delta_ctx.compile(&mut parsed_cache, deps_static.clone(), fast_upstream_dirs.clone(), true);
            let retry_missing: Option<Vec<String>> = match &shared_delta {
                DeltaResult::MissingCallee(msgs) if shards_pruned || !all_deps_loaded || deps_static.len() < all_deps_static.len() => {
                    Some(msgs.clone())
                }
                DeltaResult::Failed(_) | DeltaResult::HardRefused(_) if local_shards_pruned || nrx_tier0_pruned || !all_deps_loaded => {
                    Some(Vec::new())
                }
                DeltaResult::Unsupported(msg)
                    if (local_shards_pruned || nrx_tier0_pruned || !all_deps_loaded) && unsupported_needs_more_records(msg) =>
                {
                    Some(Vec::new())
                }
                _ => None,
            };
            if let Some(missing_msgs) = retry_missing {
                let prev_deps_len = deps_static.len();
                let mut grew = false;
                if local_shards_pruned {
                    let full_local = map_shards(&session_dir);
                    let rest = all_deps_static.split_off(local_check_end);
                    all_deps_static = full_local;
                    all_deps_static.extend(rest);
                    local_shards_pruned = false;
                    grew = true;
                }
                if !all_deps_loaded {
                    let before = all_deps_static.len();
                    append_unique_nrx(&mut all_deps_static, &nrx_paths, &mut all_seen_crates);
                    all_deps_loaded = true;
                    if all_deps_static.len() > before {
                        grew = true;
                    }
                }
                seen_crates = all_seen_crates.clone();
                deps_static = all_deps_static.clone();
                let up_dirs = if !missing_msgs.is_empty() {
                    let up = resolve_upstream_bounded(&upstream_query, &missing_msgs, inc_cache);
                    deps_static.extend(up.shards.iter().copied());
                    let dirs = up.fallback_dirs.clone();
                    resolved_upstream = Some(up);
                    dirs
                } else {
                    Vec::new()
                };
                if grew || deps_static.len() > prev_deps_len || up_dirs != fast_upstream_dirs {
                    shared_delta = delta_ctx.compile(&mut parsed_cache, deps_static.clone(), up_dirs, true);
                }
            }
            stages.compile_us += compile_t0.elapsed().as_micros();
            match &shared_delta {
                DeltaResult::Compiled(delta_obj, obj_us) => {
                    stages.obj_us += *obj_us;
                    let patch_t0 = Instant::now();
                    let patch_workers = crate::noop::max_workers().min(bin_targets.len().max(1));
                    type ArchivePatchResult = Result<(usize, usize, Vec<PathBuf>), String>;
                    type BinPatchResult = Result<(usize, usize, usize), usize>;
                    let next_bin = std::sync::atomic::AtomicUsize::new(0);
                    let (arch_res, results): (Option<ArchivePatchResult>, Vec<BinPatchResult>) = std::thread::scope(|scope| {
                        let arch_handle = (!archive_targets.is_empty())
                            .then(|| scope.spawn(|| patch_archive_targets(delta_obj, &archive_targets, Some(&root_inv.crate_name))));
                        let bins_ref = &bin_targets;
                        let mut ordered: Vec<Option<BinPatchResult>> = (0..bin_targets.len()).map(|_| None).collect();
                        let mut handles = Vec::with_capacity(patch_workers);
                        for _ in 0..patch_workers {
                            let next_ref = &next_bin;
                            handles.push(scope.spawn(move || {
                                let mut local = Vec::new();
                                loop {
                                    let pos = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                    let Some(bt) = bins_ref.get(pos) else {
                                        return local;
                                    };
                                    let extra_refs: Vec<&Path> = bt.uplifts.iter().map(PathBuf::as_path).collect();
                                    let item = match elf_patch::patch_binary_with(
                                        delta_obj,
                                        &bt.bin_out,
                                        &extra_refs,
                                        false,
                                        Some((&bt.state_path, &bt.image_path)),
                                        rlib_safe,
                                        None,
                                    ) {
                                        Ok(r) => Ok((pos, r.patched_symbols, r.bytes_written)),
                                        Err(_) => Err(pos),
                                    };
                                    local.push((pos, item));
                                }
                            }));
                        }
                        for h in handles {
                            if let Ok(part) = h.join() {
                                for (pos, item) in part {
                                    ordered[pos] = Some(item);
                                }
                            }
                        }
                        let out: Vec<BinPatchResult> = ordered
                            .into_iter()
                            .enumerate()
                            .map(|(pos, item)| item.unwrap_or(Err(pos)))
                            .collect();
                        let arch = arch_handle.map(|h| h.join().unwrap_or_else(|_| Err("archive patch panic".to_string())));
                        (arch, out)
                    });
                    stages.patch_us += patch_t0.elapsed().as_micros();
                    if let Some(arch) = arch_res {
                        let (syms, bytes, arch_paths) = match arch {
                            Ok(v) => v,
                            Err(e) => {
                                refuse.refuse(&stages, &only, &format!("archive patch err: {e}"));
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
                                    let bt = &bin_targets[pos];
                                    patched_paths.push(bt.bin_out.clone());
                                    patched_paths.extend(bt.uplifts.iter().cloned());
                                }
                            }
                            Err(pos) => retry_indices.push(pos),
                        }
                    }
                }
                DeltaResult::NoInstances => {
                    if !archive_targets.is_empty() {
                        refuse.refuse(&stages, &only, "no instances in local export for archive targets");
                        return None;
                    }
                    retry_indices.extend(0..bin_targets.len());
                }
                DeltaResult::MissingCallee(_) => {
                    need_archive_patch = !archive_targets.is_empty();
                    retry_indices.extend(0..bin_targets.len());
                }
                DeltaResult::Failed(msg) | DeltaResult::HardRefused(msg) | DeltaResult::Unsupported(msg) => {
                    if let Some(res) = try_rustc_fallback(&mut stages) {
                        return Some(res);
                    }
                    refuse.refuse(&stages, &only, msg);
                    return None;
                }
            }
        } else {
            if !archive_targets.is_empty() {
                refuse.refuse(&stages, &only, "no local mono symbols for archive targets");
                return None;
            }
            retry_indices.extend(0..bin_targets.len());
        }
        if !retry_indices.is_empty() {
            let mut extra_sessions: Vec<(Vec<PathBuf>, bool)> = Vec::with_capacity(retry_indices.len());
            let mut unique_sessions: BTreeSet<PathBuf> = BTreeSet::new();
            for &pos in &retry_indices {
                let bt = &bin_targets[pos];
                let bin_idx = &bt.unit_idx;
                let sess_key = &bt.sess_key;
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
            let sess_workers = crate::noop::max_workers().min(unique_vec.len().max(1));
            let sess_next = std::sync::atomic::AtomicUsize::new(0);
            let mapped_sessions: HashMap<PathBuf, MappedSession> = std::thread::scope(|scope| {
                let unique_ref = &unique_vec;
                let next_ref = &sess_next;
                let handles: Vec<_> = (0..sess_workers)
                    .map(|_| {
                        scope.spawn(move || {
                            let mut local = Vec::new();
                            loop {
                                let pos = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                let Some(sess) = unique_ref.get(pos) else {
                                    break;
                                };
                                let (mut shards, pruned, only_hit, _) =
                                    map_shards_pruned_inner(sess, only_ref, tags_ref, seed_ref, SHARD_SEED_FANOUT_MAX, false);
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
                let mut union_res = delta_ctx.compile(&mut parsed_cache, union_deps.clone(), fast_upstream_dirs.clone(), all_complete);
                let union_retry_missing: Option<Vec<String>> = match &union_res {
                    DeltaResult::MissingCallee(msgs) => Some(msgs.clone()),
                    DeltaResult::Failed(_) | DeltaResult::HardRefused(_) | DeltaResult::Unsupported(_) => Some(Vec::new()),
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
                        let up = resolve_upstream_bounded(&upstream_query, &missing_msgs, inc_cache);
                        full_union.extend(up.shards.iter().copied());
                        let dirs = up.fallback_dirs.clone();
                        resolved_upstream = Some(up);
                        dirs
                    } else {
                        Vec::new()
                    };
                    union_res = delta_ctx.compile(&mut parsed_cache, full_union, up_dirs, all_complete);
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
                            let (syms, bytes, arch_paths) =
                                match patch_archive_targets(&union_obj, &archive_targets, Some(&root_inv.crate_name)) {
                                    Ok(v) => v,
                                    Err(e) => {
                                        stages.patch_us += u_patch_t0.elapsed().as_micros();
                                        refuse.refuse(&stages, &only, &format!("archive patch err: {e}"));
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
                        let union_workers = crate::noop::max_workers().min(all_slots.len().max(1));
                        let union_next = std::sync::atomic::AtomicUsize::new(0);
                        let results: Vec<UnionPatchResult> = std::thread::scope(|inner| {
                            let slots_ref = &all_slots;
                            let next_ref = &union_next;
                            let handles: Vec<_> = (0..union_workers)
                                .map(|_| {
                                    inner.spawn(move || {
                                        let mut local = Vec::new();
                                        loop {
                                            let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                            let Some(&slot) = slots_ref.get(idx) else {
                                                return local;
                                            };
                                            let pos = retry_indices_ref[slot];
                                            let bt = &bin_targets_ref[pos];
                                            let extra_refs: Vec<&Path> = bt.uplifts.iter().map(PathBuf::as_path).collect();
                                            let res = elf_patch::patch_binary_with(
                                                union_ref,
                                                &bt.bin_out,
                                                &extra_refs,
                                                false,
                                                Some((&bt.state_path, &bt.image_path)),
                                                rlib_safe,
                                                None,
                                            )
                                            .ok()
                                            .map(|r| (r.patched_symbols, r.bytes_written));
                                            local.push((idx, (slot, pos, res)));
                                        }
                                    })
                                })
                                .collect();
                            let mut ordered: Vec<Option<UnionPatchResult>> = (0..all_slots.len()).map(|_| None).collect();
                            for h in handles {
                                if let Ok(part) = h.join() {
                                    for (idx, entry) in part {
                                        ordered[idx] = Some(entry);
                                    }
                                }
                            }
                            ordered.into_iter().flatten().collect()
                        });
                        stages.patch_us += u_patch_t0.elapsed().as_micros();
                        let mut succeeded: HashSet<usize> = HashSet::new();
                        for (slot, pos, res) in results {
                            if let Some((s, b)) = res {
                                succeeded.insert(slot);
                                total_symbols += s;
                                total_bytes += b;
                                if s > 0 {
                                    let bt = &bin_targets[pos];
                                    patched_paths.push(bt.bin_out.clone());
                                    patched_paths.extend(bt.uplifts.iter().cloned());
                                }
                            }
                        }
                        group_lists.retain_mut(|slots| {
                            slots.retain(|slot| !succeeded.contains(slot));
                            !slots.is_empty()
                        });
                    }
                    DeltaResult::MissingCallee(msgs) => {
                        if let Some(res) = try_rustc_fallback(&mut stages) {
                            return Some(res);
                        }
                        refuse.refuse(&stages, &only, &format!("union missing callee: {}", msgs.join("; ")));
                        return None;
                    }
                    DeltaResult::HardRefused(msg) | DeltaResult::Unsupported(msg) => {
                        if let Some(res) = try_rustc_fallback(&mut stages) {
                            return Some(res);
                        }
                        refuse.refuse(&stages, &only, &msg);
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
                let mut primary_res = delta_ctx.compile(
                    &mut parsed_cache,
                    slot_deps[primary_slot].clone(),
                    fast_upstream_dirs.clone(),
                    allow_none,
                );
                let primary_retry_missing: Option<Vec<String>> = match &primary_res {
                    DeltaResult::MissingCallee(msgs) => Some(msgs.clone()),
                    DeltaResult::Failed(_) | DeltaResult::HardRefused(_) | DeltaResult::Unsupported(_) => Some(Vec::new()),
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
                        let up = resolve_upstream_bounded(&upstream_query, &missing_msgs, inc_cache);
                        full_primary.extend(up.shards.iter().copied());
                        let dirs = up.fallback_dirs.clone();
                        resolved_upstream = Some(up);
                        dirs
                    } else {
                        Vec::new()
                    };
                    primary_res = delta_ctx.compile(&mut parsed_cache, full_primary, up_dirs, allow_none);
                }
                stages.compile_us += p_compile_t0.elapsed().as_micros();
                match primary_res {
                    DeltaResult::NoInstances => {
                        if need_archive_patch {
                            refuse.refuse(&stages, &only, "primary group had no instances for archive patch");
                            return None;
                        }
                    }
                    DeltaResult::Compiled(bin_delta, obj_us) => {
                        stages.obj_us += obj_us;
                        let p_patch_t0 = Instant::now();
                        if need_archive_patch {
                            let (syms, bytes, arch_paths) =
                                match patch_archive_targets(&bin_delta, &archive_targets, Some(&root_inv.crate_name)) {
                                    Ok(v) => v,
                                    Err(e) => {
                                        stages.patch_us += p_patch_t0.elapsed().as_micros();
                                        refuse.refuse(&stages, &only, &format!("archive patch err: {e}"));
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
                        let delta_ctx_ref = &delta_ctx;
                        let resolved_up_slice: Vec<PathBuf> =
                            resolved_upstream.as_ref().map(|up| up.fallback_dirs.clone()).unwrap_or_default();
                        let upstream_ref = &resolved_up_slice;
                        let bin_delta_ref = &bin_delta;
                        let patch_one = |slot: usize| -> Option<Option<(usize, usize, usize)>> {
                            let pos = retry_indices_ref[slot];
                            let bt = &bin_targets_ref[pos];
                            let extra_refs: Vec<&Path> = bt.uplifts.iter().map(PathBuf::as_path).collect();
                            match elf_patch::patch_binary_with(
                                bin_delta_ref,
                                &bt.bin_out,
                                &extra_refs,
                                false,
                                Some((&bt.state_path, &bt.image_path)),
                                rlib_safe,
                                None,
                            ) {
                                Ok(r) => Some(Some((pos, r.patched_symbols, r.bytes_written))),
                                Err(e) => {
                                    if slot == primary_slot {
                                        if trace {
                                            eprintln!("nanorust-fastpath: patch err ({}): {e}", bt.bin_out.display());
                                        }
                                        return None;
                                    }
                                    let mut retry_cache = HashMap::new();
                                    let fallback_delta = match delta_ctx_ref.compile(
                                        &mut retry_cache,
                                        slot_deps_ref[slot].clone(),
                                        upstream_ref.clone(),
                                        extra_sessions_ref[slot].1,
                                    ) {
                                        DeltaResult::Compiled(bytes, _) => bytes,
                                        DeltaResult::NoInstances => return Some(None),
                                        DeltaResult::Failed(_)
                                        | DeltaResult::MissingCallee(_)
                                        | DeltaResult::HardRefused(_)
                                        | DeltaResult::Unsupported(_) => {
                                            return None;
                                        }
                                    };
                                    match elf_patch::patch_binary_with(
                                        &fallback_delta,
                                        &bt.bin_out,
                                        &extra_refs,
                                        false,
                                        Some((&bt.state_path, &bt.image_path)),
                                        rlib_safe,
                                        None,
                                    ) {
                                        Ok(r) => Some(Some((pos, r.patched_symbols, r.bytes_written))),
                                        Err(e2) => {
                                            if trace {
                                                eprintln!("nanorust-fastpath: patch err ({}): {e2}", bt.bin_out.display());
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
                                refuse.refuse(&stages, &only, "binary patch failed in primary group");
                                return None;
                            };
                            if let Some((pos, s, b)) = entry {
                                total_symbols += s;
                                total_bytes += b;
                                if s > 0 {
                                    let bt = &bin_targets[pos];
                                    patched_paths.push(bt.bin_out.clone());
                                    patched_paths.extend(bt.uplifts.iter().cloned());
                                }
                            }
                        }
                    }
                    other => {
                        if let Some(res) = try_rustc_fallback(&mut stages) {
                            return Some(res);
                        }
                        refuse.refuse(&stages, &only, &other.reason());
                        return None;
                    }
                }
            } else if !group_lists.is_empty() {
                if need_archive_patch {
                    refuse.refuse(&stages, &only, "multi-group fallback incompatible with archive patch");
                    return None;
                }
                let g_t0 = Instant::now();
                let group_results: Vec<Option<Vec<(usize, usize, usize)>>> = std::thread::scope(|scope| {
                    let mut handles = Vec::with_capacity(group_lists.len());
                    for slots in &group_lists {
                        let primary_slot = slots[0];
                        let (_, complete) = &extra_sessions[primary_slot];
                        let primary_deps = slot_deps[primary_slot].clone();
                        let delta_ctx_ref = &delta_ctx;
                        let fast_up_clone = fast_upstream_dirs.clone();
                        let upstream_clone = resolved_upstream
                            .get_or_insert_with(|| resolve_upstream_bounded(&upstream_query, &[], inc_cache))
                            .fallback_dirs
                            .clone();
                        let allow_none = *complete;
                        let retry_indices_ref = &retry_indices;
                        let bin_targets_ref = &bin_targets;
                        let slot_deps_ref = &slot_deps;
                        let extra_sessions_ref = &extra_sessions;
                        handles.push(scope.spawn(move || {
                            let mut empty_cache = HashMap::new();
                            let bin_delta = match delta_ctx_ref.compile(&mut empty_cache, primary_deps, fast_up_clone, allow_none) {
                                DeltaResult::Compiled(bytes, _) => bytes,
                                DeltaResult::NoInstances => return Some(Vec::new()),
                                DeltaResult::Failed(_)
                                | DeltaResult::MissingCallee(_)
                                | DeltaResult::HardRefused(_)
                                | DeltaResult::Unsupported(_) => return None,
                            };
                            let patch_one = |slot: usize| -> Option<Option<(usize, usize, usize)>> {
                                let pos = retry_indices_ref[slot];
                                let bt = &bin_targets_ref[pos];
                                let extra_refs: Vec<&Path> = bt.uplifts.iter().map(PathBuf::as_path).collect();
                                match elf_patch::patch_binary_with(
                                    &bin_delta,
                                    &bt.bin_out,
                                    &extra_refs,
                                    false,
                                    Some((&bt.state_path, &bt.image_path)),
                                    rlib_safe,
                                    None,
                                ) {
                                    Ok(r) => Some(Some((pos, r.patched_symbols, r.bytes_written))),
                                    Err(e) => {
                                        if slot == primary_slot {
                                            if trace {
                                                eprintln!("nanorust-fastpath: patch err ({}): {e}", bt.bin_out.display());
                                            }
                                            return None;
                                        }
                                        let mut retry_cache = HashMap::new();
                                        let fallback_delta = match delta_ctx_ref.compile(
                                            &mut retry_cache,
                                            slot_deps_ref[slot].clone(),
                                            upstream_clone.clone(),
                                            extra_sessions_ref[slot].1,
                                        ) {
                                            DeltaResult::Compiled(bytes, _) => bytes,
                                            DeltaResult::NoInstances => return Some(None),
                                            DeltaResult::Failed(_)
                                            | DeltaResult::MissingCallee(_)
                                            | DeltaResult::HardRefused(_)
                                            | DeltaResult::Unsupported(_) => {
                                                return None;
                                            }
                                        };
                                        match elf_patch::patch_binary_with(
                                            &fallback_delta,
                                            &bt.bin_out,
                                            &extra_refs,
                                            false,
                                            Some((&bt.state_path, &bt.image_path)),
                                            rlib_safe,
                                            None,
                                        ) {
                                            Ok(r) => Some(Some((pos, r.patched_symbols, r.bytes_written))),
                                            Err(e2) => {
                                                if trace {
                                                    eprintln!("nanorust-fastpath: patch err ({}): {e2}", bt.bin_out.display());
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
                        refuse.refuse(&stages, &only, "multi-group compile or patch failed");
                        return None;
                    };
                    for (pos, s, b) in list {
                        total_symbols += s;
                        total_bytes += b;
                        if s > 0 {
                            let bt = &bin_targets[pos];
                            patched_paths.push(bt.bin_out.clone());
                            patched_paths.extend(bt.uplifts.iter().cloned());
                        }
                    }
                }
            }
        }
    }
    if total_symbols == 0 {
        if let Some(res) = try_rustc_fallback(&mut stages) {
            return Some(res);
        }
        refuse.refuse(&stages, &only, "0 symbols patched");
        return None;
    }

    let _ = crate::store::write_atomic(&syntax_path, &new_syntax, 0o644);
    let _ = crate::store::write_atomic(&session_dir.join(TIER1_PATCHED_MARKER), b"", 0o644);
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

fn has_inline_attr(source: &str, tokens: &nanorust_syntax::lex::Tokens, item: &nanorust_syntax::identity::Item) -> bool {
    use nanorust_syntax::token::T;
    let bytes = source.as_bytes();
    let lo = item.token_lo as usize;
    let hi = (item.token_hi as usize).min(tokens.kind.len());
    let mut t = lo;
    while t < hi {
        let kind = tokens.kind[t];
        if kind == T::KwFn {
            return false;
        }
        if kind == T::Pound && t + 1 < hi && tokens.kind[t + 1] == T::OpenBracket {
            let mut depth = 1usize;
            t += 2;
            let mut attr_inline = false;
            let mut attr_never = false;
            while t < hi && depth > 0 {
                match tokens.kind[t] {
                    T::OpenBracket => depth += 1,
                    T::CloseBracket => depth -= 1,
                    T::Ident => {
                        let s = tokens.start[t] as usize;
                        let e = tokens.end[t] as usize;
                        if let Ok(name) = std::str::from_utf8(&bytes[s..e]) {
                            if name == "inline" {
                                attr_inline = true;
                            } else if name == "never" {
                                attr_never = true;
                            }
                        }
                    }
                    _ => {}
                }
                t += 1;
            }
            if attr_inline && !attr_never {
                return true;
            }
            continue;
        }
        t += 1;
    }
    false
}

fn lifetime_only_generics_end(tokens: &nanorust_syntax::lex::Tokens, lt_pos: usize, hi: usize) -> Option<usize> {
    use nanorust_syntax::token::T;
    let mut t = lt_pos + 1;
    while t < hi {
        match tokens.kind[t] {
            T::Gt => return Some(t + 1),
            T::Lifetime | T::RawLifetime | T::Comma | T::Colon | T::Plus => t += 1,
            _ => return None,
        }
    }
    None
}

pub(crate) fn is_rlib_safe_fn(
    source: &str,
    tokens: &nanorust_syntax::lex::Tokens,
    items: &[nanorust_syntax::identity::Item],
    idx: usize,
) -> bool {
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
            let mut saw_impl = false;
            let mut checked_impl_generics = false;
            while t < hi {
                let kind = tokens.kind[t];
                if !saw_impl {
                    if kind == T::Pound && t + 1 < hi && tokens.kind[t + 1] == T::OpenBracket {
                        let mut depth = 1usize;
                        t += 2;
                        while t < hi && depth > 0 {
                            match tokens.kind[t] {
                                T::OpenBracket => depth += 1,
                                T::CloseBracket => depth -= 1,
                                _ => {}
                            }
                            t += 1;
                        }
                        continue;
                    }
                    if kind == T::KwImpl {
                        saw_impl = true;
                    }
                    t += 1;
                    continue;
                }
                if !checked_impl_generics {
                    checked_impl_generics = true;
                    if kind == T::Lt {
                        let Some(next) = lifetime_only_generics_end(tokens, t, hi) else {
                            return false;
                        };
                        t = next;
                        continue;
                    }
                }
                match kind {
                    T::OpenBrace => break,
                    T::KwWhere => return false,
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
    let mut seen_open_paren = false;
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
            T::OpenParen => {
                seen_open_paren = true;
                in_params_depth += 1;
            }
            T::CloseParen => in_params_depth = in_params_depth.saturating_sub(1),
            T::Lt if !seen_open_paren && in_params_depth == 0 => {
                let Some(next) = lifetime_only_generics_end(tokens, t, hi) else {
                    return false;
                };
                t = next;
                continue;
            }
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
        let deps = if matches!(krate, "core" | "alloc" | "std" | "test" | "proc_macro") {
            Vec::new()
        } else {
            let mut dep_set: HashSet<&str> = HashSet::new();
            collect_record_dep_krates(rec, &mut dep_set);
            let mut list: Vec<String> = dep_set.into_iter().map(str::to_string).collect();
            list.sort_unstable();
            list
        };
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
    symtab_sh_idx: usize,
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
                symtab_sh_idx: i,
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

fn elf64_contains_any_defined(obj: &[u8], targets: &HashSet<&[u8]>) -> bool {
    let Some(info) = parse_elf64_sym_info(obj) else {
        return false;
    };
    let strtab = &obj[info.strtab_off..info.strtab_off + info.strtab_size];
    let count = info.symtab_size / info.symtab_entsize;
    for idx in 0..count {
        let ent = info.symtab_off + idx * info.symtab_entsize;
        let Some(st_name) = read_u32_le(obj, ent) else {
            continue;
        };
        let st_info = obj[ent + 4];
        let Some(st_shndx) = read_u16_le(obj, ent + 6) else {
            continue;
        };
        let bind = st_info >> 4;
        if (bind == 0 || bind == 1 || bind == 2)
            && st_shndx != 0
            && st_shndx < 0xff00
            && let Some(name) = cstr_at(strtab, st_name as usize)
            && targets.contains(name)
        {
            return true;
        }
    }
    false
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

fn permute_elf64_symtab(obj: &mut [u8], info: &ElfSymInfo, new_order: &[usize], new_sh_info: u32) -> Result<Vec<usize>, String> {
    let count = info.symtab_size / info.symtab_entsize;
    assert_eq!(new_order.len(), count);
    let mut old_to_new = vec![0usize; count];
    let mut rebuilt = vec![0u8; info.symtab_size];
    for (new_idx, &old_idx) in new_order.iter().enumerate() {
        assert!(old_idx < count);
        old_to_new[old_idx] = new_idx;
        let src_start = info.symtab_off + old_idx * info.symtab_entsize;
        let dst_start = new_idx * info.symtab_entsize;
        rebuilt[dst_start..dst_start + info.symtab_entsize].copy_from_slice(&obj[src_start..src_start + info.symtab_entsize]);
    }
    obj[info.symtab_off..info.symtab_off + info.symtab_size].copy_from_slice(&rebuilt);
    let sym_hdr = info.shoff + info.symtab_sh_idx * info.shentsize;
    obj[sym_hdr + 44..sym_hdr + 48].copy_from_slice(&new_sh_info.to_le_bytes());
    for i in 0..info.shnum {
        let hdr = info.shoff + i * info.shentsize;
        let sh_type = read_u32_le(obj, hdr + 4).unwrap_or(0);
        let sh_link = read_u32_le(obj, hdr + 40).unwrap_or(0) as usize;
        if sh_link != info.symtab_sh_idx {
            continue;
        }
        if sh_type == 4 || sh_type == 9 {
            let rela_off = read_u64_le(obj, hdr + 24).unwrap_or(0) as usize;
            let rela_size = read_u64_le(obj, hdr + 32).unwrap_or(0) as usize;
            let rela_ent = read_u64_le(obj, hdr + 56).unwrap_or(0) as usize;
            if rela_ent < 16 || rela_off.checked_add(rela_size).is_none_or(|end| end > obj.len()) {
                return Err("corrupt relocation section".to_string());
            }
            let nrel = rela_size / rela_ent;
            for r in 0..nrel {
                let off = rela_off + r * rela_ent + 8;
                let r_info = read_u64_le(obj, off).ok_or_else(|| "corrupt reloc info".to_string())?;
                let old_sym = (r_info >> 32) as usize;
                if old_sym >= count {
                    return Err("relocation symbol index out of range".to_string());
                }
                let new_sym = old_to_new[old_sym] as u64;
                let updated = (new_sym << 32) | (r_info & 0xffff_ffff);
                obj[off..off + 8].copy_from_slice(&updated.to_le_bytes());
            }
        } else if sh_type == 17 {
            let old_info = read_u32_le(obj, hdr + 44).unwrap_or(0) as usize;
            if old_info < count {
                let new_info = old_to_new[old_info] as u32;
                obj[hdr + 44..hdr + 48].copy_from_slice(&new_info.to_le_bytes());
            }
        }
    }
    Ok(old_to_new)
}

fn promote_elf64_locals_to_global(obj: &mut [u8], targets: &HashSet<Vec<u8>>) -> Result<usize, String> {
    let info = parse_elf64_sym_info(obj).ok_or_else(|| "invalid elf64 object".to_string())?;
    let strtab = &obj[info.strtab_off..info.strtab_off + info.strtab_size];
    let count = info.symtab_size / info.symtab_entsize;
    let mut local_to_promote: HashSet<usize> = HashSet::new();
    for idx in 0..info.symtab_sh_info.min(count) {
        let ent = info.symtab_off + idx * info.symtab_entsize;
        let st_name = read_u32_le(obj, ent).ok_or_else(|| "bad sym name".to_string())? as usize;
        let st_info = obj[ent + 4];
        let st_shndx = read_u16_le(obj, ent + 6).ok_or_else(|| "bad shndx".to_string())?;
        if (st_info >> 4) != 0 || st_shndx == 0 || st_shndx >= 0xff00 {
            continue;
        }
        let Some(name) = cstr_at(strtab, st_name) else {
            continue;
        };
        if targets.contains(name) {
            local_to_promote.insert(idx);
        }
    }
    if local_to_promote.is_empty() {
        return Ok(0);
    }
    let mut new_order = Vec::with_capacity(count);
    for idx in 0..info.symtab_sh_info {
        if !local_to_promote.contains(&idx) {
            new_order.push(idx);
        }
    }
    let new_sh_info = new_order.len() as u32;
    for idx in info.symtab_sh_info..count {
        new_order.push(idx);
    }
    let mut promoted_sorted: Vec<usize> = local_to_promote.into_iter().collect();
    promoted_sorted.sort_unstable();
    for &idx in &promoted_sorted {
        new_order.push(idx);
    }
    let old_to_new = permute_elf64_symtab(obj, &info, &new_order, new_sh_info)?;
    for &old_idx in &promoted_sorted {
        let new_idx = old_to_new[old_idx];
        let ent = info.symtab_off + new_idx * info.symtab_entsize;
        let sym_type = obj[ent + 4] & 0x0f;
        obj[ent + 4] = (1u8 << 4) | sym_type;
    }
    Ok(promoted_sorted.len())
}

fn demote_elf64_symbols(obj: &mut [u8], targets: &HashSet<Vec<u8>>) -> Result<(usize, bool), String> {
    let info = parse_elf64_sym_info(obj).ok_or_else(|| "invalid elf64 object".to_string())?;
    let strtab = &obj[info.strtab_off..info.strtab_off + info.strtab_size];
    let shstrtab = &obj[info.shstrtab_off..info.shstrtab_off + info.shstrtab_size];
    let count = info.symtab_size / info.symtab_entsize;
    let mut to_demote: Vec<(usize, u16)> = Vec::new();
    let mut local_demote: HashSet<usize> = HashSet::new();
    let mut total_globals = 0usize;
    let mut global_demoted = 0usize;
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
            if idx < info.symtab_sh_info {
                if bind != 0 {
                    return Err("unexpected non-local symbol before sh_info".to_string());
                }
                local_demote.insert(idx);
            } else if bind == 1 || bind == 2 {
                global_demoted += 1;
            } else {
                return Err("target symbol has unsupported binding in archive object".to_string());
            }
            to_demote.push((idx, st_shndx));
        }
    }
    if to_demote.is_empty() {
        return Ok((0, false));
    }
    let all_superseded = local_demote.is_empty() && total_globals > 0 && global_demoted == total_globals;
    if !all_superseded {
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
    }
    if local_demote.is_empty() {
        for (idx, _) in &to_demote {
            let ent = info.symtab_off + idx * info.symtab_entsize;
            obj[ent + 4] = 1u8 << 4;
            obj[ent + 5] = 0;
            obj[ent + 6..ent + 8].copy_from_slice(&0u16.to_le_bytes());
            obj[ent + 8..ent + 16].copy_from_slice(&0u64.to_le_bytes());
            obj[ent + 16..ent + 24].copy_from_slice(&0u64.to_le_bytes());
        }
    } else {
        let mut new_order = Vec::with_capacity(count);
        for idx in 0..info.symtab_sh_info {
            if !local_demote.contains(&idx) {
                new_order.push(idx);
            }
        }
        let new_sh_info = new_order.len() as u32;
        for idx in info.symtab_sh_info..count {
            new_order.push(idx);
        }
        let mut locals_sorted: Vec<usize> = local_demote.into_iter().collect();
        locals_sorted.sort_unstable();
        for idx in locals_sorted {
            new_order.push(idx);
        }
        let old_to_new = permute_elf64_symtab(obj, &info, &new_order, new_sh_info)?;
        for (old_idx, _) in &to_demote {
            let new_idx = old_to_new[*old_idx];
            let ent = info.symtab_off + new_idx * info.symtab_entsize;
            obj[ent + 4] = 1u8 << 4;
            obj[ent + 5] = 0;
            obj[ent + 6..ent + 8].copy_from_slice(&0u16.to_le_bytes());
            obj[ent + 8..ent + 16].copy_from_slice(&0u64.to_le_bytes());
            obj[ent + 16..ent + 24].copy_from_slice(&0u64.to_le_bytes());
        }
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

unsafe impl Send for MappedArchive {}
unsafe impl Sync for MappedArchive {}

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

fn patch_archive_to_temp(delta_obj: &[u8], archive_path: &Path, crate_name_hint: Option<&str>) -> Result<(PathBuf, usize, usize), String> {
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

    let crate_prefix = crate_name_hint.map(|name| format!("{name}."));
    let mut members: Vec<ArMember<'_>> = Vec::with_capacity(raw_members.len() + 1);
    let mut replaced_count = 0usize;
    let mut max_delta_id = 0u32;
    let mut uninspected_obj_indices: Vec<usize> = Vec::new();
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
        let is_obj = resolved_name.ends_with(".o");
        let is_hint_obj =
            is_obj && (resolved_name.starts_with("nr_d") || crate_prefix.as_deref().is_none_or(|prefix| resolved_name.starts_with(prefix)));
        let should_inspect = if use_symtab_fast {
            target_offsets.contains(&old_off)
        } else {
            is_hint_obj && elf64_contains_any_defined(data, &delta_sym_refs)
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
            if !use_symtab_fast && is_obj && !is_hint_obj {
                uninspected_obj_indices.push(members.len());
            }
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
    if replaced_count == 0 && !uninspected_obj_indices.is_empty() {
        for idx in uninspected_obj_indices {
            let data = members[idx].data.as_slice();
            if elf64_contains_any_defined(data, &delta_sym_refs) {
                let mut owned = data.to_vec();
                let (demoted, _) = demote_elf64_symbols(&mut owned, &delta_syms)?;
                if demoted > 0 {
                    replaced_count += demoted;
                    members[idx].data = ArPayload::Owned(owned);
                    members[idx].orig_span = None;
                }
            }
        }
    }
    if replaced_count == 0 {
        return Err("no matching symbol in archive".to_string());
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

    let use_symtab_entries = parsed_symtab.is_some();
    let mut fast_syms: Vec<(&[u8], usize)> = Vec::new();
    let mut slow_syms: Vec<(Vec<u8>, usize)> = Vec::new();
    if use_symtab_entries {
        let old_entries = parsed_symtab.as_ref().unwrap();
        let orig_members = &members[..delta_member_idx];
        fast_syms.reserve(old_entries.len() + delta_syms_vec.len());
        let mut last_off = u64::MAX;
        let mut last_idx = usize::MAX;
        for &(name, old_off) in old_entries {
            if delta_sym_refs.contains(name) {
                continue;
            }
            let new_idx = if old_off == last_off {
                last_idx
            } else if let Ok(idx) = orig_members.binary_search_by_key(&old_off, |m| m.old_off) {
                last_off = old_off;
                last_idx = idx;
                idx
            } else {
                continue;
            };
            fast_syms.push((name, new_idx));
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

    let (sym_count, sym_strings_len) = if use_symtab_entries {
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
    if use_symtab_entries {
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

const INPLACE_ARCHIVE_MIN_BYTES: u64 = 65_536;

enum InPlaceArchiveOutcome {
    InPlace(usize, usize, Vec<PathBuf>),
    ClonedTemp(PathBuf, usize, usize),
}

fn clone_file_fast(src: &fs::File, dst: &Path) -> std::io::Result<fs::File> {
    use std::os::unix::fs::PermissionsExt;
    let out = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(true)
        .open(dst)?;
    let _ = fs::set_permissions(dst, fs::Permissions::from_mode(0o644));
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::io::AsRawFd;
        const FICLONE: u64 = 0x4004_9409;
        unsafe extern "C" {
            fn ioctl(fd: i32, request: u64, ...) -> i32;
        }
        let rc = unsafe { ioctl(out.as_raw_fd(), FICLONE, src.as_raw_fd()) };
        if rc == 0 {
            return Ok(out);
        }
    }
    let mut reader = src;
    let mut writer = out;
    std::io::Seek::seek(&mut reader, std::io::SeekFrom::Start(0))?;
    std::io::copy(&mut reader, &mut writer)?;
    Ok(writer)
}

fn is_rust_mangled_symbol(name: &[u8]) -> bool {
    name.starts_with(b"_ZN") || name.starts_with(b"_R")
}

fn try_patch_archive_inplace(
    delta_obj: &[u8],
    archive_path: &Path,
    uplifts: &[PathBuf],
    old_cgu_globals: Option<&HashSet<Vec<u8>>>,
    clone_tmp: Option<&Path>,
    crate_name_hint: Option<&str>,
) -> Option<Result<InPlaceArchiveOutcome, String>> {
    use std::os::unix::fs::{FileExt, MetadataExt, PermissionsExt};
    let meta = fs::metadata(archive_path).ok()?;
    if !meta.is_file() || meta.len() < INPLACE_ARCHIVE_MIN_BYTES {
        return None;
    }
    let key = (meta.dev(), meta.ino());
    let mut same_inode_uplifts = 0usize;
    let mut relink_list: Vec<&Path> = Vec::new();
    for u in uplifts {
        if let Ok(um) = fs::metadata(u)
            && (um.dev(), um.ino()) == key
        {
            same_inode_uplifts += 1;
        } else {
            relink_list.push(u.as_path());
        }
    }
    let can_edit_in_place = (meta.permissions().mode() & 0o200 != 0) && (meta.nlink() as usize) <= 1 + same_inode_uplifts;
    if !can_edit_in_place && clone_tmp.is_none() {
        return None;
    }
    let delta_syms_vec = collect_elf64_defined_globals(delta_obj)?;
    if delta_syms_vec.is_empty() {
        return None;
    }
    let mut demote_syms: HashSet<Vec<u8>> = delta_syms_vec.iter().cloned().collect();
    let delta_sym_refs: HashSet<&[u8]> = delta_syms_vec.iter().map(Vec::as_slice).collect();

    let src_file = fs::File::open(archive_path).ok()?;
    let mapped = MappedArchive::open(&src_file).ok()?;
    let rlib_bytes = mapped.as_slice();
    if rlib_bytes.len() < 8 || &rlib_bytes[..8] != b"!<arch>\n" {
        return None;
    }
    let first = rlib_bytes.get(8..68)?;
    if first[58] != b'`' || first[59] != b'\n' {
        return None;
    }
    let is_sym64 = match std::str::from_utf8(&first[0..16]).ok()?.trim_end() {
        "/" => false,
        "/SYM64/" => true,
        _ => return None,
    };
    let symtab_len = std::str::from_utf8(&first[48..58]).ok()?.trim().parse::<usize>().ok()?;
    let symtab_off = 68usize;
    let word = if is_sym64 { 8usize } else { 4usize };
    let symtab_slice = rlib_bytes.get(symtab_off..symtab_off.checked_add(symtab_len)?)?;
    let (walk, scan) = std::thread::scope(|scope| {
        let walker = scope.spawn(|| walk_gnu_archive(rlib_bytes));
        let scan = scan_gnu_ar_symtab(symtab_slice, is_sym64, &delta_sym_refs);
        (walker.join().ok().flatten(), scan)
    });
    let walk = walk?;
    let scan = scan?;
    if walk.symtab != Some((symtab_off, symtab_len, is_sym64)) {
        return None;
    }
    let ArchiveWalk {
        long_names,
        max_delta_id,
        member_spans,
        member_order,
        ..
    } = walk;
    let mut found_syms: HashSet<&[u8]> = HashSet::with_capacity(delta_sym_refs.len());
    let mut sym_slot_indices: Vec<usize> = Vec::with_capacity(scan.hits.len());
    let mut target_offsets: BTreeSet<u64> = BTreeSet::new();
    for &(idx, name, mem_off) in &scan.hits {
        found_syms.insert(name);
        sym_slot_indices.push(idx);
        target_offsets.insert(mem_off);
    }
    sym_slot_indices.sort_unstable();
    let mut merge_members: Vec<u64> = Vec::new();
    if found_syms.len() != delta_sym_refs.len() {
        if let Some(old_globals) = old_cgu_globals {
            if target_offsets.len() != 1 {
                return None;
            }
            let entries = parse_gnu_ar_symtab(symtab_slice, is_sym64)?;
            let target_off = *target_offsets.iter().next()?;
            for &(name, mem_off) in &entries {
                if mem_off == target_off && old_globals.contains(name) && !found_syms.contains(name) {
                    return None;
                }
            }
            for sym in &delta_sym_refs {
                if !found_syms.contains(sym) && !is_rust_mangled_symbol(sym) {
                    return None;
                }
            }
            for &(name, mem_off) in &entries {
                if mem_off == target_off {
                    demote_syms.insert(name.to_vec());
                }
            }
            for g in old_globals {
                demote_syms.insert(g.clone());
            }
        } else {
            let crate_prefix = crate_name_hint?;
            let missing: HashSet<&[u8]> = delta_sym_refs.iter().copied().filter(|name| !found_syms.contains(name)).collect();
            for &(mem_off, raw_name) in &member_order {
                let resolved = resolve_ar_member_name(raw_name, long_names)?;
                let is_hint_obj = resolved.ends_with(b".o")
                    && (resolved.starts_with(b"nr_d")
                        || (resolved.starts_with(crate_prefix.as_bytes()) && resolved.get(crate_prefix.len()) == Some(&b'.')));
                if !is_hint_obj {
                    continue;
                }
                let &(data_start, size) = member_spans.get(&mem_off)?;
                let data = &rlib_bytes[data_start..data_start + size];
                if elf64_strtab_mentions_any(data, &missing) && elf64_contains_any_defined(data, &missing) {
                    merge_members.push(mem_off);
                }
            }
        }
    }
    let mut merge_slots: Vec<Vec<usize>> = vec![Vec::new(); merge_members.len()];
    if !merge_members.is_empty() {
        for idx in 0..scan.count {
            let at = word + idx * word;
            let mem_off = if is_sym64 {
                u64::from_be_bytes(symtab_slice[at..at + 8].try_into().ok()?)
            } else {
                u64::from(u32::from_be_bytes(symtab_slice[at..at + 4].try_into().ok()?))
            };
            if let Some(which) = merge_members.iter().position(|&m| m == mem_off)
                && sym_slot_indices.binary_search(&idx).is_err()
            {
                merge_slots[which].push(idx);
            }
        }
        let mut kept = 0usize;
        for which in 0..merge_members.len() {
            if !merge_slots[which].is_empty() {
                merge_members.swap(kept, which);
                merge_slots.swap(kept, which);
                kept += 1;
            }
        }
        merge_members.truncate(kept);
        merge_slots.truncate(kept);
    }
    if target_offsets.is_empty() && merge_members.is_empty() {
        return None;
    }
    let old_len = rlib_bytes.len();
    let mut member_writes: Vec<(u64, Vec<u8>)> = Vec::with_capacity(target_offsets.len() + merge_members.len());
    let mut push_diff = |data_start: usize, original: &[u8], owned: &[u8]| {
        let first = original.iter().zip(owned).position(|(a, b)| a != b);
        let last = original.iter().zip(owned).rposition(|(a, b)| a != b);
        if let (Some(first), Some(last)) = (first, last) {
            member_writes.push(((data_start + first) as u64, owned[first..=last].to_vec()));
        }
    };
    let mut replaced_count = 0usize;
    for &mem_off in &target_offsets {
        if merge_members.contains(&mem_off) {
            continue;
        }
        let &(data_start, size) = member_spans.get(&mem_off)?;
        let original = &rlib_bytes[data_start..data_start + size];
        let mut owned = original.to_vec();
        let (demoted, _) = match demote_elf64_symbols(&mut owned, &demote_syms) {
            Ok(v) => v,
            Err(e) => return Some(Err(e)),
        };
        if demoted > 0 {
            push_diff(data_start, original, &owned);
            replaced_count += demoted;
        }
    }
    let mut merged_objects: Vec<(&[u8], Vec<u8>)> = Vec::with_capacity(merge_members.len());
    for &mem_off in &merge_members {
        let &(data_start, size) = member_spans.get(&mem_off)?;
        let original = &rlib_bytes[data_start..data_start + size];
        let merged = merge_delta_into_member(original, delta_obj, &found_syms)?;
        let globals: HashSet<Vec<u8>> = collect_elf64_defined_globals(original)?.into_iter().collect();
        let mut owned = original.to_vec();
        match demote_elf64_symbols(&mut owned, &globals) {
            Ok((_, true)) => {}
            Ok((_, false)) => return None,
            Err(e) => return Some(Err(e)),
        }
        push_diff(data_start, original, &owned);
        let raw_name = member_order.iter().find(|(off, _)| *off == mem_off)?.1;
        merged_objects.push((raw_name, merged));
        replaced_count += 1;
    }
    if replaced_count == 0 {
        return None;
    }
    let mut tail: Vec<u8> = Vec::new();
    if old_len & 1 == 1 {
        tail.push(b'\n');
    }
    let append_member = |tail: &mut Vec<u8>, raw_name: &[u8], data: &[u8]| -> Option<usize> {
        let at = old_len + tail.len();
        let mut name_field = [b' '; 16];
        name_field[..raw_name.len().min(16)].copy_from_slice(&raw_name[..raw_name.len().min(16)]);
        tail.extend_from_slice(&format_ar_header(&name_field, data.len()));
        tail.extend_from_slice(data);
        if data.len() & 1 == 1 {
            tail.push(b'\n');
        }
        if !is_sym64 && at > u32::MAX as usize {
            return None;
        }
        Some(at)
    };
    let mut slot_writes: Vec<(usize, usize)> = Vec::new();
    if !sym_slot_indices.is_empty() {
        let delta_name = format!("nr_d{max_delta_id}.o/");
        let delta_off = append_member(&mut tail, delta_name.as_bytes(), delta_obj)?;
        slot_writes.extend(sym_slot_indices.iter().map(|&idx| (idx, delta_off)));
    }
    for ((raw_name, merged), slots) in merged_objects.iter().zip(&merge_slots) {
        let merged_off = append_member(&mut tail, raw_name, merged)?;
        slot_writes.extend(slots.iter().map(|&idx| (idx, merged_off)));
    }
    drop(mapped);

    let (rw, cloned_path) = if can_edit_in_place {
        drop(src_file);
        match fs::OpenOptions::new().read(true).write(true).open(archive_path) {
            Ok(f) => (f, None),
            Err(e) => return Some(Err(format!("open archive {} for patch: {e}", archive_path.display()))),
        }
    } else {
        let tmp = clone_tmp?;
        match clone_file_fast(&src_file, tmp) {
            Ok(f) => {
                drop(src_file);
                (f, Some(tmp.to_path_buf()))
            }
            Err(_) => {
                let _ = fs::remove_file(tmp);
                return None;
            }
        }
    };
    let discard = |cloned: &Option<PathBuf>| {
        if let Some(tmp) = cloned {
            let _ = fs::remove_file(tmp);
        }
    };
    if let Err(e) = rw.write_all_at(&tail, old_len as u64) {
        discard(&cloned_path);
        return Some(Err(format!("append delta member {}: {e}", archive_path.display())));
    }
    for (off, bytes) in &member_writes {
        if let Err(e) = rw.write_all_at(bytes, *off) {
            discard(&cloned_path);
            return Some(Err(format!("demote archive member {}: {e}", archive_path.display())));
        }
    }
    for &(idx, target) in &slot_writes {
        let slot_off = (symtab_off + word + idx * word) as u64;
        let res = if is_sym64 {
            rw.write_all_at(&(target as u64).to_be_bytes(), slot_off)
        } else {
            rw.write_all_at(&(target as u32).to_be_bytes(), slot_off)
        };
        if let Err(e) = res {
            discard(&cloned_path);
            return Some(Err(format!("update archive symtab {}: {e}", archive_path.display())));
        }
    }
    drop(rw);
    match cloned_path {
        Some(tmp) => Some(Ok(InPlaceArchiveOutcome::ClonedTemp(tmp, replaced_count, delta_obj.len()))),
        None => {
            let mut patched_paths = Vec::with_capacity(1 + uplifts.len());
            patched_paths.push(archive_path.to_path_buf());
            for dst in relink_list {
                if let Err(e) = relink_uplift(archive_path, dst) {
                    return Some(Err(e));
                }
            }
            for u in uplifts {
                patched_paths.push(u.clone());
            }
            Some(Ok(InPlaceArchiveOutcome::InPlace(replaced_count, delta_obj.len(), patched_paths)))
        }
    }
}

struct ArmapScan<'a> {
    count: usize,
    hits: Vec<(usize, &'a [u8], u64)>,
}

fn next_nul_byte(bytes: &[u8], from: usize) -> Option<usize> {
    const LOW_BITS: u64 = 0x0101_0101_0101_0101;
    const HIGH_BITS: u64 = 0x8080_8080_8080_8080;
    let mut at = from;
    while at + 8 <= bytes.len() {
        let chunk = u64::from_le_bytes(bytes[at..at + 8].try_into().ok()?);
        let zero_mask = chunk.wrapping_sub(LOW_BITS) & !chunk & HIGH_BITS;
        if zero_mask != 0 {
            return Some(at + (zero_mask.trailing_zeros() / 8) as usize);
        }
        at += 8;
    }
    bytes[at..].iter().position(|&b| b == 0).map(|rel| at + rel)
}

struct ArchiveWalk<'a> {
    symtab: Option<(usize, usize, bool)>,
    long_names: &'a [u8],
    max_delta_id: u32,
    member_spans: HashMap<u64, (usize, usize)>,
    member_order: Vec<(u64, &'a [u8])>,
}

fn walk_gnu_archive(rlib_bytes: &[u8]) -> Option<ArchiveWalk<'_>> {
    let mut walk = ArchiveWalk {
        symtab: None,
        long_names: &[],
        max_delta_id: 0,
        member_spans: HashMap::new(),
        member_order: Vec::new(),
    };
    let mut pos = 8usize;
    while pos + 60 <= rlib_bytes.len() {
        let hdr = &rlib_bytes[pos..pos + 60];
        if hdr[58] != b'`' || hdr[59] != b'\n' {
            return None;
        }
        let size_str = std::str::from_utf8(&hdr[48..58]).ok()?.trim();
        let size = size_str.parse::<usize>().ok()?;
        let data_start = pos + 60;
        let data_end = data_start.checked_add(size)?;
        if data_end > rlib_bytes.len() {
            return None;
        }
        let trimmed = std::str::from_utf8(&hdr[0..16]).unwrap_or("").trim_end();
        if trimmed == "/" {
            walk.symtab = Some((data_start, size, false));
        } else if trimmed == "/SYM64/" {
            walk.symtab = Some((data_start, size, true));
        } else if trimmed == "__.SYMDEF" || trimmed == "__.SYMDEF SORTED" {
            return None;
        } else if trimmed.len() == 2 && trimmed.bytes().all(|b| b == b'/') {
            walk.long_names = &rlib_bytes[data_start..data_end];
        } else {
            let clean = trimmed.trim_end_matches('/');
            if let Some(id_str) = clean.strip_prefix("nr_d").and_then(|s| s.strip_suffix(".o"))
                && let Ok(id) = id_str.parse::<u32>()
            {
                walk.max_delta_id = walk.max_delta_id.max(id + 1);
            }
            walk.member_spans.insert(pos as u64, (data_start, size));
            walk.member_order.push((pos as u64, &hdr[0..16]));
        }
        pos = data_end + (size & 1);
    }
    Some(walk)
}

fn scan_gnu_ar_symtab<'a>(symtab: &'a [u8], is_sym64: bool, targets: &HashSet<&[u8]>) -> Option<ArmapScan<'a>> {
    let word = if is_sym64 { 8usize } else { 4usize };
    if symtab.len() < word {
        return None;
    }
    let count = if is_sym64 {
        usize::try_from(u64::from_be_bytes(symtab[0..8].try_into().ok()?)).ok()?
    } else {
        u32::from_be_bytes(symtab[0..4].try_into().ok()?) as usize
    };
    let names_start = word.checked_add(count.checked_mul(word)?)?;
    if names_start > symtab.len() {
        return None;
    }
    let mut target_lengths: Vec<usize> = targets.iter().map(|t| t.len()).collect();
    target_lengths.sort_unstable();
    target_lengths.dedup();
    let mut hits = Vec::new();
    let mut name_pos = names_start;
    for idx in 0..count {
        let end = next_nul_byte(symtab, name_pos)?;
        let name = &symtab[name_pos..end];
        if target_lengths.binary_search(&name.len()).is_ok() && targets.contains(name) {
            let off_pos = word + idx * word;
            let mem_off = if is_sym64 {
                u64::from_be_bytes(symtab[off_pos..off_pos + 8].try_into().ok()?)
            } else {
                u64::from(u32::from_be_bytes(symtab[off_pos..off_pos + 4].try_into().ok()?))
            };
            hits.push((idx, name, mem_off));
        }
        name_pos = end + 1;
    }
    Some(ArmapScan { count, hits })
}

fn resolve_ar_member_name<'a>(raw_name: &'a [u8], long_names: &'a [u8]) -> Option<&'a [u8]> {
    let trimmed_len = raw_name.iter().rposition(|&b| b != b' ').map_or(0, |p| p + 1);
    let trimmed = &raw_name[..trimmed_len];
    if let Some(rest) = trimmed.strip_prefix(b"/") {
        let off = std::str::from_utf8(rest).ok()?.parse::<usize>().ok()?;
        let tail = long_names.get(off..)?;
        let end = tail.iter().position(|&b| b == b'/' || b == b'\n').unwrap_or(tail.len());
        Some(&tail[..end])
    } else {
        Some(trimmed.strip_suffix(b"/").unwrap_or(trimmed))
    }
}

fn elf64_strtab_mentions_any(obj: &[u8], targets: &HashSet<&[u8]>) -> bool {
    let Some(info) = parse_elf64_sym_info(obj) else {
        return true;
    };
    let strtab = &obj[info.strtab_off..info.strtab_off + info.strtab_size];
    let mut lengths: Vec<usize> = targets.iter().map(|t| t.len()).collect();
    lengths.sort_unstable();
    lengths.dedup();
    let mut at = 0usize;
    while at < strtab.len() {
        let end = next_nul_byte(strtab, at).unwrap_or(strtab.len());
        let name = &strtab[at..end];
        for &len in &lengths {
            if len > name.len() {
                break;
            }
            if targets.contains(&name[name.len() - len..]) {
                return true;
            }
        }
        at = end + 1;
    }
    false
}

#[derive(Clone)]
struct ElfSection {
    name: u32,
    kind: u32,
    flags: u64,
    offset: usize,
    size: usize,
    link: u32,
    info: u32,
    align: u64,
    entsize: u64,
}

#[derive(Clone)]
struct ElfSymbol {
    name: u32,
    info: u8,
    other: u8,
    shndx: u16,
    value: u64,
    size: u64,
}

const ELF_SHT_SYMTAB: u32 = 2;
const ELF_SHT_STRTAB: u32 = 3;
const ELF_SHT_RELA: u32 = 4;
const ELF_SHT_NOBITS: u32 = 8;
const ELF_SHT_REL: u32 = 9;
const ELF_SHT_GROUP: u32 = 17;
const ELF_SHT_SYMTAB_SHNDX: u32 = 18;
const ELF_SHT_LLVM_ADDRSIG: u32 = 0x6fff_4c03;
const ELF_SHF_LINK_ORDER: u64 = 0x80;
const ELF_SHF_GROUP: u64 = 0x200;
const ELF_SHN_ABS: u16 = 0xfff1;
const ELF_SECTION_HEADER_BYTES: usize = 64;
const ELF_SYMBOL_BYTES: usize = 24;
const ELF_RELA_BYTES: usize = 24;

fn elf64_sections(obj: &[u8]) -> Option<(Vec<ElfSection>, usize)> {
    if obj.len() < 64 || &obj[0..4] != b"\x7fELF" || obj[4] != 2 || obj[5] != 1 || read_u16_le(obj, 16)? != 1 {
        return None;
    }
    let shoff = usize::try_from(read_u64_le(obj, 40)?).ok()?;
    let shentsize = read_u16_le(obj, 58)? as usize;
    let shnum = read_u16_le(obj, 60)? as usize;
    let shstrndx = read_u16_le(obj, 62)? as usize;
    if shentsize != ELF_SECTION_HEADER_BYTES || shnum == 0 || shstrndx >= shnum {
        return None;
    }
    if shoff.checked_add(ELF_SECTION_HEADER_BYTES.checked_mul(shnum)?)? > obj.len() {
        return None;
    }
    let mut sections = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let h = shoff + i * ELF_SECTION_HEADER_BYTES;
        let section = ElfSection {
            name: read_u32_le(obj, h)?,
            kind: read_u32_le(obj, h + 4)?,
            flags: read_u64_le(obj, h + 8)?,
            offset: usize::try_from(read_u64_le(obj, h + 24)?).ok()?,
            size: usize::try_from(read_u64_le(obj, h + 32)?).ok()?,
            link: read_u32_le(obj, h + 40)?,
            info: read_u32_le(obj, h + 44)?,
            align: read_u64_le(obj, h + 48)?,
            entsize: read_u64_le(obj, h + 56)?,
        };
        if section.kind != ELF_SHT_NOBITS && section.kind != 0 && section.offset.checked_add(section.size)? > obj.len() {
            return None;
        }
        sections.push(section);
    }
    Some((sections, shstrndx))
}

fn elf64_section_bytes<'a>(obj: &'a [u8], section: &ElfSection) -> &'a [u8] {
    if section.kind == ELF_SHT_NOBITS || section.kind == 0 {
        return &[];
    }
    &obj[section.offset..section.offset + section.size]
}

fn elf64_symbols(obj: &[u8], symtab: &ElfSection) -> Option<Vec<ElfSymbol>> {
    if symtab.entsize as usize != ELF_SYMBOL_BYTES || !symtab.size.is_multiple_of(ELF_SYMBOL_BYTES) {
        return None;
    }
    let bytes = elf64_section_bytes(obj, symtab);
    let mut symbols = Vec::with_capacity(bytes.len() / ELF_SYMBOL_BYTES);
    for at in (0..bytes.len()).step_by(ELF_SYMBOL_BYTES) {
        symbols.push(ElfSymbol {
            name: read_u32_le(bytes, at)?,
            info: bytes[at + 4],
            other: bytes[at + 5],
            shndx: read_u16_le(bytes, at + 6)?,
            value: read_u64_le(bytes, at + 8)?,
            size: read_u64_le(bytes, at + 16)?,
        });
    }
    Some(symbols)
}

fn push_elf64_symbol(out: &mut Vec<u8>, symbol: &ElfSymbol) {
    out.extend_from_slice(&symbol.name.to_le_bytes());
    out.push(symbol.info);
    out.push(symbol.other);
    out.extend_from_slice(&symbol.shndx.to_le_bytes());
    out.extend_from_slice(&symbol.value.to_le_bytes());
    out.extend_from_slice(&symbol.size.to_le_bytes());
}

fn push_elf64_section(out: &mut Vec<u8>, section: &ElfSection) {
    out.extend_from_slice(&section.name.to_le_bytes());
    out.extend_from_slice(&section.kind.to_le_bytes());
    out.extend_from_slice(&section.flags.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&(section.offset as u64).to_le_bytes());
    out.extend_from_slice(&(section.size as u64).to_le_bytes());
    out.extend_from_slice(&section.link.to_le_bytes());
    out.extend_from_slice(&section.info.to_le_bytes());
    out.extend_from_slice(&section.align.to_le_bytes());
    out.extend_from_slice(&section.entsize.to_le_bytes());
}

fn push_aligned(out: &mut Vec<u8>, data: &[u8], align_bytes: u64) -> usize {
    let align_bytes = usize::try_from(align_bytes.max(1)).unwrap_or(1);
    while !out.len().is_multiple_of(align_bytes) {
        out.push(0);
    }
    let at = out.len();
    out.extend_from_slice(data);
    at
}

fn push_cstr(table: &mut Vec<u8>, name: &[u8]) -> Option<u32> {
    if name.is_empty() {
        return Some(0);
    }
    let at = u32::try_from(table.len()).ok()?;
    table.extend_from_slice(name);
    table.push(0);
    Some(at)
}

fn read_uleb128(bytes: &[u8], at: &mut usize) -> Option<u64> {
    let mut value = 0u64;
    let mut shift = 0u32;
    loop {
        let byte = *bytes.get(*at)?;
        *at += 1;
        if shift >= 64 {
            return None;
        }
        value |= u64::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return Some(value);
        }
        shift += 7;
    }
}

fn push_uleb128(out: &mut Vec<u8>, mut value: u64) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        if value == 0 {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeltaSectionPlace {
    Drop,
    EhFrame,
    Appended(usize),
}

#[derive(Clone, Copy)]
enum DeltaSymbolPlace {
    Member(usize),
    NewLocal(usize),
    NewGlobal(usize),
}

fn merge_delta_into_member(member: &[u8], delta: &[u8], external: &HashSet<&[u8]>) -> Option<Vec<u8>> {
    if member.get(18..20)? != delta.get(18..20)? {
        return None;
    }
    let (mut xs, x_shstrndx) = elf64_sections(member)?;
    let (ds, d_shstrndx) = elf64_sections(delta)?;
    if xs
        .iter()
        .chain(&ds)
        .any(|s| s.kind == ELF_SHT_REL || s.kind == ELF_SHT_SYMTAB_SHNDX)
    {
        return None;
    }
    if ds
        .iter()
        .any(|s| s.kind == ELF_SHT_GROUP || s.flags & (ELF_SHF_LINK_ORDER | ELF_SHF_GROUP) != 0)
    {
        return None;
    }
    let single_symtab = |sections: &[ElfSection]| -> Option<usize> {
        let mut found = None;
        for (i, s) in sections.iter().enumerate() {
            if s.kind == ELF_SHT_SYMTAB {
                if found.is_some() {
                    return None;
                }
                found = Some(i);
            }
        }
        found
    };
    let x_symtab_idx = single_symtab(&xs)?;
    let d_symtab_idx = single_symtab(&ds)?;
    let x_strtab_idx = xs[x_symtab_idx].link as usize;
    let d_strtab_idx = ds[d_symtab_idx].link as usize;
    if xs.get(x_strtab_idx)?.kind != ELF_SHT_STRTAB || ds.get(d_strtab_idx)?.kind != ELF_SHT_STRTAB {
        return None;
    }
    let x_strtab = elf64_section_bytes(member, &xs[x_strtab_idx]);
    let x_shstr = elf64_section_bytes(member, &xs[x_shstrndx]);
    let d_strtab = elf64_section_bytes(delta, &ds[d_strtab_idx]);
    let d_shstr = elf64_section_bytes(delta, &ds[d_shstrndx]);
    let x_syms = elf64_symbols(member, &xs[x_symtab_idx])?;
    let d_syms = elf64_symbols(delta, &ds[d_symtab_idx])?;
    let x_sh_info = xs[x_symtab_idx].info as usize;
    let d_sh_info = ds[d_symtab_idx].info as usize;
    if x_sh_info == 0 || x_sh_info > x_syms.len() || d_sh_info == 0 || d_sh_info > d_syms.len() {
        return None;
    }
    let x_eh = xs
        .iter()
        .position(|s| s.kind != ELF_SHT_NOBITS && cstr_at(x_shstr, s.name as usize) == Some(b".eh_frame".as_slice()));
    let mut place = vec![DeltaSectionPlace::Drop; ds.len()];
    let mut appended: Vec<usize> = Vec::new();
    for (j, s) in ds.iter().enumerate().skip(1) {
        if j == d_symtab_idx || j == d_strtab_idx || j == d_shstrndx || s.kind == ELF_SHT_RELA || s.kind == ELF_SHT_LLVM_ADDRSIG {
            continue;
        }
        let name = cstr_at(d_shstr, s.name as usize)?;
        if name.starts_with(b".debug") || name.starts_with(b".note") || name == b".comment" || name == b".llvm_addrsig" {
            continue;
        }
        if name == b".eh_frame" && x_eh.is_some() {
            place[j] = DeltaSectionPlace::EhFrame;
            continue;
        }
        place[j] = DeltaSectionPlace::Appended(xs.len() + appended.len());
        appended.push(j);
    }
    let mut delta_relas: Vec<(usize, DeltaSectionPlace)> = Vec::new();
    for (j, s) in ds.iter().enumerate() {
        if s.kind != ELF_SHT_RELA {
            continue;
        }
        if s.link as usize != d_symtab_idx || s.entsize as usize != ELF_RELA_BYTES || !s.size.is_multiple_of(ELF_RELA_BYTES) {
            return None;
        }
        let target = *place.get(s.info as usize)?;
        if target != DeltaSectionPlace::Drop {
            delta_relas.push((j, target));
        }
    }
    let appended_relas = delta_relas
        .iter()
        .filter(|(_, t)| matches!(t, DeltaSectionPlace::Appended(_)))
        .count();
    if xs.len() + appended.len() + appended_relas >= 0xff00 {
        return None;
    }
    let eh_base = match x_eh {
        Some(i) if place.contains(&DeltaSectionPlace::EhFrame) => {
            if !xs[i].size.is_multiple_of(4) {
                return None;
            }
            xs[i].size as u64
        }
        _ => 0,
    };
    let mut x_local_defs: HashMap<&[u8], Vec<usize>> = HashMap::new();
    for (i, sym) in x_syms.iter().enumerate().take(x_sh_info).skip(1) {
        let kind = sym.info & 0x0f;
        if kind == 3 || kind == 4 || sym.shndx == 0 || sym.shndx >= 0xff00 {
            continue;
        }
        let name = cstr_at(x_strtab, sym.name as usize)?;
        if !name.is_empty() {
            x_local_defs.entry(name).or_default().push(i);
        }
    }
    let mut x_globals: HashMap<&[u8], usize> = HashMap::new();
    for (i, sym) in x_syms.iter().enumerate().skip(x_sh_info) {
        let name = cstr_at(x_strtab, sym.name as usize)?;
        if !name.is_empty() {
            x_globals.entry(name).or_insert(i);
        }
    }
    let remap_shndx = |shndx: u16| -> Option<(u16, u64)> {
        if shndx == ELF_SHN_ABS {
            return Some((shndx, 0));
        }
        match *place.get(shndx as usize)? {
            DeltaSectionPlace::Appended(n) => Some((u16::try_from(n).ok()?, 0)),
            DeltaSectionPlace::EhFrame => Some((u16::try_from(x_eh?).ok()?, eh_base)),
            DeltaSectionPlace::Drop => None,
        }
    };
    let mut new_locals: Vec<(ElfSymbol, &[u8])> = Vec::new();
    let mut new_globals: Vec<(ElfSymbol, &[u8])> = Vec::new();
    let mut redirects: Vec<(usize, ElfSymbol)> = Vec::new();
    let mut force_undef: Vec<usize> = Vec::new();
    let mut d_map: Vec<Option<DeltaSymbolPlace>> = vec![None; d_syms.len()];
    d_map[0] = Some(DeltaSymbolPlace::Member(0));
    for (i, sym) in d_syms.iter().enumerate().skip(1) {
        let name = cstr_at(d_strtab, sym.name as usize)?;
        let kind = sym.info & 0x0f;
        if i < d_sh_info {
            if kind == 4 || sym.shndx == 0 {
                continue;
            }
            let Some((shndx, add)) = remap_shndx(sym.shndx) else {
                continue;
            };
            if kind == 3 && add != 0 {
                continue;
            }
            let mut local = sym.clone();
            local.shndx = shndx;
            local.value = sym.value.checked_add(add)?;
            d_map[i] = Some(DeltaSymbolPlace::NewLocal(new_locals.len()));
            new_locals.push((local, name));
            continue;
        }
        if sym.shndx == 0 {
            d_map[i] = Some(if let Some(&xi) = x_globals.get(name) {
                DeltaSymbolPlace::Member(xi)
            } else if let Some(locals) = x_local_defs.get(name) {
                DeltaSymbolPlace::Member(locals[0])
            } else {
                new_globals.push((sym.clone(), name));
                DeltaSymbolPlace::NewGlobal(new_globals.len() - 1)
            });
            continue;
        }
        let (shndx, add) = remap_shndx(sym.shndx)?;
        let mut defined = sym.clone();
        defined.shndx = shndx;
        defined.value = sym.value.checked_add(add)?;
        if let Some(locals) = x_local_defs.get(name) {
            for &xi in locals {
                let mut redirected = x_syms[xi].clone();
                redirected.info = kind;
                redirected.shndx = defined.shndx;
                redirected.value = defined.value;
                redirected.size = defined.size;
                redirects.push((xi, redirected));
            }
            d_map[i] = Some(DeltaSymbolPlace::Member(locals[0]));
        } else if external.contains(name) {
            d_map[i] = Some(if let Some(&xi) = x_globals.get(name) {
                if x_syms[xi].shndx != 0 {
                    force_undef.push(xi);
                }
                DeltaSymbolPlace::Member(xi)
            } else {
                let mut undef = sym.clone();
                undef.shndx = 0;
                undef.value = 0;
                undef.size = 0;
                new_globals.push((undef, name));
                DeltaSymbolPlace::NewGlobal(new_globals.len() - 1)
            });
        } else if x_globals.contains_key(name) {
            return None;
        } else {
            defined.info = kind;
            defined.other = 0;
            d_map[i] = Some(DeltaSymbolPlace::NewLocal(new_locals.len()));
            new_locals.push((defined, name));
        }
    }
    if redirects.is_empty() {
        return None;
    }
    let replaced_sections: HashSet<u16> = redirects.iter().map(|(xi, _)| x_syms[*xi].shndx).collect();
    let replaced_section_syms: HashSet<u64> = x_syms
        .iter()
        .enumerate()
        .take(x_sh_info)
        .filter(|(_, s)| s.info & 0x0f == 3 && replaced_sections.contains(&s.shndx))
        .map(|(i, _)| i as u64)
        .collect();
    let new_local_count = new_locals.len();
    let final_index = |place: DeltaSymbolPlace| -> u64 {
        match place {
            DeltaSymbolPlace::Member(xi) if xi < x_sh_info => xi as u64,
            DeltaSymbolPlace::Member(xi) => (xi + new_local_count) as u64,
            DeltaSymbolPlace::NewLocal(n) => (x_sh_info + n) as u64,
            DeltaSymbolPlace::NewGlobal(n) => (x_syms.len() + new_local_count + n) as u64,
        }
    };
    let mut out = member.to_vec();
    for (i, s) in xs.iter().enumerate() {
        if s.kind != ELF_SHT_RELA {
            continue;
        }
        if s.link as usize != x_symtab_idx || s.entsize as usize != ELF_RELA_BYTES || !s.size.is_multiple_of(ELF_RELA_BYTES) {
            return None;
        }
        let target_name = cstr_at(x_shstr, xs.get(s.info as usize)?.name as usize)?;
        let checks_section_refs =
            !replaced_sections.contains(&(s.info as u16)) && !target_name.starts_with(b".debug") && target_name != b".eh_frame" && i != 0;
        for at in (s.offset..s.offset + s.size).step_by(ELF_RELA_BYTES) {
            let r_info = read_u64_le(member, at + 8)?;
            let sym = r_info >> 32;
            if checks_section_refs && replaced_section_syms.contains(&sym) {
                return None;
            }
            if new_local_count > 0 && sym as usize >= x_sh_info {
                let moved = ((sym + new_local_count as u64) << 32) | (r_info & 0xffff_ffff);
                out[at + 8..at + 16].copy_from_slice(&moved.to_le_bytes());
            }
        }
    }
    for s in xs.iter_mut() {
        if s.kind == ELF_SHT_GROUP && s.info as usize >= x_sh_info {
            s.info = u32::try_from(s.info as usize + new_local_count).ok()?;
        }
    }
    let shared_names = x_shstrndx == x_strtab_idx;
    let mut new_strtab = x_strtab.to_vec();
    let mut new_shstr = if shared_names { Vec::new() } else { x_shstr.to_vec() };
    let mut symtab = Vec::with_capacity((x_syms.len() + new_locals.len() + new_globals.len()) * ELF_SYMBOL_BYTES);
    let mut x_out = x_syms.clone();
    for (xi, redirected) in &redirects {
        x_out[*xi] = redirected.clone();
    }
    for &xi in &force_undef {
        x_out[xi].shndx = 0;
        x_out[xi].value = 0;
        x_out[xi].size = 0;
    }
    for sym in &x_out[..x_sh_info] {
        push_elf64_symbol(&mut symtab, sym);
    }
    for (sym, name) in &new_locals {
        let mut sym = sym.clone();
        sym.name = push_cstr(&mut new_strtab, name)?;
        push_elf64_symbol(&mut symtab, &sym);
    }
    for sym in &x_out[x_sh_info..] {
        push_elf64_symbol(&mut symtab, sym);
    }
    for (sym, name) in &new_globals {
        let mut sym = sym.clone();
        sym.name = push_cstr(&mut new_strtab, name)?;
        push_elf64_symbol(&mut symtab, &sym);
    }
    let map_rela = |rela: &[u8], offset_add: u64, out_rela: &mut Vec<u8>| -> Option<()> {
        for at in (0..rela.len()).step_by(ELF_RELA_BYTES) {
            let r_offset = read_u64_le(rela, at)?.checked_add(offset_add)?;
            let r_info = read_u64_le(rela, at + 8)?;
            let sym = (r_info >> 32) as usize;
            let mapped = final_index((*d_map.get(sym)?)?);
            out_rela.extend_from_slice(&r_offset.to_le_bytes());
            out_rela.extend_from_slice(&((mapped << 32) | (r_info & 0xffff_ffff)).to_le_bytes());
            out_rela.extend_from_slice(&rela[at + 16..at + 24]);
        }
        Some(())
    };
    let mut new_sections: Vec<ElfSection> = Vec::new();
    let mut appended_names: Vec<(usize, &[u8])> = Vec::new();
    for &j in &appended {
        let mut s = ds[j].clone();
        let data = elf64_section_bytes(delta, &ds[j]);
        s.offset = if s.kind == ELF_SHT_NOBITS {
            out.len()
        } else {
            push_aligned(&mut out, data, s.align)
        };
        s.link = 0;
        appended_names.push((xs.len() + new_sections.len(), cstr_at(d_shstr, ds[j].name as usize)?));
        new_sections.push(s);
    }
    for &(j, target) in &delta_relas {
        let rela = elf64_section_bytes(delta, &ds[j]);
        match target {
            DeltaSectionPlace::Appended(n) => {
                let mut mapped = Vec::with_capacity(rela.len());
                map_rela(rela, 0, &mut mapped)?;
                let mut s = ds[j].clone();
                s.offset = push_aligned(&mut out, &mapped, 8);
                s.size = mapped.len();
                s.link = u32::try_from(x_symtab_idx).ok()?;
                s.info = u32::try_from(n).ok()?;
                appended_names.push((xs.len() + new_sections.len(), cstr_at(d_shstr, ds[j].name as usize)?));
                new_sections.push(s);
            }
            DeltaSectionPlace::EhFrame => {
                let x_eh_idx = x_eh?;
                let x_rela_idx = xs.iter().position(|s| s.kind == ELF_SHT_RELA && s.info as usize == x_eh_idx)?;
                let x_rela = &xs[x_rela_idx];
                let mut merged = out[x_rela.offset..x_rela.offset + x_rela.size].to_vec();
                map_rela(rela, eh_base, &mut merged)?;
                let at = push_aligned(&mut out, &merged, 8);
                xs[x_rela_idx].offset = at;
                xs[x_rela_idx].size = merged.len();
            }
            DeltaSectionPlace::Drop => {}
        }
    }
    if let Some(x_eh_idx) = x_eh
        && let Some(d_eh) = place.iter().position(|p| *p == DeltaSectionPlace::EhFrame)
    {
        let mut merged = elf64_section_bytes(member, &xs[x_eh_idx]).to_vec();
        merged.extend_from_slice(elf64_section_bytes(delta, &ds[d_eh]));
        let at = push_aligned(&mut out, &merged, xs[x_eh_idx].align.max(8));
        xs[x_eh_idx].offset = at;
        xs[x_eh_idx].size = merged.len();
    }
    if new_local_count > 0 {
        for section in xs.iter_mut() {
            if section.kind != ELF_SHT_LLVM_ADDRSIG {
                continue;
            }
            let old = elf64_section_bytes(member, section);
            let mut rewritten = Vec::with_capacity(old.len() + 8);
            let mut at = 0usize;
            while at < old.len() {
                let sym = read_uleb128(old, &mut at)?;
                push_uleb128(
                    &mut rewritten,
                    if sym as usize >= x_sh_info {
                        sym + new_local_count as u64
                    } else {
                        sym
                    },
                );
            }
            section.offset = push_aligned(&mut out, &rewritten, 1);
            section.size = rewritten.len();
        }
    }
    for (index, name) in appended_names {
        let table = if shared_names { &mut new_strtab } else { &mut new_shstr };
        let off = push_cstr(table, name)?;
        new_sections[index - xs.len()].name = off;
    }
    let symtab_at = push_aligned(&mut out, &symtab, 8);
    xs[x_symtab_idx].offset = symtab_at;
    xs[x_symtab_idx].size = symtab.len();
    xs[x_symtab_idx].info = u32::try_from(x_sh_info + new_local_count).ok()?;
    let strtab_at = push_aligned(&mut out, &new_strtab, 1);
    xs[x_strtab_idx].offset = strtab_at;
    xs[x_strtab_idx].size = new_strtab.len();
    if !shared_names {
        let shstr_at = push_aligned(&mut out, &new_shstr, 1);
        xs[x_shstrndx].offset = shstr_at;
        xs[x_shstrndx].size = new_shstr.len();
    }
    let mut headers = Vec::with_capacity((xs.len() + new_sections.len()) * ELF_SECTION_HEADER_BYTES);
    for s in xs.iter().chain(&new_sections) {
        push_elf64_section(&mut headers, s);
    }
    let shnum = u16::try_from(xs.len() + new_sections.len()).ok()?;
    let shoff = push_aligned(&mut out, &headers, 8);
    out[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    out[60..62].copy_from_slice(&shnum.to_le_bytes());
    Some(out)
}

fn patch_archive_targets(
    delta_obj: &[u8],
    targets: &[(PathBuf, Vec<PathBuf>)],
    crate_name_hint: Option<&str>,
) -> Result<(usize, usize, Vec<PathBuf>), String> {
    patch_archive_targets_cgu(delta_obj, targets, crate_name_hint, None)
}

fn patch_archive_targets_cgu(
    delta_obj: &[u8],
    targets: &[(PathBuf, Vec<PathBuf>)],
    crate_name_hint: Option<&str>,
    old_cgu_globals: Option<&HashSet<Vec<u8>>>,
) -> Result<(usize, usize, Vec<PathBuf>), String> {
    assert!(!targets.is_empty());
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let pid = std::process::id();
    enum PreparedArchive {
        InPlace(usize, usize, Vec<PathBuf>),
        Temp(PathBuf, usize, usize),
    }
    let patch_one = |(idx, (path, uplifts)): (usize, &(PathBuf, Vec<PathBuf>))| -> Result<PreparedArchive, String> {
        let parent = path.parent().unwrap_or_else(|| Path::new("."));
        let clone_tmp = parent.join(format!(".nanorust-arch-clone-{pid}-{unique}-{idx}.tmp"));
        if let Some(res) = try_patch_archive_inplace(delta_obj, path, uplifts, old_cgu_globals, Some(&clone_tmp), crate_name_hint) {
            return match res? {
                InPlaceArchiveOutcome::InPlace(syms, bytes, paths) => Ok(PreparedArchive::InPlace(syms, bytes, paths)),
                InPlaceArchiveOutcome::ClonedTemp(tmp, syms, bytes) => Ok(PreparedArchive::Temp(tmp, syms, bytes)),
            };
        }
        let (tmp, syms, bytes) = patch_archive_to_temp(delta_obj, path, crate_name_hint)?;
        Ok(PreparedArchive::Temp(tmp, syms, bytes))
    };
    let workers = crate::noop::max_workers().min(targets.len());
    let prepared: Vec<Result<PreparedArchive, String>> = if workers <= 1 || targets.len() <= 1 {
        targets.iter().enumerate().map(patch_one).collect()
    } else {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let mut ordered: Vec<Option<Result<PreparedArchive, String>>> = (0..targets.len()).map(|_| None).collect();
        std::thread::scope(|scope| {
            let next_ref = &next;
            let patch_ref = &patch_one;
            let handles: Vec<_> = (0..workers)
                .map(|_| {
                    scope.spawn(move || {
                        let mut local = Vec::new();
                        loop {
                            let pos = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(item) = targets.get(pos) else {
                                return local;
                            };
                            local.push((pos, patch_ref((pos, item))));
                        }
                    })
                })
                .collect();
            for h in handles {
                if let Ok(part) = h.join() {
                    for (pos, res) in part {
                        ordered[pos] = Some(res);
                    }
                }
            }
        });
        ordered
            .into_iter()
            .map(|slot| slot.unwrap_or_else(|| Err("archive patch thread panicked".to_string())))
            .collect()
    };
    let mut ready: Vec<PreparedArchive> = Vec::with_capacity(targets.len());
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
        for item in ready {
            if let PreparedArchive::Temp(tmp, _, _) = item {
                let _ = fs::remove_file(&tmp);
            }
        }
        return Err(err);
    }
    let mut total_syms = 0usize;
    let mut total_bytes = 0usize;
    let mut patched_paths: Vec<PathBuf> = Vec::with_capacity(targets.len() * 2);
    for ((path, uplifts), item) in targets.iter().zip(ready) {
        match item {
            PreparedArchive::InPlace(syms, bytes, paths) => {
                total_syms += syms;
                total_bytes += bytes;
                patched_paths.extend(paths);
            }
            PreparedArchive::Temp(tmp, syms, bytes) => {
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
        }
    }
    Ok((total_syms, total_bytes, patched_paths))
}

mod elf_patch {
    use nanorust_front::patch::{PatchReport, find_state_for_binary};
    use nanorust_index::DenseBitSet;
    use std::collections::{HashMap, HashSet};
    use std::fs::{File, OpenOptions};
    use std::hash::Hasher;

    use std::os::unix::fs::{FileExt, MetadataExt};
    use std::path::Path;

    const HASH_MULTIPLIER: u64 = 0x51_7c_c1_b7_27_22_0a_95;
    const CHECK_SEED: &[u8] = b"nanorust-link symbol check";

    const MAGIC_V7: &[u8; 8] = b"NRLINK07";
    const MAGIC_V8: &[u8; 8] = b"NRLINK08";
    const HEADER_WORDS_V7: usize = 40;
    const HEADER_WORDS_V8: usize = 42;
    const COUNTS_FIRST: usize = 28;
    const COUNT_FIELDS: usize = 10;
    const INPUT_BYTES: usize = 40;
    const OBJECT_BYTES: usize = 80;
    const PLACED_BYTES: usize = 24;
    const DYNAMIC_BYTES: usize = 20;
    const GROUP_BYTES: usize = 8;
    const SYMBOL_RECORD_BYTES: usize = 56;
    const FUNCTION_BYTES: usize = 48;
    const ADDRESS_RECORD_BYTES: usize = 24;
    const DIGEST_BYTES: usize = 20;
    const IDENTITY_BYTES: usize = 24;
    const BUCKET_SHIFT: u32 = 12;
    const BUCKET_COUNT: usize = 1usize << BUCKET_SHIFT;
    const BUCKET_THRESHOLD: usize = 256;

    const NONE: u32 = u32::MAX;
    const SYMBOL_DEFINED: u8 = 0;
    const SYMBOL_SHARED: u8 = 1;
    const SYMBOL_ABSOLUTE: u8 = 2;
    const SYMBOL_UNDEFINED: u8 = 3;
    const SYMBOL_UNPLACED: u8 = 4;
    const FLAG_SHARED: u64 = 1;

    const GOT_ENTRY_BYTES: u64 = 8;
    const PLT_STUB_BYTES: u64 = 16;
    const TRAMPOLINE_BYTES: u64 = 5;
    const OPCODE_JUMP: u8 = 0xe9;

    const SHF_WRITE: u64 = 0x1;
    const SHF_ALLOC: u64 = 0x2;
    const SHF_EXECINSTR: u64 = 0x4;
    const SHT_SYMTAB: u32 = 2;
    const SHT_RELA: u32 = 4;
    const SHT_NOBITS: u32 = 8;
    const SHN_UNDEF: u16 = 0;
    const SHN_ABS: u16 = 0xfff1;
    const STB_LOCAL: u8 = 0;
    const STB_WEAK: u8 = 2;
    const STT_FUNC: u8 = 2;
    const STT_SECTION: u8 = 3;

    const R_X86_64_NONE: u32 = 0;
    const R_X86_64_64: u32 = 1;
    const R_X86_64_PC32: u32 = 2;
    const R_X86_64_GOT32: u32 = 3;
    const R_X86_64_PLT32: u32 = 4;
    const R_X86_64_GLOB_DAT: u32 = 6;
    const R_X86_64_RELATIVE: u32 = 8;
    const R_X86_64_GOTPCREL: u32 = 9;
    const R_X86_64_32: u32 = 10;
    const R_X86_64_32S: u32 = 11;
    const R_X86_64_DTPMOD64: u32 = 16;
    const R_X86_64_DTPOFF64: u32 = 17;
    const R_X86_64_TPOFF64: u32 = 18;
    const R_X86_64_TLSGD: u32 = 19;
    const R_X86_64_TLSLD: u32 = 20;
    const R_X86_64_DTPOFF32: u32 = 21;
    const R_X86_64_GOTTPOFF: u32 = 22;
    const R_X86_64_TPOFF32: u32 = 23;
    const R_X86_64_PC64: u32 = 24;
    const R_X86_64_GOTOFF64: u32 = 25;
    const R_X86_64_GOTPC32: u32 = 26;
    const R_X86_64_GOTPC64: u32 = 29;
    const R_X86_64_GOTPCRELX: u32 = 41;
    const R_X86_64_REX_GOTPCRELX: u32 = 42;

    fn u16_at(bytes: &[u8], at: usize) -> u16 {
        u16::from_le_bytes([bytes[at], bytes[at + 1]])
    }

    fn u32_at(bytes: &[u8], at: usize) -> u32 {
        u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
    }

    fn u64_at(bytes: &[u8], at: usize) -> u64 {
        u64::from_le_bytes([
            bytes[at],
            bytes[at + 1],
            bytes[at + 2],
            bytes[at + 3],
            bytes[at + 4],
            bytes[at + 5],
            bytes[at + 6],
            bytes[at + 7],
        ])
    }

    fn i64_at(bytes: &[u8], at: usize) -> i64 {
        u64_at(bytes, at) as i64
    }

    fn put_u32(bytes: &mut [u8], at: usize, value: u32) {
        bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }

    fn put_u64(bytes: &mut [u8], at: usize, value: u64) {
        bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
    }

    fn align_up(value: u64, align: u64) -> u64 {
        let a = align.max(1);
        value.wrapping_add(a - 1) & !(a - 1)
    }

    fn fits_i32(value: i64) -> bool {
        value >= i32::MIN as i64 && value <= i32::MAX as i64
    }

    fn write_i32(bytes: &mut [u8], at: usize, value: i64) -> Result<(), String> {
        if !fits_i32(value) {
            return Err(format!("relocation displacement {value:#x} out of i32 range"));
        }
        put_u32(bytes, at, value as i32 as u32);
        Ok(())
    }

    fn cstr(table: &[u8], offset: usize) -> &[u8] {
        if offset >= table.len() {
            return b"";
        }
        let rest = &table[offset..];
        let end = rest.iter().position(|&b| b == 0).unwrap_or(rest.len());
        &rest[..end]
    }

    fn split_version(name: &[u8]) -> (&[u8], &[u8]) {
        match name.iter().position(|&b| b == b'@') {
            Some(at) => {
                let version = &name[at + 1..];
                (&name[..at], version.strip_prefix(b"@").unwrap_or(version))
            }
            None => (name, b""),
        }
    }

    #[derive(Default)]
    struct FastHasher(u64);

    impl Hasher for FastHasher {
        fn finish(&self) -> u64 {
            self.0
        }

        fn write(&mut self, bytes: &[u8]) {
            let mut hash = self.0;
            let tail = if bytes.len() >= 32 {
                let (blocks, rest) = bytes.as_chunks::<32>();
                let mut h0 = hash;
                let mut h1 = hash ^ 0x9e37_79b9_7f4a_7c15;
                let mut h2 = hash ^ 0xc2b2_ae3d_27d4_eb4f;
                let mut h3 = hash ^ 0x1656_67b1_9e37_79f9;
                for block in blocks {
                    let w0 = u64::from_le_bytes([block[0], block[1], block[2], block[3], block[4], block[5], block[6], block[7]]);
                    let w1 = u64::from_le_bytes([block[8], block[9], block[10], block[11], block[12], block[13], block[14], block[15]]);
                    let w2 = u64::from_le_bytes([
                        block[16], block[17], block[18], block[19], block[20], block[21], block[22], block[23],
                    ]);
                    let w3 = u64::from_le_bytes([
                        block[24], block[25], block[26], block[27], block[28], block[29], block[30], block[31],
                    ]);
                    h0 = (h0.rotate_left(5) ^ w0).wrapping_mul(HASH_MULTIPLIER);
                    h1 = (h1.rotate_left(5) ^ w1).wrapping_mul(HASH_MULTIPLIER);
                    h2 = (h2.rotate_left(5) ^ w2).wrapping_mul(HASH_MULTIPLIER);
                    h3 = (h3.rotate_left(5) ^ w3).wrapping_mul(HASH_MULTIPLIER);
                }
                hash = (h0.rotate_left(7) ^ h1.rotate_left(13) ^ h2.rotate_left(19) ^ h3.rotate_left(29)).wrapping_mul(HASH_MULTIPLIER);
                rest
            } else {
                bytes
            };
            let (chunks, rest) = tail.as_chunks::<8>();
            for chunk in chunks {
                hash = (hash.rotate_left(5) ^ u64::from_le_bytes(*chunk)).wrapping_mul(HASH_MULTIPLIER);
            }
            if !rest.is_empty() {
                let mut word = [0u8; 8];
                word[..rest.len()].copy_from_slice(rest);
                hash = (hash.rotate_left(5) ^ u64::from_le_bytes(word)).wrapping_mul(HASH_MULTIPLIER);
            }
            self.0 = hash;
        }

        fn write_u64(&mut self, value: u64) {
            self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(HASH_MULTIPLIER);
        }
    }

    fn hash_bytes(parts: &[&[u8]]) -> u64 {
        let mut hasher = FastHasher::default();
        for part in parts {
            hasher.write_u64(part.len() as u64);
            hasher.write(part);
        }
        hasher.finish()
    }

    fn symbol_key(name: &[u8], version: &[u8]) -> u64 {
        hash_bytes(&[name, version])
    }

    fn symbol_check(name: &[u8], version: &[u8]) -> u64 {
        hash_bytes(&[CHECK_SEED, version, name, CHECK_SEED])
    }

    fn v0_parse_base62(s: &[u8], mut i: usize) -> Option<usize> {
        if i >= s.len() {
            return None;
        }
        if s[i] == b'_' {
            return Some(i + 1);
        }
        let start = i;
        while i < s.len() && s[i].is_ascii_alphanumeric() {
            i += 1;
        }
        if i == start || i >= s.len() || s[i] != b'_' {
            return None;
        }
        Some(i + 1)
    }

    fn v0_parse_ident(s: &[u8], mut i: usize) -> Option<usize> {
        if i < s.len() && s[i] == b'u' {
            i += 1;
        }
        if i >= s.len() || !s[i].is_ascii_digit() {
            return None;
        }
        let len = if s[i] == b'0' {
            i += 1;
            0usize
        } else {
            let mut n = 0usize;
            while i < s.len() && s[i].is_ascii_digit() {
                n = n.checked_mul(10)?.checked_add((s[i] - b'0') as usize)?;
                i += 1;
            }
            n
        };
        if len > 0 && i < s.len() && s[i] == b'_' {
            i += 1;
        }
        let end = i.checked_add(len)?;
        if end > s.len() {
            return None;
        }
        Some(end)
    }

    fn v0_parse_disamb(s: &[u8], i: usize) -> Option<usize> {
        if i < s.len() && s[i] == b's' {
            v0_parse_base62(s, i + 1)
        } else {
            Some(i)
        }
    }

    fn v0_parse_path(s: &[u8], i: usize, depth: usize) -> Option<usize> {
        if depth > 256 || i >= s.len() {
            return None;
        }
        match s[i] {
            b'C' => {
                let i = v0_parse_disamb(s, i + 1)?;
                v0_parse_ident(s, i)
            }
            b'M' => {
                let i = v0_parse_disamb(s, i + 1)?;
                let i = v0_parse_path(s, i, depth + 1)?;
                v0_parse_ty(s, i, depth + 1)
            }
            b'X' => {
                let i = v0_parse_disamb(s, i + 1)?;
                let i = v0_parse_path(s, i, depth + 1)?;
                let i = v0_parse_ty(s, i, depth + 1)?;
                v0_parse_path(s, i, depth + 1)
            }
            b'Y' => {
                let i = v0_parse_ty(s, i + 1, depth + 1)?;
                v0_parse_path(s, i, depth + 1)
            }
            b'N' => {
                if i + 1 >= s.len() || !s[i + 1].is_ascii_alphabetic() {
                    return None;
                }
                let i = v0_parse_path(s, i + 2, depth + 1)?;
                let i = v0_parse_disamb(s, i)?;
                v0_parse_ident(s, i)
            }
            b'I' => {
                let mut i = v0_parse_path(s, i + 1, depth + 1)?;
                while i < s.len() && s[i] != b'E' {
                    i = v0_parse_generic_arg(s, i, depth + 1)?;
                }
                if i < s.len() && s[i] == b'E' { Some(i + 1) } else { None }
            }
            b'B' => v0_parse_base62(s, i + 1),
            _ => None,
        }
    }

    fn v0_parse_generic_arg(s: &[u8], i: usize, depth: usize) -> Option<usize> {
        if i >= s.len() {
            return None;
        }
        match s[i] {
            b'L' => v0_parse_base62(s, i + 1),
            b'K' => v0_parse_const(s, i + 1, depth + 1),
            _ => v0_parse_ty(s, i, depth + 1),
        }
    }

    fn v0_parse_ty(s: &[u8], i: usize, depth: usize) -> Option<usize> {
        if depth > 256 || i >= s.len() {
            return None;
        }
        match s[i] {
            b'a' | b'b' | b'c' | b'd' | b'e' | b'f' | b'h' | b'i' | b'j' | b'l' | b'm' | b'n' | b'o' | b'p' | b's' | b't' | b'u' | b'v'
            | b'x' | b'y' | b'z' => Some(i + 1),
            b'A' => {
                let i = v0_parse_ty(s, i + 1, depth + 1)?;
                v0_parse_const(s, i, depth + 1)
            }
            b'S' | b'P' | b'O' => v0_parse_ty(s, i + 1, depth + 1),
            b'T' => {
                let mut i = i + 1;
                while i < s.len() && s[i] != b'E' {
                    i = v0_parse_ty(s, i, depth + 1)?;
                }
                if i < s.len() && s[i] == b'E' { Some(i + 1) } else { None }
            }
            b'R' | b'Q' => {
                let mut i = i + 1;
                if i < s.len() && s[i] == b'L' {
                    i = v0_parse_base62(s, i + 1)?;
                }
                v0_parse_ty(s, i, depth + 1)
            }
            b'F' => {
                let mut i = i + 1;
                if i < s.len() && s[i] == b'G' {
                    i = v0_parse_base62(s, i + 1)?;
                }
                if i < s.len() && s[i] == b'U' {
                    i += 1;
                }
                if i < s.len() && s[i] == b'K' {
                    i += 1;
                    if i < s.len() && s[i] == b'C' {
                        i += 1;
                    } else {
                        i = v0_parse_ident(s, i)?;
                    }
                }
                while i < s.len() && s[i] != b'E' {
                    i = v0_parse_ty(s, i, depth + 1)?;
                }
                if i < s.len() && s[i] == b'E' {
                    v0_parse_ty(s, i + 1, depth + 1)
                } else {
                    None
                }
            }
            b'D' => {
                let mut i = i + 1;
                if i < s.len() && s[i] == b'G' {
                    i = v0_parse_base62(s, i + 1)?;
                }
                while i < s.len() && s[i] != b'E' {
                    i = v0_parse_path(s, i, depth + 1)?;
                    while i < s.len() && s[i] == b'p' {
                        i = v0_parse_ident(s, i + 1)?;
                        i = v0_parse_ty(s, i, depth + 1)?;
                    }
                }
                if i >= s.len() || s[i] != b'E' {
                    return None;
                }
                i += 1;
                if i < s.len() && s[i] == b'L' {
                    v0_parse_base62(s, i + 1)
                } else {
                    None
                }
            }
            b'W' => {
                let i = v0_parse_ty(s, i + 1, depth + 1)?;
                let i = v0_parse_const(s, i, depth + 1)?;
                v0_parse_const(s, i, depth + 1)
            }
            _ => v0_parse_path(s, i, depth + 1),
        }
    }

    fn v0_parse_const(s: &[u8], i: usize, depth: usize) -> Option<usize> {
        if depth > 256 || i >= s.len() {
            return None;
        }
        match s[i] {
            b'p' => Some(i + 1),
            b'B' => v0_parse_base62(s, i + 1),
            b'A' | b'T' => {
                let mut i = i + 1;
                while i < s.len() && s[i] != b'E' {
                    i = v0_parse_const(s, i, depth + 1)?;
                }
                if i < s.len() && s[i] == b'E' { Some(i + 1) } else { None }
            }
            b'V' => {
                let i = v0_parse_path(s, i + 1, depth + 1)?;
                if i >= s.len() {
                    return None;
                }
                match s[i] {
                    b'U' => Some(i + 1),
                    b'T' => {
                        let mut i = i + 1;
                        while i < s.len() && s[i] != b'E' {
                            i = v0_parse_const(s, i, depth + 1)?;
                        }
                        if i < s.len() && s[i] == b'E' { Some(i + 1) } else { None }
                    }
                    b'S' => {
                        let mut i = i + 1;
                        while i < s.len() && s[i] != b'E' {
                            i = v0_parse_disamb(s, i)?;
                            i = v0_parse_ident(s, i)?;
                            i = v0_parse_const(s, i, depth + 1)?;
                        }
                        if i < s.len() && s[i] == b'E' { Some(i + 1) } else { None }
                    }
                    _ => None,
                }
            }
            b'R' | b'Q' => v0_parse_const(s, i + 1, depth + 1),
            b'a' | b'b' | b'c' | b'h' | b'i' | b'j' | b'l' | b'm' | b'n' | b'o' | b's' | b't' | b'x' | b'y' | b'e' => {
                let mut i = i + 1;
                if i < s.len() && s[i] == b'n' {
                    i += 1;
                }
                let start = i;
                while i < s.len() && (s[i].is_ascii_digit() || matches!(s[i], b'a'..=b'f')) {
                    i += 1;
                }
                if i > start && i < s.len() && s[i] == b'_' {
                    Some(i + 1)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn v0_instantiating_suffix(rem: &[u8]) -> Option<&[u8]> {
        if rem.is_empty() || rem[0] == b'.' || rem[0] == b'$' {
            return Some(rem);
        }
        if rem[0] != b'C' && rem[0] != b'B' {
            return None;
        }
        let end = v0_parse_path(rem, 0, 0)?;
        let tail = &rem[end..];
        if tail.is_empty() || tail[0] == b'.' || tail[0] == b'$' {
            Some(tail)
        } else {
            None
        }
    }

    fn v0_base_and_suffix(sym: &[u8]) -> Option<(&[u8], &[u8])> {
        if !sym.starts_with(b"_R") {
            return None;
        }
        let mut i = 2;
        while i < sym.len() && sym[i].is_ascii_digit() {
            i += 1;
        }
        let end_path = v0_parse_path(sym, i, 0)?;
        let vendor = v0_instantiating_suffix(&sym[end_path..])?;
        Some((&sym[..end_path], vendor))
    }

    struct BatchQuery<'q> {
        name: &'q [u8],
        name_len: usize,
        name_mid: u8,
        name_last: u8,
        v0: Option<(&'q [u8], &'q [u8], u8, u8)>,
        exact_addr: Option<u64>,
        exact_hits: u32,
        v0_matches: Vec<(bool, Vec<u8>, u64)>,
    }

    struct LocalSymtab {
        loaded: bool,
        mapped: Option<super::MappedArchive>,
        sym_range: (usize, usize),
        str_range: (usize, usize),
        entsize: usize,
    }

    impl LocalSymtab {
        fn new() -> Self {
            Self {
                loaded: false,
                mapped: None,
                sym_range: (0, 0),
                str_range: (0, 0),
                entsize: 0,
            }
        }

        fn slices(&self) -> (&[u8], &[u8]) {
            let Some(m) = self.mapped.as_ref() else {
                return (&[], &[]);
            };
            let all = m.as_slice();
            (&all[self.sym_range.0..self.sym_range.1], &all[self.str_range.0..self.str_range.1])
        }

        fn resolve_batch<'q>(&mut self, image_path: &str, names: &[&'q [u8]]) -> Vec<(Option<u64>, Vec<u64>)> {
            if names.is_empty() {
                return Vec::new();
            }
            if !self.loaded {
                self.loaded = true;
                let _ = self.load(image_path);
            }
            if self.entsize == 0 || self.sym_range.1 == self.sym_range.0 {
                return vec![(None, Vec::new()); names.len()];
            }
            let mut queries: Vec<BatchQuery<'q>> = Vec::with_capacity(names.len());
            let mut all_v0 = true;
            for &name in names {
                if !name.starts_with(b"_R") {
                    all_v0 = false;
                }
                let nlen = name.len();
                let (mid, last) = if nlen > 0 { (name[nlen / 2], name[nlen - 1]) } else { (0, 0) };
                let v0 = v0_base_and_suffix(name).map(|(base, vendor)| {
                    let blen = base.len();
                    (base, vendor, base[blen / 2], base[blen - 1])
                });
                queries.push(BatchQuery {
                    name,
                    name_len: nlen,
                    name_mid: mid,
                    name_last: last,
                    v0,
                    exact_addr: None,
                    exact_hits: 0,
                    v0_matches: Vec::new(),
                });
            }
            let (sym_bytes, str_bytes) = self.slices();
            let entsize = self.entsize;
            let count = sym_bytes.len() / entsize;
            let str_len = str_bytes.len();
            type SymtabAcc = Vec<(Option<u64>, u32, Vec<(bool, Vec<u8>, u64)>)>;
            let scan_range = |lo: usize, hi: usize, qspecs: &[BatchQuery<'q>]| -> SymtabAcc {
                let mut acc: SymtabAcc = (0..qspecs.len()).map(|_| (None, 0u32, Vec::new())).collect();
                for i in lo..hi {
                    let b = i * entsize;
                    let st_type = sym_bytes[b + 4] & 0x0f;
                    if st_type == 3 || st_type == 4 {
                        continue;
                    }
                    let st_shndx = u16_at(sym_bytes, b + 6);
                    if st_shndx == SHN_UNDEF || st_shndx >= 0xff00 {
                        continue;
                    }
                    let st_value = u64_at(sym_bytes, b + 8);
                    if st_value == 0 {
                        continue;
                    }
                    let st_name = u32_at(sym_bytes, b) as usize;
                    if st_name == 0 || st_name >= str_len {
                        continue;
                    }
                    if all_v0 && (st_name + 2 > str_len || str_bytes[st_name] != b'_' || str_bytes[st_name + 1] != b'R') {
                        continue;
                    }
                    for (qi, q) in qspecs.iter().enumerate() {
                        let nlen = q.name_len;
                        if nlen > 0
                            && st_name + nlen < str_len
                            && str_bytes[st_name + nlen] == 0
                            && str_bytes[st_name + nlen - 1] == q.name_last
                            && str_bytes[st_name + nlen / 2] == q.name_mid
                            && &str_bytes[st_name..st_name + nlen] == q.name
                        {
                            acc[qi].1 += 1;
                            if acc[qi].1 == 1 {
                                acc[qi].0 = Some(st_value);
                            } else {
                                acc[qi].0 = None;
                            }
                        }
                        if let Some((base, vendor, bmid, blast)) = q.v0 {
                            let blen = base.len();
                            if st_name + blen <= str_len
                                && str_bytes[st_name + blen - 1] == blast
                                && str_bytes[st_name + blen / 2] == bmid
                                && &str_bytes[st_name..st_name + blen] == base
                            {
                                let cand = cstr(str_bytes, st_name);
                                if let Some(cand_vendor) = v0_instantiating_suffix(&cand[blen..])
                                    && cand_vendor == vendor
                                {
                                    acc[qi].2.push((cand.len() != blen, cand.to_vec(), st_value));
                                }
                            }
                        }
                    }
                }
                acc
            };
            let workers = if count >= 8192 {
                crate::noop::max_workers().min(count.div_ceil(4096)).max(1)
            } else {
                1
            };
            if workers <= 1 {
                let part = scan_range(0, count, &queries);
                for (q, (exact, hits, v0m)) in queries.iter_mut().zip(part) {
                    q.exact_addr = exact;
                    q.exact_hits = hits;
                    q.v0_matches = v0m;
                }
            } else {
                let chunk = count.div_ceil(workers);
                let qref = &queries;
                let parts: Vec<_> = std::thread::scope(|scope| {
                    let mut handles = Vec::with_capacity(workers);
                    for w in 0..workers {
                        let lo = w * chunk;
                        let hi = ((w + 1) * chunk).min(count);
                        if lo >= hi {
                            continue;
                        }
                        handles.push(scope.spawn(move || scan_range(lo, hi, qref)));
                    }
                    handles.into_iter().filter_map(|h| h.join().ok()).collect()
                });
                for part in parts {
                    for (q, (exact, hits, v0m)) in queries.iter_mut().zip(part) {
                        if hits > 0 {
                            q.exact_hits += hits;
                            if q.exact_hits == 1 {
                                q.exact_addr = exact;
                            } else {
                                q.exact_addr = None;
                            }
                        }
                        q.v0_matches.extend(v0m);
                    }
                }
            }
            let mut out = Vec::with_capacity(queries.len());
            for mut q in queries {
                q.v0_matches.sort_unstable();
                let mut addrs: Vec<u64> = Vec::with_capacity(q.v0_matches.len());
                for (_, _, addr) in q.v0_matches {
                    if !addrs.contains(&addr) {
                        addrs.push(addr);
                    }
                }
                out.push((q.exact_addr, addrs));
            }
            out
        }

        fn load(&mut self, image_path: &str) -> Result<(), String> {
            let file = File::open(image_path).map_err(|e| format!("open image: {e}"))?;
            let mapped = super::MappedArchive::open(&file)?;
            let all = mapped.as_slice();
            if all.len() < 64 || &all[0..4] != b"\x7fELF" || all[4] != 2 || all[5] != 1 {
                return Err("not ELF64 LE".to_string());
            }
            let shoff = u64_at(all, 40) as usize;
            let shentsize = u16_at(all, 58) as usize;
            let shnum = u16_at(all, 60) as usize;
            let Some(sh_end) = shentsize.checked_mul(shnum).and_then(|n| shoff.checked_add(n)) else {
                return Ok(());
            };
            if shoff == 0 || shentsize < 64 || shnum == 0 || sh_end > all.len() {
                return Ok(());
            }
            for i in 0..shnum {
                let off = shoff + i * shentsize;
                let sh_type = u32_at(all, off + 4);
                if sh_type != SHT_SYMTAB {
                    continue;
                }
                let sym_off = u64_at(all, off + 24) as usize;
                let sym_size = u64_at(all, off + 32) as usize;
                let str_idx = u32_at(all, off + 40) as usize;
                let entsize = u64_at(all, off + 56) as usize;
                if str_idx >= shnum || entsize < 24 || sym_size == 0 || sym_off.saturating_add(sym_size) > all.len() {
                    continue;
                }
                let str_hdr = shoff + str_idx * shentsize;
                let str_off = u64_at(all, str_hdr + 24) as usize;
                let str_size = u64_at(all, str_hdr + 32) as usize;
                if str_off.saturating_add(str_size) > all.len() {
                    continue;
                }
                self.entsize = entsize;
                self.sym_range = (sym_off, sym_off + sym_size);
                self.str_range = (str_off, str_off + str_size);
                self.mapped = Some(mapped);
                break;
            }
            Ok(())
        }
    }

    #[derive(Clone, Copy)]
    struct Header {
        output_bytes: u64,
        tls_start: u64,
        tp_base: u64,
        got_start: u64,
        got_slots: u32,
        tls_ld: u32,
        rela_dyn: u64,
        grow_text: [u64; 3],
        grow_rodata: [u64; 3],
        grow_data: [u64; 3],
        rela_used: u64,
        rela_capacity: u64,
        relasz_address: u64,
        got_capacity: u32,
        flags: u64,
    }

    impl Header {
        fn is_shared(&self) -> bool {
            self.flags & FLAG_SHARED != 0
        }
    }

    #[derive(Clone, Copy)]
    struct SymbolRecord {
        hash: u64,
        check: u64,
        kind: u8,
        value: u64,
        plt: u64,
        dynsym: u32,
        got: u32,
        tls_gd: u32,
        tp_off: u32,
        got_offset: u64,
    }

    struct LinkState<'a> {
        bytes: &'a [u8],
        header: Header,
        symbol_count: usize,
        symbol_buckets_at: usize,
        symbol_hashes_at: usize,
        symbols_at: usize,
        address_count: usize,
        address_buckets_at: usize,
        address_hashes_at: usize,
        addresses_at: usize,
    }

    impl<'a> LinkState<'a> {
        fn parse(bytes: &'a [u8]) -> Option<Self> {
            let header_words = if bytes.len() >= 8 && &bytes[0..8] == MAGIC_V8 {
                HEADER_WORDS_V8
            } else if bytes.len() >= 8 && &bytes[0..8] == MAGIC_V7 {
                HEADER_WORDS_V7
            } else {
                return None;
            };
            let header_end = 8 + header_words * 8;
            if bytes.len() < header_end + IDENTITY_BYTES {
                return None;
            }
            let word = |i: usize| u64_at(bytes, 8 + i * 8);
            let mut counts = [0usize; COUNT_FIELDS];
            for (i, slot) in counts.iter_mut().enumerate() {
                *slot = usize::try_from(word(COUNTS_FIRST + i)).ok()?;
            }
            let header = Header {
                output_bytes: word(1),
                tls_start: word(2),
                tp_base: word(3),
                got_start: word(4),
                got_slots: word(5) as u32,
                tls_ld: word(6) as u32,
                rela_dyn: word(9),
                grow_text: [word(11), word(12), word(13)],
                grow_rodata: [word(14), word(15), word(16)],
                grow_data: [word(17), word(18), word(19)],
                rela_used: word(23),
                rela_capacity: word(24),
                relasz_address: word(25),
                got_capacity: word(26) as u32,
                flags: word(27),
            };
            let mut cursor = header_end;
            let advance = |cursor: &mut usize, count: usize, width: usize| -> Option<usize> {
                let start = *cursor;
                let size = count.checked_mul(width)?;
                let end = start.checked_add(size)?;
                if end + IDENTITY_BYTES > bytes.len() {
                    return None;
                }
                *cursor = end;
                Some(start)
            };
            let _ = advance(&mut cursor, counts[0], INPUT_BYTES)?;
            let _ = advance(&mut cursor, counts[1], OBJECT_BYTES)?;
            let _ = advance(&mut cursor, counts[2], PLACED_BYTES)?;
            let _ = advance(&mut cursor, counts[3], DYNAMIC_BYTES)?;
            let _ = advance(&mut cursor, counts[4], GROUP_BYTES)?;
            let symbol_count = counts[5];
            let symbol_buckets_at = if symbol_count >= BUCKET_THRESHOLD {
                advance(&mut cursor, BUCKET_COUNT + 1, 4)?
            } else {
                0
            };
            let symbol_hashes_at = advance(&mut cursor, symbol_count, 8)?;
            let symbols_at = advance(&mut cursor, symbol_count, SYMBOL_RECORD_BYTES)?;
            let _ = advance(&mut cursor, counts[6], 1)?;
            let _ = advance(&mut cursor, counts[7], FUNCTION_BYTES)?;
            let address_count = counts[8];
            let address_buckets_at = if address_count >= BUCKET_THRESHOLD {
                advance(&mut cursor, BUCKET_COUNT + 1, 4)?
            } else {
                0
            };
            let address_hashes_at = advance(&mut cursor, address_count, 8)?;
            let addresses_at = advance(&mut cursor, address_count, ADDRESS_RECORD_BYTES)?;
            let _ = advance(&mut cursor, counts[9], DIGEST_BYTES)?;
            if cursor + IDENTITY_BYTES != bytes.len() {
                return None;
            }
            Some(Self {
                bytes,
                header,
                symbol_count,
                symbol_buckets_at,
                symbol_hashes_at,
                symbols_at,
                address_count,
                address_buckets_at,
                address_hashes_at,
                addresses_at,
            })
        }

        fn symbol(&self, name: &[u8], version: &[u8]) -> Option<SymbolRecord> {
            let hash = symbol_key(name, version);
            let check = symbol_check(name, version);
            let (mut low, mut high) = if self.symbol_buckets_at != 0 {
                let b = (hash >> (64 - BUCKET_SHIFT)) as usize;
                let lo = u32_at(self.bytes, self.symbol_buckets_at + b * 4) as usize;
                let hi = u32_at(self.bytes, self.symbol_buckets_at + (b + 1) * 4) as usize;
                (lo, hi)
            } else {
                (0, self.symbol_count)
            };
            while low < high {
                let mid = low + (high - low) / 2;
                let h = u64_at(self.bytes, self.symbol_hashes_at + mid * 8);
                if h < hash {
                    low = mid + 1;
                } else {
                    high = mid;
                }
            }
            while low < self.symbol_count {
                let h = u64_at(self.bytes, self.symbol_hashes_at + low * 8);
                if h != hash {
                    break;
                }
                let at = self.symbols_at + low * SYMBOL_RECORD_BYTES;
                if u64_at(self.bytes, at) == check {
                    return Some(SymbolRecord {
                        hash,
                        check,
                        kind: u64_at(self.bytes, at + 8) as u8,
                        value: u64_at(self.bytes, at + 16),
                        plt: u64_at(self.bytes, at + 24),
                        dynsym: u32_at(self.bytes, at + 32),
                        got: u32_at(self.bytes, at + 36),
                        tls_gd: u32_at(self.bytes, at + 40),
                        tp_off: u32_at(self.bytes, at + 44),
                        got_offset: (at + 36) as u64,
                    });
                }
                low += 1;
            }
            None
        }

        fn address(&self, name: &[u8]) -> Option<(u64, u32, u64)> {
            let hash = symbol_key(name, b"");
            let check = symbol_check(name, b"");
            let (mut low, mut high) = if self.address_buckets_at != 0 {
                let b = (hash >> (64 - BUCKET_SHIFT)) as usize;
                let lo = u32_at(self.bytes, self.address_buckets_at + b * 4) as usize;
                let hi = u32_at(self.bytes, self.address_buckets_at + (b + 1) * 4) as usize;
                (lo, hi)
            } else {
                (0, self.address_count)
            };
            while low < high {
                let mid = low + (high - low) / 2;
                let h = u64_at(self.bytes, self.address_hashes_at + mid * 8);
                if h < hash {
                    low = mid + 1;
                } else {
                    high = mid;
                }
            }
            while low < self.address_count {
                let h = u64_at(self.bytes, self.address_hashes_at + low * 8);
                if h != hash {
                    break;
                }
                let at = self.addresses_at + low * ADDRESS_RECORD_BYTES;
                if u64_at(self.bytes, at) == check {
                    let addr = u64_at(self.bytes, at + 8);
                    let got = u32_at(self.bytes, at + 16);
                    return Some((addr, got, (at + 16) as u64));
                }
                low += 1;
            }
            None
        }
    }

    struct ElfSection<'a> {
        name: &'a [u8],
        kind: u32,
        flags: u64,
        data: &'a [u8],
        size: u64,
        align: u64,
        info: u32,
        entsize: u64,
    }

    struct ElfSym<'a> {
        name: &'a [u8],
        bind: u8,
        kind: u8,
        shndx: u16,
        value: u64,
        size: u64,
    }

    struct ElfObj<'a> {
        sections: Vec<ElfSection<'a>>,
        symbols: Vec<ElfSym<'a>>,
    }

    impl<'a> ElfObj<'a> {
        fn parse(bytes: &'a [u8]) -> Result<Self, String> {
            if bytes.len() < 64 || &bytes[0..4] != b"\x7fELF" || bytes[4] != 2 || bytes[5] != 1 {
                return Err("delta object is not ELF64 LE".to_string());
            }
            let shoff = u64_at(bytes, 40) as usize;
            let shentsize = u16_at(bytes, 58) as usize;
            let shnum = u16_at(bytes, 60) as usize;
            let shstrndx = u16_at(bytes, 62) as usize;
            let sh_span = shentsize.checked_mul(shnum).ok_or("shnum overflow")?;
            let sh_end = shoff.checked_add(sh_span).ok_or("shoff overflow")?;
            if shentsize < 64 || shnum == 0 || sh_end > bytes.len() {
                return Err("delta object section headers out of bounds".to_string());
            }
            let shstr_off = u64_at(bytes, shoff + shstrndx * shentsize + 24) as usize;
            let shstr_size = u64_at(bytes, shoff + shstrndx * shentsize + 32) as usize;
            let shstr = bytes.get(shstr_off..shstr_off + shstr_size).ok_or("delta shstrtab oob")?;
            let mut sections = Vec::with_capacity(shnum);
            let mut symtab_idx = None;
            let mut strtab_idx = 0usize;
            for i in 0..shnum {
                let h = shoff + i * shentsize;
                let name_off = u32_at(bytes, h) as usize;
                let kind = u32_at(bytes, h + 4);
                let flags = u64_at(bytes, h + 8);
                let off = u64_at(bytes, h + 24) as usize;
                let size = u64_at(bytes, h + 32);
                let link = u32_at(bytes, h + 40) as usize;
                let info = u32_at(bytes, h + 44);
                let align = u64_at(bytes, h + 48);
                let entsize = u64_at(bytes, h + 56);
                let data = if kind == SHT_NOBITS || size == 0 {
                    &[][..]
                } else {
                    bytes.get(off..off + size as usize).ok_or("delta section data oob")?
                };
                if kind == SHT_SYMTAB {
                    symtab_idx = Some(i);
                    strtab_idx = link;
                }
                sections.push(ElfSection {
                    name: cstr(shstr, name_off),
                    kind,
                    flags,
                    data,
                    size,
                    align,
                    info,
                    entsize,
                });
            }
            let mut symbols = Vec::new();
            if let Some(si) = symtab_idx {
                let sym_sec = &sections[si];
                let str_sec = sections.get(strtab_idx).ok_or("delta strtab missing")?;
                let es = (sym_sec.entsize as usize).max(24);
                let count = sym_sec.data.len() / es;
                symbols.reserve(count);
                for i in 0..count {
                    let b = i * es;
                    let name_off = u32_at(sym_sec.data, b) as usize;
                    let st_info = sym_sec.data[b + 4];
                    let shndx = u16_at(sym_sec.data, b + 6);
                    let value = u64_at(sym_sec.data, b + 8);
                    let size = u64_at(sym_sec.data, b + 16);
                    symbols.push(ElfSym {
                        name: cstr(str_sec.data, name_off),
                        bind: st_info >> 4,
                        kind: st_info & 0x0f,
                        shndx,
                        value,
                        size,
                    });
                }
            }
            Ok(Self { sections, symbols })
        }
    }

    #[derive(Clone, Copy)]
    enum Resolved {
        Address(u64),
        Absolute(u64),
        Shared { plt: u64, dynsym: u32 },
        Zero,
    }

    fn relax_gotpcrel(kind: u32, bytes: &mut [u8], at: usize, delta: i64, local: bool) -> bool {
        if !local || kind == R_X86_64_GOTPCREL || at < 2 || !fits_i32(delta) {
            return false;
        }
        let op = bytes[at - 2];
        let modrm = bytes[at - 1];
        if op == 0x8b && (modrm & 0xc7) == 0x05 {
            bytes[at - 2] = 0x8d;
            put_u32(bytes, at, delta as i32 as u32);
            return true;
        }
        false
    }

    fn file_identity(path: &str) -> Result<[u64; 3], String> {
        let meta = std::fs::metadata(path).map_err(|e| format!("stat {path}: {e}"))?;
        let mtime = (meta.mtime() as i128)
            .wrapping_mul(1_000_000_000)
            .wrapping_add(meta.mtime_nsec() as i128) as u64;
        Ok([meta.len(), mtime, meta.ino()])
    }

    pub(super) fn alloc_content_hash(bytes: &[u8]) -> u64 {
        let Ok(obj) = ElfObj::parse(bytes) else {
            return super::fnv1a_bytes(bytes);
        };
        let mut h = super::FNV1A_OFFSET_BASIS;
        let mix = |h: &mut u64, data: &[u8]| {
            *h = super::fnv1a_update(*h, data);
        };
        for sec in &obj.sections {
            let is_alloc = (sec.flags & SHF_ALLOC) != 0 && !sec.name.starts_with(b".debug");
            let is_alloc_rela = sec.kind == SHT_RELA
                && obj
                    .sections
                    .get(sec.info as usize)
                    .is_some_and(|t| (t.flags & SHF_ALLOC) != 0 && !t.name.starts_with(b".debug"));
            if !is_alloc && !is_alloc_rela {
                continue;
            }
            mix(&mut h, sec.name);
            mix(&mut h, &sec.flags.to_le_bytes());
            mix(&mut h, &sec.size.to_le_bytes());
            if (sec.flags & SHF_EXECINSTR) != 0 || sec.kind == SHT_RELA || sec.size <= super::DELTA_DATA_SEC_HASH_MAX {
                mix(&mut h, sec.data);
            }
        }
        for sym in &obj.symbols {
            if sym.shndx != 0
                && let Some(sec) = obj.sections.get(sym.shndx as usize)
                && (sec.flags & SHF_ALLOC) != 0
                && !sec.name.starts_with(b".debug")
            {
                mix(&mut h, sym.name);
                mix(&mut h, &sym.value.to_le_bytes());
                mix(&mut h, &sym.size.to_le_bytes());
            }
        }
        h
    }

    fn hash_section_fingerprint(
        obj: &ElfObj<'_>,
        rela_for_sec: &[Vec<usize>],
        sec_idx: usize,
        visited: &mut DenseBitSet<usize>,
        h: &mut u64,
    ) {
        let mix = |acc: &mut u64, bytes: &[u8]| {
            *acc = super::fnv1a_update(*acc, bytes);
        };
        if sec_idx >= obj.sections.len() || !visited.insert(sec_idx) {
            mix(h, &sec_idx.to_le_bytes());
            return;
        }
        let sec = &obj.sections[sec_idx];
        mix(h, &sec.kind.to_le_bytes());
        mix(h, &sec.flags.to_le_bytes());
        mix(h, &sec.size.to_le_bytes());
        if sec.kind != SHT_NOBITS {
            mix(h, sec.data);
        }
        for &ridx in &rela_for_sec[sec_idx] {
            let rela_sec = &obj.sections[ridx];
            let es = (rela_sec.entsize as usize).max(24);
            let count = rela_sec.data.len() / es;
            for r in 0..count {
                let rb = r * es;
                let r_offset = u64_at(rela_sec.data, rb);
                let r_info = u64_at(rela_sec.data, rb + 8);
                let r_addend = u64_at(rela_sec.data, rb + 16);
                let r_type = (r_info & 0xffff_ffff) as u32;
                if r_type == R_X86_64_NONE {
                    continue;
                }
                mix(h, &r_offset.to_le_bytes());
                mix(h, &r_type.to_le_bytes());
                mix(h, &r_addend.to_le_bytes());
                let r_sym = (r_info >> 32) as usize;
                if let Some(sym) = obj.symbols.get(r_sym) {
                    if sym.bind == STB_LOCAL && sym.shndx != SHN_UNDEF && sym.shndx != SHN_ABS {
                        mix(h, &[1u8]);
                        mix(h, &sym.value.to_le_bytes());
                        hash_section_fingerprint(obj, rela_for_sec, sym.shndx as usize, visited, h);
                    } else {
                        mix(h, &[2u8]);
                        mix(h, sym.name);
                    }
                }
            }
        }
    }

    type SymbolFingerprints<'a> = (HashMap<&'a [u8], u64>, HashMap<&'a [u8], u64>);

    fn build_symbol_fingerprints<'a>(obj: &ElfObj<'a>) -> SymbolFingerprints<'a> {
        let mut rela_for_sec: Vec<Vec<usize>> = vec![Vec::new(); obj.sections.len()];
        for (ridx, sec) in obj.sections.iter().enumerate() {
            if sec.kind == SHT_RELA && (sec.info as usize) < obj.sections.len() {
                rela_for_sec[sec.info as usize].push(ridx);
            }
        }
        let mut funcs: HashMap<&'a [u8], u64> = HashMap::new();
        let mut datas: HashMap<&'a [u8], u64> = HashMap::new();
        let mut visited = DenseBitSet::new_empty(obj.sections.len());
        for sym in &obj.symbols {
            if sym.shndx == SHN_UNDEF || sym.shndx == SHN_ABS || sym.name.is_empty() {
                continue;
            }
            let sidx = sym.shndx as usize;
            let Some(sec) = obj.sections.get(sidx) else {
                continue;
            };
            if (sec.flags & SHF_ALLOC) == 0 || sec.name == b".eh_frame" || sec.name.starts_with(b".debug") {
                continue;
            }
            if sym.bind == STB_LOCAL
                && ((sec.flags & SHF_EXECINSTR) == 0
                    || (sym.kind != STT_FUNC && sym.size == 0)
                    || sym.name.starts_with(b".L")
                    || sym.name.starts_with(b"__nanorust_"))
            {
                continue;
            }
            visited.clear();
            let mut h = super::fnv1a_update(super::FNV1A_OFFSET_BASIS, &sym.value.to_le_bytes());
            h = super::fnv1a_update(h, &sym.size.to_le_bytes());
            hash_section_fingerprint(obj, &rela_for_sec, sidx, &mut visited, &mut h);
            if (sec.flags & SHF_EXECINSTR) != 0 {
                if sym.kind == STT_FUNC || sym.size > 0 {
                    funcs.insert(sym.name, h);
                }
            } else if !sym.name.starts_with(b"DW.ref.") {
                datas.insert(sym.name, h);
            }
        }
        (funcs, datas)
    }

    pub(super) fn diff_changed_symbols(new_bytes: &[u8], old_bytes: &[u8]) -> Option<(HashSet<Vec<u8>>, bool)> {
        let new_obj = ElfObj::parse(new_bytes).ok()?;
        let old_obj = ElfObj::parse(old_bytes).ok()?;
        let (new_funcs, new_datas) = build_symbol_fingerprints(&new_obj);
        let (old_funcs, old_datas) = build_symbol_fingerprints(&old_obj);
        let mut changed_funcs: HashSet<Vec<u8>> = HashSet::new();
        for (name, new_h) in &new_funcs {
            if old_funcs.get(name).copied() != Some(*new_h) {
                changed_funcs.insert(name.to_vec());
            }
        }
        let mut data_changed = false;
        for (name, new_h) in &new_datas {
            if old_datas.get(name).copied() != Some(*new_h) {
                data_changed = true;
                break;
            }
        }
        Some((changed_funcs, data_changed))
    }

    pub(super) struct PreparedTarget {
        state_map: Option<super::MappedArchive>,
        symtab: LocalSymtab,
    }

    const RUSTC_DELTA_PULL_ROUNDS_MAX: usize = 8;
    const RUSTC_DELTA_BUNDLED_OBJS_MAX: usize = super::RUSTC_DELTA_CHANGED_OBJS_MAX + 16;

    pub(super) fn validate_rustc_delta_objects(
        objs: &mut Vec<Vec<u8>>,
        only_per_obj: &mut Vec<Option<HashSet<Vec<u8>>>>,
        session_dir_new: &Path,
        included_names: &HashSet<std::ffi::OsString>,
        target_states: &[(&Path, &str)],
    ) -> Result<Vec<PreparedTarget>, String> {
        assert_eq!(objs.len(), only_per_obj.len());
        let mut mapped_states: Vec<super::MappedArchive> = Vec::with_capacity(target_states.len());
        for (state_path, _) in target_states {
            let file = File::open(state_path).map_err(|e| format!("open {}: {e}", state_path.display()))?;
            mapped_states.push(super::MappedArchive::open(&file)?);
        }
        let mut states: Vec<LinkState<'_>> = Vec::with_capacity(mapped_states.len());
        for (mapped, (state_path, _)) in mapped_states.iter().zip(target_states.iter()) {
            let state = LinkState::parse(mapped.as_slice()).ok_or_else(|| format!("invalid link state {}", state_path.display()))?;
            states.push(state);
        }
        let mut symtabs: Vec<LocalSymtab> = (0..target_states.len()).map(|_| LocalSymtab::new()).collect();
        let mut pulled_names: HashSet<std::ffi::OsString> = included_names.clone();
        let mut candidate_extra_files: Option<Vec<std::ffi::OsString>> = None;

        for _round in 0..=RUSTC_DELTA_PULL_ROUNDS_MAX {
            let mut parsed = Vec::with_capacity(objs.len());
            let mut rela_per_obj: Vec<Vec<Vec<usize>>> = Vec::with_capacity(objs.len());
            let mut global_defs: std::collections::BTreeMap<&[u8], (usize, usize, bool, bool)> = std::collections::BTreeMap::new();
            for (oi, bytes) in objs.iter().enumerate() {
                let obj = ElfObj::parse(bytes)?;
                let mut rela_for_sec: Vec<Vec<usize>> = vec![Vec::new(); obj.sections.len()];
                for (ridx, sec) in obj.sections.iter().enumerate() {
                    if sec.kind == SHT_RELA && (sec.info as usize) < obj.sections.len() {
                        rela_for_sec[sec.info as usize].push(ridx);
                    }
                }
                for sym in &obj.symbols {
                    if sym.bind == STB_LOCAL || sym.shndx == SHN_UNDEF || sym.shndx == SHN_ABS || sym.name.is_empty() {
                        continue;
                    }
                    let shndx = sym.shndx as usize;
                    if shndx >= obj.sections.len() {
                        continue;
                    }
                    let sec = &obj.sections[shndx];
                    if (sec.flags & SHF_ALLOC) == 0 || sec.size == 0 || sec.name == b".eh_frame" || sec.name.starts_with(b".debug") {
                        continue;
                    }
                    let is_exec = (sec.flags & SHF_EXECINSTR) != 0;
                    let is_write = (sec.flags & SHF_WRITE) != 0;
                    let entry = (oi, shndx, is_exec, is_write);
                    if sym.bind == STB_WEAK {
                        global_defs.entry(sym.name).or_insert(entry);
                    } else {
                        global_defs.insert(sym.name, entry);
                    }
                }
                rela_per_obj.push(rela_for_sec);
                parsed.push(obj);
            }

            let mut live: Vec<Vec<bool>> = parsed.iter().map(|o| vec![false; o.sections.len()]).collect();
            let mut queue: Vec<(usize, usize)> = Vec::new();
            for (oi, obj) in parsed.iter().enumerate() {
                match only_per_obj.get(oi).and_then(|o| o.as_ref()) {
                    Some(filter) => {
                        for sym in &obj.symbols {
                            if sym.shndx != SHN_UNDEF && sym.shndx != SHN_ABS && filter.contains(sym.name) {
                                let sidx = sym.shndx as usize;
                                if sidx < live[oi].len() && !live[oi][sidx] {
                                    let sec = &obj.sections[sidx];
                                    if (sec.flags & SHF_ALLOC) != 0
                                        && sec.size != 0
                                        && sec.name != b".eh_frame"
                                        && !sec.name.starts_with(b".debug")
                                    {
                                        live[oi][sidx] = true;
                                        queue.push((oi, sidx));
                                    }
                                }
                            }
                        }
                    }
                    None => {
                        for (sidx, sec) in obj.sections.iter().enumerate() {
                            if (sec.flags & SHF_ALLOC) != 0 && sec.size != 0 && sec.name != b".eh_frame" && !sec.name.starts_with(b".debug")
                            {
                                live[oi][sidx] = true;
                                queue.push((oi, sidx));
                            }
                        }
                    }
                }
            }

            let mut undef_needed: std::collections::BTreeSet<Vec<u8>> = std::collections::BTreeSet::new();
            while let Some((oi, cur)) = queue.pop() {
                let obj = &parsed[oi];
                for &ridx in &rela_per_obj[oi][cur] {
                    let rela_sec = &obj.sections[ridx];
                    let es = (rela_sec.entsize as usize).max(24);
                    let count = rela_sec.data.len() / es;
                    for r in 0..count {
                        let rb = r * es;
                        let r_info = u64_at(rela_sec.data, rb + 8);
                        let r_type = (r_info & 0xffff_ffff) as u32;
                        if r_type == R_X86_64_NONE {
                            continue;
                        }
                        let r_sym = (r_info >> 32) as usize;
                        let Some(sym) = obj.symbols.get(r_sym) else {
                            continue;
                        };
                        if sym.shndx != SHN_UNDEF && sym.shndx != SHN_ABS {
                            let ts = sym.shndx as usize;
                            if ts < live[oi].len() && !live[oi][ts] {
                                let tsec = &obj.sections[ts];
                                if (tsec.flags & SHF_ALLOC) != 0
                                    && tsec.size != 0
                                    && tsec.name != b".eh_frame"
                                    && !tsec.name.starts_with(b".debug")
                                {
                                    live[oi][ts] = true;
                                    queue.push((oi, ts));
                                }
                            }
                        } else if sym.shndx == SHN_UNDEF && sym.bind != STB_LOCAL && !sym.name.is_empty() {
                            let (base_name, version) = split_version(sym.name);
                            if version.is_empty() {
                                if let Some(&(dj, dsidx, is_exec, is_write)) = global_defs.get(base_name) {
                                    let in_all_states = !states.is_empty()
                                        && states
                                            .iter()
                                            .all(|st| st.symbol(base_name, b"").is_some() || st.address(base_name).is_some());
                                    let unchanged_in_dj = only_per_obj
                                        .get(dj)
                                        .and_then(|o| o.as_ref())
                                        .is_some_and(|f| !f.contains(base_name));
                                    let reuse_existing = in_all_states && (!is_exec || unchanged_in_dj);
                                    if !reuse_existing && !(is_write && !is_exec) && !live[dj][dsidx] {
                                        live[dj][dsidx] = true;
                                        queue.push((dj, dsidx));
                                    }
                                } else if sym.bind != STB_WEAK {
                                    undef_needed.insert(base_name.to_vec());
                                }
                            }
                        }
                    }
                }
            }

            let mut writable_data_needed: Vec<Vec<u8>> = Vec::new();
            for (oi, obj) in parsed.iter().enumerate() {
                for sym in &obj.symbols {
                    if sym.bind == STB_LOCAL || sym.shndx == SHN_UNDEF || sym.shndx == SHN_ABS || sym.name.is_empty() {
                        continue;
                    }
                    let shndx = sym.shndx as usize;
                    if shndx >= obj.sections.len() || !live[oi][shndx] {
                        continue;
                    }
                    let flags = obj.sections[shndx].flags;
                    if !states.is_empty()
                        && (flags & SHF_ALLOC) != 0
                        && (flags & SHF_EXECINSTR) == 0
                        && (flags & SHF_WRITE) != 0
                        && !sym.name.starts_with(b"DW.ref.")
                    {
                        writable_data_needed.push(sym.name.to_vec());
                    }
                }
            }
            if !writable_data_needed.is_empty() {
                writable_data_needed.sort_unstable();
                writable_data_needed.dedup();
                for ((state, (_, image_path)), symtab) in states.iter().zip(target_states.iter()).zip(symtabs.iter_mut()) {
                    let missing: Vec<&[u8]> = writable_data_needed
                        .iter()
                        .map(Vec::as_slice)
                        .filter(|&name| state.symbol(name, b"").is_none() && state.address(name).is_none())
                        .collect();
                    if !missing.is_empty() {
                        let resolved = symtab.resolve_batch(image_path, &missing);
                        for (name, (exact, v0)) in missing.into_iter().zip(resolved) {
                            if exact.is_none() && v0.is_empty() {
                                return Err(format!(
                                    "non-local writable data symbol missing from link state: {}",
                                    String::from_utf8_lossy(name)
                                ));
                            }
                        }
                    }
                }
            }

            let mut unresolved_external: std::collections::BTreeSet<Vec<u8>> = std::collections::BTreeSet::new();
            if !undef_needed.is_empty() && !states.is_empty() {
                for ((state, (_, image_path)), symtab) in states.iter().zip(target_states.iter()).zip(symtabs.iter_mut()) {
                    let missing: Vec<&[u8]> = undef_needed
                        .iter()
                        .map(Vec::as_slice)
                        .filter(|&name| state.symbol(name, b"").is_none() && state.address(name).is_none())
                        .collect();
                    if !missing.is_empty() {
                        let resolved = symtab.resolve_batch(image_path, &missing);
                        for (name, (exact, v0)) in missing.into_iter().zip(resolved) {
                            if exact.is_none() && v0.is_empty() {
                                unresolved_external.insert(name.to_vec());
                            }
                        }
                    }
                }
            }

            drop(parsed);
            if unresolved_external.is_empty() {
                break;
            }

            let extra_list = candidate_extra_files.get_or_insert_with(|| {
                let mut names: Vec<std::ffi::OsString> = Vec::new();
                if let Ok(entries) = std::fs::read_dir(session_dir_new) {
                    for entry in entries.flatten() {
                        let fname = entry.file_name();
                        if fname.as_encoded_bytes().ends_with(b".o") && !pulled_names.contains(&fname) {
                            names.push(fname);
                        }
                    }
                }
                names.sort();
                names
            });

            let mut pulled_any = false;
            if objs.len() < RUSTC_DELTA_BUNDLED_OBJS_MAX {
                let want: HashSet<&[u8]> = unresolved_external.iter().map(Vec::as_slice).collect();
                for fname in extra_list.iter() {
                    if pulled_names.contains(fname) || objs.len() >= RUSTC_DELTA_BUNDLED_OBJS_MAX {
                        continue;
                    }
                    let path = session_dir_new.join(fname);
                    let Ok(bytes) = std::fs::read(&path) else {
                        continue;
                    };
                    if super::elf64_contains_any_defined(&bytes, &want) {
                        pulled_names.insert(fname.clone());
                        objs.push(bytes);
                        only_per_obj.push(Some(HashSet::new()));
                        pulled_any = true;
                    }
                }
            }
            if !pulled_any {
                let first = unresolved_external.iter().next().expect("non-empty unresolved");
                return Err(format!(
                    "cross-cgu new symbol missing from link state: {}",
                    String::from_utf8_lossy(first)
                ));
            }
        }

        drop(states);
        Ok(mapped_states
            .into_iter()
            .zip(symtabs)
            .map(|(state_map, symtab)| PreparedTarget {
                state_map: Some(state_map),
                symtab,
            })
            .collect())
    }

    pub(super) fn patch_binary_with(
        delta_object: &[u8],
        binary: &Path,
        extra_copies: &[&Path],
        require_all_symbols: bool,
        state_override: Option<(&str, &str)>,
        skip_v0_scan: bool,
        only_symbols: Option<&HashSet<Vec<u8>>>,
    ) -> Result<PatchReport, String> {
        let (state_path, image_path) = match state_override {
            Some((s, i)) => (s.to_string(), i.to_string()),
            None => find_state_for_binary(binary)?,
        };
        let state_file = File::open(&state_path).map_err(|e| format!("open {state_path}: {e}"))?;
        let mapped_state = super::MappedArchive::open(&state_file)?;
        drop(state_file);
        let mut symtab = LocalSymtab::new();
        let inputs = [(delta_object, only_symbols)];
        patch_binary_multi_core(
            mapped_state,
            &mut symtab,
            (&state_path, &image_path),
            &inputs,
            binary,
            extra_copies,
            require_all_symbols,
            skip_v0_scan,
        )
    }

    pub(super) type DeltaInput<'a> = (&'a [u8], Option<&'a HashSet<Vec<u8>>>);

    #[allow(clippy::too_many_arguments)]
    pub(super) fn patch_binary_multi_with_prepared(
        prepared: &mut PreparedTarget,
        reuse_state_map: bool,
        state_override: (&str, &str),
        inputs: &[DeltaInput<'_>],
        binary: &Path,
        extra_copies: &[&Path],
        require_all_symbols: bool,
        skip_v0_scan: bool,
    ) -> Result<PatchReport, String> {
        let (state_path, image_path) = state_override;
        let mapped_state = if reuse_state_map && let Some(cached) = prepared.state_map.take() {
            cached
        } else {
            let state_file = File::open(state_path).map_err(|e| format!("open {state_path}: {e}"))?;
            let mapped = super::MappedArchive::open(&state_file)?;
            drop(state_file);
            mapped
        };
        patch_binary_multi_core(
            mapped_state,
            &mut prepared.symtab,
            (state_path, image_path),
            inputs,
            binary,
            extra_copies,
            require_all_symbols,
            skip_v0_scan,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn patch_binary_multi_core(
        mapped_state: super::MappedArchive,
        symtab: &mut LocalSymtab,
        state_paths: (&str, &str),
        inputs: &[DeltaInput<'_>],
        binary: &Path,
        extra_copies: &[&Path],
        require_all_symbols: bool,
        skip_v0_scan: bool,
    ) -> Result<PatchReport, String> {
        assert!(!inputs.is_empty());
        let (state_path, image_path) = state_paths;
        let state_bytes = mapped_state.as_slice();
        let state = LinkState::parse(state_bytes).ok_or_else(|| format!("{state_path}: unreadable NRLINK state"))?;
        let state_len = state_bytes.len();
        let mut header = state.header;

        let mut objs: Vec<ElfObj<'_>> = Vec::with_capacity(inputs.len());
        let mut allocatable_per_obj: Vec<Vec<bool>> = Vec::with_capacity(inputs.len());
        for &(delta_object, _) in inputs {
            let obj = ElfObj::parse(delta_object)?;
            let allocatable: Vec<bool> = obj
                .sections
                .iter()
                .map(|sec| sec.flags & SHF_ALLOC != 0 && sec.size != 0 && sec.name != b".eh_frame" && !sec.name.starts_with(b".debug"))
                .collect();
            allocatable_per_obj.push(allocatable);
            objs.push(obj);
        }

        let mut matched_syms: Vec<(usize, usize, Vec<u64>)> = Vec::new();
        let mut def_queries: Vec<(usize, usize, &[u8], Vec<u64>)> = Vec::new();
        for (oi, (obj, &(_, only_symbols))) in objs.iter().zip(inputs.iter()).enumerate() {
            let allocatable = &allocatable_per_obj[oi];
            for (sym_idx, sym) in obj.symbols.iter().enumerate() {
                if sym.shndx == SHN_UNDEF || sym.shndx == SHN_ABS || sym.name.is_empty() {
                    continue;
                }
                if let Some(filter) = only_symbols
                    && !filter.contains(sym.name)
                {
                    continue;
                }
                if sym.kind != STT_FUNC && sym.size == 0 {
                    continue;
                }
                let sec_idx = sym.shndx as usize;
                if !allocatable.get(sec_idx).copied().unwrap_or(false) {
                    continue;
                }
                if sym.bind == STB_LOCAL {
                    let is_exec = (obj.sections[sec_idx].flags & SHF_EXECINSTR) != 0;
                    let allowed_local = is_exec
                        && !sym.name.starts_with(b".L")
                        && !sym.name.starts_with(b"__nanorust_")
                        && (only_symbols.is_some() || sym.name.starts_with(b"_R"));
                    if !allowed_local {
                        continue;
                    }
                }
                if skip_v0_scan && (obj.sections[sec_idx].flags & SHF_EXECINSTR) == 0 {
                    continue;
                }
                let mut old_addrs: Vec<u64> = Vec::new();
                if let Some(rec) = state.symbol(sym.name, b"")
                    && rec.kind == SYMBOL_DEFINED
                    && rec.value != 0
                {
                    old_addrs.push(rec.value);
                }
                if old_addrs.is_empty()
                    && let Some((addr, _, _)) = state.address(sym.name)
                    && addr != 0
                {
                    old_addrs.push(addr);
                }
                if let Some((base, vendor)) = v0_base_and_suffix(sym.name)
                    && vendor.is_empty()
                    && base != sym.name
                {
                    if let Some(rec) = state.symbol(base, b"")
                        && rec.kind == SYMBOL_DEFINED
                        && rec.value != 0
                        && !old_addrs.contains(&rec.value)
                    {
                        old_addrs.push(rec.value);
                    } else if let Some((addr, _, _)) = state.address(base)
                        && addr != 0
                        && !old_addrs.contains(&addr)
                    {
                        old_addrs.push(addr);
                    }
                }
                let need_v0_scan = !require_all_symbols && !skip_v0_scan && sym.name.starts_with(b"_R");
                if old_addrs.is_empty() || need_v0_scan {
                    def_queries.push((oi, sym_idx, sym.name, old_addrs));
                } else {
                    matched_syms.push((oi, sym_idx, old_addrs));
                }
            }
        }
        if !def_queries.is_empty() {
            let query_names: Vec<&[u8]> = def_queries.iter().map(|&(_, _, n, _)| n).collect();
            let resolved = symtab.resolve_batch(image_path, &query_names);
            for ((oi, sym_idx, sym_name, mut old_addrs), (exact, v0_addrs)) in def_queries.into_iter().zip(resolved) {
                if let Some(addr) = exact
                    && addr != 0
                    && !old_addrs.contains(&addr)
                {
                    old_addrs.push(addr);
                }
                for addr in v0_addrs {
                    if addr != 0 && !old_addrs.contains(&addr) {
                        old_addrs.push(addr);
                    }
                }
                if old_addrs.is_empty() {
                    if require_all_symbols {
                        return Err(format!(
                            "defined symbol '{}' not found in target binary",
                            String::from_utf8_lossy(sym_name)
                        ));
                    }
                    continue;
                }
                matched_syms.push((oi, sym_idx, old_addrs));
            }
        }

        if matched_syms.is_empty() {
            return Ok(PatchReport {
                image_path: image_path.to_string(),
                patched_symbols: 0,
                bytes_written: 0,
            });
        }

        let all_unfiltered = inputs.iter().all(|(_, only)| only.is_none());
        let live_per_obj: Vec<Vec<bool>> = if require_all_symbols && all_unfiltered {
            allocatable_per_obj.clone()
        } else {
            let mut global_def_by_name: std::collections::BTreeMap<&[u8], (usize, usize, bool, bool)> = std::collections::BTreeMap::new();
            let mut rela_per_obj: Vec<Vec<Vec<usize>>> = Vec::with_capacity(objs.len());
            for (oi, obj) in objs.iter().enumerate() {
                let allocatable = &allocatable_per_obj[oi];
                for sym in &obj.symbols {
                    if sym.bind != STB_LOCAL && sym.shndx != SHN_UNDEF && sym.shndx != SHN_ABS {
                        let sidx = sym.shndx as usize;
                        if allocatable.get(sidx).copied().unwrap_or(false) {
                            let flags = obj.sections[sidx].flags;
                            let entry = (oi, sidx, (flags & SHF_EXECINSTR) != 0, (flags & SHF_WRITE) != 0);
                            if sym.bind == STB_WEAK {
                                global_def_by_name.entry(sym.name).or_insert(entry);
                            } else {
                                global_def_by_name.insert(sym.name, entry);
                            }
                        }
                    }
                }
                let mut rela_for_sec: Vec<Vec<usize>> = vec![Vec::new(); obj.sections.len()];
                for (ridx, sec) in obj.sections.iter().enumerate() {
                    if sec.kind == SHT_RELA && (sec.info as usize) < obj.sections.len() {
                        rela_for_sec[sec.info as usize].push(ridx);
                    }
                }
                rela_per_obj.push(rela_for_sec);
            }
            let mut live: Vec<Vec<bool>> = objs.iter().map(|o| vec![false; o.sections.len()]).collect();
            let mut queue: Vec<(usize, usize)> = Vec::new();
            for &(oi, sym_idx, _) in &matched_syms {
                let sidx = objs[oi].symbols[sym_idx].shndx as usize;
                if !live[oi][sidx] {
                    live[oi][sidx] = true;
                    queue.push((oi, sidx));
                }
            }
            while let Some((oi, cur)) = queue.pop() {
                let obj = &objs[oi];
                let only_symbols = inputs[oi].1;
                for &ridx in &rela_per_obj[oi][cur] {
                    let rela_sec = &obj.sections[ridx];
                    let es = (rela_sec.entsize as usize).max(24);
                    let count = rela_sec.data.len() / es;
                    for r in 0..count {
                        let rb = r * es;
                        let r_info = u64_at(rela_sec.data, rb + 8);
                        let r_type = (r_info & 0xffff_ffff) as u32;
                        if r_type == R_X86_64_NONE {
                            continue;
                        }
                        let r_sym = (r_info >> 32) as usize;
                        let Some(sym) = obj.symbols.get(r_sym) else {
                            continue;
                        };
                        let is_existing_global_data = skip_v0_scan
                            && sym.bind != STB_LOCAL
                            && sym.shndx != SHN_UNDEF
                            && sym.shndx != SHN_ABS
                            && !sym.name.starts_with(b"DW.ref.")
                            && obj.sections.get(sym.shndx as usize).is_some_and(|s| (s.flags & SHF_EXECINSTR) == 0)
                            && (state.symbol(sym.name, b"").is_some() || state.address(sym.name).is_some());
                        let is_existing_unchanged_fn = only_symbols.is_some_and(|filter| !filter.contains(sym.name))
                            && sym.bind != STB_LOCAL
                            && sym.shndx != SHN_UNDEF
                            && sym.shndx != SHN_ABS
                            && obj.sections.get(sym.shndx as usize).is_some_and(|s| (s.flags & SHF_EXECINSTR) != 0)
                            && (state.symbol(sym.name, b"").is_some() || state.address(sym.name).is_some());
                        let target = if is_existing_global_data || is_existing_unchanged_fn {
                            None
                        } else if sym.shndx != SHN_UNDEF && sym.shndx != SHN_ABS {
                            Some((oi, sym.shndx as usize))
                        } else if sym.shndx == SHN_UNDEF {
                            let (base_name, version) = split_version(sym.name);
                            if version.is_empty()
                                && let Some(&(dj, dsidx, is_exec, is_write)) = global_def_by_name.get(base_name)
                            {
                                let in_state = state.symbol(base_name, b"").is_some() || state.address(base_name).is_some();
                                let unchanged_in_dj = inputs[dj].1.is_some_and(|filter| !filter.contains(base_name));
                                if (in_state && (!is_exec || unchanged_in_dj)) || (is_write && !is_exec) {
                                    None
                                } else {
                                    Some((dj, dsidx))
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        if let Some((to, ts)) = target
                            && allocatable_per_obj[to].get(ts).copied().unwrap_or(false)
                            && !live[to][ts]
                        {
                            live[to][ts] = true;
                            queue.push((to, ts));
                        }
                    }
                }
            }
            live
        };

        let mut sec_addrs: Vec<Vec<Option<u64>>> = objs.iter().map(|o| vec![None; o.sections.len()]).collect();
        let mut sec_write_idx: Vec<Vec<Option<usize>>> = objs.iter().map(|o| vec![None; o.sections.len()]).collect();
        let mut writable_sec: Vec<Vec<bool>> = objs.iter().map(|o| vec![false; o.sections.len()]).collect();
        let mut grow_writes: Vec<(u64, Vec<u8>)> = Vec::new();
        for (oi, obj) in objs.iter().enumerate() {
            for (idx, sec) in obj.sections.iter().enumerate() {
                if !live_per_obj[oi][idx] {
                    continue;
                }
                let class = if sec.flags & SHF_EXECINSTR != 0 {
                    0usize
                } else if sec.flags & SHF_WRITE == 0 {
                    1usize
                } else {
                    2usize
                };
                writable_sec[oi][idx] = class == 2;
                let region = match class {
                    0 => &mut header.grow_text,
                    1 => &mut header.grow_rodata,
                    _ => &mut header.grow_data,
                };
                let off = align_up(region[2], sec.align.max(1));
                if off + sec.size > region[1] {
                    return Err(format!("growth region {class} full"));
                }
                region[2] = off + sec.size;
                let addr = region[0] + off;
                sec_addrs[oi][idx] = Some(addr);
                sec_write_idx[oi][idx] = Some(grow_writes.len());
                let mut buf = if sec.kind == SHT_NOBITS {
                    vec![0u8; sec.size as usize]
                } else {
                    sec.data.to_vec()
                };
                buf.resize(sec.size as usize, 0);
                grow_writes.push((addr, buf));
            }
        }

        let mut local_defs: std::collections::BTreeMap<&[u8], u64> = std::collections::BTreeMap::new();
        for (oi, obj) in objs.iter().enumerate() {
            for sym in &obj.symbols {
                if sym.bind != STB_LOCAL
                    && sym.shndx != SHN_UNDEF
                    && sym.shndx != SHN_ABS
                    && let Some(base) = sec_addrs[oi].get(sym.shndx as usize).copied().flatten()
                {
                    let addr = base + sym.value;
                    if sym.bind == STB_WEAK {
                        local_defs.entry(sym.name).or_insert(addr);
                    } else {
                        local_defs.insert(sym.name, addr);
                    }
                }
            }
        }

        let mut trampolines: Vec<(u64, [u8; 5])> = Vec::new();
        let mut patched_symbols = 0usize;
        let mut patched_old_addrs: HashSet<u64> = HashSet::new();

        for (oi, sym_idx, old_addrs) in matched_syms {
            let sym = &objs[oi].symbols[sym_idx];
            let Some(new_base) = sec_addrs[oi].get(sym.shndx as usize).copied().flatten() else {
                continue;
            };
            let new_addr = new_base + sym.value;
            for old_addr in old_addrs {
                if !patched_old_addrs.insert(old_addr) {
                    continue;
                }
                let disp = new_addr as i64 - (old_addr as i64 + TRAMPOLINE_BYTES as i64);
                if !fits_i32(disp) {
                    return Err(format!(
                        "trampoline displacement out of range for '{}'",
                        String::from_utf8_lossy(sym.name)
                    ));
                }
                let mut jmp = [0u8; 5];
                jmp[0] = OPCODE_JUMP;
                jmp[1..5].copy_from_slice(&(disp as i32).to_le_bytes());
                trampolines.push((old_addr, jmp));
                patched_symbols += 1;
            }
        }

        let mut got_used = header.got_slots;
        let mut assigned_got: HashMap<(u64, u64), u32> = HashMap::new();
        let mut new_got_slots: Vec<(u32, Resolved, u64)> = Vec::new();
        let mut tls_assigned: HashMap<(u64, u64, bool), u32> = HashMap::new();
        let mut new_tls_slots: Vec<(u32, Resolved, bool)> = Vec::new();
        let mut tls_ld_slot = header.tls_ld;
        let mut new_tls_ld: Option<u32> = None;
        let mut plt_assigned: HashMap<u32, u64> = HashMap::new();
        let mut new_plts: Vec<(u64, u64)> = Vec::new();
        let mut dyn_relative: Vec<(u64, u64, i64)> = Vec::new();
        let mut dyn_other: Vec<(u64, u64, i64)> = Vec::new();
        let mut state_edits: Vec<(u64, Vec<u8>)> = Vec::new();

        let alloc_got = |rec: Option<SymbolRecord>,
                         resolved: Resolved,
                         got_used: &mut u32,
                         assigned_got: &mut HashMap<(u64, u64), u32>,
                         new_got_slots: &mut Vec<(u32, Resolved, u64)>|
         -> Result<i64, String> {
            let rec = match rec {
                Some(r) => r,
                None => match resolved {
                    Resolved::Address(addr) => SymbolRecord {
                        hash: 0,
                        check: addr,
                        kind: SYMBOL_DEFINED,
                        value: addr,
                        plt: 0,
                        dynsym: NONE,
                        got: NONE,
                        tls_gd: NONE,
                        tp_off: NONE,
                        got_offset: 0,
                    },
                    Resolved::Absolute(val) => SymbolRecord {
                        hash: 1,
                        check: val,
                        kind: SYMBOL_ABSOLUTE,
                        value: val,
                        plt: 0,
                        dynsym: NONE,
                        got: NONE,
                        tls_gd: NONE,
                        tp_off: NONE,
                        got_offset: 0,
                    },
                    Resolved::Zero => SymbolRecord {
                        hash: 2,
                        check: 0,
                        kind: SYMBOL_UNDEFINED,
                        value: 0,
                        plt: 0,
                        dynsym: NONE,
                        got: NONE,
                        tls_gd: NONE,
                        tp_off: NONE,
                        got_offset: 0,
                    },
                    Resolved::Shared { .. } => return Err("shared symbol without record for GOT".to_string()),
                },
            };
            if rec.got != NONE && rec.got < *got_used {
                return Ok((header.got_start + rec.got as u64 * GOT_ENTRY_BYTES) as i64);
            }
            if let Resolved::Shared { dynsym, .. } = resolved
                && dynsym == NONE
            {
                return Err("shared symbol missing dynsym for GOT".to_string());
            }
            let key = (rec.hash, rec.check);
            let slot = if let Some(&s) = assigned_got.get(&key) {
                s
            } else {
                let s = *got_used;
                if s >= header.got_capacity {
                    return Err("GOT capacity exhausted".to_string());
                }
                *got_used = s + 1;
                assigned_got.insert(key, s);
                new_got_slots.push((s, resolved, rec.got_offset));
                s
            };
            Ok((header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
        };

        type SymResolveEntry = Option<(Resolved, Option<SymbolRecord>)>;
        let mut sym_resolve_cache: Vec<Vec<SymResolveEntry>> = objs.iter().map(|o| vec![None; o.symbols.len()]).collect();
        let mut sym_seen: Vec<Vec<bool>> = objs.iter().map(|o| vec![false; o.symbols.len()]).collect();
        let mut reloc_misses: Vec<(usize, usize, &[u8])> = Vec::new();
        for (oi, obj) in objs.iter().enumerate() {
            for rela_sec in &obj.sections {
                if rela_sec.kind != SHT_RELA {
                    continue;
                }
                let target_idx = rela_sec.info as usize;
                if sec_write_idx[oi].get(target_idx).copied().flatten().is_none() {
                    continue;
                }
                let es = (rela_sec.entsize as usize).max(24);
                let count = rela_sec.data.len() / es;
                for r in 0..count {
                    let rb = r * es;
                    let r_info = u64_at(rela_sec.data, rb + 8);
                    let r_type = (r_info & 0xffff_ffff) as u32;
                    if r_type == R_X86_64_NONE {
                        continue;
                    }
                    let r_sym = (r_info >> 32) as usize;
                    if r_sym >= obj.symbols.len() {
                        return Err("reloc sym out of bounds".to_string());
                    }
                    if sym_seen[oi][r_sym] {
                        continue;
                    }
                    sym_seen[oi][r_sym] = true;
                    let sym = &obj.symbols[r_sym];
                    let resolved = if sym.kind == STT_SECTION || (sym.bind == STB_LOCAL && sym.shndx != SHN_UNDEF) {
                        if sym.shndx == SHN_ABS {
                            Some((Resolved::Absolute(sym.value), None))
                        } else if let Some(base) = sec_addrs[oi].get(sym.shndx as usize).copied().flatten() {
                            Some((Resolved::Address(base + sym.value), None))
                        } else if let Some(sec) = obj.sections.get(sym.shndx as usize)
                            && (sec.flags & SHF_ALLOC) != 0
                            && sec.size == 0
                        {
                            let region = if sec.flags & SHF_EXECINSTR != 0 {
                                header.grow_text
                            } else if sec.flags & SHF_WRITE == 0 {
                                header.grow_rodata
                            } else {
                                header.grow_data
                            };
                            Some((Resolved::Address(region[0] + region[2] + sym.value), None))
                        } else {
                            return Err("relocation references unplaced local section".to_string());
                        }
                    } else if sym.shndx != SHN_UNDEF
                        && sym.shndx != SHN_ABS
                        && let Some(base) = sec_addrs[oi].get(sym.shndx as usize).copied().flatten()
                    {
                        Some((Resolved::Address(base + sym.value), None))
                    } else {
                        let (base_name, version) = split_version(sym.name);
                        if version.is_empty()
                            && let Some(&addr) = local_defs.get(base_name)
                        {
                            Some((Resolved::Address(addr), None))
                        } else if let Some(rec) = state.symbol(base_name, version)
                            && rec.kind != SYMBOL_UNPLACED
                            && rec.kind != SYMBOL_UNDEFINED
                        {
                            let r = match rec.kind {
                                SYMBOL_DEFINED => Resolved::Address(rec.value),
                                SYMBOL_ABSOLUTE => Resolved::Absolute(rec.value),
                                SYMBOL_SHARED => Resolved::Shared {
                                    plt: rec.plt,
                                    dynsym: rec.dynsym,
                                },
                                _ => Resolved::Zero,
                            };
                            Some((r, Some(rec)))
                        } else if version.is_empty()
                            && let Some((addr, got, got_off)) = state.address(base_name)
                        {
                            let rec = SymbolRecord {
                                hash: symbol_key(base_name, b""),
                                check: symbol_check(base_name, b""),
                                kind: SYMBOL_DEFINED,
                                value: addr,
                                plt: 0,
                                dynsym: NONE,
                                got,
                                tls_gd: NONE,
                                tp_off: NONE,
                                got_offset: got_off,
                            };
                            Some((Resolved::Address(addr), Some(rec)))
                        } else if version.is_empty() {
                            reloc_misses.push((oi, r_sym, base_name));
                            None
                        } else if sym.bind == STB_WEAK {
                            Some((Resolved::Zero, None))
                        } else {
                            return Err(format!("unresolved symbol '{}'", String::from_utf8_lossy(sym.name)));
                        }
                    };
                    sym_resolve_cache[oi][r_sym] = resolved;
                }
            }
        }
        if !reloc_misses.is_empty() {
            let miss_names: Vec<&[u8]> = reloc_misses.iter().map(|&(_, _, n)| n).collect();
            let batch = symtab.resolve_batch(image_path, &miss_names);
            for ((oi, r_sym, _), (exact, v0_addrs)) in reloc_misses.into_iter().zip(batch) {
                let sym = &objs[oi].symbols[r_sym];
                if let Some(addr) = exact {
                    sym_resolve_cache[oi][r_sym] = Some((Resolved::Address(addr), None));
                } else if let Some(&addr) = v0_addrs.first() {
                    sym_resolve_cache[oi][r_sym] = Some((Resolved::Address(addr), None));
                } else if sym.bind == STB_WEAK {
                    sym_resolve_cache[oi][r_sym] = Some((Resolved::Zero, None));
                } else {
                    return Err(format!("unresolved symbol '{}'", String::from_utf8_lossy(sym.name)));
                }
            }
        }

        for (oi, obj) in objs.iter().enumerate() {
            for rela_sec in &obj.sections {
                if rela_sec.kind != SHT_RELA {
                    continue;
                }
                let target_idx = rela_sec.info as usize;
                let Some(write_idx) = sec_write_idx[oi].get(target_idx).copied().flatten() else {
                    continue;
                };
                let target_base = sec_addrs[oi][target_idx].unwrap();
                let writable = writable_sec[oi][target_idx];
                let es = (rela_sec.entsize as usize).max(24);
                let count = rela_sec.data.len() / es;

                for r in 0..count {
                    let rb = r * es;
                    let r_offset = u64_at(rela_sec.data, rb);
                    let r_info = u64_at(rela_sec.data, rb + 8);
                    let r_addend = i64_at(rela_sec.data, rb + 16);
                    let r_sym = (r_info >> 32) as usize;
                    let r_type = (r_info & 0xffff_ffff) as u32;
                    if r_type == R_X86_64_NONE {
                        continue;
                    }
                    let (resolved, record) = sym_resolve_cache[oi][r_sym].ok_or("unresolved reloc symbol")?;

                    let place = target_base + r_offset;
                    let at = r_offset as usize;
                    let bytes = &mut grow_writes[write_idx].1;
                    let s = match resolved {
                        Resolved::Address(v) | Resolved::Absolute(v) => v,
                        Resolved::Shared { plt, .. } => plt,
                        Resolved::Zero => 0,
                    } as i64;
                    let a = r_addend;
                    let p = place as i64;
                    let is_shared_sym = matches!(resolved, Resolved::Shared { .. });

                    match r_type {
                        R_X86_64_64 => match resolved {
                            Resolved::Address(_) => {
                                if !writable {
                                    return Err("R_X86_64_64 in read-only section".to_string());
                                }
                                let val = s.wrapping_add(a);
                                dyn_relative.push((place, R_X86_64_RELATIVE as u64, val));
                                put_u64(bytes, at, val as u64);
                            }
                            Resolved::Shared { dynsym, .. } => {
                                if !writable || dynsym == NONE {
                                    return Err("R_X86_64_64 shared in read-only section".to_string());
                                }
                                dyn_other.push((place, ((dynsym as u64) << 32) | R_X86_64_64 as u64, a));
                                put_u64(bytes, at, 0);
                            }
                            _ => {
                                put_u64(bytes, at, s.wrapping_add(a) as u64);
                            }
                        },
                        R_X86_64_PC32 | R_X86_64_PLT32 => {
                            let target_s = if is_shared_sym && s == 0 {
                                let Resolved::Shared { dynsym, .. } = resolved else {
                                    return Err("shared symbol without PLT".to_string());
                                };
                                if dynsym == NONE {
                                    return Err("shared symbol without PLT or dynsym".to_string());
                                }
                                if let Some(&stub) = plt_assigned.get(&dynsym) {
                                    stub as i64
                                } else {
                                    let got_addr = alloc_got(
                                        record,
                                        Resolved::Shared { plt: 0, dynsym },
                                        &mut got_used,
                                        &mut assigned_got,
                                        &mut new_got_slots,
                                    )? as u64;
                                    let off = align_up(header.grow_text[2], PLT_STUB_BYTES);
                                    if off + PLT_STUB_BYTES > header.grow_text[1] {
                                        return Err("growth text full for PLT stub".to_string());
                                    }
                                    header.grow_text[2] = off + PLT_STUB_BYTES;
                                    let stub = header.grow_text[0] + off;
                                    plt_assigned.insert(dynsym, stub);
                                    new_plts.push((stub, got_addr));
                                    stub as i64
                                }
                            } else {
                                s
                            };
                            write_i32(bytes, at, target_s.wrapping_add(a).wrapping_sub(p))?;
                        }
                        R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                            let local = matches!(resolved, Resolved::Address(_));
                            let direct_delta = s.wrapping_add(a).wrapping_sub(p);
                            if !relax_gotpcrel(r_type, bytes, at, direct_delta, local) {
                                let got = alloc_got(record, resolved, &mut got_used, &mut assigned_got, &mut new_got_slots)?;
                                write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))?;
                            }
                        }
                        R_X86_64_32 | R_X86_64_32S => {
                            if !matches!(resolved, Resolved::Absolute(_) | Resolved::Zero) {
                                return Err("R_X86_64_32 on non-absolute symbol".to_string());
                            }
                            let v = s.wrapping_add(a);
                            if r_type == R_X86_64_32 {
                                let u = u32::try_from(v).map_err(|_| "R_X86_64_32 overflow")?;
                                put_u32(bytes, at, u);
                            } else {
                                write_i32(bytes, at, v)?;
                            }
                        }
                        R_X86_64_PC64 if !is_shared_sym => {
                            put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(p) as u64);
                        }
                        R_X86_64_TLSGD => {
                            let got = if let Some(rec) = record
                                && rec.tls_gd != NONE
                                && rec.tls_gd < header.got_slots
                            {
                                (header.got_start + rec.tls_gd as u64 * GOT_ENTRY_BYTES) as i64
                            } else {
                                let id = match (record, resolved) {
                                    (Some(rec), _) => (rec.hash, rec.check),
                                    (None, Resolved::Address(addr)) => (0, addr),
                                    _ => return Err("TLSGD slot missing".to_string()),
                                };
                                let key = (id.0, id.1, true);
                                let slot = if let Some(&s_idx) = tls_assigned.get(&key) {
                                    s_idx
                                } else {
                                    let s_idx = got_used;
                                    if s_idx + 2 > header.got_capacity {
                                        return Err("GOT capacity exhausted for TLSGD".to_string());
                                    }
                                    got_used = s_idx + 2;
                                    tls_assigned.insert(key, s_idx);
                                    new_tls_slots.push((s_idx, resolved, true));
                                    s_idx
                                };
                                (header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64
                            };
                            write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))?;
                        }
                        R_X86_64_TLSLD => {
                            let slot = if tls_ld_slot != NONE {
                                tls_ld_slot
                            } else {
                                let s_idx = got_used;
                                if s_idx + 2 > header.got_capacity {
                                    return Err("GOT capacity exhausted for TLSLD".to_string());
                                }
                                got_used = s_idx + 2;
                                tls_ld_slot = s_idx;
                                new_tls_ld = Some(s_idx);
                                s_idx
                            };
                            let got = (header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64;
                            write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))?;
                        }
                        R_X86_64_GOTTPOFF => {
                            let got = if let Some(rec) = record
                                && rec.tp_off != NONE
                                && rec.tp_off < header.got_slots
                            {
                                (header.got_start + rec.tp_off as u64 * GOT_ENTRY_BYTES) as i64
                            } else {
                                let id = match (record, resolved) {
                                    (Some(rec), _) => (rec.hash, rec.check),
                                    (None, Resolved::Address(addr)) => (0, addr),
                                    _ => return Err("GOTTPOFF slot missing".to_string()),
                                };
                                let key = (id.0, id.1, false);
                                let slot = if let Some(&s_idx) = tls_assigned.get(&key) {
                                    s_idx
                                } else {
                                    let s_idx = got_used;
                                    if s_idx + 1 > header.got_capacity {
                                        return Err("GOT capacity exhausted for GOTTPOFF".to_string());
                                    }
                                    got_used = s_idx + 1;
                                    tls_assigned.insert(key, s_idx);
                                    new_tls_slots.push((s_idx, resolved, false));
                                    s_idx
                                };
                                (header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64
                            };
                            write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))?;
                        }
                        R_X86_64_DTPOFF32 => {
                            write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(header.tls_start as i64))?;
                        }
                        R_X86_64_DTPOFF64 => {
                            put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(header.tls_start as i64) as u64);
                        }
                        R_X86_64_TPOFF32 if !is_shared_sym && !header.is_shared() => {
                            write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(header.tp_base as i64))?;
                        }
                        R_X86_64_GOTOFF64 => {
                            put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(header.got_start as i64) as u64);
                        }
                        R_X86_64_GOTPC32 => {
                            write_i32(bytes, at, (header.got_start as i64).wrapping_add(a).wrapping_sub(p))?;
                        }
                        R_X86_64_GOTPC64 => {
                            put_u64(bytes, at, (header.got_start as i64).wrapping_add(a).wrapping_sub(p) as u64);
                        }
                        R_X86_64_GOT32 => return Err("R_X86_64_GOT32 unsupported".to_string()),
                        other => return Err(format!("unsupported relocation type {other}")),
                    }
                }
            }
        }

        for (stub_addr, got_addr) in new_plts {
            let disp = got_addr as i64 - (stub_addr as i64 + 6);
            if !fits_i32(disp) {
                return Err("synthetic PLT stub displacement out of range".to_string());
            }
            let mut stub = [0xccu8; PLT_STUB_BYTES as usize];
            stub[0] = 0xff;
            stub[1] = 0x25;
            put_u32(&mut stub, 2, disp as i32 as u32);
            grow_writes.push((stub_addr, stub.to_vec()));
        }

        for (slot, resolved, got_offset) in new_got_slots {
            let at = header.got_start + slot as u64 * GOT_ENTRY_BYTES;
            let value = match resolved {
                Resolved::Address(v) => {
                    dyn_relative.push((at, R_X86_64_RELATIVE as u64, v as i64));
                    v
                }
                Resolved::Shared { dynsym, .. } => {
                    dyn_other.push((at, ((dynsym as u64) << 32) | R_X86_64_GLOB_DAT as u64, 0));
                    0
                }
                Resolved::Absolute(v) => v,
                Resolved::Zero => 0,
            };
            grow_writes.push((at, value.to_le_bytes().to_vec()));
            if got_offset != 0 {
                state_edits.push((got_offset, slot.to_le_bytes().to_vec()));
            }
        }

        let is_shared = header.is_shared();
        for (slot, resolved, gd) in new_tls_slots {
            let at = header.got_start + slot as u64 * GOT_ENTRY_BYTES;
            if gd {
                match resolved {
                    Resolved::Shared { dynsym, .. } => {
                        dyn_other.push((at, ((dynsym as u64) << 32) | R_X86_64_DTPMOD64 as u64, 0));
                        dyn_other.push((at + GOT_ENTRY_BYTES, ((dynsym as u64) << 32) | R_X86_64_DTPOFF64 as u64, 0));
                        grow_writes.push((at, vec![0u8; 16]));
                    }
                    Resolved::Address(value) => {
                        let offset = value.wrapping_sub(header.tls_start);
                        let mut pair = [0u8; 16];
                        if is_shared {
                            dyn_other.push((at, R_X86_64_DTPMOD64 as u64, 0));
                        } else {
                            pair[..8].copy_from_slice(&1u64.to_le_bytes());
                        }
                        pair[8..16].copy_from_slice(&offset.to_le_bytes());
                        grow_writes.push((at, pair.to_vec()));
                    }
                    _ => grow_writes.push((at, vec![0u8; 16])),
                }
            } else {
                match resolved {
                    Resolved::Shared { dynsym, .. } => {
                        dyn_other.push((at, ((dynsym as u64) << 32) | R_X86_64_TPOFF64 as u64, 0));
                        grow_writes.push((at, 0u64.to_le_bytes().to_vec()));
                    }
                    Resolved::Address(value) => {
                        if is_shared {
                            let offset = value.wrapping_sub(header.tls_start) as i64;
                            dyn_other.push((at, R_X86_64_TPOFF64 as u64, offset));
                            grow_writes.push((at, 0u64.to_le_bytes().to_vec()));
                        } else {
                            let offset = value.wrapping_sub(header.tp_base);
                            grow_writes.push((at, offset.to_le_bytes().to_vec()));
                        }
                    }
                    _ => grow_writes.push((at, 0u64.to_le_bytes().to_vec())),
                }
            }
        }

        if let Some(slot) = new_tls_ld {
            let at = header.got_start + slot as u64 * GOT_ENTRY_BYTES;
            let mut pair = [0u8; 16];
            if is_shared {
                dyn_other.push((at, R_X86_64_DTPMOD64 as u64, 0));
            } else {
                pair[..8].copy_from_slice(&1u64.to_le_bytes());
            }
            grow_writes.push((at, pair.to_vec()));
            header.tls_ld = slot;
        }
        header.got_slots = got_used;

        let new_dyn_count = (dyn_relative.len() + dyn_other.len()) as u64;
        if header.rela_used + new_dyn_count > header.rela_capacity {
            return Err("rela.dyn capacity exhausted".to_string());
        }
        let mut rela_writes: Vec<(u64, Vec<u8>)> = Vec::new();
        if new_dyn_count > 0 {
            let mut buf = Vec::with_capacity(new_dyn_count as usize * 24);
            for (off, info, add) in dyn_relative.iter().chain(dyn_other.iter()) {
                buf.extend_from_slice(&off.to_le_bytes());
                buf.extend_from_slice(&info.to_le_bytes());
                buf.extend_from_slice(&add.to_le_bytes());
            }
            let at = header.rela_dyn + header.rela_used * 24;
            rela_writes.push((at, buf));
            header.rela_used += new_dyn_count;
            if header.relasz_address != 0 {
                let total_bytes = header.rela_used * 24;
                rela_writes.push((header.relasz_address, total_bytes.to_le_bytes().to_vec()));
            }
        }

        if patched_symbols == 0 {
            return Ok(PatchReport {
                image_path: image_path.to_string(),
                patched_symbols: 0,
                bytes_written: 0,
            });
        }

        for (addr, data) in grow_writes.iter().chain(rela_writes.iter()) {
            if addr.checked_add(data.len() as u64).is_none_or(|end| end > header.output_bytes) {
                return Err("patch write falls outside binary".to_string());
            }
        }
        for (addr, jmp) in &trampolines {
            if addr.checked_add(jmp.len() as u64).is_none_or(|end| end > header.output_bytes) {
                return Err("trampoline write falls outside binary".to_string());
            }
        }

        let mut bytes_written = 0usize;
        let apply_to_file = |file: &File| -> Result<usize, String> {
            let mut written = 0usize;
            for (addr, data) in &grow_writes {
                file.write_all_at(data, *addr)
                    .map_err(|e| format!("write growth at {addr:#x}: {e}"))?;
                written += data.len();
            }
            for (addr, data) in &rela_writes {
                file.write_all_at(data, *addr)
                    .map_err(|e| format!("write rela at {addr:#x}: {e}"))?;
                written += data.len();
            }
            for (addr, jmp) in &trampolines {
                file.write_all_at(jmp, *addr)
                    .map_err(|e| format!("write trampoline at {addr:#x}: {e}"))?;
                written += jmp.len();
            }
            Ok(written)
        };

        let mut targets: Vec<&Path> = Vec::with_capacity(2 + extra_copies.len());
        targets.push(Path::new(&image_path));
        targets.push(binary);
        targets.extend_from_slice(extra_copies);
        let mut seen_inodes: Vec<(u64, u64)> = Vec::with_capacity(targets.len());
        for target_path in targets {
            let Ok(meta) = std::fs::metadata(target_path) else {
                continue;
            };
            if meta.len() != header.output_bytes {
                continue;
            }
            let key = (meta.dev(), meta.ino());
            if seen_inodes.contains(&key) {
                continue;
            }
            seen_inodes.push(key);
            let file = OpenOptions::new()
                .read(true)
                .write(true)
                .open(target_path)
                .map_err(|e| format!("open {} for patch: {e}", target_path.display()))?;
            let w = apply_to_file(&file)?;
            if bytes_written == 0 {
                bytes_written = w;
            }
        }
        if seen_inodes.is_empty() {
            return Err(format!("image {image_path} size mismatch or missing"));
        }

        drop(mapped_state);

        let new_id = file_identity(image_path)?;
        let state_rw = OpenOptions::new()
            .read(true)
            .write(true)
            .open(state_path)
            .map_err(|e| format!("open {state_path} for update: {e}"))?;
        let write_word = |slot: usize, val: u64| -> Result<(), String> {
            state_rw
                .write_all_at(&val.to_le_bytes(), (8 + slot * 8) as u64)
                .map_err(|e| format!("update state word {slot}: {e}"))
        };
        write_word(5, header.got_slots as u64)?;
        if new_tls_ld.is_some() {
            write_word(6, header.tls_ld as u64)?;
        }
        write_word(13, header.grow_text[2])?;
        write_word(16, header.grow_rodata[2])?;
        write_word(19, header.grow_data[2])?;
        write_word(23, header.rela_used)?;
        for (off, data) in &state_edits {
            state_rw
                .write_all_at(data, *off)
                .map_err(|e| format!("update state edit at {off}: {e}"))?;
        }
        let body = state_len - IDENTITY_BYTES;
        let mut id_bytes = [0u8; IDENTITY_BYTES];
        for (i, v) in new_id.iter().enumerate() {
            id_bytes[i * 8..(i + 1) * 8].copy_from_slice(&v.to_le_bytes());
        }
        state_rw
            .write_all_at(&id_bytes, body as u64)
            .map_err(|e| format!("update state identity: {e}"))?;

        Ok(PatchReport {
            image_path: image_path.to_string(),
            patched_symbols,
            bytes_written,
        })
    }
}
