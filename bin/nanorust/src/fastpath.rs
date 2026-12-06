use crate::direct::{Unit, Units};
use nanorust_front::patch;
use nanorust_front::splice::{DiskSources, Target, compile_bodies};
use nanorust_ir::Signature;
use nanorust_syntax::Edition;
use nanorust_syntax::crate_table;
use nanorust_syntax::identity::Change;
use std::collections::{BTreeSet, HashMap, HashSet};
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
    let prefix = format!("{crate_name}-");
    let mut best: Option<(SystemTime, PathBuf)> = None;
    for crate_entry in fs::read_dir(incremental).ok()?.flatten() {
        let name = crate_entry.file_name();
        if !name.to_string_lossy().starts_with(&prefix) {
            continue;
        }
        let crate_dir = crate_entry.path();
        let Ok(sessions) = fs::read_dir(&crate_dir) else { continue };
        for session in sessions.flatten() {
            let dir = session.path();
            let record = dir.join(SESSION_RECORD);
            let Ok(meta) = fs::metadata(&record) else { continue };
            let modified = meta.modified().unwrap_or(SystemTime::UNIX_EPOCH);
            if best.as_ref().is_none_or(|(best_time, _)| modified > *best_time) {
                best = Some((modified, dir));
            }
        }
    }
    best.map(|(_, dir)| dir)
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

fn binary_output_for_unit(unit: &Unit) -> Option<PathBuf> {
    for output in &unit.outputs {
        if output.ends_with(".d") || output.ends_with(".rlib") || output.ends_with(".rmeta") || output.ends_with(".o") {
            continue;
        }
        let path = PathBuf::from(output);
        if patch::find_state_for_binary(&path).is_ok() {
            return Some(path);
        }
    }
    for (from, _) in &unit.uplifts {
        let path = PathBuf::from(from);
        if patch::find_state_for_binary(&path).is_ok() {
            return Some(path);
        }
    }
    None
}

fn read_shards(session_dir: &Path) -> Vec<Vec<u8>> {
    let mut paths: Vec<PathBuf> = fs::read_dir(session_dir)
        .ok()
        .into_iter()
        .flatten()
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some(SHARD_EXTENSION))
        .collect();
    paths.sort();
    paths.into_iter().filter_map(|path| fs::read(&path).ok()).collect()
}

fn collect_reachable_crate_names(units: &Units, deps: &[Vec<usize>], start: usize) -> HashSet<String> {
    let mut visited = BTreeSet::new();
    let mut stack = vec![start];
    let mut names = HashSet::new();
    for sys in ["core", "alloc", "std", "proc_macro", "test"] {
        names.insert(sys.to_string());
    }
    while let Some(idx) = stack.pop() {
        if !visited.insert(idx) {
            continue;
        }
        let unit = &units.units[idx];
        if let Ok(inv) = nanorust::invocation::parse(&unit.argv[1..]) {
            names.insert(inv.crate_name);
            for ext in flag_values(&inv.args, "--extern") {
                if let Some((name, _)) = ext.split_once('=') {
                    let clean = name.rsplit(':').next().unwrap_or(name);
                    names.insert(clean.to_string());
                } else {
                    names.insert(ext.to_string());
                }
            }
        }
        for &dep in &deps[idx] {
            if !visited.contains(&dep) {
                stack.push(dep);
            }
        }
    }
    names
}

fn nrx_crate_prefix(path: &Path) -> Option<&str> {
    let stem = path.file_stem()?.to_str()?;
    let (name, _) = stem.rsplit_once('-')?;
    Some(name)
}

fn has_inline_always_near(source_path: &str, fn_name: &str) -> bool {
    let Ok(text) = fs::read_to_string(source_path) else {
        return false;
    };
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
    if !enabled() || root_dirty.len() != 1 || changes.is_empty() {
        return None;
    }
    if !changes.iter().all(|path| path.ends_with(".rs")) {
        return None;
    }
    let root_idx = *root_dirty.iter().next()?;
    let root_unit = &units.units[root_idx];
    if root_unit.is_build_script() {
        return None;
    }
    let root_inv = nanorust::invocation::parse(&root_unit.argv[1..]).ok()?;
    if is_test_build(&root_inv.args) || is_optimized(&root_inv.args) {
        return None;
    }
    let root_types = crate_types(&root_inv.args);
    if root_types.iter().any(|ct| ct == "proc-macro") {
        return None;
    }
    let incremental = root_inv.incremental.as_deref()?;
    let inc_path = PathBuf::from(resolve_path(incremental, &root_unit.cwd));
    let session_dir = latest_session(&inc_path, &root_inv.crate_name)?;
    let syntax_path = session_dir.join(SYNTAX_TABLE);
    let old_syntax = fs::read(&syntax_path).ok()?;
    let old_rec = crate_table::Record::parse(&old_syntax).ok()?;

    let is_root_bin = root_types.iter().any(|ct| ct == "bin") && all_dirty.len() == 1;
    let is_lib_edit = !is_root_bin;
    let mut bin_targets: Vec<(usize, PathBuf, Vec<PathBuf>, Option<PathBuf>)> = Vec::new();
    if is_root_bin {
        let bin_out = binary_output_for_unit(root_unit)?;
        let uplifts = root_unit.uplifts.iter().map(|(_, to)| PathBuf::from(to)).collect();
        bin_targets.push((root_idx, bin_out, uplifts, None));
    } else {
        for &idx in all_dirty {
            if idx == root_idx {
                continue;
            }
            let unit = &units.units[idx];
            if unit.is_build_script() {
                return None;
            }
            let inv = nanorust::invocation::parse(&unit.argv[1..]).ok()?;
            if is_test_build(&inv.args) || is_optimized(&inv.args) {
                return None;
            }
            let cts = crate_types(&inv.args);
            if cts.iter().any(|ct| ct == "proc-macro") {
                return None;
            }
            if cts.iter().any(|ct| ct == "bin" || ct == "cdylib") {
                let bin_out = binary_output_for_unit(unit)?;
                let uplifts = unit.uplifts.iter().map(|(_, to)| PathBuf::from(to)).collect();
                let bin_sess = inv
                    .incremental
                    .as_deref()
                    .map(|inc| PathBuf::from(resolve_path(inc, &unit.cwd)))
                    .and_then(|inc| latest_session(&inc, &inv.crate_name));
                bin_targets.push((idx, bin_out, uplifts, bin_sess));
            }
        }
        if bin_targets.is_empty() {
            return None;
        }
    }

    let edition = crate::neutral::edition_of(&root_inv.args);
    let root_file = resolve_path(&root_inv.source, &root_unit.cwd);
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

    let export_dir = target.join(EXPORT_DIRECTORY);
    let local_bytes = fs::read(session_dir.join(SESSION_RECORD)).ok()?;
    let local_meta = nanorust_export::Record::parse(&local_bytes).ok()?;
    let local_krate = local_meta.krate().to_string();
    let local_stable = local_meta.stable_crate_id();

    let reachable = collect_reachable_crate_names(units, deps, root_idx);
    let mut nrx_paths: Vec<PathBuf> = fs::read_dir(&export_dir)
        .ok()?
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("nrx"))
        .filter(|path| nrx_crate_prefix(path).is_none_or(|name| reachable.contains(name)))
        .collect();
    nrx_paths.sort();

    let local_shards = read_shards(&session_dir);
    let mut dep_bufs: Vec<Vec<u8>> = Vec::with_capacity(local_shards.len() + nrx_paths.len());
    dep_bufs.extend(local_shards);

    let loaded_deps: Vec<Vec<u8>> = std::thread::scope(|scope| {
        let handles: Vec<_> = nrx_paths.iter().map(|path| scope.spawn(move || fs::read(path).ok())).collect();
        handles.into_iter().filter_map(|h| h.join().ok().flatten()).collect()
    });
    let mut seen_crates: HashSet<(String, u64)> = HashSet::new();
    seen_crates.insert((local_krate, local_stable));
    for buf in loaded_deps {
        if let Ok(rec) = nanorust_export::Record::parse(&buf) {
            let key = (rec.krate().to_string(), rec.stable_crate_id());
            if seen_crates.insert(key) {
                dep_bufs.push(buf);
            }
        }
    }

    if is_lib_edit {
        for (_, _, _, bin_sess) in &bin_targets {
            if let Some(sess) = bin_sess.as_deref() {
                dep_bufs.extend(read_shards(sess));
                if let Ok(bin_rec) = fs::read(sess.join(SESSION_RECORD))
                    && let Ok(parsed) = nanorust_export::Record::parse(&bin_rec)
                    && seen_crates.insert((parsed.krate().to_string(), parsed.stable_crate_id()))
                {
                    dep_bufs.push(bin_rec);
                }
            }
        }
    }

    let local_static: &'static [u8] = Box::leak(local_bytes.into_boxed_slice());
    let deps_static: Vec<&'static [u8]> = dep_bufs
        .into_iter()
        .map(|buf| Box::leak(buf.into_boxed_slice()) as &'static [u8])
        .collect();
    let target_cfg = Target {
        record: local_static,
        deps: deps_static,
        panic_symbols: panics(&session_dir),
        cfg: Some(cfg_from_args(&root_inv.args)),
        overflow_checks: overflow_checks_from_args(&root_inv.args),
    };
    let splice = match compile_bodies(&table, &mut DiskSources, target_cfg, Some(&only)) {
        Ok(s) => s,
        Err(e) => {
            if trace {
                eprintln!("nanorust-fastpath: compile_bodies err: {e:?}");
            }
            return None;
        }
    };
    if !splice.refused.is_empty() || splice.bodies.is_empty() {
        if trace {
            for r in &splice.refused {
                eprintln!("nanorust-fastpath: refused {}: {:?}", r.0, r.1);
            }
        }
        return None;
    }

    let delta_obj = match patch::compile_object(&splice.module) {
        Ok(o) => o,
        Err(e) => {
            if trace {
                eprintln!("nanorust-fastpath: codegen err: {e}");
            }
            return None;
        }
    };
    let mut total_symbols = 0usize;
    let mut total_bytes = 0usize;
    for (_, bin_out, uplifts, _) in &bin_targets {
        let extra_refs: Vec<&Path> = uplifts.iter().map(PathBuf::as_path).collect();
        let report = match patch::patch_binary_with(&delta_obj, bin_out, &extra_refs, !is_lib_edit) {
            Ok(r) => r,
            Err(e) => {
                if trace {
                    eprintln!("nanorust-fastpath: patch err ({}): {e}", bin_out.display());
                }
                return None;
            }
        };
        total_symbols += report.patched_symbols;
        total_bytes += report.bytes_written;
    }
    if total_symbols == 0 {
        if trace {
            eprintln!("nanorust-fastpath: decline: 0 symbols patched");
        }
        return None;
    }

    let _ = crate::store::write_atomic(&syntax_path, &new_syntax, 0o644);
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    Some((
        LivePatchReport {
            units: all_dirty.len(),
            symbols: total_symbols,
            bytes: total_bytes,
            elapsed_ms,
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
    let local_bytes = fs::read(session.join(SESSION_RECORD)).map_err(|e| e.to_string())?;
    let mut dep_bufs = read_shards(session);
    if let Ok(entries) = fs::read_dir(export_dir) {
        for entry in entries.flatten() {
            let path = entry.path();
            if path.extension().and_then(|ext| ext.to_str()) == Some("nrx")
                && let Ok(bytes) = fs::read(&path)
            {
                dep_bufs.push(bytes);
            }
        }
    }
    let table = crate_table::build(root_file, Edition::E2024, "", &mut DiskSources).map_err(|e| format!("{e:?}"))?;
    let only = resolve_changed_keys(&table, changed);
    let local: &'static [u8] = Box::leak(local_bytes.into_boxed_slice());
    let deps: Vec<&'static [u8]> = dep_bufs
        .into_iter()
        .map(|buf| Box::leak(buf.into_boxed_slice()) as &'static [u8])
        .collect();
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
