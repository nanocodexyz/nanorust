use crate::{enforce_strict_cold, nrx, rlib};
use nanorust_front::macros::MacroEnv;
use nanorust_front::program::{ColdConfig, build_crate_with_deps_timed, expand_file_with_library, parse_file};
use nanorust_syntax::{Edition, File};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CrateKind {
    Lib,
    Bin,
}

#[derive(Clone, Debug)]
pub struct GraphNode {
    pub id: usize,
    pub package_name: String,
    pub crate_name: String,
    pub kind: CrateKind,
    pub manifest_dir: PathBuf,
    pub root: PathBuf,
    pub edition: Edition,
    pub deps: Vec<usize>,
}

#[derive(Clone, Debug)]
pub struct WorkspaceGraph {
    pub root: PathBuf,
    pub nodes: Vec<GraphNode>,
    pub levels: Vec<Vec<usize>>,
}

#[derive(Clone, Debug, Default)]
struct WorkspaceDepSpec {
    path: Option<PathBuf>,
    package: Option<String>,
}

#[derive(Clone, Debug, Default)]
struct WorkspaceManifest {
    members: Vec<String>,
    exclude: Vec<String>,
    edition: Option<Edition>,
    deps: BTreeMap<String, WorkspaceDepSpec>,
    has_package: bool,
}

#[derive(Clone, Debug)]
struct MemberDepRef {
    key: String,
    path: Option<String>,
    workspace: bool,
    package: Option<String>,
}

#[derive(Clone, Debug, Default)]
struct MemberManifest {
    package_name: Option<String>,
    edition: Option<Edition>,
    edition_workspace: bool,
    lib_name: Option<String>,
    lib_path: Option<String>,
    bins: Vec<(Option<String>, Option<String>)>,
    deps: Vec<MemberDepRef>,
}

#[derive(Clone, Debug)]
struct NodeOutcome {
    node_id: usize,
    crate_name: String,
    ok: bool,
    bodies: usize,
    checked: usize,
    lowered: usize,
    funcs: usize,
    sig_err: usize,
    refused: usize,
    rlib_bytes: usize,
    nrx_bytes: usize,
    obj_bytes: usize,
    elapsed_ms: f64,
    error: Option<String>,
    nrx_leak: Option<&'static [u8]>,
}

pub fn run_compile_graph(args: &[String]) -> ExitCode {
    let mut workspace_arg: Option<PathBuf> = None;
    let mut dep_paths: Vec<PathBuf> = Vec::new();
    let mut packages: Vec<String> = Vec::new();
    let mut emit_dir: Option<PathBuf> = None;
    let mut emit_obj = false;
    let mut strict = std::env::var("NANORUST_FRONT_STRICT").ok().as_deref() == Some("1");
    let mut plan_only = false;
    let mut verbose = false;
    let mut jobs = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--deps" => {
                i += 1;
                if let Some(p) = args.get(i) {
                    dep_paths.push(PathBuf::from(p));
                }
            }
            "-p" | "--package" => {
                i += 1;
                if let Some(p) = args.get(i) {
                    packages.push(p.clone());
                }
            }
            "--jobs" => {
                i += 1;
                if let Some(val) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    jobs = val.max(1);
                }
            }
            "--emit-dir" => {
                i += 1;
                emit_dir = args.get(i).map(PathBuf::from);
            }
            "--emit-obj" => emit_obj = true,
            "--strict" => strict = true,
            "--plan" | "--dry-run" => plan_only = true,
            "-v" | "--verbose" => verbose = true,
            other if !other.starts_with('-') => {
                if workspace_arg.is_none() {
                    workspace_arg = Some(PathBuf::from(other));
                } else {
                    eprintln!("compile-graph: unexpected argument {other}");
                    return ExitCode::from(2);
                }
            }
            other => {
                eprintln!("compile-graph: unknown flag {other}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let workspace_path = workspace_arg.unwrap_or_else(|| PathBuf::from("."));
    let graph = match load_workspace_graph(&workspace_path, &packages) {
        Ok(g) => g,
        Err(err) => {
            if strict {
                panic!("strict compile-graph failed: {err}");
            }
            eprintln!("compile-graph: {err}");
            return ExitCode::from(1);
        }
    };

    if plan_only {
        println!(
            "compile-graph plan root={} crates={} levels={}",
            graph.root.display(),
            graph.nodes.len(),
            graph.levels.len()
        );
        for (lvl_idx, level) in graph.levels.iter().enumerate() {
            let mut entries = Vec::with_capacity(level.len());
            for &id in level {
                let node = &graph.nodes[id];
                let kind_tag = match node.kind {
                    CrateKind::Lib => "lib",
                    CrateKind::Bin => "bin",
                };
                if node.deps.is_empty() {
                    entries.push(format!("{}({kind_tag})", node.crate_name));
                } else {
                    let dep_names: Vec<&str> = node.deps.iter().map(|&d| graph.nodes[d].crate_name.as_str()).collect();
                    entries.push(format!("{}({kind_tag})[{}]", node.crate_name, dep_names.join(",")));
                }
            }
            println!("  level {lvl_idx}: {}", entries.join(" "));
        }
        return ExitCode::SUCCESS;
    }

    if let Some(dir) = &emit_dir
        && let Err(err) = std::fs::create_dir_all(dir)
    {
        if strict {
            panic!("strict compile-graph failed: create emit dir {}: {err}", dir.display());
        }
        eprintln!("compile-graph: create emit dir {}: {err}", dir.display());
        return ExitCode::from(1);
    }

    if strict {
        ColdConfig::set_strict_no_fallback(true);
    }

    dep_paths.sort();
    let base_deps = collect_dep_records(&dep_paths);
    let transitive_deps = compute_transitive_deps(&graph.nodes);

    let total_start = Instant::now();
    let mut emitted_nrx: Vec<Option<&'static [u8]>> = vec![None; graph.nodes.len()];
    let mut total_compiled = 0usize;
    let mut total_failed = 0usize;
    let mut total_bodies = 0usize;
    let mut total_checked = 0usize;
    let mut total_lowered = 0usize;
    let mut total_funcs = 0usize;
    let mut total_sig_err = 0usize;
    let mut total_refused = 0usize;
    let mut total_rlib_bytes = 0usize;
    let mut total_nrx_bytes = 0usize;
    let mut total_obj_bytes = 0usize;

    for (lvl_idx, level) in graph.levels.iter().enumerate() {
        let level_start = Instant::now();
        let next = AtomicUsize::new(0);
        let abort = AtomicBool::new(false);
        let slots: Vec<Mutex<Option<NodeOutcome>>> = (0..level.len()).map(|_| Mutex::new(None)).collect();
        let worker_count = jobs.min(level.len()).max(1);
        let emitted_ref = &emitted_nrx;
        let base_ref = &base_deps;
        let trans_ref = &transitive_deps;
        let nodes_ref = &graph.nodes;
        let emit_dir_ref = emit_dir.as_deref();

        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(|| {
                    loop {
                        if strict && abort.load(Ordering::Acquire) {
                            break;
                        }
                        let slot = next.fetch_add(1, Ordering::Relaxed);
                        if slot >= level.len() {
                            break;
                        }
                        let node_id = level[slot];
                        let node = &nodes_ref[node_id];
                        let outcome = compile_graph_node(
                            node,
                            nodes_ref,
                            &trans_ref[node_id],
                            base_ref,
                            emitted_ref,
                            emit_dir_ref,
                            emit_obj,
                            strict,
                            &abort,
                        );
                        *slots[slot].lock().expect("slot lock") = Some(outcome);
                    }
                });
            }
        });

        let mut level_ok = 0usize;
        let mut level_fail = 0usize;
        for slot in slots {
            let Some(outcome) = slot.into_inner().expect("slot into_inner") else {
                continue;
            };
            if outcome.ok {
                level_ok += 1;
                total_compiled += 1;
                total_bodies += outcome.bodies;
                total_checked += outcome.checked;
                total_lowered += outcome.lowered;
                total_funcs += outcome.funcs;
                total_sig_err += outcome.sig_err;
                total_refused += outcome.refused;
                total_rlib_bytes += outcome.rlib_bytes;
                total_nrx_bytes += outcome.nrx_bytes;
                total_obj_bytes += outcome.obj_bytes;
                emitted_nrx[outcome.node_id] = outcome.nrx_leak;
                if verbose {
                    println!(
                        "  [L{lvl_idx}] ok {} bodies={} lowered={} funcs={} sig_err={} refused={} rlib={}B nrx={}B obj={}B {:.1}ms",
                        outcome.crate_name,
                        outcome.bodies,
                        outcome.lowered,
                        outcome.funcs,
                        outcome.sig_err,
                        outcome.refused,
                        outcome.rlib_bytes,
                        outcome.nrx_bytes,
                        outcome.obj_bytes,
                        outcome.elapsed_ms
                    );
                }
            } else {
                level_fail += 1;
                total_failed += 1;
                let msg = outcome.error.unwrap_or_else(|| "unknown error".to_string());
                if strict {
                    panic!("strict compile-graph failed on crate {}: {msg}", outcome.crate_name);
                }
                eprintln!("  [L{lvl_idx}] fail {}: {msg}", outcome.crate_name);
            }
        }
        if verbose {
            println!(
                "level {lvl_idx}: crates={} ok={} fail={} {:.1}ms",
                level.len(),
                level_ok,
                level_fail,
                level_start.elapsed().as_secs_f64() * 1e3
            );
        }
    }

    let total_ms = total_start.elapsed().as_secs_f64() * 1e3;
    println!(
        "compile-graph levels={} crates={} compiled={} failed={} strict={} jobs={} bodies={} checked={} lowered={} funcs={} sig_err={} refused={} rlib_bytes={} nrx_bytes={} obj_bytes={} total={total_ms:.1}ms",
        graph.levels.len(),
        graph.nodes.len(),
        total_compiled,
        total_failed,
        strict,
        jobs,
        total_bodies,
        total_checked,
        total_lowered,
        total_funcs,
        total_sig_err,
        total_refused,
        total_rlib_bytes,
        total_nrx_bytes,
        total_obj_bytes
    );

    if total_failed > 0 { ExitCode::from(1) } else { ExitCode::SUCCESS }
}

#[allow(clippy::too_many_arguments)]
fn compile_graph_node(
    node: &GraphNode,
    all_nodes: &[GraphNode],
    transitive_dep_ids: &[usize],
    base_deps: &[&'static [u8]],
    emitted_nrx: &[Option<&'static [u8]>],
    emit_dir: Option<&Path>,
    emit_obj: bool,
    strict: bool,
    abort: &AtomicBool,
) -> NodeOutcome {
    let started = Instant::now();
    let source = match std::fs::read_to_string(&node.root) {
        Ok(s) => s,
        Err(err) => {
            let msg = format!("read {}: {err}", node.root.display());
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return fail_outcome(node, started, msg);
        }
    };

    if strict {
        let mut check_file = File::default();
        if let Some(err) = check_file.parse(&source, node.edition) {
            let msg = format!("parse {}: {err:?}", node.root.display());
            abort.store(true, Ordering::Release);
            panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
        }
    }

    let cfg = default_host_cfg();
    let env_vars = discover_cargo_env(&node.root);
    let root_str = node.root.to_string_lossy().into_owned();
    let disk_read = |p: &str| std::fs::read(p).ok();
    let menv = MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };

    let mut macro_lib = nanorust_syntax::expand::Library::default();
    let mut preloaded = HashMap::new();
    if let Some(root_dir) = node.root.parent() {
        let mut stack = vec![root_dir.to_path_buf()];
        let mut raw_files = Vec::new();
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
            paths.sort();
            for p in paths {
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().and_then(|e| e.to_str()) == Some("rs")
                    && let Ok(text) = std::fs::read_to_string(&p)
                {
                    if strict {
                        let mut check_file = File::default();
                        if let Some(err) = check_file.parse(&text, node.edition) {
                            let msg = format!("parse {}: {err:?}", p.display());
                            abort.store(true, Ordering::Release);
                            panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
                        }
                    }
                    if text.contains("macro_rules!") {
                        let rel = p.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                        let module = nanorust_syntax::expand::module_of(rel);
                        macro_lib.add_crate_source_edition("crate", &module, &text, node.edition);
                    }
                    if p != node.root {
                        raw_files.push((p, text));
                    }
                }
            }
        }
        let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
        for (p, text) in raw_files {
            let ps = p.to_string_lossy().into_owned();
            let sf = if lib_ref.is_none()
                && !text.contains("include!")
                && !text.contains("macro_rules!")
                && !text.contains("thread_local!")
                && let Ok(parsed) = parse_file(&ps, text.clone())
            {
                parsed
            } else {
                expand_file_with_library(&ps, &text, node.edition, true, Some(&cfg), &menv, lib_ref)
            };
            preloaded.insert(p, sf);
        }
    }

    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let root = expand_file_with_library(&root_str, &source, node.edition, true, Some(&cfg), &menv, lib_ref);
    let cfg_clone = cfg.clone();
    let env_clone = env_vars.clone();
    let edition = node.edition;
    let mut load = |parent: &str, name: &str, _: &str| {
        let parent_path = Path::new(parent);
        let dir = parent_path.parent()?;
        let stem = parent_path.file_stem()?.to_str()?;
        let mut candidates = Vec::new();
        if matches!(stem, "lib" | "main" | "mod") {
            candidates.push(dir.join(format!("{name}.rs")));
            candidates.push(dir.join(name).join("mod.rs"));
        } else {
            candidates.push(dir.join(stem).join(format!("{name}.rs")));
            candidates.push(dir.join(stem).join(name).join("mod.rs"));
        }
        for candidate in candidates {
            if let Some(sf) = preloaded.remove(&candidate) {
                return Some(sf);
            }
            if let Ok(text) = std::fs::read_to_string(&candidate) {
                let ps = candidate.to_string_lossy().into_owned();
                let mod_read = |p: &str| std::fs::read(p).ok();
                let mod_env = MacroEnv {
                    env: Some(&env_clone),
                    read_file: Some(&mod_read),
                };
                return Some(expand_file_with_library(
                    &ps,
                    &text,
                    edition,
                    true,
                    Some(&cfg_clone),
                    &mod_env,
                    lib_ref,
                ));
            }
        }
        None
    };

    let mut deps: Vec<&'static [u8]> = Vec::with_capacity(base_deps.len() + transitive_dep_ids.len());
    deps.extend_from_slice(base_deps);
    let mut dep_entries: Vec<(&str, usize)> = transitive_dep_ids
        .iter()
        .map(|&dep_id| (all_nodes[dep_id].crate_name.as_str(), dep_id))
        .collect();
    dep_entries.sort();
    for (_, dep_id) in dep_entries {
        if let Some(bytes) = emitted_nrx[dep_id] {
            deps.push(bytes);
        } else if strict {
            abort.store(true, Ordering::Release);
            panic!(
                "strict compile-graph missing emitted .nrx for upstream dependency {} of {}",
                all_nodes[dep_id].crate_name, node.crate_name
            );
        }
    }

    let config = ColdConfig {
        crate_name: node.crate_name.clone(),
        cfg: Some(cfg),
        overflow_checks: true,
        panic_symbols: BTreeMap::new(),
        workspace_deps: Vec::new(),
    };

    let mut built = match build_crate_with_deps_timed(root, &mut load, deps, config) {
        Ok((built, _)) => built,
        Err(err) => {
            let msg = format!("front error: {err:?}");
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return fail_outcome(node, started, msg);
        }
    };

    if strict {
        if built.signature_errors > 0 || !built.refused.is_empty() {
            abort.store(true, Ordering::Release);
        }
        enforce_strict_cold(&node.crate_name, &built);
    }

    let obj = match nanorust_front::patch::compile_object(&built.module) {
        Ok(obj) => obj,
        Err(err) => {
            let msg = format!("codegen error: {err}");
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return fail_outcome(node, started, msg);
        }
    };

    let rlib_bytes = rlib::package_rlib(&node.crate_name, &obj);
    let nrx_bytes = nrx::emit_nrx(&node.crate_name, &mut built);
    if let Err(err) = nanorust_export::Record::parse(&nrx_bytes) {
        abort.store(true, Ordering::Release);
        panic!("compile-graph produced invalid .nrx for {}: {err:?}", node.crate_name);
    }

    if let Some(dir) = emit_dir {
        let stem = if node.kind == CrateKind::Bin {
            node.package_name.replace('-', "_")
        } else {
            node.crate_name.clone()
        };
        let rlib_path = dir.join(format!("lib{stem}.rlib"));
        let nrx_path = dir.join(format!("{stem}.nrx"));
        if let Err(err) = std::fs::write(&rlib_path, &rlib_bytes) {
            let msg = format!("write {}: {err}", rlib_path.display());
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return fail_outcome(node, started, msg);
        }
        if let Err(err) = std::fs::write(&nrx_path, &nrx_bytes) {
            let msg = format!("write {}: {err}", nrx_path.display());
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return fail_outcome(node, started, msg);
        }
        if emit_obj {
            let obj_path = dir.join(format!("{}.o", node.crate_name));
            if let Err(err) = std::fs::write(&obj_path, &obj) {
                let msg = format!("write {}: {err}", obj_path.display());
                if strict {
                    abort.store(true, Ordering::Release);
                    panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
                }
                return fail_outcome(node, started, msg);
            }
        }
    }

    let nrx_len = nrx_bytes.len();
    let nrx_leak: &'static [u8] = Box::leak(nrx_bytes.into_boxed_slice());

    NodeOutcome {
        node_id: node.id,
        crate_name: node.crate_name.clone(),
        ok: true,
        bodies: built.bodies,
        checked: built.checked,
        lowered: built.lowered,
        funcs: built.module.funcs.len(),
        sig_err: built.signature_errors,
        refused: built.refused.len(),
        rlib_bytes: rlib_bytes.len(),
        nrx_bytes: nrx_len,
        obj_bytes: obj.len(),
        elapsed_ms: started.elapsed().as_secs_f64() * 1e3,
        error: None,
        nrx_leak: Some(nrx_leak),
    }
}

fn fail_outcome(node: &GraphNode, started: Instant, msg: String) -> NodeOutcome {
    NodeOutcome {
        node_id: node.id,
        crate_name: node.crate_name.clone(),
        ok: false,
        bodies: 0,
        checked: 0,
        lowered: 0,
        funcs: 0,
        sig_err: 0,
        refused: 0,
        rlib_bytes: 0,
        nrx_bytes: 0,
        obj_bytes: 0,
        elapsed_ms: started.elapsed().as_secs_f64() * 1e3,
        error: Some(msg),
        nrx_leak: None,
    }
}

fn collect_dep_records(dep_paths: &[PathBuf]) -> Vec<&'static [u8]> {
    let mut files: Vec<PathBuf> = Vec::new();
    for path in dep_paths {
        if path.is_dir() {
            if let Ok(entries) = std::fs::read_dir(path) {
                for entry in entries.flatten() {
                    let p = entry.path();
                    if p.extension().and_then(|e| e.to_str()) == Some("nrx") {
                        files.push(p);
                    }
                }
            }
        } else if path.is_file() {
            files.push(path.clone());
        }
    }
    files.sort();
    files.dedup();
    let mut records = Vec::with_capacity(files.len());
    for file in files {
        if let Some(bytes) = nanorust_front::import::map_file(&file) {
            records.push(bytes);
        }
    }
    records
}

fn default_host_cfg() -> Vec<(String, Option<String>)> {
    let mut cfg: Vec<(String, Option<String>)> = ["unix", "debug_assertions", "overflow_checks"]
        .iter()
        .map(|name| (name.to_string(), None))
        .collect();
    for (name, value) in [
        ("target_os", std::env::consts::OS),
        ("target_family", std::env::consts::FAMILY),
        ("target_arch", std::env::consts::ARCH),
        ("target_pointer_width", "64"),
        ("target_endian", "little"),
        ("panic", "unwind"),
    ] {
        cfg.push((name.to_string(), Some(value.to_string())));
    }
    cfg
}

fn discover_cargo_env(root_path: &Path) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let mut dir = root_path.parent();
    while let Some(d) = dir {
        let manifest = d.join("Cargo.toml");
        if manifest.is_file() {
            if let Ok(canon) = std::fs::canonicalize(d) {
                map.insert("CARGO_MANIFEST_DIR".to_string(), canon.to_string_lossy().into_owned());
            }
            if let Ok(text) = std::fs::read_to_string(&manifest) {
                let mut in_pkg = false;
                for raw in text.lines() {
                    let t = strip_toml_comment(raw).trim();
                    if t.starts_with('[') {
                        in_pkg = t == "[package]";
                        continue;
                    }
                    if in_pkg && let Some((k, v)) = t.split_once('=') {
                        let k = k.trim();
                        if let Some(val) = unquote_toml_str(v) {
                            match k {
                                "name" => {
                                    map.insert("CARGO_PKG_NAME".to_string(), val);
                                }
                                "version" => {
                                    map.insert("CARGO_PKG_VERSION".to_string(), val);
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            break;
        }
        dir = d.parent();
    }
    map
}

pub fn load_workspace_graph(path: &Path, filter_packages: &[String]) -> Result<WorkspaceGraph, String> {
    let manifest_path = if path.is_dir() {
        path.join("Cargo.toml")
    } else {
        path.to_path_buf()
    };
    let manifest_text = std::fs::read_to_string(&manifest_path).map_err(|e| format!("read {}: {e}", manifest_path.display()))?;
    let root_dir = manifest_path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .canonicalize()
        .unwrap_or_else(|_| manifest_path.parent().unwrap_or_else(|| Path::new(".")).to_path_buf());

    let ws = parse_workspace_manifest(&manifest_text, &root_dir);
    let mut member_dirs: BTreeSet<PathBuf> = BTreeSet::new();
    let mut excluded_dirs: BTreeSet<PathBuf> = BTreeSet::new();

    for pattern in &ws.exclude {
        for dir in expand_member_pattern(&root_dir, pattern) {
            excluded_dirs.insert(dir);
        }
    }

    if ws.members.is_empty() {
        if ws.has_package {
            member_dirs.insert(root_dir.clone());
        }
    } else {
        for pattern in &ws.members {
            for dir in expand_member_pattern(&root_dir, pattern) {
                if !excluded_dirs.contains(&dir) {
                    member_dirs.insert(dir);
                }
            }
        }
        if ws.has_package && !excluded_dirs.contains(&root_dir) {
            member_dirs.insert(root_dir.clone());
        }
    }

    if member_dirs.is_empty() {
        return Err(format!("no workspace members found in {}", manifest_path.display()));
    }

    let ws_edition = ws.edition.unwrap_or(Edition::E2024);
    let mut raw_members: Vec<(PathBuf, MemberManifest)> = Vec::with_capacity(member_dirs.len());
    for dir in member_dirs {
        let mpath = dir.join("Cargo.toml");
        let Ok(text) = std::fs::read_to_string(&mpath) else {
            continue;
        };
        let member = parse_member_manifest(&text);
        if member.package_name.is_none() {
            continue;
        }
        raw_members.push((dir, member));
    }

    let mut nodes: Vec<GraphNode> = Vec::with_capacity(raw_members.len());
    let mut parsed_deps: Vec<Vec<MemberDepRef>> = Vec::with_capacity(raw_members.len());

    for (dir, member) in raw_members {
        let Some(ref pkg_name) = member.package_name else {
            continue;
        };
        let edition = if member.edition_workspace {
            ws_edition
        } else {
            member.edition.unwrap_or(ws_edition)
        };
        let Some((kind, crate_name, root)) = resolve_member_target(&dir, pkg_name, &member) else {
            continue;
        };
        let pkg_name = pkg_name.clone();
        nodes.push(GraphNode {
            id: 0,
            package_name: pkg_name,
            crate_name,
            kind,
            manifest_dir: dir,
            root,
            edition,
            deps: Vec::new(),
        });
        parsed_deps.push(member.deps);
    }

    let mut order: Vec<usize> = (0..nodes.len()).collect();
    order.sort_by(|&a, &b| {
        nodes[a]
            .crate_name
            .cmp(&nodes[b].crate_name)
            .then_with(|| nodes[a].package_name.cmp(&nodes[b].package_name))
            .then_with(|| nodes[a].manifest_dir.cmp(&nodes[b].manifest_dir))
    });
    let mut sorted_nodes = Vec::with_capacity(nodes.len());
    let mut sorted_deps = Vec::with_capacity(parsed_deps.len());
    for (new_id, old_idx) in order.into_iter().enumerate() {
        let mut node = nodes[old_idx].clone();
        node.id = new_id;
        sorted_nodes.push(node);
        sorted_deps.push(parsed_deps[old_idx].clone());
    }

    let mut by_dir: BTreeMap<PathBuf, usize> = BTreeMap::new();
    let mut by_pkg: BTreeMap<String, usize> = BTreeMap::new();
    for node in &sorted_nodes {
        by_dir.insert(node.manifest_dir.clone(), node.id);
        by_pkg.insert(node.package_name.clone(), node.id);
    }

    for (idx, dep_refs) in sorted_deps.iter().enumerate() {
        let dir = &sorted_nodes[idx].manifest_dir;
        let mut resolved: BTreeSet<usize> = BTreeSet::new();
        for dep in dep_refs {
            if let Some(target_id) = resolve_dep_to_node(dir, dep, &ws.deps, &by_dir, &by_pkg)
                && target_id != idx
            {
                resolved.insert(target_id);
            }
        }
        sorted_nodes[idx].deps = resolved.into_iter().collect();
    }

    let final_nodes = if filter_packages.is_empty() {
        sorted_nodes
    } else {
        filter_subgraph(&sorted_nodes, filter_packages)?
    };

    let levels = topo_sort_levels(&final_nodes)?;
    Ok(WorkspaceGraph {
        root: root_dir,
        nodes: final_nodes,
        levels,
    })
}

fn filter_subgraph(nodes: &[GraphNode], wanted: &[String]) -> Result<Vec<GraphNode>, String> {
    let mut selected: BTreeSet<usize> = BTreeSet::new();
    let mut stack: Vec<usize> = Vec::new();
    for req in wanted {
        let req_ident = req.replace('-', "_");
        let found = nodes
            .iter()
            .find(|n| n.package_name == *req || n.crate_name == *req || n.crate_name == req_ident);
        let Some(node) = found else {
            return Err(format!("package {req:?} not found in workspace"));
        };
        if selected.insert(node.id) {
            stack.push(node.id);
        }
    }
    while let Some(id) = stack.pop() {
        for &dep in &nodes[id].deps {
            if selected.insert(dep) {
                stack.push(dep);
            }
        }
    }
    let old_to_new: BTreeMap<usize, usize> = selected.iter().enumerate().map(|(new_id, &old_id)| (old_id, new_id)).collect();
    let mut out = Vec::with_capacity(selected.len());
    for (new_id, &old_id) in selected.iter().enumerate() {
        let mut node = nodes[old_id].clone();
        node.id = new_id;
        node.deps = node.deps.iter().filter_map(|d| old_to_new.get(d).copied()).collect();
        node.deps.sort_unstable();
        node.deps.dedup();
        out.push(node);
    }
    Ok(out)
}

fn topo_sort_levels(nodes: &[GraphNode]) -> Result<Vec<Vec<usize>>, String> {
    let n = nodes.len();
    let mut in_degree = vec![0usize; n];
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
    for node in nodes {
        in_degree[node.id] = node.deps.len();
        for &dep in &node.deps {
            dependents[dep].push(node.id);
        }
    }

    let mut ready: Vec<usize> = (0..n).filter(|&i| in_degree[i] == 0).collect();
    sort_node_ids(&mut ready, nodes);

    let mut levels: Vec<Vec<usize>> = Vec::new();
    let mut scheduled = 0usize;
    while !ready.is_empty() {
        let current = ready;
        scheduled += current.len();
        let mut next_ready = Vec::new();
        for &u in &current {
            for &v in &dependents[u] {
                in_degree[v] -= 1;
                if in_degree[v] == 0 {
                    next_ready.push(v);
                }
            }
        }
        sort_node_ids(&mut next_ready, nodes);
        levels.push(current);
        ready = next_ready;
    }

    if scheduled != n {
        let cyclic: Vec<&str> = (0..n)
            .filter(|&i| in_degree[i] > 0)
            .map(|i| nodes[i].package_name.as_str())
            .collect();
        return Err(format!("workspace dependency cycle involving: {}", cyclic.join(", ")));
    }
    Ok(levels)
}

fn sort_node_ids(ids: &mut [usize], nodes: &[GraphNode]) {
    ids.sort_by(|&a, &b| {
        nodes[a]
            .crate_name
            .cmp(&nodes[b].crate_name)
            .then_with(|| nodes[a].package_name.cmp(&nodes[b].package_name))
            .then_with(|| nodes[a].manifest_dir.cmp(&nodes[b].manifest_dir))
    });
}

fn compute_transitive_deps(nodes: &[GraphNode]) -> Vec<Vec<usize>> {
    let mut out = Vec::with_capacity(nodes.len());
    for node in nodes {
        let mut seen: BTreeSet<usize> = BTreeSet::new();
        let mut stack: Vec<usize> = node.deps.clone();
        while let Some(d) = stack.pop() {
            if seen.insert(d) {
                for &dd in &nodes[d].deps {
                    if !seen.contains(&dd) {
                        stack.push(dd);
                    }
                }
            }
        }
        out.push(seen.into_iter().collect());
    }
    out
}

fn resolve_member_target(dir: &Path, pkg_name: &str, member: &MemberManifest) -> Option<(CrateKind, String, PathBuf)> {
    let lib_candidate = if let Some(path) = &member.lib_path {
        Some(dir.join(path))
    } else if dir.join("src/lib.rs").is_file() {
        Some(dir.join("src/lib.rs"))
    } else {
        None
    };
    if let Some(root) = lib_candidate
        && root.is_file()
    {
        let crate_name = member.lib_name.clone().unwrap_or_else(|| pkg_name.replace('-', "_"));
        return Some((CrateKind::Lib, crate_name, root));
    }
    for (bin_name, bin_path) in &member.bins {
        let candidate = if let Some(path) = bin_path {
            dir.join(path)
        } else if let Some(name) = bin_name {
            let p1 = dir.join("src/bin").join(format!("{name}.rs"));
            if p1.is_file() { p1 } else { dir.join("src/main.rs") }
        } else {
            dir.join("src/main.rs")
        };
        if candidate.is_file() {
            let crate_name = bin_name.clone().unwrap_or_else(|| pkg_name.to_string()).replace('-', "_");
            return Some((CrateKind::Bin, crate_name, candidate));
        }
    }
    let default_bin = dir.join("src/main.rs");
    if default_bin.is_file() {
        return Some((CrateKind::Bin, pkg_name.replace('-', "_"), default_bin));
    }
    None
}

fn resolve_dep_to_node(
    member_dir: &Path,
    dep: &MemberDepRef,
    ws_deps: &BTreeMap<String, WorkspaceDepSpec>,
    by_dir: &BTreeMap<PathBuf, usize>,
    by_pkg: &BTreeMap<String, usize>,
) -> Option<usize> {
    if let Some(rel) = &dep.path {
        let joined = member_dir.join(rel);
        let canon = joined.canonicalize().unwrap_or(joined);
        if let Some(&id) = by_dir.get(&canon) {
            return Some(id);
        }
    }
    if dep.workspace {
        let lookup_key = dep.package.as_deref().unwrap_or(dep.key.as_str());
        if let Some(spec) = ws_deps.get(lookup_key).or_else(|| ws_deps.get(&dep.key)) {
            if let Some(path) = &spec.path
                && let Some(&id) = by_dir.get(path)
            {
                return Some(id);
            }
            if let Some(pkg) = &spec.package
                && let Some(&id) = by_pkg.get(pkg)
            {
                return Some(id);
            }
        }
        if let Some(&id) = by_pkg.get(lookup_key) {
            return Some(id);
        }
    }
    if let Some(pkg) = &dep.package
        && dep.path.is_some()
        && let Some(&id) = by_pkg.get(pkg)
    {
        return Some(id);
    }
    None
}

fn expand_member_pattern(root: &Path, pattern: &str) -> Vec<PathBuf> {
    let clean = pattern.trim().trim_end_matches('/');
    if clean.is_empty() {
        return Vec::new();
    }
    let parts: Vec<&str> = clean.split('/').filter(|s| !s.is_empty()).collect();
    let mut current = vec![root.to_path_buf()];
    for part in parts {
        let mut next = Vec::new();
        for dir in current {
            if part.contains('*') {
                let Ok(rd) = std::fs::read_dir(&dir) else {
                    continue;
                };
                for entry in rd.flatten() {
                    let path = entry.path();
                    if !path.is_dir() {
                        continue;
                    }
                    let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
                        continue;
                    };
                    if name.starts_with('.') || name == "target" {
                        continue;
                    }
                    if wildcard_match(part, name) {
                        next.push(path);
                    }
                }
            } else {
                let cand = dir.join(part);
                if cand.is_dir() {
                    next.push(cand);
                }
            }
        }
        current = next;
    }
    let mut out = Vec::new();
    for dir in current {
        if dir.join("Cargo.toml").is_file() {
            let canon = dir.canonicalize().unwrap_or(dir);
            out.push(canon);
        }
    }
    out.sort();
    out.dedup();
    out
}

fn wildcard_match(pattern: &str, text: &str) -> bool {
    let p = pattern.as_bytes();
    let t = text.as_bytes();
    let (mut pi, mut ti) = (0usize, 0usize);
    let mut star_idx: Option<usize> = None;
    let mut match_idx = 0usize;
    while ti < t.len() {
        if pi < p.len() && p[pi] == t[ti] {
            pi += 1;
            ti += 1;
        } else if pi < p.len() && p[pi] == b'*' {
            star_idx = Some(pi);
            match_idx = ti;
            pi += 1;
        } else if let Some(si) = star_idx {
            pi = si + 1;
            match_idx += 1;
            ti = match_idx;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == b'*' {
        pi += 1;
    }
    pi == p.len()
}

fn strip_toml_comment(line: &str) -> &str {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            if ch == '\'' {
                in_single = false;
            }
        } else if ch == '"' {
            in_double = true;
        } else if ch == '\'' {
            in_single = true;
        } else if ch == '#' {
            return &line[..idx];
        }
    }
    line
}

fn unquote_toml_str(raw: &str) -> Option<String> {
    let s = raw.trim();
    if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
        return Some(s[1..s.len() - 1].to_string());
    }
    if s.len() >= 2 && s.starts_with('\'') && s.ends_with('\'') {
        return Some(s[1..s.len() - 1].to_string());
    }
    None
}

fn extract_quoted_strings(text: &str, out: &mut Vec<String>) {
    let mut chars = text.char_indices().peekable();
    while let Some((idx, ch)) = chars.next() {
        if ch == '"' || ch == '\'' {
            let quote = ch;
            let start = idx + 1;
            let mut end = start;
            let mut escaped = false;
            for (j, c) in chars.by_ref() {
                if quote == '"' && escaped {
                    escaped = false;
                    continue;
                }
                if quote == '"' && c == '\\' {
                    escaped = true;
                    continue;
                }
                if c == quote {
                    end = j;
                    break;
                }
            }
            if end >= start {
                out.push(text[start..end].to_string());
            }
        }
    }
}

fn parse_edition_str(s: &str) -> Option<Edition> {
    match s.trim() {
        "2018" => Some(Edition::E2018),
        "2021" => Some(Edition::E2021),
        "2024" => Some(Edition::E2024),
        _ => None,
    }
}

fn parse_inline_kv(inline: &str, wanted_key: &str) -> Option<String> {
    let inner = inline.trim().strip_prefix('{')?.strip_suffix('}')?;
    let mut depth = 0usize;
    let mut in_str: Option<char> = None;
    let mut start = 0usize;
    let bytes = inner.as_bytes();
    for (idx, ch) in inner.char_indices() {
        if let Some(q) = in_str {
            if ch == q && (idx == 0 || bytes[idx - 1] != b'\\') {
                in_str = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => in_str = Some(ch),
            '[' | '{' => depth += 1,
            ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                if let Some(val) = match_kv_pair(&inner[start..idx], wanted_key) {
                    return Some(val);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    match_kv_pair(&inner[start..], wanted_key)
}

fn match_kv_pair(part: &str, wanted_key: &str) -> Option<String> {
    let (k, v) = part.split_once('=')?;
    if k.trim() == wanted_key { Some(v.trim().to_string()) } else { None }
}

fn parse_workspace_manifest(text: &str, root_dir: &Path) -> WorkspaceManifest {
    let mut ws = WorkspaceManifest::default();
    let mut section = String::new();
    let mut active_array: Option<&str> = None;

    for raw_line in text.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(arr_name) = active_array {
            let mut items = Vec::new();
            extract_quoted_strings(line, &mut items);
            if arr_name == "members" {
                ws.members.extend(items);
            } else {
                ws.exclude.extend(items);
            }
            if line.contains(']') {
                active_array = None;
            }
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line.trim_matches(|c| c == '[' || c == ']').trim().to_string();
            if section == "package" {
                ws.has_package = true;
            }
            continue;
        }
        if section == "workspace" {
            if let Some((k, v)) = line.split_once('=') {
                let key = k.trim();
                let val = v.trim();
                if key == "members" || key == "exclude" {
                    let mut items = Vec::new();
                    extract_quoted_strings(val, &mut items);
                    if key == "members" {
                        ws.members.extend(items);
                    } else {
                        ws.exclude.extend(items);
                    }
                    if val.contains('[') && !val.contains(']') {
                        active_array = Some(if key == "members" { "members" } else { "exclude" });
                    }
                }
            }
        } else if section == "workspace.package" {
            if let Some((k, v)) = line.split_once('=')
                && k.trim() == "edition"
                && let Some(s) = unquote_toml_str(v)
            {
                ws.edition = parse_edition_str(&s);
            }
        } else if section == "workspace.dependencies" {
            if let Some((k, v)) = line.split_once('=') {
                let raw_key = k.trim();
                let val = v.trim();
                if let Some((dep_key, field)) = raw_key.split_once('.') {
                    let entry = ws.deps.entry(dep_key.trim().to_string()).or_default();
                    if field.trim() == "path"
                        && let Some(rel) = unquote_toml_str(val)
                    {
                        let joined = root_dir.join(rel);
                        entry.path = Some(joined.canonicalize().unwrap_or(joined));
                    } else if field.trim() == "package"
                        && let Some(pkg) = unquote_toml_str(val)
                    {
                        entry.package = Some(pkg);
                    }
                } else {
                    let entry = ws.deps.entry(raw_key.to_string()).or_default();
                    if let Some(path_raw) = parse_inline_kv(val, "path")
                        && let Some(rel) = unquote_toml_str(&path_raw)
                    {
                        let joined = root_dir.join(rel);
                        entry.path = Some(joined.canonicalize().unwrap_or(joined));
                    }
                    if let Some(pkg_raw) = parse_inline_kv(val, "package")
                        && let Some(pkg) = unquote_toml_str(&pkg_raw)
                    {
                        entry.package = Some(pkg);
                    }
                }
            }
        } else if let Some(dep_key) = section.strip_prefix("workspace.dependencies.") {
            let entry = ws.deps.entry(dep_key.trim().to_string()).or_default();
            if let Some((k, v)) = line.split_once('=') {
                if k.trim() == "path"
                    && let Some(rel) = unquote_toml_str(v)
                {
                    let joined = root_dir.join(rel);
                    entry.path = Some(joined.canonicalize().unwrap_or(joined));
                } else if k.trim() == "package"
                    && let Some(pkg) = unquote_toml_str(v)
                {
                    entry.package = Some(pkg);
                }
            }
        }
    }
    ws
}

fn parse_member_manifest(text: &str) -> MemberManifest {
    let mut m = MemberManifest::default();
    let mut section = String::new();
    let mut dep_map: BTreeMap<String, MemberDepRef> = BTreeMap::new();

    for raw_line in text.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with("[[") && line.ends_with("]]") {
            section = line[2..line.len() - 2].trim().to_string();
            if section == "bin" {
                m.bins.push((None, None));
            }
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line[1..line.len() - 1].trim().to_string();
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let key = k.trim();
        let val = v.trim();

        if section == "package" {
            if key == "name" {
                m.package_name = unquote_toml_str(val);
            } else if key == "edition" {
                if let Some(s) = unquote_toml_str(val) {
                    m.edition = parse_edition_str(&s);
                } else if parse_inline_kv(val, "workspace").as_deref() == Some("true") {
                    m.edition_workspace = true;
                }
            } else if key == "edition.workspace" && val == "true" {
                m.edition_workspace = true;
            }
        } else if section == "lib" {
            if key == "name" {
                m.lib_name = unquote_toml_str(val);
            } else if key == "path" {
                m.lib_path = unquote_toml_str(val);
            }
        } else if section == "bin" {
            if let Some(last) = m.bins.last_mut() {
                if key == "name" {
                    last.0 = unquote_toml_str(val);
                } else if key == "path" {
                    last.1 = unquote_toml_str(val);
                }
            }
        } else if is_runtime_deps_section(&section) {
            if let Some((dep_key, field)) = key.split_once('.') {
                let entry = dep_map.entry(dep_key.trim().to_string()).or_insert_with(|| MemberDepRef {
                    key: dep_key.trim().to_string(),
                    path: None,
                    workspace: false,
                    package: None,
                });
                match field.trim() {
                    "workspace" if val == "true" => entry.workspace = true,
                    "path" => entry.path = unquote_toml_str(val),
                    "package" => entry.package = unquote_toml_str(val),
                    _ => {}
                }
            } else {
                let entry = dep_map.entry(key.to_string()).or_insert_with(|| MemberDepRef {
                    key: key.to_string(),
                    path: None,
                    workspace: false,
                    package: None,
                });
                if let Some(path_raw) = parse_inline_kv(val, "path") {
                    entry.path = unquote_toml_str(&path_raw);
                }
                if parse_inline_kv(val, "workspace").as_deref() == Some("true") {
                    entry.workspace = true;
                }
                if let Some(pkg_raw) = parse_inline_kv(val, "package") {
                    entry.package = unquote_toml_str(&pkg_raw);
                }
            }
        } else if let Some(dep_key) = runtime_dep_table_key(&section) {
            let entry = dep_map.entry(dep_key.to_string()).or_insert_with(|| MemberDepRef {
                key: dep_key.to_string(),
                path: None,
                workspace: false,
                package: None,
            });
            match key {
                "workspace" if val == "true" => entry.workspace = true,
                "path" => entry.path = unquote_toml_str(val),
                "package" => entry.package = unquote_toml_str(val),
                _ => {}
            }
        }
    }

    m.deps = dep_map.into_values().collect();
    m
}

fn is_runtime_deps_section(section: &str) -> bool {
    section == "dependencies" || (section.starts_with("target.") && section.ends_with(".dependencies"))
}

fn runtime_dep_table_key(section: &str) -> Option<&str> {
    if let Some(rest) = section.strip_prefix("dependencies.") {
        return Some(rest.trim());
    }
    if section.starts_with("target.")
        && let Some(pos) = section.find(".dependencies.")
    {
        return Some(section[pos + ".dependencies.".len()..].trim());
    }
    None
}
