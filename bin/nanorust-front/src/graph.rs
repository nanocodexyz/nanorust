use crate::{enforce_strict_cold, nrx, rlib};
use nanorust_front::macros::MacroEnv;
use nanorust_front::program::{
    ColdConfig, PreparedCrate, SharedBaseDeps, SharedDepRecord, expand_file_with_library, has_macro_invocation, lower_and_finish_crate,
    parse_edition, prepare_and_check_crate, upgrade_prepared_deps, verify_and_prune_cold_program,
};
use nanorust_syntax::{Edition, File};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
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

#[derive(Clone)]
struct NodeOutcome {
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
    dep_record: Option<Arc<SharedDepRecord>>,
}

struct DagState {
    ready_stage34: Vec<BinaryHeap<(u64, usize, Reverse<usize>)>>,
    ready_stage12_final: BinaryHeap<(u64, usize, Reverse<usize>)>,
    ready_stage12_early: BinaryHeap<(u64, usize, Reverse<usize>)>,
    stage12_started: Vec<bool>,
    early_notified: Vec<bool>,
    final_notified: Vec<bool>,
    remaining_early_deps: Vec<usize>,
    remaining_final_deps: Vec<usize>,
    early_emitted: Vec<Option<Arc<SharedDepRecord>>>,
    final_emitted: Vec<Option<Arc<SharedDepRecord>>>,
    parked_owner: Vec<Option<usize>>,
    parked_count: usize,
    outcomes: Vec<Option<NodeOutcome>>,
    in_flight: usize,
    completed: usize,
}

impl DagState {
    fn update_busy(&self, busy_ref: &AtomicUsize, max_parked: usize) {
        let s34: usize = self.ready_stage34.iter().map(BinaryHeap::len).sum();
        let early_avail = if self.parked_count < max_parked {
            self.ready_stage12_early.len().min(max_parked - self.parked_count)
        } else {
            0
        };
        busy_ref.store(
            self.in_flight + s34 + self.ready_stage12_final.len() + early_avail,
            Ordering::Relaxed,
        );
    }
}

enum WorkerTask {
    Stage12(usize, Vec<Arc<SharedDepRecord>>),
    Stage34(usize, Vec<Arc<SharedDepRecord>>),
}

struct ParkedEntry {
    prepared: PreparedCrate,
    started: Instant,
}

fn estimate_node_weight(node: &GraphNode) -> u64 {
    let mut bytes = std::fs::metadata(&node.root).map_or(1024, |m| m.len());
    if node.root.file_name().and_then(|s| s.to_str()) == Some("lib.rs")
        && let Ok(text) = std::fs::read_to_string(&node.root)
        && let Some(dir) = node.root.parent()
    {
        for line in text.lines() {
            let t = line.trim();
            let rest = t.strip_prefix("pub mod ").or_else(|| t.strip_prefix("mod "));
            if let Some(rest) = rest {
                let name = rest.trim_end_matches(';').trim();
                if !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                    let f1 = dir.join(format!("{name}.rs"));
                    let f2 = dir.join(name).join("mod.rs");
                    if let Ok(m) = std::fs::metadata(&f1) {
                        bytes = bytes.saturating_add(m.len());
                    } else if let Ok(m) = std::fs::metadata(&f2) {
                        bytes = bytes.saturating_add(m.len());
                    }
                }
            }
        }
    } else if let Some(dir) = node.root.parent()
        && let Ok(entries) = std::fs::read_dir(dir)
    {
        for entry in entries.flatten() {
            let p = entry.path();
            if p != node.root
                && p.extension().and_then(|e| e.to_str()) == Some("rs")
                && let Ok(m) = std::fs::metadata(&p)
            {
                bytes = bytes.saturating_add(m.len());
            }
        }
    }
    bytes.max(1024)
}

fn compute_critical_priorities(nodes: &[GraphNode], levels: &[Vec<usize>]) -> (Vec<Vec<usize>>, Vec<(u64, usize)>) {
    let n = nodes.len();
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
    for node in nodes {
        for &dep in &node.deps {
            dependents[dep].push(node.id);
        }
    }
    for list in &mut dependents {
        list.sort_unstable();
    }
    let self_weight: Vec<u64> = nodes.iter().map(estimate_node_weight).collect();
    let mut cp_weight = vec![0u64; n];
    let mut downstream_count = vec![0usize; n];
    for level in levels.iter().rev() {
        for &u in level {
            let mut max_child = 0u64;
            let mut down = 0usize;
            for &v in &dependents[u] {
                max_child = max_child.max(cp_weight[v]);
                down = down.saturating_add(1 + downstream_count[v]);
            }
            cp_weight[u] = self_weight[u].saturating_add(max_child);
            downstream_count[u] = down;
        }
    }
    let priorities = (0..n).map(|i| (cp_weight[i], downstream_count[i])).collect();
    (dependents, priorities)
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
    let mut jobs = nanorust_front::program::max_threads();

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--deps" | "--sysroot-nrx" => {
                i += 1;
                if let Some(p) = args.get(i) {
                    dep_paths.push(PathBuf::from(p));
                }
            }
            "--manifest-path" => {
                i += 1;
                if let Some(p) = args.get(i) {
                    workspace_arg = Some(PathBuf::from(p));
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
            "--emit-dir" | "--out-dir" => {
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
    let base_dep_blobs = collect_dep_records(&dep_paths);
    let total_start = Instant::now();
    let shared_base = match SharedBaseDeps::from_blobs(&base_dep_blobs, false, jobs) {
        Ok(b) => b,
        Err(err) => {
            if strict {
                panic!("strict compile-graph failed: load deps: {err}");
            }
            eprintln!("compile-graph: load deps: {err}");
            return ExitCode::from(1);
        }
    };
    let transitive_deps = compute_transitive_deps(&graph.nodes);
    let (dependents, priorities) = compute_critical_priorities(&graph.nodes, &graph.levels);
    let host_cfg = default_host_cfg();

    let n_nodes = graph.nodes.len();
    let worker_count = jobs.min(n_nodes.max(1)).max(1);
    let max_parked = if worker_count <= 1 { 0 } else { worker_count };
    let mut init_ready: BinaryHeap<(u64, usize, Reverse<usize>)> = BinaryHeap::new();
    let mut remaining_deps = vec![0usize; n_nodes];
    for node in &graph.nodes {
        remaining_deps[node.id] = node.deps.len();
        if node.deps.is_empty() {
            let (cp, down) = priorities[node.id];
            init_ready.push((cp, down, Reverse(node.id)));
        }
    }
    let init_ready_len = init_ready.len();
    let busy_crates = AtomicUsize::new(init_ready_len);
    let intra_pool_lock = Mutex::new(());
    let backend_pool_lock = Mutex::new(());
    let abort = AtomicBool::new(false);
    let dag_lock = Mutex::new(DagState {
        ready_stage34: (0..worker_count).map(|_| BinaryHeap::new()).collect(),
        ready_stage12_final: init_ready,
        ready_stage12_early: BinaryHeap::new(),
        stage12_started: vec![false; n_nodes],
        early_notified: vec![false; n_nodes],
        final_notified: vec![false; n_nodes],
        remaining_early_deps: remaining_deps.clone(),
        remaining_final_deps: remaining_deps,
        early_emitted: vec![None; n_nodes],
        final_emitted: vec![None; n_nodes],
        parked_owner: vec![None; n_nodes],
        parked_count: 0,
        outcomes: (0..n_nodes).map(|_| None).collect(),
        in_flight: 0,
        completed: 0,
    });
    let dag_cvar = Condvar::new();

    let nodes_ref = &graph.nodes;
    let trans_ref = &transitive_deps;
    let deps_map_ref = &dependents;
    let prio_ref = &priorities;
    let base_ref = &shared_base;
    let emit_dir_ref = emit_dir.as_deref();
    let host_cfg_ref = &host_cfg;
    let busy_ref = &busy_crates;
    let intra_lock_ref = &intra_pool_lock;
    let backend_lock_ref = &backend_pool_lock;
    let abort_ref = &abort;
    let lock_ref = &dag_lock;
    let cvar_ref = &dag_cvar;

    let collect_extra_deps = |st: &DagState, id: usize, require_final: bool| -> Vec<Arc<SharedDepRecord>> {
        let mut dep_entries: Vec<(&str, usize)> = trans_ref[id]
            .iter()
            .map(|&dep_id| (nodes_ref[dep_id].crate_name.as_str(), dep_id))
            .collect();
        dep_entries.sort_unstable();
        let mut extra = Vec::with_capacity(dep_entries.len());
        for (_, dep_id) in dep_entries {
            let rec_opt = if require_final {
                st.final_emitted[dep_id].as_ref()
            } else {
                st.final_emitted[dep_id].as_ref().or(st.early_emitted[dep_id].as_ref())
            };
            if let Some(rec) = rec_opt {
                extra.push(Arc::clone(rec));
            } else if strict {
                abort_ref.store(true, Ordering::Release);
                cvar_ref.notify_all();
                panic!(
                    "strict compile-graph missing emitted .nrx for upstream dependency {} of {}",
                    nodes_ref[dep_id].crate_name, nodes_ref[id].crate_name
                );
            }
        }
        extra
    };

    let run_worker = |worker_idx: usize| {
        let cg_cap = |_min_heavy: usize| -> usize {
            if jobs <= 1 {
                return 1;
            }
            let busy = busy_ref.load(Ordering::Relaxed);
            if busy < jobs { (jobs - busy + 1).min(jobs) } else { 1 }
        };
        let mut local_parked: HashMap<usize, ParkedEntry> = HashMap::new();
        loop {
            let task = {
                let mut st = lock_ref.lock().expect("dag lock");
                loop {
                    if (strict && abort_ref.load(Ordering::Acquire)) || st.completed == n_nodes {
                        return;
                    }
                    if let Some((_, _, Reverse(id))) = st.ready_stage34[worker_idx].pop() {
                        st.parked_owner[id] = None;
                        st.parked_count -= 1;
                        st.in_flight += 1;
                        st.update_busy(busy_ref, max_parked);
                        let extra = collect_extra_deps(&st, id, true);
                        break WorkerTask::Stage34(id, extra);
                    }
                    let mut popped_final = None;
                    while let Some((_, _, Reverse(id))) = st.ready_stage12_final.pop() {
                        if !st.stage12_started[id] {
                            st.stage12_started[id] = true;
                            popped_final = Some(id);
                            break;
                        }
                    }
                    if let Some(id) = popped_final {
                        st.in_flight += 1;
                        st.update_busy(busy_ref, max_parked);
                        let extra = collect_extra_deps(&st, id, true);
                        break WorkerTask::Stage12(id, extra);
                    }
                    if st.parked_count < max_parked {
                        let mut popped_early = None;
                        while let Some((_, _, Reverse(id))) = st.ready_stage12_early.pop() {
                            if !st.stage12_started[id] {
                                st.stage12_started[id] = true;
                                popped_early = Some(id);
                                break;
                            }
                        }
                        if let Some(id) = popped_early {
                            st.in_flight += 1;
                            st.update_busy(busy_ref, max_parked);
                            let extra = collect_extra_deps(&st, id, false);
                            break WorkerTask::Stage12(id, extra);
                        }
                    }
                    if st.in_flight == 0 && st.parked_count == 0 {
                        return;
                    }
                    st = cvar_ref.wait(st).expect("dag cvar wait");
                }
            };

            let publish_early = |node_id: usize, rec: Option<Arc<SharedDepRecord>>| {
                let mut st = lock_ref.lock().expect("dag lock");
                if st.early_notified[node_id] {
                    return;
                }
                st.early_notified[node_id] = true;
                if let Some(r) = rec {
                    st.early_emitted[node_id] = Some(r);
                }
                for &v in &deps_map_ref[node_id] {
                    st.remaining_early_deps[v] -= 1;
                    if st.remaining_early_deps[v] == 0 && !st.stage12_started[v] && st.remaining_final_deps[v] > 0 {
                        let (cp, down) = prio_ref[v];
                        st.ready_stage12_early.push((cp, down, Reverse(v)));
                    }
                }
                st.update_busy(busy_ref, max_parked);
                cvar_ref.notify_all();
            };

            let publish_final = |node_id: usize, rec: Option<Arc<SharedDepRecord>>| {
                let mut st = lock_ref.lock().expect("dag lock");
                if st.final_notified[node_id] {
                    return;
                }
                st.final_notified[node_id] = true;
                if !st.early_notified[node_id] {
                    st.early_notified[node_id] = true;
                    for &v in &deps_map_ref[node_id] {
                        st.remaining_early_deps[v] -= 1;
                    }
                }
                if let Some(r) = rec {
                    st.final_emitted[node_id] = Some(r);
                }
                for &v in &deps_map_ref[node_id] {
                    st.remaining_final_deps[v] -= 1;
                    if st.remaining_final_deps[v] == 0 {
                        let (cp, down) = prio_ref[v];
                        if let Some(owner) = st.parked_owner[v] {
                            st.ready_stage34[owner].push((cp, down, Reverse(v)));
                        } else if !st.stage12_started[v] {
                            st.ready_stage12_final.push((cp, down, Reverse(v)));
                        }
                    }
                }
                st.update_busy(busy_ref, max_parked);
                cvar_ref.notify_all();
            };

            match task {
                WorkerTask::Stage12(node_id, extra_deps) => {
                    let node = &nodes_ref[node_id];
                    let has_dependents = !deps_map_ref[node_id].is_empty();
                    let emit_early_for_node = has_dependents && worker_count >= 2;
                    let mut on_early = |rec: Option<Arc<SharedDepRecord>>| {
                        publish_early(node_id, rec);
                    };
                    match run_stage12(
                        node,
                        base_ref,
                        &extra_deps,
                        emit_early_for_node,
                        host_cfg_ref,
                        strict,
                        abort_ref,
                        &cg_cap,
                        intra_lock_ref,
                        &mut on_early,
                    ) {
                        Ok(entry) => {
                            let immediate_final_deps = {
                                let mut st = lock_ref.lock().expect("dag lock");
                                if st.remaining_final_deps[node_id] == 0 {
                                    Some(collect_extra_deps(&st, node_id, true))
                                } else {
                                    st.parked_owner[node_id] = Some(worker_idx);
                                    st.parked_count += 1;
                                    st.in_flight -= 1;
                                    st.update_busy(busy_ref, max_parked);
                                    cvar_ref.notify_all();
                                    None
                                }
                            };
                            if let Some(final_deps) = immediate_final_deps {
                                let mut on_final = |rec: Option<Arc<SharedDepRecord>>| {
                                    publish_final(node_id, rec);
                                };
                                let outcome = run_stage34(
                                    node,
                                    entry,
                                    base_ref,
                                    &final_deps,
                                    has_dependents,
                                    emit_dir_ref,
                                    emit_obj,
                                    strict,
                                    abort_ref,
                                    &cg_cap,
                                    intra_lock_ref,
                                    backend_lock_ref,
                                    &mut on_final,
                                );
                                publish_final(node_id, outcome.dep_record.clone());
                                let mut st = lock_ref.lock().expect("dag lock");
                                st.in_flight -= 1;
                                st.completed += 1;
                                st.outcomes[node_id] = Some(outcome);
                                st.update_busy(busy_ref, max_parked);
                                cvar_ref.notify_all();
                            } else {
                                local_parked.insert(node_id, entry);
                            }
                        }
                        Err(outcome) => {
                            publish_final(node_id, None);
                            let mut st = lock_ref.lock().expect("dag lock");
                            st.in_flight -= 1;
                            st.completed += 1;
                            st.outcomes[node_id] = Some(*outcome);
                            st.update_busy(busy_ref, max_parked);
                            cvar_ref.notify_all();
                        }
                    }
                }
                WorkerTask::Stage34(node_id, final_deps) => {
                    let node = &nodes_ref[node_id];
                    let has_dependents = !deps_map_ref[node_id].is_empty();
                    let entry = local_parked.remove(&node_id).expect("parked crate");
                    let mut on_final = |rec: Option<Arc<SharedDepRecord>>| {
                        publish_final(node_id, rec);
                    };
                    let outcome = run_stage34(
                        node,
                        entry,
                        base_ref,
                        &final_deps,
                        has_dependents,
                        emit_dir_ref,
                        emit_obj,
                        strict,
                        abort_ref,
                        &cg_cap,
                        intra_lock_ref,
                        backend_lock_ref,
                        &mut on_final,
                    );
                    publish_final(node_id, outcome.dep_record.clone());
                    let mut st = lock_ref.lock().expect("dag lock");
                    st.in_flight -= 1;
                    st.completed += 1;
                    st.outcomes[node_id] = Some(outcome);
                    st.update_busy(busy_ref, max_parked);
                    cvar_ref.notify_all();
                }
            }
        }
    };

    if worker_count <= 1 {
        run_worker(0);
    } else {
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(worker_count - 1);
            for idx in 1..worker_count {
                let h = std::thread::Builder::new()
                    .name(format!("graph-dag-{idx}"))
                    .stack_size(nanorust_front::pool::WORKER_STACK_BYTES_MAX)
                    .spawn_scoped(scope, move || run_worker(idx))
                    .expect("spawn dag worker");
                handles.push(h);
            }
            run_worker(0);
            for h in handles {
                if let Err(payload) = h.join() {
                    std::panic::resume_unwind(payload);
                }
            }
        });
    }

    let outcomes = dag_lock.into_inner().expect("dag into_inner").outcomes;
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
        let mut level_ok = 0usize;
        let mut level_fail = 0usize;
        let mut level_max_ms = 0.0f64;
        for &node_id in level {
            let Some(outcome) = outcomes[node_id].as_ref() else {
                continue;
            };
            if outcome.elapsed_ms > level_max_ms {
                level_max_ms = outcome.elapsed_ms;
            }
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
                let msg = outcome.error.as_deref().unwrap_or("unknown error");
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
                level_max_ms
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

fn expand_or_parse_source(
    path: &str,
    text: String,
    edition: Edition,
    cfg: &[(String, Option<String>)],
    menv: &MacroEnv<'_>,
    lib_ref: Option<&nanorust_syntax::expand::Library>,
) -> nanorust_front::collect::SourceFile {
    if lib_ref.is_none() && !has_macro_invocation(&text) && !text.contains("derive") {
        let fallback = text.clone();
        if let Ok(parsed) = parse_edition(path, text, edition) {
            return parsed;
        }
        return expand_file_with_library(path, &fallback, edition, true, Some(cfg), menv, lib_ref);
    }
    expand_file_with_library(path, &text, edition, true, Some(cfg), menv, lib_ref)
}

fn collect_root_mod_paths(root_source: &str, root_dir: &Path, raw_files_map: &HashMap<PathBuf, String>) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for line in root_source.lines() {
        let t = line.trim();
        let rest = t
            .strip_prefix("pub mod ")
            .or_else(|| t.strip_prefix("pub(crate) mod "))
            .or_else(|| t.strip_prefix("mod "));
        if let Some(rest) = rest {
            let name = rest.trim_end_matches(';').trim();
            if !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                let f1 = root_dir.join(format!("{name}.rs"));
                let f2 = root_dir.join(name).join("mod.rs");
                if raw_files_map.contains_key(&f1) {
                    out.push(f1);
                } else if raw_files_map.contains_key(&f2) {
                    out.push(f2);
                }
            }
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn run_stage12(
    node: &GraphNode,
    base_deps: &SharedBaseDeps,
    extra_deps: &[Arc<SharedDepRecord>],
    emit_early: bool,
    host_cfg: &[(String, Option<String>)],
    strict: bool,
    abort: &AtomicBool,
    worker_cap: &(dyn Fn(usize) -> usize + Sync),
    intra_pool_lock: &Mutex<()>,
    publish_early: &mut dyn FnMut(Option<Arc<SharedDepRecord>>),
) -> Result<ParkedEntry, Box<NodeOutcome>> {
    let started = Instant::now();
    let source = match std::fs::read_to_string(&node.root) {
        Ok(s) => s,
        Err(err) => {
            let msg = format!("read {}: {err}", node.root.display());
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return Err(Box::new(fail_outcome(node, started, msg)));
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

    let cfg = host_cfg.to_vec();
    let env_vars = discover_cargo_env(&node.root);
    let root_str = node.root.to_string_lossy().into_owned();
    let disk_read = |p: &str| std::fs::read(p).ok();
    let menv = MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };

    let mut macro_lib = nanorust_syntax::expand::Library::default();
    let mut raw_files_map: HashMap<PathBuf, String> = HashMap::new();
    if let Some(root_dir) = node.root.parent() {
        if source.contains("macro_rules!") {
            let rel = node.root.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
            let module = nanorust_syntax::expand::module_of(rel);
            macro_lib.add_crate_source_edition("crate", &module, &source, node.edition);
        }
        let mut stack = vec![root_dir.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
            paths.sort();
            for p in paths {
                if p.is_dir() {
                    stack.push(p);
                } else if p != node.root
                    && p.extension().and_then(|e| e.to_str()) == Some("rs")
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
                    raw_files_map.insert(p, text);
                }
            }
        }
    }

    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let mut preloaded: HashMap<PathBuf, nanorust_front::collect::SourceFile> = HashMap::new();
    if let Some(root_dir) = node.root.parent() {
        let mod_paths = collect_root_mod_paths(&source, root_dir, &raw_files_map);
        let parse_min = if mod_paths.len() >= 10 { usize::MAX } else { 1 };
        let cap_parse = worker_cap(parse_min);
        if cap_parse >= 2
            && mod_paths.len() >= 4
            && let Ok(_guard) = intra_pool_lock.try_lock()
        {
            let mut items: Vec<(PathBuf, String)> = Vec::with_capacity(mod_paths.len());
            for p in mod_paths {
                if let Some(t) = raw_files_map.remove(&p) {
                    items.push((p, t));
                }
            }
            items.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
            let p_workers = nanorust_front::pool::workers_for_cap(items.len(), nanorust_front::pool::MIN_ITEMS_PER_WORKER_PARSE, cap_parse);
            if p_workers >= 2 {
                let next = AtomicUsize::new(0);
                let mut slots: Vec<Vec<(PathBuf, nanorust_front::collect::SourceFile)>> = (0..p_workers).map(|_| Vec::new()).collect();
                let items_ref = &items;
                let cfg_ref = &cfg;
                let env_ref = &env_vars;
                let ed = node.edition;
                nanorust_front::pool::run_workers_mut(&mut slots, |_, out| {
                    let mod_read = |p: &str| std::fs::read(p).ok();
                    let mod_env = MacroEnv {
                        env: Some(env_ref),
                        read_file: Some(&mod_read),
                    };
                    loop {
                        let idx = next.fetch_add(1, Ordering::Relaxed);
                        if idx >= items_ref.len() {
                            break;
                        }
                        let (ref p, ref text) = items_ref[idx];
                        let ps = p.to_string_lossy().into_owned();
                        let sf = expand_or_parse_source(&ps, text.clone(), ed, cfg_ref, &mod_env, lib_ref);
                        out.push((p.clone(), sf));
                    }
                });
                for part in slots {
                    for (p, sf) in part {
                        preloaded.insert(p, sf);
                    }
                }
            } else {
                for (p, t) in items {
                    raw_files_map.insert(p, t);
                }
            }
        }
    }
    let root = expand_or_parse_source(&root_str, source, node.edition, &cfg, &menv, lib_ref);
    let cfg_clone = cfg.clone();
    let env_clone = env_vars.clone();
    let edition = node.edition;
    let mut load = |parent: &str, name: &str, _: &str| {
        let parent_path = Path::new(parent);
        let dir = parent_path.parent()?;
        let stem = parent_path.file_stem()?.to_str()?;
        let candidates = if matches!(stem, "lib" | "main" | "mod") {
            [dir.join(format!("{name}.rs")), dir.join(name).join("mod.rs")]
        } else {
            [dir.join(stem).join(format!("{name}.rs")), dir.join(stem).join(name).join("mod.rs")]
        };
        for candidate in candidates {
            if let Some(sf) = preloaded.remove(&candidate) {
                return Some(sf);
            }
            let text_opt = raw_files_map
                .remove(&candidate)
                .or_else(|| std::fs::read_to_string(&candidate).ok());
            if let Some(text) = text_opt {
                let ps = candidate.to_string_lossy().into_owned();
                let mod_read = |p: &str| std::fs::read(p).ok();
                let mod_env = MacroEnv {
                    env: Some(&env_clone),
                    read_file: Some(&mod_read),
                };
                return Some(expand_or_parse_source(&ps, text, edition, &cfg_clone, &mod_env, lib_ref));
            }
        }
        None
    };

    let config = ColdConfig {
        crate_name: node.crate_name.clone(),
        cfg: Some(cfg),
        overflow_checks: true,
        panic_symbols: BTreeMap::new(),
        workspace_deps: Vec::new(),
    };

    let crate_name = node.crate_name.as_str();
    let mut early_cb = |world: &mut nanorust_front::world::World| {
        if !emit_early {
            return;
        }
        let early_bytes = nrx::emit_early_nrx(crate_name, world);
        let leaked: &'static [u8] = Box::leak(early_bytes.into_boxed_slice());
        if let Ok(rec) = SharedDepRecord::from_bytes(leaked, false) {
            publish_early(Some(Arc::new(rec)));
        }
    };
    let prepared = match prepare_and_check_crate(
        root,
        &mut load,
        base_deps,
        extra_deps,
        config,
        Some(worker_cap),
        Some(intra_pool_lock),
        emit_early.then_some(&mut early_cb as &mut dyn FnMut(&mut nanorust_front::world::World)),
    ) {
        Ok(res) => res,
        Err(err) => {
            let msg = format!("front error: {err:?}");
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return Err(Box::new(fail_outcome(node, started, msg)));
        }
    };
    Ok(ParkedEntry { prepared, started })
}

#[allow(clippy::too_many_arguments)]
fn run_stage34(
    node: &GraphNode,
    mut entry: ParkedEntry,
    base_deps: &SharedBaseDeps,
    final_deps: &[Arc<SharedDepRecord>],
    has_dependents: bool,
    emit_dir: Option<&Path>,
    emit_obj: bool,
    strict: bool,
    abort: &AtomicBool,
    worker_cap: &(dyn Fn(usize) -> usize + Sync),
    intra_pool_lock: &Mutex<()>,
    backend_pool_lock: &Mutex<()>,
    publish_nrx: &mut dyn FnMut(Option<Arc<SharedDepRecord>>),
) -> NodeOutcome {
    let started = entry.started;
    if let Err(err) = upgrade_prepared_deps(&mut entry.prepared, base_deps, final_deps) {
        let msg = format!("front error: {err:?}");
        if strict {
            abort.store(true, Ordering::Release);
            panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
        }
        return fail_outcome(node, started, msg);
    }
    let (mut built, to_verify, _cold_timings) = match lower_and_finish_crate(entry.prepared, Some(worker_cap), Some(intra_pool_lock), true)
    {
        Ok(res) => res,
        Err(err) => {
            let msg = format!("front error: {err:?}");
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return fail_outcome(node, started, msg);
        }
    };

    let target = if cfg!(target_arch = "aarch64") {
        nanorust_backend::Target::Aarch64Linux
    } else {
        nanorust_backend::Target::X86_64Linux
    };
    let defined = built.module.funcs.iter().filter(|f| f.body.is_some()).count();
    let cg_min = if defined >= 500 { 2 } else { 1 };
    let desired_cg = if defined >= 16 {
        worker_cap(cg_min).min(defined / 8).max(1)
    } else {
        1
    };
    let (cg_threads, _cg_lease) = if desired_cg >= 2
        && let Ok(g) = backend_pool_lock.try_lock()
    {
        (desired_cg, Some(g))
    } else {
        (1, None)
    };
    let empty_precompiled = BTreeMap::new();
    let obj = match nanorust_backend::compile_module_threads(
        &built.module,
        target,
        nanorust_backend::OptLevel::None,
        &empty_precompiled,
        cg_threads,
    ) {
        Ok(obj) => obj,
        Err(nanorust_backend::BackendError::Verify(_)) => {
            verify_and_prune_cold_program(&mut built, &node.crate_name, &to_verify, strict);
            match nanorust_backend::compile_module_threads(
                &built.module,
                target,
                nanorust_backend::OptLevel::None,
                &empty_precompiled,
                cg_threads,
            ) {
                Ok(obj) => obj,
                Err(err) => {
                    let msg = format!("codegen error: codegen failed: {err:?}");
                    if strict {
                        abort.store(true, Ordering::Release);
                        panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
                    }
                    return fail_outcome(node, started, msg);
                }
            }
        }
        Err(err) => {
            let msg = format!("codegen error: codegen failed: {err:?}");
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return fail_outcome(node, started, msg);
        }
    };
    drop(_cg_lease);

    if strict {
        if built.signature_errors > 0 || !built.refused.is_empty() {
            abort.store(true, Ordering::Release);
        }
        enforce_strict_cold(&node.crate_name, &built);
    }

    let nrx_bytes = nrx::emit_nrx(&node.crate_name, &mut built);
    let nrx_len = nrx_bytes.len();
    let (nrx_slice, dep_record): (&[u8], Option<Arc<SharedDepRecord>>) = if has_dependents {
        let nrx_leak: &'static [u8] = Box::leak(nrx_bytes.into_boxed_slice());
        let rec = match SharedDepRecord::from_bytes(nrx_leak, true) {
            Ok(rec) => Arc::new(rec),
            Err(err) => {
                abort.store(true, Ordering::Release);
                panic!("compile-graph produced invalid .nrx for {}: {err:?}", node.crate_name);
            }
        };
        publish_nrx(Some(Arc::clone(&rec)));
        (nrx_leak, Some(rec))
    } else {
        if let Err(err) = nanorust_export::Record::parse(&nrx_bytes) {
            abort.store(true, Ordering::Release);
            panic!("compile-graph produced invalid .nrx for {}: {err:?}", node.crate_name);
        }
        publish_nrx(None);
        (&nrx_bytes, None)
    };

    let bodies_count = built.bodies;
    let checked_count = built.checked;
    let lowered_count = built.lowered;
    let funcs_count = built.module.funcs.len();
    let sig_err_count = built.signature_errors;
    let refused_count = built.refused.len();
    drop(built);

    let rlib_len: usize;
    if let Some(dir) = emit_dir {
        let stem = if node.kind == CrateKind::Bin {
            node.package_name.replace('-', "_")
        } else {
            node.crate_name.clone()
        };
        let rlib_path = dir.join(format!("lib{stem}.rlib"));
        let nrx_path = dir.join(format!("{stem}.nrx"));
        match rlib::write_rlib_to_file(&rlib_path, &node.crate_name, &obj) {
            Ok(len) => rlib_len = len,
            Err(err) => {
                let msg = format!("write {}: {err}", rlib_path.display());
                if strict {
                    abort.store(true, Ordering::Release);
                    panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
                }
                return fail_outcome(node, started, msg);
            }
        }
        if let Err(err) = std::fs::write(&nrx_path, nrx_slice) {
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
    } else {
        rlib_len = rlib::measure_rlib_bytes(&node.crate_name, &obj);
    }

    NodeOutcome {
        crate_name: node.crate_name.clone(),
        ok: true,
        bodies: bodies_count,
        checked: checked_count,
        lowered: lowered_count,
        funcs: funcs_count,
        sig_err: sig_err_count,
        refused: refused_count,
        rlib_bytes: rlib_len,
        nrx_bytes: nrx_len,
        obj_bytes: obj.len(),
        elapsed_ms: started.elapsed().as_secs_f64() * 1e3,
        error: None,
        dep_record,
    }
}

fn fail_outcome(node: &GraphNode, started: Instant, msg: String) -> NodeOutcome {
    NodeOutcome {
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
        dep_record: None,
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
