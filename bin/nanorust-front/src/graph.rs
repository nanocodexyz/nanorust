use crate::{enforce_strict_cold, nrx, rlib};
use nanorust_front::macros::MacroEnv;
use nanorust_front::program::{
    ColdConfig, LazyConfig, PreparedCrate, SharedBaseDeps, SharedDepRecord, WorkspaceDep, build_crate_with_shared_deps_timed_lazy,
    expand_file_with_library, has_macro_invocation, lower_and_finish_crate, parse_edition, prepare_and_check_crate_lazy,
    upgrade_prepared_deps, verify_and_prune_cold_program,
};
use nanorust_syntax::{Edition, File};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, VecDeque};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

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

struct Stage4Job {
    node_id: usize,
    module: Arc<nanorust_ir::Module>,
    defined: usize,
    bodies_count: usize,
    checked_count: usize,
    lowered_count: usize,
    funcs_count: usize,
    sig_err_count: usize,
    refused_count: usize,
    nrx_len: usize,
    nrx_owned: Option<Vec<u8>>,
    nrx_static: Option<&'static [u8]>,
    dep_record: Option<Arc<SharedDepRecord>>,
    started: Instant,
    is_giant: bool,
    my_weight: u64,
    w_be: u64,
}

enum WorkerTask {
    Stage12 {
        node_id: usize,
        extra_deps: Vec<Arc<SharedDepRecord>>,
    },
    Stage4 {
        job: Box<Stage4Job>,
    },
}

struct DagState {
    ready_stage34: BinaryHeap<(u64, usize, Reverse<usize>)>,
    ready_stage12_final: BinaryHeap<(u64, usize, Reverse<usize>)>,
    ready_stage12_early: BinaryHeap<(u64, usize, Reverse<usize>)>,
    ready_stage4: BinaryHeap<(usize, u64, Reverse<usize>)>,
    stage12_started: Vec<bool>,
    is_early_s12: Vec<bool>,
    early_in_flight: usize,
    early_notified: Vec<bool>,
    final_notified: Vec<bool>,
    remaining_early_deps: Vec<usize>,
    remaining_final_deps: Vec<usize>,
    early_emitted: Vec<Option<Arc<SharedDepRecord>>>,
    final_emitted: Vec<Option<Arc<SharedDepRecord>>>,
    is_parked: Vec<bool>,
    parked_count: usize,
    in_stage3: Vec<bool>,
    stage3_start: Vec<Option<Instant>>,
    s3_ms_per_byte: f64,
    stage4_jobs: Vec<Option<Box<Stage4Job>>>,
    deferred_s4_count: usize,
    deferred_s4_funcs: usize,
    outcomes: Vec<Option<NodeOutcome>>,
    in_flight: usize,
    completed: usize,
    idle_unparked: u64,
}

impl DagState {
    fn update_busy(&self, busy_ref: &AtomicUsize) {
        busy_ref.store(self.in_flight, Ordering::Relaxed);
    }

    fn clean_s12_heaps(&mut self) {
        while let Some(&(_, _, Reverse(id))) = self.ready_stage12_final.peek() {
            if self.stage12_started[id] {
                self.ready_stage12_final.pop();
            } else {
                break;
            }
        }
        while let Some(&(_, _, Reverse(id))) = self.ready_stage12_early.peek() {
            if self.stage12_started[id] {
                self.ready_stage12_early.pop();
            } else {
                break;
            }
        }
    }

    fn compute_imminent_cp(&self, nodes: &[GraphNode], priorities: &[(u64, usize)], weights: &[u64]) -> u64 {
        if self.parked_count == 0 {
            return 0;
        }
        let now = Instant::now();
        let mut best = 0u64;
        for (id, &parked) in self.is_parked.iter().enumerate() {
            if !parked || self.remaining_final_deps[id] == 0 {
                continue;
            }
            let mut all_in_s3 = true;
            let mut max_rem_ms = 0.0f64;
            for &dep in &nodes[id].deps {
                if self.final_notified[dep] {
                    continue;
                }
                if !self.in_stage3[dep] {
                    all_in_s3 = false;
                    break;
                }
                let elapsed_ms = self.stage3_start[dep].map_or(0.0, |t| now.saturating_duration_since(t).as_secs_f64() * 1e3);
                let est_ms = (weights[dep] as f64 * self.s3_ms_per_byte).clamp(4.0, 420.0);
                let rem_ms = (est_ms - elapsed_ms).max(0.0);
                if rem_ms > max_rem_ms {
                    max_rem_ms = rem_ms;
                }
            }
            if all_in_s3 && max_rem_ms <= 30.0 {
                best = best.max(priorities[id].0);
            }
        }
        best
    }
}

struct ThreadBudget {
    max_threads: usize,
    extra_used: AtomicUsize,
}

struct ExtraThreadsGuard<'a> {
    budget: &'a ThreadBudget,
    extra: usize,
}

impl Drop for ExtraThreadsGuard<'_> {
    fn drop(&mut self) {
        if self.extra > 0 {
            self.budget.extra_used.fetch_sub(self.extra, Ordering::AcqRel);
        }
    }
}

impl ThreadBudget {
    fn new(max_threads: usize) -> Self {
        Self {
            max_threads,
            extra_used: AtomicUsize::new(0),
        }
    }

    fn available_for(&self, busy_ref: &AtomicUsize, allow_burst: usize) -> usize {
        if self.max_threads <= 1 {
            return 1;
        }
        let busy = busy_ref.load(Ordering::Relaxed);
        let used = self.extra_used.load(Ordering::Relaxed);
        let cap = self.max_threads.saturating_add(allow_burst);
        (1 + cap.saturating_sub(busy.saturating_add(used))).min(self.max_threads)
    }

    fn acquire(&self, busy_ref: &AtomicUsize, want_total: usize, allow_burst: usize) -> (usize, ExtraThreadsGuard<'_>) {
        if self.max_threads <= 1 || want_total <= 1 {
            return (1, ExtraThreadsGuard { budget: self, extra: 0 });
        }
        let want_extra = want_total.min(self.max_threads).saturating_sub(1);
        let cap = self.max_threads.saturating_add(allow_burst);
        loop {
            let busy = busy_ref.load(Ordering::Relaxed);
            let used = self.extra_used.load(Ordering::Relaxed);
            let free = cap.saturating_sub(busy.saturating_add(used));
            let take = want_extra.min(free);
            if take == 0 {
                return (1, ExtraThreadsGuard { budget: self, extra: 0 });
            }
            if self
                .extra_used
                .compare_exchange_weak(used, used + take, Ordering::AcqRel, Ordering::Relaxed)
                .is_ok()
            {
                return (1 + take, ExtraThreadsGuard { budget: self, extra: take });
            }
        }
    }
}

struct SendWorld(Box<nanorust_front::world::World>);

unsafe impl Send for SendWorld {}

impl SendWorld {
    fn new(mut world: nanorust_front::world::World) -> Self {
        world.ext.scope_traits.clear();
        Self(Box::new(world))
    }
}

enum IoTask {
    Nrx {
        path: PathBuf,
        owned: Option<Vec<u8>>,
        static_bytes: Option<&'static [u8]>,
    },
    EmitNrx {
        node_id: usize,
        crate_name: String,
        path: PathBuf,
        world: SendWorld,
        module: Arc<nanorust_ir::Module>,
    },
    Rlib {
        node_id: usize,
        crate_name: String,
        rlib_path: PathBuf,
        obj: Arc<Vec<u8>>,
    },
    Obj {
        obj_path: PathBuf,
        obj: Arc<Vec<u8>>,
    },
}

type IoQueue = Arc<(Mutex<(VecDeque<IoTask>, bool)>, Condvar)>;

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn tune_glibc_mmap_threshold() {
    unsafe extern "C" {
        fn mallopt(param: i32, value: i32) -> i32;
    }
    const M_MMAP_THRESHOLD: i32 = -3;
    unsafe {
        mallopt(M_MMAP_THRESHOLD, 4 * 1024 * 1024);
    }
}

#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
fn tune_glibc_mmap_threshold() {}

#[allow(dead_code)]
enum DropItem {
    Items(Box<nanorust_front::collect::Items>),
    Module(Arc<nanorust_ir::Module>, usize),
    World(SendWorld),
}

struct GiantStage3Guard<'a> {
    counter: &'a AtomicUsize,
    cvar: &'a Condvar,
    active: bool,
}

impl<'a> GiantStage3Guard<'a> {
    fn new(counter: &'a AtomicUsize, cvar: &'a Condvar, is_giant_cp: bool) -> Self {
        if is_giant_cp {
            counter.fetch_add(1, Ordering::AcqRel);
        }
        Self {
            counter,
            cvar,
            active: is_giant_cp,
        }
    }

    fn release(&mut self) {
        if self.active {
            self.active = false;
            self.counter.fetch_sub(1, Ordering::AcqRel);
            self.cvar.notify_all();
        }
    }
}

impl Drop for GiantStage3Guard<'_> {
    fn drop(&mut self) {
        self.release();
    }
}

type DropQueue = Arc<(Mutex<(VecDeque<DropItem>, bool)>, Condvar)>;

fn enqueue_drop(queue: Option<&DropQueue>, item: DropItem) {
    if let Some(q) = queue {
        let (lock, cvar) = &**q;
        let mut guard = lock.lock().expect("drop queue push");
        guard.0.push_back(item);
        cvar.notify_one();
    } else {
        drop(item);
    }
}

struct ParkedEntry {
    prepared: PreparedCrate,
    started: Instant,
}

fn estimate_node_weight(node: &GraphNode) -> u64 {
    let mut bytes = std::fs::metadata(&node.root).map_or(1024, |m| m.len());
    let mut files = 1u64;
    if let Some(root_dir) = node.root.parent() {
        let mut stack = vec![root_dir.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            for entry in entries.flatten() {
                let p = entry.path();
                if p == node.root {
                    continue;
                }
                if let Ok(ft) = entry.file_type() {
                    if ft.is_dir() {
                        stack.push(p);
                    } else if ft.is_file()
                        && p.extension().and_then(|e| e.to_str()) == Some("rs")
                        && let Ok(m) = entry.metadata()
                    {
                        bytes = bytes.saturating_add(m.len());
                        files += 1;
                    }
                }
            }
        }
    }
    bytes.saturating_add(files.saturating_mul(8192)).max(1024)
}

struct PreloadedCrate {
    edition: Edition,
    root_source: Option<String>,
    root_err: Option<String>,
    raw_files: HashMap<PathBuf, String>,
    move_sources: Vec<Mutex<Option<String>>>,
    ordered_paths: Vec<PathBuf>,
    env_vars: BTreeMap<String, String>,
    macro_lib: nanorust_syntax::expand::Library,
    parse_order: Vec<(PathBuf, bool)>,
    parse_cursor: AtomicUsize,
    parsed: Vec<Mutex<Option<nanorust_front::collect::SourceFile>>>,
    parsed_done: Vec<AtomicBool>,
}

impl PreloadedCrate {
    fn parse_entry(&self, idx: usize, host_cfg: &[(String, Option<String>)]) -> Option<nanorust_front::collect::SourceFile> {
        let (ref path, is_root) = self.parse_order[idx];
        let text = if let Some(slot) = self.move_sources.get(idx) {
            if let Some(owned) = slot.lock().expect("source move lock").take() {
                owned
            } else if is_root {
                self.root_source.clone()?
            } else {
                self.raw_files.get(path).cloned()?
            }
        } else if is_root {
            self.root_source.clone()?
        } else {
            self.raw_files.get(path).cloned()?
        };
        let lib_ref = (!self.macro_lib.is_empty()).then_some(&self.macro_lib);
        let disk_read = |p: &str| std::fs::read(p).ok();
        let menv = MacroEnv {
            env: Some(&self.env_vars),
            read_file: Some(&disk_read),
        };
        let ps = path.to_string_lossy().into_owned();
        Some(expand_or_parse_source(&ps, text, self.edition, host_cfg, &menv, lib_ref))
    }

    fn try_parse_one(&self, host_cfg: &[(String, Option<String>)]) -> bool {
        loop {
            let idx = self.parse_cursor.fetch_add(1, Ordering::Relaxed);
            if idx >= self.parse_order.len() {
                return false;
            }
            if self.parsed_done[idx].load(Ordering::Relaxed) {
                continue;
            }
            let Ok(mut slot) = self.parsed[idx].try_lock() else {
                continue;
            };
            if self.parsed_done[idx].load(Ordering::Acquire) || slot.is_some() {
                continue;
            }
            if let Some(sf) = self.parse_entry(idx, host_cfg) {
                *slot = Some(sf);
            }
            self.parsed_done[idx].store(true, Ordering::Release);
            return true;
        }
    }

    fn take_or_parse(&self, idx: usize, host_cfg: &[(String, Option<String>)]) -> Option<nanorust_front::collect::SourceFile> {
        let mut slot = self.parsed[idx].lock().expect("preparse slot lock");
        if let Some(sf) = slot.take() {
            return Some(sf);
        }
        if self.parsed_done[idx].load(Ordering::Acquire) {
            return None;
        }
        let sf = self.parse_entry(idx, host_cfg);
        self.parsed_done[idx].store(true, Ordering::Release);
        sf
    }
}

fn preload_crate_sources(node: &GraphNode, keep_raw_for_strict: bool) -> PreloadedCrate {
    let (mut root_source, root_err) = match std::fs::read_to_string(&node.root) {
        Ok(s) => (Some(s), None),
        Err(err) => (None, Some(format!("read {}: {err}", node.root.display()))),
    };
    let env_vars = discover_cargo_env(&node.root);
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    let mut raw_files: HashMap<PathBuf, String> = HashMap::new();
    let mut ordered_paths: Vec<PathBuf> = Vec::new();
    if let (Some(source), Some(root_dir)) = (&root_source, node.root.parent()) {
        if source.contains("macro_rules!") {
            let rel = node.root.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
            let module = nanorust_syntax::expand::module_of(rel);
            macro_lib.add_crate_source_edition("crate", &module, source, node.edition);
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
                    if text.contains("macro_rules!") {
                        let rel = p.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                        let module = nanorust_syntax::expand::module_of(rel);
                        macro_lib.add_crate_source_edition("crate", &module, &text, node.edition);
                    }
                    if keep_raw_for_strict {
                        ordered_paths.push(p.clone());
                    }
                    raw_files.insert(p, text);
                }
            }
        }
    }
    let mut parse_order: Vec<(PathBuf, bool)> = Vec::new();
    if let Some(source) = &root_source {
        parse_order.push((node.root.clone(), true));
        if node.root.parent().is_some() {
            let mut mods = collect_mod_paths(&node.root, source, &raw_files);
            mods.sort_by(|a, b| {
                let la = raw_files.get(a).map_or(0, String::len);
                let lb = raw_files.get(b).map_or(0, String::len);
                lb.cmp(&la).then_with(|| a.cmp(b))
            });
            for p in mods {
                parse_order.push((p, false));
            }
        }
    }
    let len = parse_order.len();
    let move_sources: Vec<Mutex<Option<String>>> = if keep_raw_for_strict {
        Vec::new()
    } else {
        let mut slots = Vec::with_capacity(len);
        for (path, is_root) in &parse_order {
            let owned = if *is_root { root_source.take() } else { raw_files.remove(path) };
            slots.push(Mutex::new(owned));
        }
        slots
    };
    PreloadedCrate {
        edition: node.edition,
        root_source,
        root_err,
        raw_files,
        move_sources,
        ordered_paths,
        env_vars,
        macro_lib,
        parse_order,
        parse_cursor: AtomicUsize::new(0),
        parsed: (0..len).map(|_| Mutex::new(None)).collect(),
        parsed_done: (0..len).map(|_| AtomicBool::new(false)).collect(),
    }
}

enum PreloadSlot {
    Empty,
    Loaded(Arc<PreloadedCrate>),
    Consumed,
}

struct PreloadPool {
    slots: Vec<Mutex<PreloadSlot>>,
    order: Vec<usize>,
    read_cursor: AtomicUsize,
    parse_cursor: AtomicUsize,
    loaded_count: AtomicUsize,
    max_loaded: usize,
    keep_raw_for_strict: bool,
}

impl PreloadPool {
    fn new(nodes: &[GraphNode], levels: &[Vec<usize>], priorities: &[(u64, usize)], max_loaded: usize, keep_raw_for_strict: bool) -> Self {
        let n = nodes.len();
        let mut node_level = vec![0usize; n];
        for (lvl, ids) in levels.iter().enumerate() {
            for &id in ids {
                node_level[id] = lvl;
            }
        }
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by(|&a, &b| {
            node_level[a]
                .cmp(&node_level[b])
                .then_with(|| priorities[b].0.cmp(&priorities[a].0))
                .then_with(|| a.cmp(&b))
        });
        Self {
            slots: (0..n).map(|_| Mutex::new(PreloadSlot::Empty)).collect(),
            order,
            read_cursor: AtomicUsize::new(0),
            parse_cursor: AtomicUsize::new(0),
            loaded_count: AtomicUsize::new(0),
            max_loaded: max_loaded.max(1),
            keep_raw_for_strict,
        }
    }

    fn has_idle_work(&self) -> bool {
        (self.read_cursor.load(Ordering::Relaxed) < self.order.len() && self.loaded_count.load(Ordering::Relaxed) < self.max_loaded)
            || self.parse_cursor.load(Ordering::Relaxed) < self.read_cursor.load(Ordering::Relaxed).min(self.order.len())
    }

    fn do_one_idle_step(&self, nodes: &[GraphNode], host_cfg: &[(String, Option<String>)]) -> bool {
        while self.loaded_count.load(Ordering::Relaxed) < self.max_loaded {
            let pos = self.read_cursor.load(Ordering::Relaxed);
            if pos >= self.order.len() {
                break;
            }
            if self
                .read_cursor
                .compare_exchange_weak(pos, pos + 1, Ordering::AcqRel, Ordering::Relaxed)
                .is_err()
            {
                continue;
            }
            let id = self.order[pos];
            let Ok(mut guard) = self.slots[id].try_lock() else {
                continue;
            };
            if matches!(*guard, PreloadSlot::Empty) {
                *guard = PreloadSlot::Loaded(Arc::new(preload_crate_sources(&nodes[id], self.keep_raw_for_strict)));
                self.loaded_count.fetch_add(1, Ordering::Relaxed);
                return true;
            }
        }
        loop {
            let pos = self.parse_cursor.load(Ordering::Relaxed);
            if pos >= self.order.len() {
                return false;
            }
            let id = self.order[pos];
            let read_pos = self.read_cursor.load(Ordering::Acquire);
            if pos >= read_pos {
                return false;
            }
            let pre_opt = {
                let Ok(guard) = self.slots[id].try_lock() else {
                    return false;
                };
                match &*guard {
                    PreloadSlot::Loaded(arc) => Some(Arc::clone(arc)),
                    PreloadSlot::Consumed | PreloadSlot::Empty => None,
                }
            };
            if let Some(pre) = pre_opt {
                if pre.try_parse_one(host_cfg) {
                    return true;
                }
                let _ = self
                    .parse_cursor
                    .compare_exchange(pos, pos + 1, Ordering::AcqRel, Ordering::Relaxed);
            } else {
                let _ = self
                    .parse_cursor
                    .compare_exchange(pos, pos + 1, Ordering::AcqRel, Ordering::Relaxed);
            }
        }
    }

    fn get_or_load(&self, node: &GraphNode) -> Arc<PreloadedCrate> {
        let mut guard = self.slots[node.id].lock().expect("preload slot lock");
        match &*guard {
            PreloadSlot::Loaded(arc) => Arc::clone(arc),
            PreloadSlot::Empty | PreloadSlot::Consumed => {
                let arc = Arc::new(preload_crate_sources(node, self.keep_raw_for_strict));
                *guard = PreloadSlot::Loaded(Arc::clone(&arc));
                self.loaded_count.fetch_add(1, Ordering::Relaxed);
                arc
            }
        }
    }

    fn release(&self, node_id: usize) {
        let prev = {
            let mut guard = self.slots[node_id].lock().expect("preload slot lock");
            std::mem::replace(&mut *guard, PreloadSlot::Consumed)
        };
        if matches!(prev, PreloadSlot::Loaded(_)) {
            self.loaded_count.fetch_sub(1, Ordering::Relaxed);
        }
    }
}

struct CriticalPriorities {
    dependents: Vec<Vec<usize>>,
    priorities: Vec<(u64, usize)>,
    self_weights: Vec<u64>,
}

fn compute_critical_priorities(nodes: &[GraphNode], levels: &[Vec<usize>]) -> CriticalPriorities {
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
    CriticalPriorities {
        dependents,
        priorities,
        self_weights: self_weight,
    }
}

pub fn run_compile_graph(args: &[String]) -> ExitCode {
    let mut workspace_arg: Option<PathBuf> = None;
    let mut dep_paths: Vec<PathBuf> = Vec::new();
    let mut packages: Vec<String> = Vec::new();
    let mut bin_target: Option<String> = None;
    let mut lazy = ColdConfig::lazy_bin();
    let mut lazy_roots: Vec<String> = Vec::new();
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
            "--bin" => {
                i += 1;
                if let Some(b) = args.get(i) {
                    bin_target = Some(b.clone());
                }
            }
            "--lazy" => lazy = true,
            "--lazy-root" => {
                i += 1;
                if let Some(r) = args.get(i) {
                    lazy = true;
                    lazy_roots.push(r.clone());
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
    let graph = match if let Some(ref bin_name) = bin_target {
        load_workspace_graph_for_bin(&workspace_path, bin_name)
    } else {
        load_workspace_graph(&workspace_path, &packages)
    } {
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
    if jobs >= 2 {
        tune_glibc_mmap_threshold();
    }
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
    if lazy && bin_target.is_some() {
        return run_whole_graph_lazy_bin(
            &graph,
            &shared_base,
            &lazy_roots,
            emit_dir.as_deref(),
            emit_obj,
            strict,
            verbose,
            jobs,
            total_start,
        );
    }
    let lazy_roots_ref = &lazy_roots;
    let transitive_deps = compute_transitive_deps(&graph.nodes);
    let CriticalPriorities {
        dependents,
        priorities,
        self_weights,
    } = compute_critical_priorities(&graph.nodes, &graph.levels);
    let n_nodes = graph.nodes.len();
    let worker_count = jobs.min(n_nodes.max(1)).max(1);
    let max_preloaded = (worker_count * 2).max(6);
    let preload_pool = PreloadPool::new(&graph.nodes, &graph.levels, &priorities, max_preloaded, strict);
    let host_cfg = default_host_cfg();

    let max_parked = if worker_count <= 1 { 0 } else { 4usize.min(n_nodes) };
    let max_deferred_s4: usize = if worker_count <= 1 { 0 } else { 10 };
    let max_deferred_s4_funcs: usize = 14_000;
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
    let total_weight: u64 = self_weights.iter().copied().sum();
    let busy_crates = AtomicUsize::new(init_ready_len);
    let giant_in_stage3 = AtomicUsize::new(0);
    let remaining_weight = AtomicU64::new(total_weight);
    let thread_budget = ThreadBudget::new(jobs);
    let intra_pool_lock = Mutex::new(());
    let abort = AtomicBool::new(false);
    let dag_lock = Mutex::new(DagState {
        ready_stage34: BinaryHeap::new(),
        ready_stage12_final: init_ready,
        ready_stage12_early: BinaryHeap::new(),
        ready_stage4: BinaryHeap::new(),
        stage12_started: vec![false; n_nodes],
        is_early_s12: vec![false; n_nodes],
        early_in_flight: 0,
        early_notified: vec![false; n_nodes],
        final_notified: vec![false; n_nodes],
        remaining_early_deps: remaining_deps.clone(),
        remaining_final_deps: remaining_deps,
        early_emitted: vec![None; n_nodes],
        final_emitted: vec![None; n_nodes],
        is_parked: vec![false; n_nodes],
        parked_count: 0,
        in_stage3: vec![false; n_nodes],
        stage3_start: vec![None; n_nodes],
        s3_ms_per_byte: 0.000045,
        stage4_jobs: (0..n_nodes).map(|_| None).collect(),
        deferred_s4_count: 0,
        deferred_s4_funcs: 0,
        outcomes: (0..n_nodes).map(|_| None).collect(),
        in_flight: 0,
        completed: 0,
        idle_unparked: 0,
    });
    let dag_cvar = Condvar::new();

    let nodes_ref = &graph.nodes;
    let trans_ref = &transitive_deps;
    let deps_map_ref = &dependents;
    let prio_ref = &priorities;
    let weights_ref = &self_weights;
    let base_ref = &shared_base;
    let emit_dir_ref = emit_dir.as_deref();
    let io_error: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
    let io_rlib_lens: Arc<Vec<AtomicUsize>> = Arc::new((0..n_nodes).map(|_| AtomicUsize::new(0)).collect());
    let io_nrx_lens: Arc<Vec<AtomicUsize>> = Arc::new((0..n_nodes).map(|_| AtomicUsize::new(0)).collect());
    let io_queue: Option<IoQueue> = if emit_dir.is_some() && worker_count >= 2 {
        Some(Arc::new((Mutex::new((VecDeque::with_capacity(64), false)), Condvar::new())))
    } else {
        None
    };
    let io_queue_ref = io_queue.as_ref();
    let drop_queue: Option<DropQueue> = if worker_count >= 2 {
        Some(Arc::new((Mutex::new((VecDeque::with_capacity(64), false)), Condvar::new())))
    } else {
        None
    };
    let drop_queue_ref = drop_queue.as_ref();
    let preload_ref = &preload_pool;
    let host_cfg_ref = &host_cfg;
    let busy_ref = &busy_crates;
    let giant_s3_ref = &giant_in_stage3;
    let rem_weight_ref = &remaining_weight;
    let budget_ref = &thread_budget;
    let intra_lock_ref = &intra_pool_lock;
    let abort_ref = &abort;
    let lock_ref = &dag_lock;
    let cvar_ref = &dag_cvar;

    let collect_extra_deps = |st: &DagState, id: usize, require_final: bool| -> Vec<Arc<SharedDepRecord>> {
        let deps = &trans_ref[id];
        let mut extra = Vec::with_capacity(deps.len());
        for &dep_id in deps {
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
            if st.remaining_early_deps[v] == 0
                && !st.stage12_started[v]
                && st.remaining_final_deps[v] > 0
                && (!deps_map_ref[v].is_empty() || weights_ref[v] >= 1_500_000)
            {
                let (cp, down) = prio_ref[v];
                st.ready_stage12_early.push((cp, down, Reverse(v)));
            }
        }
        st.update_busy(busy_ref);
        cvar_ref.notify_all();
    };

    let publish_final = |node_id: usize, rec: Option<Arc<SharedDepRecord>>| {
        let mut st = lock_ref.lock().expect("dag lock");
        if st.in_stage3[node_id] {
            st.in_stage3[node_id] = false;
            if let Some(start) = st.stage3_start[node_id].take() {
                let w = weights_ref[node_id];
                if w >= 100_000 {
                    let rate = (start.elapsed().as_secs_f64() * 1e3) / (w as f64);
                    st.s3_ms_per_byte = st.s3_ms_per_byte * 0.7 + rate.clamp(0.00003, 0.0006) * 0.3;
                }
            }
        }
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
                if st.is_early_s12[v] {
                    st.is_early_s12[v] = false;
                    st.early_in_flight -= 1;
                }
                let (cp, down) = prio_ref[v];
                if st.is_parked[v] {
                    st.ready_stage34.push((cp, down, Reverse(v)));
                } else if !st.stage12_started[v] {
                    st.ready_stage12_final.push((cp, down, Reverse(v)));
                }
            }
        }
        st.update_busy(busy_ref);
        cvar_ref.notify_all();
    };

    struct PanicAbortGuard<'a> {
        abort: &'a AtomicBool,
        cvar: &'a Condvar,
    }
    impl Drop for PanicAbortGuard<'_> {
        fn drop(&mut self) {
            if std::thread::panicking() {
                self.abort.store(true, Ordering::Release);
                self.cvar.notify_all();
            }
        }
    }

    let run_worker = |worker_idx: usize| {
        let _panic_guard = PanicAbortGuard {
            abort: abort_ref,
            cvar: cvar_ref,
        };
        let my_bit = if worker_idx < 64 { 1u64 << worker_idx } else { 0 };
        let lower_mask = if worker_idx < 64 { my_bit - 1 } else { u64::MAX };
        let mut pending_s4: Option<Box<Stage4Job>> = None;
        loop {
            let task = if let Some(job) = pending_s4.take() {
                WorkerTask::Stage4 { job }
            } else {
                let mut st = lock_ref.lock().expect("dag lock");
                st.idle_unparked |= my_bit;
                loop {
                    if (strict && abort_ref.load(Ordering::Acquire)) || st.completed == n_nodes {
                        st.idle_unparked &= !my_bit;
                        return;
                    }
                    st.clean_s12_heaps();
                    let is_lowest_idle = (st.idle_unparked & lower_mask) == 0;
                    let giant_active = giant_s3_ref.load(Ordering::Acquire) > 0;
                    if giant_active {
                        let max_with_giant = if worker_count >= 4 { 3 } else { 1 };
                        let cp_floor = 350_000u64;
                        let parked_cp_ready = st
                            .ready_stage34
                            .peek()
                            .is_some_and(|&(cp, _, Reverse(id))| !deps_map_ref[id].is_empty() && cp >= cp_floor);
                        if is_lowest_idle && st.in_flight < max_with_giant && !parked_cp_ready {
                            if let Some(&(cp, _, Reverse(id))) = st.ready_stage12_final.peek()
                                && !deps_map_ref[id].is_empty()
                                && cp >= cp_floor
                            {
                                st.ready_stage12_final.pop();
                                st.idle_unparked &= !my_bit;
                                st.stage12_started[id] = true;
                                st.in_flight += 1;
                                st.update_busy(busy_ref);
                                let extra = collect_extra_deps(&st, id, true);
                                break WorkerTask::Stage12 {
                                    node_id: id,
                                    extra_deps: extra,
                                };
                            }
                            if st.parked_count + st.early_in_flight < max_parked
                                && let Some(&(cp, _, Reverse(id))) = st.ready_stage12_early.peek()
                                && !deps_map_ref[id].is_empty()
                                && cp >= cp_floor
                            {
                                st.ready_stage12_early.pop();
                                st.idle_unparked &= !my_bit;
                                st.stage12_started[id] = true;
                                st.is_early_s12[id] = true;
                                st.early_in_flight += 1;
                                st.in_flight += 1;
                                st.update_busy(busy_ref);
                                let extra = collect_extra_deps(&st, id, false);
                                break WorkerTask::Stage12 {
                                    node_id: id,
                                    extra_deps: extra,
                                };
                            }
                        }
                        st = cvar_ref.wait(st).expect("dag cvar wait");
                        continue;
                    }

                    if is_lowest_idle && st.in_flight < worker_count && st.ready_stage34.is_empty() {
                        let top_final = st.ready_stage12_final.peek().copied();
                        let top_early = if st.parked_count + st.early_in_flight < max_parked {
                            st.ready_stage12_early.peek().copied()
                        } else {
                            None
                        };
                        let pick_early = match (top_final, top_early) {
                            (None, Some(_)) => true,
                            (Some((fcp, _, _)), Some((ecp, _, _))) => ecp > fcp.saturating_add(fcp / 8),
                            _ => false,
                        };
                        let best_s12 = if pick_early {
                            top_early.map(|(cp, _, Reverse(id))| (cp, id, true))
                        } else {
                            top_final.map(|(cp, _, Reverse(id))| (cp, id, false))
                        };
                        let top_s4 = st.ready_stage4.peek().copied();
                        let s4_pressure = st.deferred_s4_count >= max_deferred_s4 || st.deferred_s4_funcs >= max_deferred_s4_funcs;
                        let choose_s4 = match (best_s12, top_s4) {
                            (None, Some(_)) => true,
                            (Some((_, s12_id, _)), Some((s4_funcs, _, _))) => {
                                let s12_small_leaf = deps_map_ref[s12_id].is_empty() && weights_ref[s12_id] < 200_000;
                                s12_small_leaf || (s4_funcs >= 3500 && s4_pressure)
                            }
                            _ => false,
                        };
                        let cand_cp = if choose_s4 {
                            top_s4.map_or(0, |(_, w, _)| w)
                        } else {
                            best_s12.map_or(0, |(cp, _, _)| cp)
                        };
                        let imm_cp = if worker_count >= 2 && st.in_flight >= worker_count - 1 && cand_cp < 200_000 {
                            st.compute_imminent_cp(nodes_ref, prio_ref, weights_ref)
                        } else {
                            0
                        };
                        if imm_cp > cand_cp && cand_cp > 0 && st.in_flight > 0 {
                            let (next_st, _) = cvar_ref.wait_timeout(st, Duration::from_millis(6)).expect("dag cvar wait_timeout");
                            st = next_st;
                            continue;
                        }
                        if choose_s4 {
                            if let Some((_, _, Reverse(id))) = st.ready_stage4.pop() {
                                st.idle_unparked &= !my_bit;
                                let job = st.stage4_jobs[id].take().expect("stage4 job");
                                st.deferred_s4_count -= 1;
                                st.deferred_s4_funcs = st.deferred_s4_funcs.saturating_sub(job.funcs_count);
                                st.in_flight += 1;
                                st.update_busy(busy_ref);
                                if st.in_flight < worker_count {
                                    cvar_ref.notify_all();
                                }
                                break WorkerTask::Stage4 { job };
                            }
                        } else if let Some((_, id, is_early)) = best_s12 {
                            st.idle_unparked &= !my_bit;
                            if is_early {
                                st.ready_stage12_early.pop();
                                st.stage12_started[id] = true;
                                st.is_early_s12[id] = true;
                                st.early_in_flight += 1;
                                st.in_flight += 1;
                                st.update_busy(busy_ref);
                                if st.in_flight < worker_count {
                                    cvar_ref.notify_all();
                                }
                                let extra = collect_extra_deps(&st, id, false);
                                break WorkerTask::Stage12 {
                                    node_id: id,
                                    extra_deps: extra,
                                };
                            } else {
                                st.ready_stage12_final.pop();
                                st.stage12_started[id] = true;
                                st.in_flight += 1;
                                st.update_busy(busy_ref);
                                if st.in_flight < worker_count {
                                    cvar_ref.notify_all();
                                }
                                let extra = collect_extra_deps(&st, id, true);
                                break WorkerTask::Stage12 {
                                    node_id: id,
                                    extra_deps: extra,
                                };
                            }
                        } else if worker_count >= 2 && preload_ref.has_idle_work() {
                            st.idle_unparked &= !my_bit;
                            st.in_flight += 1;
                            st.update_busy(busy_ref);
                            if st.in_flight < worker_count {
                                cvar_ref.notify_all();
                            }
                            drop(st);
                            let did_work = preload_ref.do_one_idle_step(nodes_ref, host_cfg_ref);
                            st = lock_ref.lock().expect("dag lock");
                            st.in_flight -= 1;
                            st.idle_unparked |= my_bit;
                            st.update_busy(busy_ref);
                            if did_work {
                                cvar_ref.notify_all();
                                continue;
                            }
                        }
                    }
                    if st.in_flight == 0 && st.parked_count == 0 && st.deferred_s4_count == 0 {
                        st.idle_unparked &= !my_bit;
                        return;
                    }
                    st = cvar_ref.wait(st).expect("dag cvar wait");
                }
            };

            match task {
                WorkerTask::Stage12 { node_id, extra_deps } => {
                    let node = &nodes_ref[node_id];
                    let has_dependents = !deps_map_ref[node_id].is_empty();
                    let my_weight = weights_ref[node_id];
                    let is_giant = my_weight >= 3_000_000;
                    let is_cp_heavy = has_dependents && my_weight >= 350_000;
                    let w_s12 = my_weight / 3;
                    let w_lo = my_weight / 3;
                    let w_be = my_weight - w_s12 - w_lo;
                    let cg_cap = |min_heavy: usize| -> usize {
                        if jobs <= 1 {
                            return 1;
                        }
                        if !is_giant && giant_s3_ref.load(Ordering::Relaxed) > 0 {
                            return 1;
                        }
                        let rem = rem_weight_ref.load(Ordering::Relaxed);
                        let is_straggler = my_weight.saturating_mul(jobs as u64) >= rem;
                        if (is_giant || is_straggler || is_cp_heavy) && min_heavy >= 2 {
                            if is_giant && giant_s3_ref.load(Ordering::Relaxed) > 0 {
                                return jobs;
                            }
                            let busy = busy_ref.load(Ordering::Relaxed);
                            if busy <= 2 || is_straggler {
                                return jobs;
                            }
                            if is_giant {
                                return (jobs - 1).max(2);
                            }
                            return (jobs / 2).max(2);
                        }
                        budget_ref.available_for(busy_ref, 0)
                    };
                    let emit_early_for_node = has_dependents && worker_count >= 2;
                    let mut on_early = |rec: Option<Arc<SharedDepRecord>>| {
                        publish_early(node_id, rec);
                    };
                    let node_lazy = lazy.then(|| LazyConfig {
                        enabled: true,
                        whole_workspace: false,
                        include_pub_roots: node.kind == CrateKind::Lib,
                        roots: lazy_roots_ref.clone(),
                    });
                    let s12_res = if strict {
                        run_stage12(
                            node,
                            preload_ref,
                            base_ref,
                            &extra_deps,
                            emit_early_for_node,
                            host_cfg_ref,
                            strict,
                            abort_ref,
                            &cg_cap,
                            intra_lock_ref,
                            node_lazy.as_ref(),
                            &mut on_early,
                        )
                    } else {
                        let s12_start = Instant::now();
                        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            run_stage12(
                                node,
                                preload_ref,
                                base_ref,
                                &extra_deps,
                                emit_early_for_node,
                                host_cfg_ref,
                                strict,
                                abort_ref,
                                &cg_cap,
                                intra_lock_ref,
                                node_lazy.as_ref(),
                                &mut on_early,
                            )
                        })) {
                            Ok(r) => r,
                            Err(payload) => Err(Box::new(fail_outcome(
                                node,
                                s12_start,
                                format!("panic in stage12: {}", panic_payload_msg(&payload)),
                            ))),
                        }
                    };
                    preload_ref.release(node_id);
                    match s12_res {
                        Ok(entry) => {
                            rem_weight_ref.fetch_sub(w_s12, Ordering::Relaxed);
                            let final_deps = {
                                let mut st = lock_ref.lock().expect("dag lock");
                                if st.is_early_s12[node_id] {
                                    st.is_early_s12[node_id] = false;
                                    st.early_in_flight -= 1;
                                }
                                let g_active = giant_s3_ref.load(Ordering::Acquire) > 0;
                                if st.remaining_final_deps[node_id] == 0 && !(g_active && !has_dependents) {
                                    st.in_stage3[node_id] = true;
                                    st.stage3_start[node_id] = Some(Instant::now());
                                    Some(collect_extra_deps(&st, node_id, true))
                                } else {
                                    let ready_now = st.remaining_final_deps[node_id] == 0;
                                    st.is_parked[node_id] = true;
                                    st.parked_count += 1;
                                    if ready_now {
                                        let (cp, down) = prio_ref[node_id];
                                        st.ready_stage34.push((cp, down, Reverse(node_id)));
                                    }
                                    st.in_flight -= 1;
                                    st.update_busy(busy_ref);
                                    cvar_ref.notify_all();
                                    loop {
                                        if strict && abort_ref.load(Ordering::Acquire) {
                                            st.is_parked[node_id] = false;
                                            st.parked_count -= 1;
                                            cvar_ref.notify_all();
                                            return;
                                        }
                                        let ga = giant_s3_ref.load(Ordering::Acquire) > 0;
                                        let slot_limit = if ga {
                                            if has_dependents && prio_ref[node_id].0 >= 1_500_000 {
                                                if worker_count >= 4 { 2 } else { 1 }
                                            } else {
                                                0
                                            }
                                        } else {
                                            worker_count
                                        };
                                        if st.remaining_final_deps[node_id] == 0
                                            && st.in_flight < slot_limit
                                            && st.ready_stage34.peek().is_some_and(|&(_, _, Reverse(top))| top == node_id)
                                        {
                                            st.ready_stage34.pop();
                                            st.is_parked[node_id] = false;
                                            st.parked_count -= 1;
                                            st.in_stage3[node_id] = true;
                                            st.stage3_start[node_id] = Some(Instant::now());
                                            st.in_flight += 1;
                                            st.update_busy(busy_ref);
                                            cvar_ref.notify_all();
                                            break Some(collect_extra_deps(&st, node_id, true));
                                        }
                                        st = cvar_ref.wait(st).expect("dag cvar wait");
                                    }
                                }
                            };
                            if let Some(final_deps) = final_deps {
                                let mut on_final = |rec: Option<Arc<SharedDepRecord>>| {
                                    publish_final(node_id, rec);
                                };
                                let s3_res = if strict {
                                    run_stage3(
                                        node,
                                        entry,
                                        base_ref,
                                        &final_deps,
                                        has_dependents,
                                        is_giant,
                                        worker_count,
                                        emit_dir_ref,
                                        strict,
                                        abort_ref,
                                        jobs,
                                        my_weight,
                                        w_lo,
                                        w_be,
                                        busy_ref,
                                        giant_s3_ref,
                                        cvar_ref,
                                        rem_weight_ref,
                                        budget_ref,
                                        &cg_cap,
                                        intra_lock_ref,
                                        io_queue_ref,
                                        drop_queue_ref,
                                        &mut on_final,
                                    )
                                } else {
                                    let s3_start = entry.started;
                                    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                                        run_stage3(
                                            node,
                                            entry,
                                            base_ref,
                                            &final_deps,
                                            has_dependents,
                                            is_giant,
                                            worker_count,
                                            emit_dir_ref,
                                            strict,
                                            abort_ref,
                                            jobs,
                                            my_weight,
                                            w_lo,
                                            w_be,
                                            busy_ref,
                                            giant_s3_ref,
                                            cvar_ref,
                                            rem_weight_ref,
                                            budget_ref,
                                            &cg_cap,
                                            intra_lock_ref,
                                            io_queue_ref,
                                            drop_queue_ref,
                                            &mut on_final,
                                        )
                                    })) {
                                        Ok(r) => r,
                                        Err(payload) => Err(Box::new(fail_outcome(
                                            node,
                                            s3_start,
                                            format!("panic in stage3: {}", panic_payload_msg(&payload)),
                                        ))),
                                    }
                                };
                                match s3_res {
                                    Ok(s4_job) => {
                                        let mut st = lock_ref.lock().expect("dag lock");
                                        st.clean_s12_heaps();
                                        let own_s3_waiting = !st.ready_stage34.is_empty();
                                        let cp_s12_waiting = st
                                            .ready_stage12_final
                                            .peek()
                                            .is_some_and(|&(_, _, Reverse(id))| !deps_map_ref[id].is_empty())
                                            || (st.parked_count + st.early_in_flight < max_parked
                                                && st
                                                    .ready_stage12_early
                                                    .peek()
                                                    .is_some_and(|&(_, _, Reverse(id))| !deps_map_ref[id].is_empty()));
                                        let slot_needed = st.in_flight >= worker_count;
                                        let has_s4_budget = worker_count >= 2
                                            && slot_needed
                                            && s4_job.defined >= 64
                                            && st.deferred_s4_count < max_deferred_s4
                                            && st.deferred_s4_funcs.saturating_add(s4_job.funcs_count) <= max_deferred_s4_funcs;
                                        let should_defer = own_s3_waiting || (has_dependents && cp_s12_waiting);
                                        if has_s4_budget && should_defer {
                                            let funcs_count = s4_job.funcs_count;
                                            st.stage4_jobs[node_id] = Some(Box::new(s4_job));
                                            st.ready_stage4.push((funcs_count, w_be, Reverse(node_id)));
                                            st.deferred_s4_count += 1;
                                            st.deferred_s4_funcs = st.deferred_s4_funcs.saturating_add(funcs_count);
                                            st.in_flight -= 1;
                                            st.update_busy(busy_ref);
                                            cvar_ref.notify_all();
                                        } else {
                                            pending_s4 = Some(Box::new(s4_job));
                                        }
                                    }
                                    Err(outcome) => {
                                        rem_weight_ref.fetch_sub(w_lo + w_be, Ordering::Relaxed);
                                        publish_final(node_id, None);
                                        let mut st = lock_ref.lock().expect("dag lock");
                                        st.in_flight -= 1;
                                        st.completed += 1;
                                        st.outcomes[node_id] = Some(*outcome);
                                        st.update_busy(busy_ref);
                                        cvar_ref.notify_all();
                                    }
                                }
                            }
                        }
                        Err(outcome) => {
                            rem_weight_ref.fetch_sub(my_weight, Ordering::Relaxed);
                            publish_final(node_id, None);
                            let mut st = lock_ref.lock().expect("dag lock");
                            if st.is_early_s12[node_id] {
                                st.is_early_s12[node_id] = false;
                                st.early_in_flight -= 1;
                            }
                            st.in_flight -= 1;
                            st.completed += 1;
                            st.outcomes[node_id] = Some(*outcome);
                            st.update_busy(busy_ref);
                            cvar_ref.notify_all();
                        }
                    }
                }
                WorkerTask::Stage4 { job } => {
                    let node_id = job.node_id;
                    let w_be = job.w_be;
                    let node = &nodes_ref[node_id];
                    let outcome = if strict {
                        run_stage4(
                            node,
                            *job,
                            emit_dir_ref,
                            emit_obj,
                            strict,
                            abort_ref,
                            jobs,
                            busy_ref,
                            giant_s3_ref,
                            rem_weight_ref,
                            budget_ref,
                            io_queue_ref,
                            drop_queue_ref,
                        )
                    } else {
                        let s4_start = job.started;
                        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            run_stage4(
                                node,
                                *job,
                                emit_dir_ref,
                                emit_obj,
                                strict,
                                abort_ref,
                                jobs,
                                busy_ref,
                                giant_s3_ref,
                                rem_weight_ref,
                                budget_ref,
                                io_queue_ref,
                                drop_queue_ref,
                            )
                        })) {
                            Ok(o) => o,
                            Err(payload) => fail_outcome(node, s4_start, format!("panic in stage4: {}", panic_payload_msg(&payload))),
                        }
                    };
                    rem_weight_ref.fetch_sub(w_be, Ordering::Relaxed);
                    publish_final(node_id, outcome.dep_record.clone());
                    let mut st = lock_ref.lock().expect("dag lock");
                    st.in_flight -= 1;
                    st.completed += 1;
                    st.outcomes[node_id] = Some(outcome);
                    st.update_busy(busy_ref);
                    cvar_ref.notify_all();
                }
            }
        }
    };

    let mut drop_handles: Vec<std::thread::JoinHandle<()>> = Vec::new();
    if let Some(ref queue) = drop_queue {
        let drop_workers = if worker_count >= 2 { 2 } else { 1 };
        for di in 0..drop_workers {
            let q = Arc::clone(queue);
            let h = std::thread::Builder::new()
                .name(format!("graph-drop-{di}"))
                .stack_size(nanorust_front::pool::WORKER_STACK_BYTES_MAX)
                .spawn(move || {
                    let (lock, cvar) = &*q;
                    loop {
                        let item = {
                            let mut guard = lock.lock().expect("drop queue lock");
                            loop {
                                if let Some(it) = guard.0.pop_front() {
                                    break Some(it);
                                }
                                if guard.1 {
                                    break None;
                                }
                                guard = cvar.wait(guard).expect("drop queue wait");
                            }
                        };
                        let Some(item) = item else {
                            break;
                        };
                        drop(item);
                    }
                })
                .expect("spawn graph drop thread");
            drop_handles.push(h);
        }
    }

    let mut io_handles: Vec<std::thread::JoinHandle<()>> = Vec::new();
    if let Some(ref queue) = io_queue {
        let io_workers = if worker_count >= 2 { 2 } else { 1 };
        for io_idx in 0..io_workers {
            let q = Arc::clone(queue);
            let lens = Arc::clone(&io_rlib_lens);
            let nrx_lens = Arc::clone(&io_nrx_lens);
            let err_slot = Arc::clone(&io_error);
            let h = std::thread::Builder::new()
                .name(format!("graph-io-{io_idx}"))
                .stack_size(nanorust_front::pool::WORKER_STACK_BYTES_MAX)
                .spawn(move || {
                    let (lock, cvar) = &*q;
                    loop {
                        let job = {
                            let mut guard = lock.lock().expect("io queue lock");
                            loop {
                                if let Some(j) = guard.0.pop_front() {
                                    break Some(j);
                                }
                                if guard.1 {
                                    break None;
                                }
                                guard = cvar.wait(guard).expect("io queue wait");
                            }
                        };
                        let Some(job) = job else {
                            break;
                        };
                        let write_err = match job {
                            IoTask::Nrx { path, owned, static_bytes } => {
                                let nrx_slice: &[u8] = match (&owned, static_bytes) {
                                    (_, Some(s)) => s,
                                    (Some(v), None) => v.as_slice(),
                                    (None, None) => &[],
                                };
                                std::fs::write(&path, nrx_slice)
                                    .err()
                                    .map(|err| format!("write {}: {err}", path.display()))
                            }
                            IoTask::EmitNrx {
                                node_id,
                                crate_name,
                                path,
                                mut world,
                                module,
                            } => {
                                let nrx_bytes = nrx::emit_nrx_parts(&crate_name, &mut world.0, &module);
                                if let Err(err) = nanorust_export::Record::open(&nrx_bytes) {
                                    Some(format!("compile-graph produced invalid .nrx for {crate_name}: {err:?}"))
                                } else {
                                    nrx_lens[node_id].store(nrx_bytes.len(), Ordering::Relaxed);
                                    std::fs::write(&path, &nrx_bytes)
                                        .err()
                                        .map(|err| format!("write {}: {err}", path.display()))
                                }
                            }
                            IoTask::Rlib {
                                node_id,
                                crate_name,
                                rlib_path,
                                obj,
                            } => match rlib::write_rlib_to_file(&rlib_path, &crate_name, &obj) {
                                Ok(len) => {
                                    lens[node_id].store(len, Ordering::Relaxed);
                                    None
                                }
                                Err(err) => Some(format!("write {}: {err}", rlib_path.display())),
                            },
                            IoTask::Obj { obj_path, obj } => std::fs::write(&obj_path, &*obj)
                                .err()
                                .map(|err| format!("write {}: {err}", obj_path.display())),
                        };
                        if let Some(msg) = write_err {
                            let mut eg = err_slot.lock().expect("io err lock");
                            if eg.is_none() {
                                *eg = Some(msg);
                            }
                        }
                    }
                })
                .expect("spawn graph io thread");
            io_handles.push(h);
        }
    }

    let total_threads = if worker_count <= 1 { 1 } else { worker_count + max_parked };
    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(total_threads);
        for idx in 0..total_threads {
            let h = std::thread::Builder::new()
                .name(format!("graph-dag-{idx}"))
                .stack_size(nanorust_front::pool::WORKER_STACK_BYTES_MAX)
                .spawn_scoped(scope, move || run_worker(idx))
                .expect("spawn dag worker");
            handles.push(h);
        }
        for h in handles {
            if let Err(payload) = h.join() {
                std::panic::resume_unwind(payload);
            }
        }
    });
    if let Some(ref queue) = io_queue {
        let (lock, cvar) = &**queue;
        let mut guard = lock.lock().expect("io queue close");
        guard.1 = true;
        cvar.notify_all();
    }
    if let Some(ref queue) = drop_queue {
        let (lock, cvar) = &**queue;
        let mut guard = lock.lock().expect("drop queue close");
        guard.1 = true;
        cvar.notify_all();
    }
    for handle in io_handles {
        let _ = handle.join();
    }
    for handle in drop_handles {
        let _ = handle.join();
    }
    let io_err_opt = io_error.lock().expect("io err lock").take();
    if let Some(err) = io_err_opt {
        if strict {
            panic!("strict compile-graph failed: {err}");
        }
        eprintln!("compile-graph: {err}");
        return ExitCode::from(1);
    }

    let mut outcomes = dag_lock.into_inner().expect("dag into_inner").outcomes;
    for (idx, slot) in outcomes.iter_mut().enumerate() {
        let len = io_rlib_lens[idx].load(Ordering::Relaxed);
        let nlen = io_nrx_lens[idx].load(Ordering::Relaxed);
        if let Some(outcome) = slot.as_mut() {
            if len > 0 {
                outcome.rlib_bytes = len;
            }
            if nlen > 0 {
                outcome.nrx_bytes = nlen;
            }
        }
    }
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

fn collect_mod_paths(root_path: &Path, root_source: &str, raw_files_map: &HashMap<PathBuf, String>) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut seen: std::collections::HashSet<PathBuf> = std::collections::HashSet::new();
    let mut queue: std::collections::VecDeque<(PathBuf, &str)> = std::collections::VecDeque::new();
    queue.push_back((root_path.to_path_buf(), root_source));
    while let Some((parent_path, src)) = queue.pop_front() {
        let Some(dir) = parent_path.parent() else {
            continue;
        };
        let stem = parent_path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
        let is_dir_mod = matches!(stem, "lib" | "main" | "mod");
        for line in src.lines() {
            let t = line.trim();
            let rest = t
                .strip_prefix("pub mod ")
                .or_else(|| t.strip_prefix("pub(crate) mod "))
                .or_else(|| t.strip_prefix("pub(super) mod "))
                .or_else(|| t.strip_prefix("mod "));
            let Some(rest) = rest else {
                continue;
            };
            if !rest.ends_with(';') {
                continue;
            }
            let name = rest.trim_end_matches(';').trim();
            if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                continue;
            }
            let candidates = if is_dir_mod {
                [dir.join(format!("{name}.rs")), dir.join(name).join("mod.rs")]
            } else {
                [dir.join(stem).join(format!("{name}.rs")), dir.join(stem).join(name).join("mod.rs")]
            };
            for candidate in candidates {
                if let Some(child_src) = raw_files_map.get(&candidate) {
                    if seen.insert(candidate.clone()) {
                        out.push(candidate.clone());
                        queue.push_back((candidate, child_src.as_str()));
                    }
                    break;
                }
            }
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn run_stage12(
    node: &GraphNode,
    preload_pool: &PreloadPool,
    base_deps: &SharedBaseDeps,
    extra_deps: &[Arc<SharedDepRecord>],
    emit_early: bool,
    host_cfg: &[(String, Option<String>)],
    strict: bool,
    abort: &AtomicBool,
    worker_cap: &(dyn Fn(usize) -> usize + Sync),
    intra_pool_lock: &Mutex<()>,
    lazy: Option<&LazyConfig>,
    publish_early: &mut dyn FnMut(Option<Arc<SharedDepRecord>>),
) -> Result<ParkedEntry, Box<NodeOutcome>> {
    let started = Instant::now();
    let pre = preload_pool.get_or_load(node);
    if pre.root_err.is_some() || pre.parse_order.is_empty() {
        let msg = pre.root_err.clone().unwrap_or_else(|| format!("read {}", node.root.display()));
        if strict {
            abort.store(true, Ordering::Release);
            panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
        }
        return Err(Box::new(fail_outcome(node, started, msg)));
    }

    if strict {
        if let Some(ref source) = pre.root_source {
            let mut check_file = File::default();
            if let Some(err) = check_file.parse(source, node.edition) {
                let msg = format!("parse {}: {err:?}", node.root.display());
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
        }
        for p in &pre.ordered_paths {
            if let Some(text) = pre.raw_files.get(p) {
                let mut cf = File::default();
                if let Some(err) = cf.parse(text, node.edition) {
                    let msg = format!("parse {}: {err:?}", p.display());
                    abort.store(true, Ordering::Release);
                    panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
                }
            }
        }
    }

    let cfg = host_cfg.to_vec();
    let lib_ref = (!pre.macro_lib.is_empty()).then_some(&pre.macro_lib);
    let mod_count = pre.parse_order.len().saturating_sub(1);
    let mut preloaded: HashMap<PathBuf, nanorust_front::collect::SourceFile> = HashMap::with_capacity(mod_count);
    let mut mod_idx_map: HashMap<&Path, usize> = HashMap::with_capacity(mod_count);
    let mut pending_indices: Vec<usize> = Vec::new();
    for idx in 1..pre.parse_order.len() {
        let (ref p, _) = pre.parse_order[idx];
        mod_idx_map.insert(p.as_path(), idx);
        if pre.parsed_done[idx].load(Ordering::Acquire) {
            if let Some(sf) = pre.take_or_parse(idx, host_cfg) {
                preloaded.insert(p.clone(), sf);
            }
        } else {
            pending_indices.push(idx);
        }
    }
    if pending_indices.len() >= 4 {
        let parse_min = if pending_indices.len() >= 8 { usize::MAX } else { 2 };
        let cap_parse = worker_cap(parse_min);
        if cap_parse >= 2
            && let Ok(_guard) = intra_pool_lock.try_lock()
        {
            let p_workers =
                nanorust_front::pool::workers_for_cap(pending_indices.len(), nanorust_front::pool::MIN_ITEMS_PER_WORKER_PARSE, cap_parse);
            if p_workers >= 2 {
                let next = AtomicUsize::new(0);
                let mut slots: Vec<Vec<(PathBuf, nanorust_front::collect::SourceFile)>> = (0..p_workers).map(|_| Vec::new()).collect();
                let pending_ref = &pending_indices;
                let pre_ref = pre.as_ref();
                nanorust_front::pool::run_workers_mut(&mut slots, |_, out| {
                    loop {
                        let pos = next.fetch_add(1, Ordering::Relaxed);
                        if pos >= pending_ref.len() {
                            break;
                        }
                        let idx = pending_ref[pos];
                        if let Some(sf) = pre_ref.take_or_parse(idx, host_cfg) {
                            out.push((pre_ref.parse_order[idx].0.clone(), sf));
                        }
                    }
                });
                for part in slots {
                    for (p, sf) in part {
                        preloaded.insert(p, sf);
                    }
                }
            }
        }
    }
    let root = pre.take_or_parse(0, host_cfg).expect("preloaded root source");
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
            if let Some(&idx) = mod_idx_map.get(candidate.as_path())
                && let Some(sf) = pre.take_or_parse(idx, host_cfg)
            {
                return Some(sf);
            }
            let text_opt = pre
                .raw_files
                .get(&candidate)
                .cloned()
                .or_else(|| std::fs::read_to_string(&candidate).ok());
            if let Some(text) = text_opt {
                let ps = candidate.to_string_lossy().into_owned();
                let mod_read = |p: &str| std::fs::read(p).ok();
                let mod_env = MacroEnv {
                    env: Some(&pre.env_vars),
                    read_file: Some(&mod_read),
                };
                return Some(expand_or_parse_source(&ps, text, edition, host_cfg, &mod_env, lib_ref));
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
    let prepared = match prepare_and_check_crate_lazy(
        root,
        &mut load,
        base_deps,
        extra_deps,
        config,
        Some(worker_cap),
        Some(intra_pool_lock),
        emit_early.then_some(&mut early_cb as &mut dyn FnMut(&mut nanorust_front::world::World)),
        lazy,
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

fn verify_module_pooled(
    module: &nanorust_ir::Module,
    want_threads: usize,
    burst: usize,
    busy_ref: &AtomicUsize,
    budget: &ThreadBudget,
    intra_pool_lock: &Mutex<()>,
) -> Result<(), nanorust_ir::VerifyError> {
    nanorust_ir::verify_decls(module)?;
    let count = module.funcs.len();
    if count == 0 {
        return Ok(());
    }
    if want_threads >= 2
        && count >= 2
        && let Ok(_pool_guard) = intra_pool_lock.try_lock()
    {
        let (verify_threads, _verify_guard) = budget.acquire(busy_ref, want_threads, burst);
        if verify_threads >= 2 {
            let chunk = (count / (verify_threads * 8)).clamp(1, 64);
            let next = AtomicUsize::new(0);
            let failed = AtomicBool::new(false);
            let first: Mutex<Option<(usize, nanorust_ir::VerifyError)>> = Mutex::new(None);
            nanorust_front::pool::run_workers(verify_threads, |_, _| {
                let mut scratch = nanorust_front::pool::take_verify_scratch();
                loop {
                    if failed.load(Ordering::Relaxed) {
                        break;
                    }
                    let start = next.fetch_add(chunk, Ordering::Relaxed);
                    if start >= count {
                        break;
                    }
                    let end = (start + chunk).min(count);
                    for index in start..end {
                        if let Err(error) = nanorust_ir::verify_function_scratch(module, nanorust_ir::FuncId::new(index), &mut scratch) {
                            failed.store(true, Ordering::Relaxed);
                            let mut slot = first.lock().expect("verify error slot");
                            if slot.as_ref().is_none_or(|(at, _)| index < *at) {
                                *slot = Some((index, error));
                            }
                            break;
                        }
                    }
                }
                nanorust_front::pool::put_verify_scratch(scratch);
            });
            drop(_verify_guard);
            drop(_pool_guard);
            return match first.into_inner().expect("verify error slot") {
                Some((_, error)) => Err(error),
                None => Ok(()),
            };
        }
    }
    let mut scratch = nanorust_front::pool::take_verify_scratch();
    let mut res = Ok(());
    for index in 0..count {
        if let Err(error) = nanorust_ir::verify_function_scratch(module, nanorust_ir::FuncId::new(index), &mut scratch) {
            res = Err(error);
            break;
        }
    }
    nanorust_front::pool::put_verify_scratch(scratch);
    res
}

#[allow(clippy::too_many_arguments)]
fn run_stage3(
    node: &GraphNode,
    mut entry: ParkedEntry,
    base_deps: &SharedBaseDeps,
    final_deps: &[Arc<SharedDepRecord>],
    has_dependents: bool,
    is_giant: bool,
    worker_count: usize,
    emit_dir: Option<&Path>,
    strict: bool,
    abort: &AtomicBool,
    jobs: usize,
    my_weight: u64,
    w_lo: u64,
    w_be: u64,
    busy_ref: &AtomicUsize,
    giant_s3_ref: &AtomicUsize,
    dag_cvar: &Condvar,
    rem_weight_ref: &AtomicU64,
    budget: &ThreadBudget,
    worker_cap: &(dyn Fn(usize) -> usize + Sync),
    intra_pool_lock: &Mutex<()>,
    io_queue: Option<&IoQueue>,
    drop_queue: Option<&DropQueue>,
    publish_nrx: &mut dyn FnMut(Option<Arc<SharedDepRecord>>),
) -> Result<Stage4Job, Box<NodeOutcome>> {
    let started = entry.started;
    if let Err(err) = upgrade_prepared_deps(&mut entry.prepared, base_deps, final_deps) {
        let msg = format!("front error: {err:?}");
        if strict {
            abort.store(true, Ordering::Release);
            panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
        }
        return Err(Box::new(fail_outcome(node, started, msg)));
    }
    let _ = my_weight;
    let mut giant_guard = GiantStage3Guard::new(giant_s3_ref, dag_cvar, is_giant && has_dependents && worker_count >= 2);
    let (mut built, to_verify, _cold_timings) = match lower_and_finish_crate(entry.prepared, Some(worker_cap), Some(intra_pool_lock), true)
    {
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

    let defined = built.module.funcs.iter().filter(|f| f.body.is_some()).count();
    let want_verify = if jobs <= 1 || defined < 32 || (!is_giant && giant_s3_ref.load(Ordering::Relaxed) > 0) {
        1
    } else {
        jobs.min(defined / 16).max(1)
    };
    let rem_vf = rem_weight_ref.load(Ordering::Relaxed);
    let is_straggler_vf = my_weight.saturating_mul(jobs as u64) >= rem_vf;
    let burst = if is_straggler_vf || (is_giant && giant_s3_ref.load(Ordering::Relaxed) > 0) {
        jobs.saturating_sub(1)
    } else if is_giant {
        1
    } else {
        0
    };
    if verify_module_pooled(&built.module, want_verify, burst, busy_ref, budget, intra_pool_lock).is_err() {
        verify_and_prune_cold_program(&mut built, &node.crate_name, &to_verify, strict);
        if let Err(err) = verify_module_pooled(&built.module, want_verify, burst, busy_ref, budget, intra_pool_lock) {
            let msg = format!("codegen error: verify failed: {err:?}");
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return Err(Box::new(fail_outcome(node, started, msg)));
        }
    }
    giant_guard.release();

    if strict {
        if built.signature_errors > 0 || !built.refused.is_empty() {
            abort.store(true, Ordering::Release);
        }
        enforce_strict_cold(&node.crate_name, &built);
    }

    let bodies_count = built.bodies;
    let checked_count = built.checked;
    let lowered_count = built.lowered;
    let sig_err_count = built.signature_errors;
    let refused_count = built.refused.len();
    let mut world = built.world;
    let module = Arc::new(built.module);
    let funcs_count = module.funcs.len();
    enqueue_drop(drop_queue, DropItem::Items(Box::new(built.items)));
    drop(built.precompiled);
    drop(built.unresolved_extern_counts);
    drop(built.refused);

    let async_leaf_nrx = !has_dependents && emit_dir.is_some() && io_queue.is_some();
    let need_nrx = has_dependents || (emit_dir.is_some() && !async_leaf_nrx);
    let (nrx_len, mut nrx_owned, nrx_leak_opt, dep_record) = if async_leaf_nrx {
        publish_nrx(None);
        let dir = emit_dir.expect("emit dir");
        let queue = io_queue.expect("io queue");
        let stem = if node.kind == CrateKind::Bin {
            node.package_name.replace('-', "_")
        } else {
            node.crate_name.clone()
        };
        let nrx_path = dir.join(format!("{stem}.nrx"));
        let (lock, cvar) = &**queue;
        let mut guard = lock.lock().expect("io queue push");
        guard.0.push_back(IoTask::EmitNrx {
            node_id: node.id,
            crate_name: node.crate_name.clone(),
            path: nrx_path,
            world: SendWorld::new(world),
            module: Arc::clone(&module),
        });
        cvar.notify_one();
        (0, None, None, None)
    } else if need_nrx {
        let nrx_bytes = nrx::emit_nrx_parts(&node.crate_name, &mut world, &module);
        let len = nrx_bytes.len();
        let res = if has_dependents {
            let nrx_leak: &'static [u8] = Box::leak(nrx_bytes.into_boxed_slice());
            let rec = match SharedDepRecord::from_bytes(nrx_leak, false) {
                Ok(rec) => Arc::new(rec),
                Err(err) => {
                    abort.store(true, Ordering::Release);
                    panic!("compile-graph produced invalid .nrx for {}: {err:?}", node.crate_name);
                }
            };
            publish_nrx(Some(Arc::clone(&rec)));
            (len, None, Some(nrx_leak), Some(rec))
        } else {
            if let Err(err) = nanorust_export::Record::open(&nrx_bytes) {
                abort.store(true, Ordering::Release);
                panic!("compile-graph produced invalid .nrx for {}: {err:?}", node.crate_name);
            }
            publish_nrx(None);
            (len, Some(nrx_bytes), None, None)
        };
        enqueue_drop(drop_queue, DropItem::World(SendWorld::new(world)));
        res
    } else {
        publish_nrx(None);
        enqueue_drop(drop_queue, DropItem::World(SendWorld::new(world)));
        (0, None, None, None)
    };

    if !async_leaf_nrx && let (Some(dir), Some(queue)) = (emit_dir, io_queue) {
        let stem = if node.kind == CrateKind::Bin {
            node.package_name.replace('-', "_")
        } else {
            node.crate_name.clone()
        };
        let nrx_path = dir.join(format!("{stem}.nrx"));
        let (lock, cvar) = &**queue;
        let mut guard = lock.lock().expect("io queue push");
        guard.0.push_back(IoTask::Nrx {
            path: nrx_path,
            owned: nrx_owned.take(),
            static_bytes: nrx_leak_opt,
        });
        cvar.notify_one();
    } else if emit_dir.is_none() {
        drop(nrx_owned.take());
    }

    rem_weight_ref.fetch_sub(w_lo, Ordering::Relaxed);
    Ok(Stage4Job {
        node_id: node.id,
        module,
        defined,
        bodies_count,
        checked_count,
        lowered_count,
        funcs_count,
        sig_err_count,
        refused_count,
        nrx_len,
        nrx_owned,
        nrx_static: nrx_leak_opt,
        dep_record,
        started,
        is_giant,
        my_weight,
        w_be,
    })
}

#[allow(clippy::too_many_arguments)]
fn run_stage4(
    node: &GraphNode,
    job: Stage4Job,
    emit_dir: Option<&Path>,
    emit_obj: bool,
    strict: bool,
    abort: &AtomicBool,
    jobs: usize,
    busy_ref: &AtomicUsize,
    giant_s3_ref: &AtomicUsize,
    rem_weight_ref: &AtomicU64,
    budget: &ThreadBudget,
    io_queue: Option<&IoQueue>,
    drop_queue: Option<&DropQueue>,
) -> NodeOutcome {
    let Stage4Job {
        node_id: _,
        module,
        defined,
        bodies_count,
        checked_count,
        lowered_count,
        funcs_count,
        sig_err_count,
        refused_count,
        nrx_len,
        nrx_owned,
        nrx_static: nrx_leak_opt,
        dep_record,
        started,
        is_giant,
        my_weight,
        w_be: _,
    } = job;
    let target = if cfg!(target_arch = "aarch64") {
        nanorust_backend::Target::Aarch64Linux
    } else {
        nanorust_backend::Target::X86_64Linux
    };
    let want_be = if jobs <= 1 || defined < 16 || (!is_giant && giant_s3_ref.load(Ordering::Relaxed) > 0) {
        1
    } else {
        jobs.min(defined / 8).max(1)
    };
    let rem_be = rem_weight_ref.load(Ordering::Relaxed);
    let is_straggler_be = my_weight.saturating_mul(jobs as u64) >= rem_be;
    let burst_be = if is_straggler_be || is_giant { jobs.saturating_sub(1) } else { 0 };
    let (cg_threads, _cg_guard) = budget.acquire(busy_ref, want_be, burst_be);
    let empty_precompiled = BTreeMap::new();
    let obj = match nanorust_backend::compile_verified_module_threads(
        &module,
        target,
        nanorust_backend::OptLevel::None,
        &empty_precompiled,
        cg_threads,
    ) {
        Ok(obj) => obj,
        Err(err) => {
            enqueue_drop(drop_queue, DropItem::Module(module, funcs_count));
            let msg = format!("codegen error: codegen failed: {err:?}");
            if strict {
                abort.store(true, Ordering::Release);
                panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
            }
            return fail_outcome(node, started, msg);
        }
    };
    drop(_cg_guard);
    enqueue_drop(drop_queue, DropItem::Module(module, funcs_count));

    let obj_len = obj.len();

    let rlib_len: usize;
    if let Some(dir) = emit_dir {
        let stem = if node.kind == CrateKind::Bin {
            node.package_name.replace('-', "_")
        } else {
            node.crate_name.clone()
        };
        let rlib_path = dir.join(format!("lib{stem}.rlib"));
        let nrx_path = dir.join(format!("{stem}.nrx"));
        let obj_path = emit_obj.then(|| dir.join(format!("{}.o", node.crate_name)));
        if let Some(queue) = io_queue {
            rlib_len = 0;
            let obj_arc = Arc::new(obj);
            let (lock, cvar) = &**queue;
            let mut guard = lock.lock().expect("io queue push");
            guard.0.push_back(IoTask::Rlib {
                node_id: node.id,
                crate_name: node.crate_name.clone(),
                rlib_path,
                obj: Arc::clone(&obj_arc),
            });
            if let Some(obj_path) = obj_path {
                guard.0.push_back(IoTask::Obj { obj_path, obj: obj_arc });
                cvar.notify_all();
            } else {
                cvar.notify_one();
            }
        } else {
            let nrx_slice: &[u8] = match (&nrx_owned, nrx_leak_opt) {
                (_, Some(s)) => s,
                (Some(v), None) => v.as_slice(),
                (None, None) => &[],
            };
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
            if let Some(obj_path) = &obj_path
                && let Err(err) = std::fs::write(obj_path, &obj)
            {
                let msg = format!("write {}: {err}", obj_path.display());
                if strict {
                    abort.store(true, Ordering::Release);
                    panic!("strict compile-graph failed on crate {}: {msg}", node.crate_name);
                }
                return fail_outcome(node, started, msg);
            }
            drop(obj);
            drop(nrx_owned);
        }
    } else {
        rlib_len = rlib::measure_rlib_bytes(&node.crate_name, &obj);
        drop(obj);
        drop(nrx_owned);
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
        obj_bytes: obj_len,
        elapsed_ms: started.elapsed().as_secs_f64() * 1e3,
        error: None,
        dep_record,
    }
}

fn panic_payload_msg(payload: &Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "unknown panic".to_string()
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
        let mut dep_ids: Vec<usize> = seen.into_iter().collect();
        dep_ids.sort_unstable_by(|&a, &b| nodes[a].crate_name.cmp(&nodes[b].crate_name).then_with(|| a.cmp(&b)));
        out.push(dep_ids);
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

fn unquote_toml_key(raw: &str) -> String {
    unquote_toml_str(raw).unwrap_or_else(|| raw.trim().to_string())
}

fn split_dotted_toml_key(raw: &str) -> Option<(String, String)> {
    let s = raw.trim();
    let mut in_quote: Option<char> = None;
    let bytes = s.as_bytes();
    for (idx, ch) in s.char_indices() {
        if let Some(q) = in_quote {
            if ch == q && (idx == 0 || bytes[idx - 1] != b'\\') {
                in_quote = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => in_quote = Some(ch),
            '.' => {
                let left = unquote_toml_key(&s[..idx]);
                let right = unquote_toml_key(&s[idx + 1..]);
                return Some((left, right));
            }
            _ => {}
        }
    }
    None
}

fn split_cfg_args(inner: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut in_quote: Option<char> = None;
    let mut start = 0usize;
    let bytes = inner.as_bytes();
    for (idx, ch) in inner.char_indices() {
        if let Some(q) = in_quote {
            if ch == q && (idx == 0 || bytes[idx - 1] != b'\\') {
                in_quote = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => in_quote = Some(ch),
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let part = inner[start..idx].trim();
                if !part.is_empty() {
                    out.push(part);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

fn eval_cfg_predicate(expr: &str) -> bool {
    let s = expr.trim();
    if let Some(inner) = s.strip_prefix("cfg(").and_then(|r| r.strip_suffix(')')) {
        return eval_cfg_predicate(inner);
    }
    if let Some(inner) = s.strip_prefix("not(").and_then(|r| r.strip_suffix(')')) {
        return !eval_cfg_predicate(inner);
    }
    if let Some(inner) = s.strip_prefix("all(").and_then(|r| r.strip_suffix(')')) {
        return split_cfg_args(inner).into_iter().all(eval_cfg_predicate);
    }
    if let Some(inner) = s.strip_prefix("any(").and_then(|r| r.strip_suffix(')')) {
        return split_cfg_args(inner).into_iter().any(eval_cfg_predicate);
    }
    if let Some((k, v)) = s.split_once('=') {
        let key = k.trim();
        let val = unquote_toml_str(v).unwrap_or_else(|| v.trim().to_string());
        return match key {
            "target_os" => val == std::env::consts::OS,
            "target_family" => val == std::env::consts::FAMILY,
            "target_arch" => val == std::env::consts::ARCH,
            "target_env" => val == "gnu",
            "target_endian" => val == "little",
            "target_pointer_width" => val == "64",
            _ => false,
        };
    }
    match s {
        "unix" => cfg!(unix),
        "windows" => cfg!(windows),
        "debug_assertions" => true,
        _ => false,
    }
}

fn target_spec_matches_host(spec: &str) -> bool {
    let s = unquote_toml_str(spec).unwrap_or_else(|| spec.trim().to_string());
    if s.starts_with("cfg(") {
        return eval_cfg_predicate(&s);
    }
    if s.contains("windows") || s.contains("apple") || s.contains("darwin") || s.contains("wasm") || s.contains("android") {
        return false;
    }
    if s.contains("linux") {
        return cfg!(target_os = "linux");
    }
    true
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
                if let Some((dep_key, field)) = split_dotted_toml_key(raw_key) {
                    let entry = ws.deps.entry(dep_key).or_default();
                    if field == "path"
                        && let Some(rel) = unquote_toml_str(val)
                    {
                        let joined = root_dir.join(rel);
                        entry.path = Some(joined.canonicalize().unwrap_or(joined));
                    } else if field == "package"
                        && let Some(pkg) = unquote_toml_str(val)
                    {
                        entry.package = Some(pkg);
                    }
                } else {
                    let entry = ws.deps.entry(unquote_toml_key(raw_key)).or_default();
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
            let entry = ws.deps.entry(unquote_toml_key(dep_key)).or_default();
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

pub(crate) fn parse_workspace_dep_paths(text: &str, root_dir: &Path) -> BTreeMap<String, PathBuf> {
    let ws = parse_workspace_manifest(text, root_dir);
    let mut out = BTreeMap::new();
    for (k, spec) in ws.deps {
        if let Some(path) = spec.path {
            if let Some(pkg) = spec.package {
                out.entry(pkg).or_insert_with(|| path.clone());
            }
            out.insert(k, path);
        }
    }
    out
}

pub(crate) fn parse_member_crate_and_dep_paths(
    text: &str,
    manifest_dir: &Path,
    ws_dep_paths: &BTreeMap<String, PathBuf>,
) -> (Option<String>, Vec<PathBuf>) {
    let member = parse_member_manifest(text);
    let crate_name = member.lib_name.or_else(|| member.package_name.map(|p| p.replace('-', "_")));
    let mut dep_dirs = Vec::new();
    for dep in member.deps {
        if let Some(rel) = dep.path {
            let joined = manifest_dir.join(rel);
            if let Ok(canon) = std::fs::canonicalize(&joined) {
                dep_dirs.push(canon);
            }
        } else if dep.workspace {
            let lookup = dep.package.as_deref().unwrap_or(dep.key.as_str());
            if let Some(path) = ws_dep_paths.get(lookup).or_else(|| ws_dep_paths.get(&dep.key)) {
                dep_dirs.push(path.clone());
            }
        }
    }
    (crate_name, dep_dirs)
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
            if let Some((dep_key, field)) = split_dotted_toml_key(key) {
                let entry = dep_map.entry(dep_key.clone()).or_insert_with(|| MemberDepRef {
                    key: dep_key,
                    path: None,
                    workspace: false,
                    package: None,
                });
                match field.as_str() {
                    "workspace" if val == "true" => entry.workspace = true,
                    "path" => entry.path = unquote_toml_str(val),
                    "package" => entry.package = unquote_toml_str(val),
                    _ => {}
                }
            } else {
                let clean_key = unquote_toml_key(key);
                let entry = dep_map.entry(clean_key.clone()).or_insert_with(|| MemberDepRef {
                    key: clean_key,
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
            let clean_key = unquote_toml_key(dep_key);
            let entry = dep_map.entry(clean_key.clone()).or_insert_with(|| MemberDepRef {
                key: clean_key,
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
    if section == "dependencies" {
        return true;
    }
    if let Some(rest) = section.strip_prefix("target.")
        && let Some(target_spec) = rest.strip_suffix(".dependencies")
    {
        return target_spec_matches_host(target_spec);
    }
    false
}

fn runtime_dep_table_key(section: &str) -> Option<&str> {
    if let Some(rest) = section.strip_prefix("dependencies.") {
        return Some(rest.trim());
    }
    if let Some(rest) = section.strip_prefix("target.")
        && let Some(pos) = rest.find(".dependencies.")
    {
        let target_spec = &rest[..pos];
        if target_spec_matches_host(target_spec) {
            return Some(rest[pos + ".dependencies.".len()..].trim());
        }
    }
    None
}

fn resolve_member_bins(dir: &Path, pkg_name: &str, member: &MemberManifest) -> Vec<(String, PathBuf)> {
    let mut out = Vec::new();
    let mut seen_paths = BTreeSet::new();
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
            let name = bin_name.clone().unwrap_or_else(|| pkg_name.to_string());
            let canon = candidate.canonicalize().unwrap_or_else(|_| candidate.clone());
            if seen_paths.insert(canon) {
                out.push((name, candidate));
            }
        }
    }
    let default_bin = dir.join("src/main.rs");
    if default_bin.is_file() {
        let canon = default_bin.canonicalize().unwrap_or_else(|_| default_bin.clone());
        if seen_paths.insert(canon) {
            out.push((pkg_name.to_string(), default_bin));
        }
    }
    let bin_dir = dir.join("src/bin");
    if let Ok(rd) = std::fs::read_dir(&bin_dir) {
        let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        entries.sort();
        for p in entries {
            if p.is_file() && p.extension().and_then(|e| e.to_str()) == Some("rs") {
                if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
                    let canon = p.canonicalize().unwrap_or_else(|_| p.clone());
                    if seen_paths.insert(canon) {
                        out.push((stem.to_string(), p));
                    }
                }
            } else if p.is_dir()
                && p.join("main.rs").is_file()
                && let Some(stem) = p.file_name().and_then(|s| s.to_str())
            {
                let main_p = p.join("main.rs");
                let canon = main_p.canonicalize().unwrap_or_else(|_| main_p.clone());
                if seen_paths.insert(canon) {
                    out.push((stem.to_string(), main_p));
                }
            }
        }
    }
    out
}

pub fn load_workspace_graph_for_bin(path: &Path, bin_name: &str) -> Result<WorkspaceGraph, String> {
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

    let bin_ident = bin_name.replace('-', "_");
    let mut nodes: Vec<GraphNode> = Vec::with_capacity(raw_members.len() + 1);
    let mut parsed_deps: Vec<Vec<MemberDepRef>> = Vec::with_capacity(raw_members.len() + 1);
    let mut by_dir: BTreeMap<PathBuf, usize> = BTreeMap::new();
    let mut by_pkg: BTreeMap<String, usize> = BTreeMap::new();
    struct MatchedBin {
        dir: PathBuf,
        name: String,
        edition: Edition,
        root: PathBuf,
        deps: Vec<MemberDepRef>,
        own_lib_id: Option<usize>,
    }
    let mut matched_bin: Option<MatchedBin> = None;

    for (dir, member) in &raw_members {
        let Some(ref pkg_name) = member.package_name else {
            continue;
        };
        let edition = if member.edition_workspace {
            ws_edition
        } else {
            member.edition.unwrap_or(ws_edition)
        };
        let lib_candidate = if let Some(p) = &member.lib_path {
            Some(dir.join(p))
        } else if dir.join("src/lib.rs").is_file() {
            Some(dir.join("src/lib.rs"))
        } else {
            None
        };
        let mut own_lib_id: Option<usize> = None;
        if let Some(lib_root) = lib_candidate
            && lib_root.is_file()
        {
            let id = nodes.len();
            let crate_name = member.lib_name.clone().unwrap_or_else(|| pkg_name.replace('-', "_"));
            nodes.push(GraphNode {
                id,
                package_name: pkg_name.clone(),
                crate_name,
                kind: CrateKind::Lib,
                manifest_dir: dir.clone(),
                root: lib_root,
                edition,
                deps: Vec::new(),
            });
            parsed_deps.push(member.deps.clone());
            by_dir.insert(dir.clone(), id);
            by_pkg.insert(pkg_name.clone(), id);
            own_lib_id = Some(id);
        }
        if matched_bin.is_none() {
            for (bname, broot) in resolve_member_bins(dir, pkg_name, member) {
                let bident = bname.replace('-', "_");
                if bname == bin_name || bident == bin_ident || pkg_name == bin_name {
                    matched_bin = Some(MatchedBin {
                        dir: dir.clone(),
                        name: bname,
                        edition,
                        root: broot,
                        deps: member.deps.clone(),
                        own_lib_id,
                    });
                    break;
                }
            }
        }
    }

    let Some(MatchedBin {
        dir: bdir,
        name: bname,
        edition: bedition,
        root: broot,
        deps: bdeps,
        own_lib_id,
    }) = matched_bin
    else {
        return Err(format!("binary target {bin_name:?} not found in workspace"));
    };

    let bin_id = nodes.len();
    nodes.push(GraphNode {
        id: bin_id,
        package_name: bname.clone(),
        crate_name: bname.replace('-', "_"),
        kind: CrateKind::Bin,
        manifest_dir: bdir,
        root: broot,
        edition: bedition,
        deps: Vec::new(),
    });
    parsed_deps.push(bdeps);

    for (idx, dep_refs) in parsed_deps.iter().enumerate() {
        let dir = &nodes[idx].manifest_dir;
        let mut resolved: BTreeSet<usize> = BTreeSet::new();
        if idx == bin_id
            && let Some(lib_id) = own_lib_id
        {
            resolved.insert(lib_id);
        }
        for dep in dep_refs {
            if let Some(target_id) = resolve_dep_to_node(dir, dep, &ws.deps, &by_dir, &by_pkg)
                && target_id != idx
            {
                resolved.insert(target_id);
            }
        }
        nodes[idx].deps = resolved.into_iter().collect();
    }

    let mut selected: BTreeSet<usize> = BTreeSet::new();
    let mut stack = vec![bin_id];
    selected.insert(bin_id);
    while let Some(id) = stack.pop() {
        for &dep in &nodes[id].deps {
            if selected.insert(dep) {
                stack.push(dep);
            }
        }
    }
    let old_to_new: BTreeMap<usize, usize> = selected.iter().enumerate().map(|(n, &o)| (o, n)).collect();
    let mut final_nodes = Vec::with_capacity(selected.len());
    for (new_id, &old_id) in selected.iter().enumerate() {
        let mut node = nodes[old_id].clone();
        node.id = new_id;
        node.deps = node.deps.iter().filter_map(|d| old_to_new.get(d).copied()).collect();
        node.deps.sort_unstable();
        node.deps.dedup();
        final_nodes.push(node);
    }
    let levels = topo_sort_levels(&final_nodes)?;
    Ok(WorkspaceGraph {
        root: root_dir,
        nodes: final_nodes,
        levels,
    })
}

#[allow(clippy::too_many_arguments)]
fn run_whole_graph_lazy_bin(
    graph: &WorkspaceGraph,
    shared_base: &SharedBaseDeps,
    lazy_roots: &[String],
    emit_dir: Option<&Path>,
    emit_obj: bool,
    strict: bool,
    verbose: bool,
    jobs: usize,
    total_start: Instant,
) -> ExitCode {
    std::thread::scope(|scope| {
        let handle = std::thread::Builder::new()
            .name("graph-lazy-bin".to_string())
            .stack_size(nanorust_front::pool::WORKER_STACK_BYTES_MAX)
            .spawn_scoped(scope, || {
                run_whole_graph_lazy_bin_inner(
                    graph,
                    shared_base,
                    lazy_roots,
                    emit_dir,
                    emit_obj,
                    strict,
                    verbose,
                    jobs,
                    total_start,
                )
            })
            .expect("spawn lazy bin thread");
        match handle.join() {
            Ok(code) => code,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn run_whole_graph_lazy_bin_inner(
    graph: &WorkspaceGraph,
    shared_base: &SharedBaseDeps,
    lazy_roots: &[String],
    emit_dir: Option<&Path>,
    emit_obj: bool,
    strict: bool,
    verbose: bool,
    jobs: usize,
    total_start: Instant,
) -> ExitCode {
    let Some(bin_node) = graph.nodes.iter().find(|n| n.kind == CrateKind::Bin) else {
        eprintln!("compile-graph: no binary target in graph");
        return ExitCode::from(1);
    };
    let mut dep_nodes: Vec<&GraphNode> = Vec::new();
    for level in &graph.levels {
        for &id in level {
            let n = &graph.nodes[id];
            if n.id != bin_node.id {
                dep_nodes.push(n);
            }
        }
    }

    let host_cfg = default_host_cfg();
    let bin_root_name = bin_node.root.file_name().map(|n| n.to_os_string());
    let bin_root_canon = std::fs::canonicalize(&bin_node.root).ok();
    let bin_dir_canon = bin_node.root.parent().and_then(|d| std::fs::canonicalize(d).ok());
    let shares_dir_with_dep = bin_dir_canon.as_ref().is_some_and(|bd| {
        dep_nodes
            .iter()
            .any(|d| d.root.parent().and_then(|p| std::fs::canonicalize(p).ok()).as_ref() == Some(bd))
    });

    struct RawCrateFiles {
        crate_name: String,
        edition: Edition,
        env_vars: BTreeMap<String, String>,
        root_path: PathBuf,
        root_src: String,
        files: Vec<(PathBuf, String)>,
        macro_lib: nanorust_syntax::expand::Library,
    }

    struct ScannedCrate {
        root_src: Result<String, String>,
        env_vars: BTreeMap<String, String>,
        files: Vec<(PathBuf, String)>,
        macro_files: Vec<(String, String)>,
    }

    let t_read = Instant::now();
    let total_scan = dep_nodes.len() + 1;
    let mut scanned: Vec<Option<ScannedCrate>> = (0..total_scan).map(|_| None).collect();
    let scan_one = |idx: usize| -> ScannedCrate {
        let is_bin = idx == dep_nodes.len();
        let node = if is_bin { bin_node } else { dep_nodes[idx] };
        let root_src = std::fs::read_to_string(&node.root).map_err(|_| format!("read {}", node.root.display()));
        let env_vars = discover_cargo_env(&node.root);
        let mut files = Vec::new();
        let mut macro_files = Vec::new();
        if let Ok(ref rsrc) = root_src {
            if is_bin && shares_dir_with_dep {
                if rsrc.contains("macro_rules!") {
                    macro_files.push((String::new(), rsrc.clone()));
                }
            } else if let Some(root_dir) = node.root.parent() {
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
                        } else if p.extension().and_then(|e| e.to_str()) == Some("rs")
                            && (is_bin
                                || bin_root_name.as_deref() != p.file_name()
                                || bin_root_canon
                                    .as_ref()
                                    .is_none_or(|bc| std::fs::canonicalize(&p).ok().as_ref() != Some(bc)))
                        {
                            let text_opt = if p == node.root {
                                Some(rsrc.clone())
                            } else {
                                std::fs::read_to_string(&p).ok()
                            };
                            if let Some(text) = text_opt {
                                if text.contains("macro_rules!") {
                                    let rel = p.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                                    let module = nanorust_syntax::expand::module_of(rel);
                                    macro_files.push((module, text.clone()));
                                }
                                if p != node.root {
                                    files.push((p, text));
                                }
                            }
                        }
                    }
                }
            }
        }
        ScannedCrate {
            root_src,
            env_vars,
            files,
            macro_files,
        }
    };
    let read_workers = nanorust_front::pool::workers_for_cap(total_scan, 1, jobs);
    if read_workers <= 1 {
        for (idx, slot) in scanned.iter_mut().enumerate().take(total_scan) {
            *slot = Some(scan_one(idx));
        }
    } else {
        let next_scan = AtomicUsize::new(0);
        let mut scan_batches: Vec<Vec<(usize, ScannedCrate)>> = (0..read_workers).map(|_| Vec::new()).collect();
        nanorust_front::pool::run_workers_mut(&mut scan_batches, |_, out| {
            loop {
                let idx = next_scan.fetch_add(1, Ordering::Relaxed);
                if idx >= total_scan {
                    break;
                }
                out.push((idx, scan_one(idx)));
            }
        });
        for batch in scan_batches {
            for (idx, item) in batch {
                scanned[idx] = Some(item);
            }
        }
    }

    let mut shared_exported_lib = nanorust_syntax::expand::Library::default();
    let mut raw_deps: Vec<RawCrateFiles> = Vec::with_capacity(dep_nodes.len());
    for (idx, dep) in dep_nodes.iter().enumerate() {
        let sc = scanned[idx].take().expect("scanned dep");
        let root_src = match sc.root_src {
            Ok(s) => s,
            Err(msg) => {
                if strict {
                    panic!("strict compile-graph failed on crate {}: {msg}", dep.crate_name);
                }
                eprintln!("compile-graph: {msg}");
                return ExitCode::from(1);
            }
        };
        let mut dep_lib = shared_exported_lib.clone();
        for (module, text) in &sc.macro_files {
            dep_lib.add_crate_source_edition("crate", module, text, dep.edition);
            shared_exported_lib.add_crate_source_edition(&dep.crate_name, module, text, dep.edition);
        }
        raw_deps.push(RawCrateFiles {
            crate_name: dep.crate_name.clone(),
            edition: dep.edition,
            env_vars: sc.env_vars,
            root_path: dep.root.clone(),
            root_src,
            files: sc.files,
            macro_lib: dep_lib,
        });
    }

    let bin_sc = scanned[dep_nodes.len()].take().expect("scanned bin");
    let bin_root_src = match bin_sc.root_src {
        Ok(s) => s,
        Err(msg) => {
            if strict {
                panic!("strict compile-graph failed on crate {}: {msg}", bin_node.crate_name);
            }
            eprintln!("compile-graph: {msg}");
            return ExitCode::from(1);
        }
    };
    let mut bin_macro_lib = shared_exported_lib;
    for (module, text) in &bin_sc.macro_files {
        bin_macro_lib.add_crate_source_edition("crate", module, text, bin_node.edition);
    }
    let bin_raw_files = bin_sc.files;
    let bin_env = bin_sc.env_vars;
    let read_ms = t_read.elapsed().as_secs_f64() * 1e3;
    let t_parse = Instant::now();

    let bin_crate_idx = raw_deps.len();
    let mut flat_jobs: Vec<(usize, bool, PathBuf, String)> = Vec::new();
    for (idx, dep) in raw_deps.iter_mut().enumerate() {
        flat_jobs.push((idx, true, dep.root_path.clone(), std::mem::take(&mut dep.root_src)));
        for (p, text) in std::mem::take(&mut dep.files) {
            flat_jobs.push((idx, false, p, text));
        }
    }
    flat_jobs.push((bin_crate_idx, true, bin_node.root.clone(), bin_root_src));
    for (p, text) in bin_raw_files {
        flat_jobs.push((bin_crate_idx, false, p, text));
    }

    let mut order: Vec<(usize, usize)> = flat_jobs.iter().enumerate().map(|(i, (_, _, _, t))| (i, t.len())).collect();
    order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    let workers = nanorust_front::pool::workers_for_cap(flat_jobs.len(), 1, jobs);
    let mut job_sources: Vec<Mutex<String>> = flat_jobs
        .iter_mut()
        .map(|(_, _, _, text)| Mutex::new(std::mem::take(text)))
        .collect();
    let mut parsed_slots: Vec<Option<nanorust_front::collect::SourceFile>> = (0..flat_jobs.len()).map(|_| None).collect();
    if workers <= 1 {
        let mod_read = |p: &str| std::fs::read(p).ok();
        for (slot_idx, _) in order {
            let (cidx, _, ref path, _) = flat_jobs[slot_idx];
            let text = std::mem::take(&mut *job_sources[slot_idx].get_mut().expect("job source"));
            let ps = path.to_string_lossy().into_owned();
            let (ed, env_map, lib_opt) = if cidx == bin_crate_idx {
                (bin_node.edition, &bin_env, (!bin_macro_lib.is_empty()).then_some(&bin_macro_lib))
            } else {
                let d = &raw_deps[cidx];
                (d.edition, &d.env_vars, (!d.macro_lib.is_empty()).then_some(&d.macro_lib))
            };
            let menv = MacroEnv {
                env: Some(env_map),
                read_file: Some(&mod_read),
            };
            parsed_slots[slot_idx] = Some(expand_or_parse_source(&ps, text, ed, &host_cfg, &menv, lib_opt));
        }
    } else {
        let next = AtomicUsize::new(0);
        let mut batches: Vec<Vec<(usize, nanorust_front::collect::SourceFile)>> = (0..workers).map(|_| Vec::new()).collect();
        let sources_ref: &[Mutex<String>] = &job_sources;
        nanorust_front::pool::run_workers_mut(&mut batches, |_, out| {
            let mod_read = |p: &str| std::fs::read(p).ok();
            loop {
                let pos = next.fetch_add(1, Ordering::Relaxed);
                if pos >= order.len() {
                    break;
                }
                let slot_idx = order[pos].0;
                let (cidx, _, ref path, _) = flat_jobs[slot_idx];
                let text = std::mem::take(&mut *sources_ref[slot_idx].lock().expect("job source"));
                let ps = path.to_string_lossy().into_owned();
                let (ed, env_map, lib_opt) = if cidx == bin_crate_idx {
                    (bin_node.edition, &bin_env, (!bin_macro_lib.is_empty()).then_some(&bin_macro_lib))
                } else {
                    let d = &raw_deps[cidx];
                    (d.edition, &d.env_vars, (!d.macro_lib.is_empty()).then_some(&d.macro_lib))
                };
                let menv = MacroEnv {
                    env: Some(env_map),
                    read_file: Some(&mod_read),
                };
                let sf = expand_or_parse_source(&ps, text, ed, &host_cfg, &menv, lib_opt);
                out.push((slot_idx, sf));
            }
        });
        for batch in batches {
            for (slot_idx, sf) in batch {
                parsed_slots[slot_idx] = Some(sf);
            }
        }
    }

    let mut dep_roots: Vec<Option<nanorust_front::collect::SourceFile>> = (0..raw_deps.len()).map(|_| None).collect();
    let mut dep_maps: Vec<BTreeMap<PathBuf, nanorust_front::collect::SourceFile>> = (0..raw_deps.len()).map(|_| BTreeMap::new()).collect();
    let mut bin_root_sf: Option<nanorust_front::collect::SourceFile> = None;
    let mut bin_preloaded: HashMap<PathBuf, nanorust_front::collect::SourceFile> = HashMap::new();
    for ((cidx, is_root, path, _), sf_opt) in flat_jobs.into_iter().zip(parsed_slots) {
        let Some(sf) = sf_opt else {
            continue;
        };
        if cidx == bin_crate_idx {
            if is_root {
                bin_root_sf = Some(sf);
            } else {
                bin_preloaded.insert(path, sf);
            }
        } else if is_root {
            dep_roots[cidx] = Some(sf);
        } else {
            dep_maps[cidx].insert(path, sf);
        }
    }

    let mut workspace_deps: Vec<WorkspaceDep> = Vec::with_capacity(raw_deps.len());
    for (dep, (r_opt, files)) in raw_deps.into_iter().zip(dep_roots.into_iter().zip(dep_maps)) {
        if let Some(root) = r_opt {
            workspace_deps.push(WorkspaceDep {
                name: dep.crate_name,
                root,
                files,
            });
        }
    }
    let parse_ms = t_parse.elapsed().as_secs_f64() * 1e3;
    let root_sf = bin_root_sf.expect("bin root source");
    let bin_edition = bin_node.edition;
    let bin_lib_ref = (!bin_macro_lib.is_empty()).then_some(&bin_macro_lib);
    let mut load = |parent: &str, name: &str, _: &str| -> Option<nanorust_front::collect::SourceFile> {
        let parent_path = Path::new(parent);
        let dir = parent_path.parent()?;
        let stem = parent_path.file_stem()?.to_str()?;
        let candidates = if matches!(stem, "lib" | "main" | "mod") {
            [dir.join(format!("{name}.rs")), dir.join(name).join("mod.rs")]
        } else {
            [dir.join(stem).join(format!("{name}.rs")), dir.join(stem).join(name).join("mod.rs")]
        };
        for candidate in candidates {
            if let Some(sf) = bin_preloaded.remove(&candidate) {
                return Some(sf);
            }
            if let Ok(text) = std::fs::read_to_string(&candidate) {
                let ps = candidate.to_string_lossy().into_owned();
                let mod_read = |p: &str| std::fs::read(p).ok();
                let menv = MacroEnv {
                    env: Some(&bin_env),
                    read_file: Some(&mod_read),
                };
                return Some(expand_or_parse_source(&ps, text, bin_edition, &host_cfg, &menv, bin_lib_ref));
            }
        }
        None
    };

    let config = ColdConfig {
        crate_name: bin_node.crate_name.clone(),
        cfg: Some(host_cfg.clone()),
        overflow_checks: true,
        panic_symbols: BTreeMap::new(),
        workspace_deps,
    };
    let lazy_cfg = LazyConfig {
        enabled: true,
        whole_workspace: true,
        include_pub_roots: false,
        roots: lazy_roots.to_vec(),
    };
    let cap_fn = |_: usize| -> usize { jobs };
    let (built, timings) =
        match build_crate_with_shared_deps_timed_lazy(root_sf, &mut load, shared_base, &[], config, Some(&cap_fn), None, Some(&lazy_cfg)) {
            Ok(res) => res,
            Err(err) => {
                let msg = format!("front error: {err:?}");
                if strict {
                    panic!("strict compile-graph failed on crate {}: {msg}", bin_node.crate_name);
                }
                eprintln!("compile-graph: {msg}");
                return ExitCode::from(1);
            }
        };
    if strict {
        enforce_strict_cold(&bin_node.crate_name, &built);
    }

    let bodies_count = built.bodies;
    let checked_count = built.checked;
    let lowered_count = built.lowered;
    let mono_count = built.monomorphized;
    let funcs_count = built.module.funcs.len();
    let sig_err_count = built.signature_errors;
    let refused_count = built.refused.len();
    let world_send = SendWorld::new(built.world);
    let items_box = Box::new(built.items);
    let module = built.module;
    drop(built.precompiled);
    drop(built.unresolved_extern_counts);
    drop(built.refused);

    let target = if cfg!(target_arch = "aarch64") {
        nanorust_backend::Target::Aarch64Linux
    } else {
        nanorust_backend::Target::X86_64Linux
    };
    let nrx_path_opt = emit_dir.filter(|_| !emit_obj).map(|dir| {
        let stem = bin_node.package_name.replace('-', "_");
        dir.join(format!("{stem}.nrx"))
    });
    let t_cg = Instant::now();
    let empty_precompiled = BTreeMap::new();
    let (obj_res, nrx_res): (Result<Vec<u8>, _>, Result<usize, String>) = if jobs >= 2 {
        let module_ref = &module;
        let crate_name_ref = bin_node.crate_name.as_str();
        let nrx_path_ref = nrx_path_opt.as_deref();
        std::thread::scope(|s| {
            let nrx_handle = s.spawn(move || {
                let mut ws = world_send;
                let res = if let Some(nrx_path) = nrx_path_ref {
                    let nrx_bytes = nrx::emit_nrx_parts(crate_name_ref, &mut ws.0, module_ref);
                    let len = nrx_bytes.len();
                    std::fs::write(nrx_path, &nrx_bytes)
                        .map(|()| len)
                        .map_err(|err| format!("write {}: {err}", nrx_path.display()))
                } else {
                    Ok(0)
                };
                drop(ws);
                res
            });
            let cg_threads = if nrx_path_ref.is_some() && jobs >= 4 {
                jobs - 1
            } else {
                jobs.max(1)
            };
            let cg = nanorust_backend::compile_verified_module_threads(
                module_ref,
                target,
                nanorust_backend::OptLevel::None,
                &empty_precompiled,
                cg_threads,
            );
            let nrx_out = nrx_handle.join().expect("lazy nrx thread");
            drop(items_box);
            (cg, nrx_out)
        })
    } else {
        drop(items_box);
        let cg =
            nanorust_backend::compile_verified_module_threads(&module, target, nanorust_backend::OptLevel::None, &empty_precompiled, 1);
        let mut w = world_send.0;
        let nrx_out = if let Some(nrx_path) = nrx_path_opt.as_deref() {
            let nrx_bytes = nrx::emit_nrx_parts(&bin_node.crate_name, &mut w, &module);
            let len = nrx_bytes.len();
            std::fs::write(nrx_path, &nrx_bytes)
                .map(|()| len)
                .map_err(|err| format!("write {}: {err}", nrx_path.display()))
        } else {
            Ok(0)
        };
        drop(w);
        (cg, nrx_out)
    };
    let obj = match obj_res {
        Ok(obj) => obj,
        Err(err) => {
            let msg = format!("codegen failed: {err:?}");
            if strict {
                panic!("strict compile-graph failed on crate {}: {msg}", bin_node.crate_name);
            }
            eprintln!("compile-graph: {msg}");
            return ExitCode::from(1);
        }
    };
    let nrx_len = match nrx_res {
        Ok(len) => len,
        Err(msg) => {
            if strict {
                panic!("strict compile-graph failed: {msg}");
            }
            eprintln!("compile-graph: {msg}");
            return ExitCode::from(1);
        }
    };

    let cg_ms = t_cg.elapsed().as_secs_f64() * 1e3;
    let t_emit = Instant::now();
    let obj_len = obj.len();
    let rlib_len = if let Some(dir) = emit_dir {
        let stem = bin_node.package_name.replace('-', "_");
        if emit_obj {
            let obj_path = dir.join(format!("{}.o", bin_node.crate_name));
            if let Err(err) = std::fs::write(&obj_path, &obj) {
                if strict {
                    panic!("strict compile-graph failed: write {}: {err}", obj_path.display());
                }
                eprintln!("compile-graph: write {}: {err}", obj_path.display());
                return ExitCode::from(1);
            }
            0
        } else {
            let rlib_path = dir.join(format!("lib{stem}.rlib"));
            match rlib::write_rlib_to_file(&rlib_path, &bin_node.crate_name, &obj) {
                Ok(l) => l,
                Err(err) => {
                    if strict {
                        panic!("strict compile-graph failed: write {}: {err}", rlib_path.display());
                    }
                    eprintln!("compile-graph: write {}: {err}", rlib_path.display());
                    return ExitCode::from(1);
                }
            }
        }
    } else {
        0
    };

    let emit_ms = t_emit.elapsed().as_secs_f64() * 1e3;
    let total_ms = total_start.elapsed().as_secs_f64() * 1e3;
    if verbose {
        println!(
            "  [lazy-bin] ok {} bodies={} checked={} lowered={} mono={} funcs={} sig_err={} refused={} rlib={}B nrx={}B obj={}B read={:.1}ms parse={:.1}ms load={:.1}ms collect={:.1}ms sigs={:.1}ms check={:.1}ms decl={:.1}ms lower={:.1}ms mono={:.1}ms verify={:.1}ms cg={:.1}ms emit={:.1}ms total={:.1}ms",
            bin_node.crate_name,
            bodies_count,
            checked_count,
            lowered_count,
            mono_count,
            funcs_count,
            sig_err_count,
            refused_count,
            rlib_len,
            nrx_len,
            obj_len,
            read_ms,
            parse_ms,
            timings.load_records_ns as f64 / 1e6,
            timings.collect_ns as f64 / 1e6,
            timings.signatures_ns as f64 / 1e6,
            timings.check_ns as f64 / 1e6,
            timings.declare_ns as f64 / 1e6,
            timings.lower_ns as f64 / 1e6,
            timings.mono_ns as f64 / 1e6,
            timings.verify_ns as f64 / 1e6,
            cg_ms,
            emit_ms,
            total_ms
        );
    }
    println!(
        "compile-graph levels={} crates={} compiled={} failed=0 strict={} jobs={} lazy=true bodies={} checked={} lowered={} mono={} funcs={} sig_err={} refused={} rlib_bytes={} nrx_bytes={} obj_bytes={} total={total_ms:.1}ms",
        graph.levels.len(),
        graph.nodes.len(),
        graph.nodes.len(),
        strict,
        jobs,
        bodies_count,
        checked_count,
        lowered_count,
        mono_count,
        funcs_count,
        sig_err_count,
        refused_count,
        rlib_len,
        nrx_len,
        obj_len
    );
    ExitCode::SUCCESS
}
