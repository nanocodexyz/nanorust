use crate::config::Config;
use nanorust::invocation;
use nanorust::sha256::Sha256 as Hasher;
use nanorust_front::collect::SourceFile;
use nanorust_front::macros::MacroEnv;
use nanorust_front::program::{
    ColdConfig, ColdProgram, build_crate_with_deps_timed, emit_nrx_record_into, expand_file_with_library, max_threads, parse_file,
};
use nanorust_ir::FuncId;
use nanorust_syntax::Edition;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::env;
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Condvar, Mutex, OnceLock};
use std::time::{Instant, UNIX_EPOCH};

const MAX_FEATURE_ROUNDS: usize = 64;
const MAX_GRAPH_NODES: usize = 2048;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum NativeAction {
    Build,
    Check,
    Run,
    Test,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum TargetKind {
    Lib,
    Bin,
}

#[derive(Clone, Debug)]
struct NativeOpts {
    action: NativeAction,
    manifest_path: Option<PathBuf>,
    target_dir: Option<PathBuf>,
    sysroot: Option<PathBuf>,
    sysroot_nrx: Option<PathBuf>,
    packages: Vec<String>,
    bins: Vec<String>,
    lib_only: bool,
    release: bool,
    no_default_features: bool,
    all_features: bool,
    features: Vec<String>,
    jobs: usize,
    verbose: bool,
    quiet: bool,
    standalone: bool,
    jit: bool,
    test_list: bool,
    test_ignored: bool,
    test_filters: Vec<String>,
    run_args: Vec<String>,
}

#[derive(Clone, Debug, Default)]
struct DepSpec {
    dep_key: String,
    package: Option<String>,
    path: Option<String>,
    version: Option<String>,
    workspace: bool,
    optional: bool,
    default_features: bool,
    features: Vec<String>,
}

#[derive(Clone, Debug)]
struct BinTarget {
    name: String,
    path: PathBuf,
}

#[derive(Clone, Debug, Default)]
struct PackageManifest {
    name: String,
    version: String,
    edition: Option<Edition>,
    edition_workspace: bool,
    version_workspace: bool,
    build_script: Option<String>,
    build_disabled: bool,
    lib_name: Option<String>,
    lib_path: Option<String>,
    bins: Vec<(String, String)>,
    deps: Vec<DepSpec>,
    build_deps: Vec<DepSpec>,
    features: BTreeMap<String, Vec<String>>,
}

#[derive(Clone, Debug, Default)]
struct WorkspaceManifest {
    members: Vec<String>,
    exclude: Vec<String>,
    edition: Option<Edition>,
    version: Option<String>,
    deps: BTreeMap<String, DepSpec>,
    has_workspace: bool,
}

#[derive(Clone, Debug)]
struct LockPackage {
    name: String,
    version: String,
    source: Option<String>,
    deps: Vec<String>,
}

#[derive(Clone, Debug)]
struct ResolvedPackage {
    name: String,
    version: String,
    edition: Edition,
    dir: PathBuf,
    manifest_path: PathBuf,
    lib_target: Option<(String, PathBuf)>,
    bin_targets: Vec<BinTarget>,
    build_script: Option<PathBuf>,
    deps: Vec<DepSpec>,
    build_deps: Vec<DepSpec>,
    features_table: BTreeMap<String, Vec<String>>,
    is_workspace_member: bool,
}

#[derive(Clone, Debug)]
struct DagNode {
    pkg_idx: usize,
    pkg_name: String,
    crate_name: String,
    version: String,
    edition: Edition,
    kind: TargetKind,
    root: PathBuf,
    manifest_dir: PathBuf,
    deps: Vec<usize>,
    active_features: BTreeSet<String>,
    extra_cfgs: Vec<(String, Option<String>)>,
    extra_env: BTreeMap<String, String>,
    link_libs: Vec<String>,
    link_search: Vec<PathBuf>,
}

#[derive(Clone, Debug, Default)]
struct BuildScriptResult {
    cfgs: Vec<(String, Option<String>)>,
    envs: BTreeMap<String, String>,
    link_libs: Vec<String>,
    link_search: Vec<PathBuf>,
    ran: bool,
}

struct CompiledUnit {
    nrx: &'static [u8],
    nrx_hash: String,
    obj_path: PathBuf,
    rlib_path: PathBuf,
    cached: bool,
    bodies: usize,
    lowered: usize,
    elapsed_ms: u128,
}

struct NodeError {
    crate_name: String,
    message: String,
}

struct SysrootPaths {
    standalone: bool,
    lib_dir: PathBuf,
    rlibs: Vec<PathBuf>,
    nrx_dir: Option<PathBuf>,
    nrx_cache: OnceLock<Result<Vec<&'static [u8]>, String>>,
    alloc_prefix: Option<String>,
    catch_unwind_cleanup: Option<String>,
}

impl SysrootPaths {
    fn nrx_records(&self) -> Result<&[&'static [u8]], String> {
        if self.standalone {
            return Ok(&[]);
        }
        let cached = self.nrx_cache.get_or_init(|| {
            let dir = self.nrx_dir.as_ref().ok_or_else(|| "missing sysroot .nrx directory".to_string())?;
            let recs = load_nrx_dir(dir)?;
            if recs.is_empty() {
                return Err(format!("no .nrx files found in {}", dir.display()));
            }
            Ok(recs)
        });
        match cached {
            Ok(recs) => Ok(recs.as_slice()),
            Err(err) => Err(err.clone()),
        }
    }
}

pub fn run(subcommand: &str, args: &[String], cwd: &Path, force_standalone: bool, force_jit: bool) -> i32 {
    let started = Instant::now();
    let action = match subcommand {
        "build" | "b" => NativeAction::Build,
        "check" | "c" => NativeAction::Check,
        "run" | "r" => NativeAction::Run,
        "test" | "t" => NativeAction::Test,
        other => {
            eprintln!("nanorust --native: unsupported subcommand '{other}' (supported: build, check, run, test)");
            return 2;
        }
    };
    let opts = match parse_opts(action, args, force_standalone, force_jit) {
        Ok(o) => o,
        Err(err) => {
            eprintln!("nanorust --native: {err}");
            return 2;
        }
    };
    let config = Config::from_env();
    match execute(&opts, &config, cwd, started) {
        Ok(code) => code,
        Err(err) => {
            eprintln!("nanorust --native: {err}");
            1
        }
    }
}

fn parse_opts(action: NativeAction, args: &[String], force_standalone: bool, force_jit: bool) -> Result<NativeOpts, String> {
    let mut opts = NativeOpts {
        action,
        manifest_path: None,
        target_dir: None,
        sysroot: None,
        sysroot_nrx: None,
        packages: Vec::new(),
        bins: Vec::new(),
        lib_only: false,
        release: false,
        no_default_features: false,
        all_features: false,
        features: Vec::new(),
        jobs: max_threads(),
        verbose: false,
        quiet: false,
        standalone: force_standalone,
        jit: force_jit,
        test_list: false,
        test_ignored: false,
        test_filters: Vec::new(),
        run_args: Vec::new(),
    };
    let mut i = 0usize;
    let mut after_sub = false;
    while i < args.len() {
        let arg = args[i].as_str();
        if !after_sub {
            if matches!(arg, "build" | "b" | "check" | "c" | "run" | "r" | "test" | "t") {
                after_sub = true;
                i += 1;
                continue;
            }
            if arg == "--manifest-path" {
                i += 1;
                opts.manifest_path = Some(PathBuf::from(args.get(i).ok_or("--manifest-path requires a value")?));
                i += 1;
                continue;
            }
            if let Some(val) = arg.strip_prefix("--manifest-path=") {
                opts.manifest_path = Some(PathBuf::from(val));
                i += 1;
                continue;
            }
            i += 1;
            continue;
        }
        if arg == "--" {
            if action == NativeAction::Test {
                for extra in &args[i + 1..] {
                    match extra.as_str() {
                        "--list" => opts.test_list = true,
                        "--ignored" => opts.test_ignored = true,
                        "--nocapture" | "--show-output" | "--exact" | "--quiet" => {}
                        s if s.starts_with('-') => {}
                        filter => opts.test_filters.push(filter.to_string()),
                    }
                }
            } else {
                opts.run_args.extend_from_slice(&args[i + 1..]);
            }
            break;
        }
        match arg {
            "-p" | "--package" => {
                i += 1;
                opts.packages.push(args.get(i).ok_or("--package requires a value")?.clone());
            }
            "--bin" => {
                i += 1;
                opts.bins.push(args.get(i).ok_or("--bin requires a value")?.clone());
            }
            "--lib" => opts.lib_only = true,
            "--release" | "-r" => opts.release = true,
            "--no-default-features" => opts.no_default_features = true,
            "--all-features" => opts.all_features = true,
            "-F" | "--features" => {
                i += 1;
                let val = args.get(i).ok_or("--features requires a value")?;
                for part in val.split([',', ' ']) {
                    let t = part.trim();
                    if !t.is_empty() {
                        opts.features.push(t.to_string());
                    }
                }
            }
            "-j" | "--jobs" => {
                i += 1;
                let val = args.get(i).ok_or("--jobs requires a value")?;
                let parsed: usize = val.parse().map_err(|_| format!("invalid --jobs value '{val}'"))?;
                opts.jobs = parsed.max(1);
            }
            "--manifest-path" => {
                i += 1;
                opts.manifest_path = Some(PathBuf::from(args.get(i).ok_or("--manifest-path requires a value")?));
            }
            "--target-dir" => {
                i += 1;
                opts.target_dir = Some(PathBuf::from(args.get(i).ok_or("--target-dir requires a value")?));
            }
            "--sysroot" => {
                i += 1;
                opts.sysroot = Some(PathBuf::from(args.get(i).ok_or("--sysroot requires a value")?));
            }
            "--sysroot-nrx" => {
                i += 1;
                opts.sysroot_nrx = Some(PathBuf::from(args.get(i).ok_or("--sysroot-nrx requires a value")?));
            }
            "-v" | "--verbose" => opts.verbose = true,
            "-q" | "--quiet" => opts.quiet = true,
            "--standalone" => opts.standalone = true,
            "--jit" => opts.jit = true,
            "--list" if action == NativeAction::Test => opts.test_list = true,
            "--ignored" if action == NativeAction::Test => opts.test_ignored = true,
            "--nocapture" | "--no-fail-fast" if action == NativeAction::Test => {}
            "--locked" | "--offline" | "--frozen" | "--workspace" => {}
            _ if arg.starts_with("--manifest-path=") => {
                opts.manifest_path = Some(PathBuf::from(&arg["--manifest-path=".len()..]));
            }
            _ if arg.starts_with("--target-dir=") => {
                opts.target_dir = Some(PathBuf::from(&arg["--target-dir=".len()..]));
            }
            _ if arg.starts_with("--sysroot=") => {
                opts.sysroot = Some(PathBuf::from(&arg["--sysroot=".len()..]));
            }
            _ if arg.starts_with("--sysroot-nrx=") => {
                opts.sysroot_nrx = Some(PathBuf::from(&arg["--sysroot-nrx=".len()..]));
            }
            _ if arg.starts_with("--package=") => {
                opts.packages.push(arg["--package=".len()..].to_string());
            }
            _ if arg.starts_with("--bin=") => {
                opts.bins.push(arg["--bin=".len()..].to_string());
            }
            _ if arg.starts_with("--features=") => {
                for part in arg["--features=".len()..].split([',', ' ']) {
                    let t = part.trim();
                    if !t.is_empty() {
                        opts.features.push(t.to_string());
                    }
                }
            }
            _ if arg.starts_with("-j") && arg.len() > 2 => {
                let parsed: usize = arg[2..].parse().map_err(|_| format!("invalid jobs flag '{arg}'"))?;
                opts.jobs = parsed.max(1);
            }
            _ if arg.starts_with("--jobs=") => {
                let parsed: usize = arg["--jobs=".len()..].parse().map_err(|_| format!("invalid jobs flag '{arg}'"))?;
                opts.jobs = parsed.max(1);
            }
            _ if arg.starts_with('-') => {
                return Err(format!("unsupported flag '{arg}' in --native mode"));
            }
            _ if action == NativeAction::Test => {
                opts.test_filters.push(arg.to_string());
            }
            _ => {
                return Err(format!("unexpected argument '{arg}' in --native mode"));
            }
        }
        i += 1;
    }
    Ok(opts)
}

fn execute(opts: &NativeOpts, config: &Config, cwd: &Path, started: Instant) -> Result<i32, String> {
    let manifest_file = locate_manifest(opts.manifest_path.as_deref(), cwd)?;
    let (ws_root, ws_manifest, member_dirs) = load_workspace(&manifest_file)?;
    let lock_pkgs = load_cargo_lock(&ws_root);
    let registry_roots = discover_registry_roots();
    let sysroot = discover_sysroot(opts, config)?;

    let mut packages: Vec<ResolvedPackage> = Vec::new();
    let mut pkg_by_dir: HashMap<PathBuf, usize> = HashMap::new();
    let mut member_by_name: BTreeMap<String, usize> = BTreeMap::new();

    for dir in &member_dirs {
        let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.clone());
        if pkg_by_dir.contains_key(&canon) {
            continue;
        }
        let mpath = canon.join("Cargo.toml");
        let Ok(text) = fs::read_to_string(&mpath) else {
            continue;
        };
        let pm = parse_package_manifest(&text);
        if pm.name.is_empty() {
            continue;
        }
        let resolved = resolve_package(&canon, &mpath, pm, &ws_manifest, true);
        let idx = packages.len();
        member_by_name.insert(resolved.name.clone(), idx);
        pkg_by_dir.insert(canon, idx);
        packages.push(resolved);
    }

    if packages.is_empty() {
        return Err(format!("no packages found under {}", ws_root.display()));
    }

    let root_pkg_dir =
        fs::canonicalize(manifest_file.parent().unwrap_or(cwd)).unwrap_or_else(|_| manifest_file.parent().unwrap_or(cwd).to_path_buf());
    let selected_roots: Vec<usize> = if !opts.packages.is_empty() {
        let mut out = Vec::new();
        for name in &opts.packages {
            let idx = member_by_name
                .get(name)
                .copied()
                .ok_or_else(|| format!("package '{name}' not found in workspace {}", ws_root.display()))?;
            if !out.contains(&idx) {
                out.push(idx);
            }
        }
        out
    } else if !opts.bins.is_empty() {
        let mut out = Vec::new();
        for bname in &opts.bins {
            let found = packages
                .iter()
                .enumerate()
                .find(|(_, p)| p.is_workspace_member && p.bin_targets.iter().any(|b| b.name == *bname))
                .map(|(i, _)| i)
                .ok_or_else(|| format!("binary target '{bname}' not found in workspace"))?;
            if !out.contains(&found) {
                out.push(found);
            }
        }
        out
    } else if let Some(&idx) = pkg_by_dir.get(&root_pkg_dir) {
        vec![idx]
    } else {
        (0..packages.len()).filter(|&i| packages[i].is_workspace_member).collect()
    };

    let mut pkg_features: Vec<BTreeSet<String>> = vec![BTreeSet::new(); packages.len()];
    for &root_idx in &selected_roots {
        if opts.all_features {
            for k in packages[root_idx].features_table.keys() {
                pkg_features[root_idx].insert(k.clone());
            }
        } else {
            if !opts.no_default_features && packages[root_idx].features_table.contains_key("default") {
                pkg_features[root_idx].insert("default".to_string());
            }
            for feat in &opts.features {
                pkg_features[root_idx].insert(feat.clone());
            }
        }
    }

    let mut resolved_edges: Vec<Vec<(String, usize)>> = vec![Vec::new(); packages.len()];
    let mut resolved_build_edges: Vec<Vec<(String, usize)>> = vec![Vec::new(); packages.len()];
    let mut visited_pkgs: HashSet<usize> = HashSet::new();
    let mut queue: Vec<usize> = selected_roots.clone();

    while let Some(pkg_idx) = queue.pop() {
        if !visited_pkgs.insert(pkg_idx) {
            continue;
        }
        expand_local_features(&packages[pkg_idx], &mut pkg_features[pkg_idx]);
        let active_feats = pkg_features[pkg_idx].clone();
        let pkg_dir = packages[pkg_idx].dir.clone();
        let deps = packages[pkg_idx].deps.clone();
        let bdeps = packages[pkg_idx].build_deps.clone();

        for dep in &deps {
            if dep.optional && !is_optional_dep_enabled(dep, &active_feats) {
                continue;
            }
            let dep_idx = resolve_dep_package(
                dep,
                &pkg_dir,
                &ws_root,
                &ws_manifest,
                &lock_pkgs,
                &registry_roots,
                &mut packages,
                &mut pkg_by_dir,
                &member_by_name,
            )?;
            while pkg_features.len() < packages.len() {
                pkg_features.push(BTreeSet::new());
                resolved_edges.push(Vec::new());
                resolved_build_edges.push(Vec::new());
            }
            apply_dep_features(dep, &active_feats, &packages[dep_idx], &mut pkg_features[dep_idx]);
            if !resolved_edges[pkg_idx].iter().any(|(_, idx)| *idx == dep_idx) {
                resolved_edges[pkg_idx].push((dep.dep_key.clone(), dep_idx));
            }
            if !visited_pkgs.contains(&dep_idx) {
                queue.push(dep_idx);
            }
        }
        for bdep in &bdeps {
            if bdep.optional {
                continue;
            }
            let dep_idx = resolve_dep_package(
                bdep,
                &pkg_dir,
                &ws_root,
                &ws_manifest,
                &lock_pkgs,
                &registry_roots,
                &mut packages,
                &mut pkg_by_dir,
                &member_by_name,
            )?;
            while pkg_features.len() < packages.len() {
                pkg_features.push(BTreeSet::new());
                resolved_edges.push(Vec::new());
                resolved_build_edges.push(Vec::new());
            }
            apply_dep_features(bdep, &active_feats, &packages[dep_idx], &mut pkg_features[dep_idx]);
            if !resolved_build_edges[pkg_idx].iter().any(|(_, idx)| *idx == dep_idx) {
                resolved_build_edges[pkg_idx].push((bdep.dep_key.clone(), dep_idx));
            }
            if !visited_pkgs.contains(&dep_idx) {
                queue.push(dep_idx);
            }
        }
    }

    for _ in 0..MAX_FEATURE_ROUNDS {
        let mut changed = false;
        for pkg_idx in 0..packages.len() {
            if !visited_pkgs.contains(&pkg_idx) {
                continue;
            }
            let before = pkg_features[pkg_idx].len();
            expand_local_features(&packages[pkg_idx], &mut pkg_features[pkg_idx]);
            if pkg_features[pkg_idx].len() > before {
                changed = true;
            }
            let active = pkg_features[pkg_idx].clone();
            let deps_copy = packages[pkg_idx].deps.clone();
            for (dep_key, dep_idx) in resolved_edges[pkg_idx].clone() {
                if let Some(dep_spec) = deps_copy.iter().find(|d| d.dep_key == dep_key) {
                    let b2 = pkg_features[dep_idx].len();
                    apply_dep_features(dep_spec, &active, &packages[dep_idx], &mut pkg_features[dep_idx]);
                    if pkg_features[dep_idx].len() > b2 {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let target_dir = opts
        .target_dir
        .clone()
        .or_else(|| env::var_os("CARGO_TARGET_DIR").filter(|v| !v.is_empty()).map(PathBuf::from))
        .unwrap_or_else(|| ws_root.join("target"));
    let profile_name = if opts.release { "release" } else { "debug" };
    let profile_dir = target_dir.join(profile_name);
    let cache_dir = target_dir.join("native").join(profile_name).join("cache");
    let build_dir = target_dir.join("native").join(profile_name).join("build");
    fs::create_dir_all(&profile_dir).map_err(|e| format!("create {}: {e}", profile_dir.display()))?;
    fs::create_dir_all(&cache_dir).map_err(|e| format!("create {}: {e}", cache_dir.display()))?;
    fs::create_dir_all(&build_dir).map_err(|e| format!("create {}: {e}", build_dir.display()))?;

    let mut nodes: Vec<DagNode> = Vec::new();
    let mut lib_node_for_pkg: HashMap<usize, usize> = HashMap::new();
    let mut visited_list: Vec<usize> = visited_pkgs.iter().copied().collect();
    visited_list.sort_unstable();

    for &pkg_idx in &visited_list {
        let pkg = &packages[pkg_idx];
        if let Some((crate_name, root)) = &pkg.lib_target {
            let nid = nodes.len();
            lib_node_for_pkg.insert(pkg_idx, nid);
            nodes.push(DagNode {
                pkg_idx,
                pkg_name: pkg.name.clone(),
                crate_name: crate_name.clone(),
                version: pkg.version.clone(),
                edition: pkg.edition,
                kind: TargetKind::Lib,
                root: root.clone(),
                manifest_dir: pkg.dir.clone(),
                deps: Vec::new(),
                active_features: pkg_features[pkg_idx].clone(),
                extra_cfgs: Vec::new(),
                extra_env: BTreeMap::new(),
                link_libs: Vec::new(),
                link_search: Vec::new(),
            });
        }
    }

    for node in &mut nodes {
        let pkg_idx = node.pkg_idx;
        let mut dep_ids: Vec<usize> = resolved_edges[pkg_idx]
            .iter()
            .filter_map(|(_, dep_pkg)| lib_node_for_pkg.get(dep_pkg).copied())
            .collect();
        dep_ids.sort_unstable();
        dep_ids.dedup();
        node.deps = dep_ids;
    }

    let mut bin_node_ids: Vec<(String, usize)> = Vec::new();
    if !opts.lib_only {
        for &pkg_idx in &selected_roots {
            let pkg = &packages[pkg_idx];
            for bin in &pkg.bin_targets {
                if !opts.bins.is_empty() && !opts.bins.iter().any(|b| b == &bin.name) {
                    continue;
                }
                let mut dep_ids: Vec<usize> = resolved_edges[pkg_idx]
                    .iter()
                    .filter_map(|(_, dep_pkg)| lib_node_for_pkg.get(dep_pkg).copied())
                    .collect();
                if let Some(&own_lib) = lib_node_for_pkg.get(&pkg_idx) {
                    dep_ids.push(own_lib);
                }
                dep_ids.sort_unstable();
                dep_ids.dedup();
                let nid = nodes.len();
                bin_node_ids.push((bin.name.clone(), nid));
                nodes.push(DagNode {
                    pkg_idx,
                    pkg_name: pkg.name.clone(),
                    crate_name: bin.name.replace('-', "_"),
                    version: pkg.version.clone(),
                    edition: pkg.edition,
                    kind: TargetKind::Bin,
                    root: bin.path.clone(),
                    manifest_dir: pkg.dir.clone(),
                    deps: dep_ids,
                    active_features: pkg_features[pkg_idx].clone(),
                    extra_cfgs: Vec::new(),
                    extra_env: BTreeMap::new(),
                    link_libs: Vec::new(),
                    link_search: Vec::new(),
                });
            }
        }
    }

    if nodes.len() > MAX_GRAPH_NODES {
        return Err(format!("crate graph exceeds bound ({MAX_GRAPH_NODES})"));
    }

    let levels = topo_sort_levels(&nodes)?;
    let transitive_deps = compute_transitive_deps(&nodes);

    let mut build_scripts_run = 0usize;
    let mut pkg_build_results: HashMap<usize, BuildScriptResult> = HashMap::new();
    let mut compiled: Vec<Option<CompiledUnit>> = (0..nodes.len()).map(|_| None).collect();
    let mut cached_count = 0usize;
    let mut compiled_count = 0usize;

    for &pkg_idx in &visited_list {
        let Some(bs_path) = packages[pkg_idx].build_script.clone() else {
            continue;
        };
        if !resolved_build_edges[pkg_idx].is_empty() {
            let bdep_nids: Vec<usize> = resolved_build_edges[pkg_idx]
                .iter()
                .filter_map(|(_, p)| lib_node_for_pkg.get(p).copied())
                .collect();
            for &bnid in &bdep_nids {
                if compiled[bnid].is_none() {
                    let sub_trans = &transitive_deps[bnid];
                    for &dep_id in sub_trans {
                        if compiled[dep_id].is_none() {
                            let unit = compile_unit(
                                &nodes[dep_id],
                                &nodes,
                                &transitive_deps[dep_id],
                                &compiled,
                                &sysroot,
                                &cache_dir,
                                opts.release,
                            )
                            .map_err(|e| format!("{}: {}", e.crate_name, e.message))?;
                            if unit.cached {
                                cached_count += 1;
                            } else {
                                compiled_count += 1;
                            }
                            compiled[dep_id] = Some(unit);
                        }
                    }
                    let unit = compile_unit(
                        &nodes[bnid],
                        &nodes,
                        &transitive_deps[bnid],
                        &compiled,
                        &sysroot,
                        &cache_dir,
                        opts.release,
                    )
                    .map_err(|e| format!("{}: {}", e.crate_name, e.message))?;
                    if unit.cached {
                        cached_count += 1;
                    } else {
                        compiled_count += 1;
                    }
                    compiled[bnid] = Some(unit);
                }
            }
        }
        let bdep_rlibs: Vec<PathBuf> = resolved_build_edges[pkg_idx]
            .iter()
            .filter_map(|(_, p)| lib_node_for_pkg.get(p).copied())
            .flat_map(|nid| {
                let mut v: Vec<usize> = transitive_deps[nid].clone();
                v.push(nid);
                v
            })
            .filter_map(|nid| compiled[nid].as_ref().map(|u| u.rlib_path.clone()))
            .collect();
        let bdep_nrx: Vec<&'static [u8]> = resolved_build_edges[pkg_idx]
            .iter()
            .filter_map(|(_, p)| lib_node_for_pkg.get(p).copied())
            .flat_map(|nid| {
                let mut v: Vec<usize> = transitive_deps[nid].clone();
                v.push(nid);
                v
            })
            .filter_map(|nid| compiled[nid].as_ref().map(|u| u.nrx))
            .collect();
        let bs_res = run_native_build_script(
            &packages[pkg_idx],
            &bs_path,
            &pkg_features[pkg_idx],
            &bdep_nrx,
            &bdep_rlibs,
            &sysroot,
            &build_dir,
            config,
            opts.release,
            opts.jobs,
        )?;
        if bs_res.ran {
            build_scripts_run += 1;
        }
        pkg_build_results.insert(pkg_idx, bs_res);
    }

    for node in &mut nodes {
        if let Some(bs) = pkg_build_results.get(&node.pkg_idx) {
            node.extra_cfgs.extend(bs.cfgs.iter().cloned());
            for (k, v) in &bs.envs {
                node.extra_env.insert(k.clone(), v.clone());
            }
            node.link_libs.extend(bs.link_libs.iter().cloned());
            node.link_search.extend(bs.link_search.iter().cloned());
        }
    }

    let _ = &levels;
    let heights = compute_node_heights(&nodes);
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    let mut remaining_deps: Vec<usize> = vec![0; nodes.len()];
    let mut initial_ready: Vec<usize> = Vec::new();
    let mut total_pending = 0usize;
    for (nid, node) in nodes.iter().enumerate() {
        if compiled[nid].is_some() {
            continue;
        }
        total_pending += 1;
        let mut unmet = 0usize;
        for &dep in &node.deps {
            if compiled[dep].is_none() {
                unmet += 1;
                dependents[dep].push(nid);
            }
        }
        remaining_deps[nid] = unmet;
        if unmet == 0 {
            initial_ready.push(nid);
        }
    }
    sort_ready_queue(&mut initial_ready, &heights);
    if total_pending > 0 {
        struct SchedState {
            ready: Vec<usize>,
            remaining: Vec<usize>,
            compiled: Vec<Option<CompiledUnit>>,
            completed: usize,
            first_err: Option<NodeError>,
        }
        let shared = (
            Mutex::new(SchedState {
                ready: initial_ready,
                remaining: remaining_deps,
                compiled: std::mem::take(&mut compiled),
                completed: 0,
                first_err: None,
            }),
            Condvar::new(),
        );
        let workers = opts.jobs.min(total_pending).max(1);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    loop {
                        let (nid, dep_units) = {
                            let mut st = shared.0.lock().unwrap();
                            loop {
                                if st.first_err.is_some() || st.completed >= total_pending {
                                    return;
                                }
                                if let Some(nid) = st.ready.pop() {
                                    let snap: Vec<(usize, &'static [u8], String)> = transitive_deps[nid]
                                        .iter()
                                        .filter_map(|&d| st.compiled[d].as_ref().map(|u| (d, u.nrx, u.nrx_hash.clone())))
                                        .collect();
                                    break (nid, snap);
                                }
                                st = shared.1.wait(st).unwrap();
                            }
                        };
                        let mut dep_view: Vec<Option<CompiledUnit>> = (0..nodes.len()).map(|_| None).collect();
                        for (d, nrx, nrx_hash) in dep_units {
                            dep_view[d] = Some(CompiledUnit {
                                nrx,
                                nrx_hash,
                                obj_path: PathBuf::new(),
                                rlib_path: PathBuf::new(),
                                cached: true,
                                bodies: 0,
                                lowered: 0,
                                elapsed_ms: 0,
                            });
                        }
                        let outcome = compile_unit(
                            &nodes[nid],
                            &nodes,
                            &transitive_deps[nid],
                            &dep_view,
                            &sysroot,
                            &cache_dir,
                            opts.release,
                        );
                        let mut st = shared.0.lock().unwrap();
                        match outcome {
                            Ok(unit) => {
                                if opts.verbose {
                                    let tag = if unit.cached { "cached" } else { "compiled" };
                                    eprintln!(
                                        "  [{tag}] {} ({:?}) bodies={} lowered={} {:.1}ms",
                                        nodes[nid].crate_name, nodes[nid].kind, unit.bodies, unit.lowered, unit.elapsed_ms
                                    );
                                }
                                st.compiled[nid] = Some(unit);
                                st.completed += 1;
                                let mut pushed = false;
                                for &child in &dependents[nid] {
                                    if st.remaining[child] > 0 {
                                        st.remaining[child] -= 1;
                                        if st.remaining[child] == 0 {
                                            st.ready.push(child);
                                            pushed = true;
                                        }
                                    }
                                }
                                if pushed {
                                    sort_ready_queue(&mut st.ready, &heights);
                                }
                                shared.1.notify_all();
                            }
                            Err(err) => {
                                if st.first_err.is_none() {
                                    st.first_err = Some(err);
                                }
                                shared.1.notify_all();
                                return;
                            }
                        }
                    }
                });
            }
        });
        let mut st = shared.0.into_inner().unwrap();
        compiled = std::mem::take(&mut st.compiled);
        if let Some(err) = st.first_err {
            return Err(format!("crate '{}': {}", err.crate_name, err.message));
        }
        for unit in compiled.iter().flatten() {
            if unit.cached {
                cached_count += 1;
            } else {
                compiled_count += 1;
            }
        }
    }

    if opts.action == NativeAction::Test {
        return run_native_tests(
            opts,
            &selected_roots,
            &packages,
            &lib_node_for_pkg,
            &nodes,
            &transitive_deps,
            &compiled,
            &sysroot,
            config,
            &profile_dir,
            &cache_dir,
            cwd,
            started,
        );
    }

    let mut linked_bins: Vec<(String, PathBuf)> = Vec::new();
    let mut linked_count = 0usize;
    if opts.action != NativeAction::Check {
        for (bin_name, nid) in &bin_node_ids {
            let unit = compiled[*nid]
                .as_ref()
                .ok_or_else(|| format!("missing compiled binary '{bin_name}'"))?;
            let mut dep_rlibs: Vec<PathBuf> = Vec::new();
            let mut extra_libs: Vec<String> = nodes[*nid].link_libs.clone();
            let mut extra_search: Vec<PathBuf> = nodes[*nid].link_search.clone();
            let mut trans_sorted: Vec<(&str, usize)> = transitive_deps[*nid].iter().map(|&d| (nodes[d].crate_name.as_str(), d)).collect();
            trans_sorted.sort();
            for (_, dep_id) in trans_sorted {
                if let Some(du) = compiled[dep_id].as_ref() {
                    dep_rlibs.push(du.rlib_path.clone());
                }
                extra_libs.extend(nodes[dep_id].link_libs.iter().cloned());
                extra_search.extend(nodes[dep_id].link_search.iter().cloned());
            }
            let out_bin = profile_dir.join(bin_name);
            let did_link = link_native_executable(
                &unit.obj_path,
                &dep_rlibs,
                &extra_libs,
                &extra_search,
                &sysroot,
                config,
                &out_bin,
                &cache_dir,
            )?;
            if did_link {
                linked_count += 1;
            }
            linked_bins.push((bin_name.clone(), out_bin));
        }
    }

    if !opts.quiet {
        let wall_ms = started.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "nanorust-native: {} crates ({cached_count} cached, {compiled_count} compiled, {linked_count} linked, {build_scripts_run} build-scripts); wall {wall_ms:.1}ms",
            nodes.len()
        );
    }

    if opts.action == NativeAction::Run {
        let (_, bin_path) = match linked_bins.as_slice() {
            [] => return Err("no binary target selected to run".to_string()),
            [only] => only,
            many => {
                let names: Vec<&str> = many.iter().map(|(n, _)| n.as_str()).collect();
                return Err(format!("multiple binary targets ({}); pass --bin <name>", names.join(", ")));
            }
        };
        let status = Command::new(bin_path)
            .args(&opts.run_args)
            .current_dir(cwd)
            .status()
            .map_err(|e| format!("execute {}: {e}", bin_path.display()))?;
        return Ok(status.code().unwrap_or(1));
    }

    Ok(0)
}

fn compile_unit(
    node: &DagNode,
    all_nodes: &[DagNode],
    transitive_dep_ids: &[usize],
    compiled: &[Option<CompiledUnit>],
    sysroot: &SysrootPaths,
    cache_dir: &Path,
    release: bool,
) -> Result<CompiledUnit, NodeError> {
    let started = Instant::now();
    let fail = |msg: String| NodeError {
        crate_name: node.crate_name.clone(),
        message: msg,
    };

    let mut cfg = default_host_cfg();
    for feat in &node.active_features {
        cfg.push(("feature".to_string(), Some(feat.clone())));
    }
    for (k, v) in &node.extra_cfgs {
        cfg.push((k.clone(), v.clone()));
    }
    cfg.sort();
    cfg.dedup();

    let mut env_vars = build_cargo_env(node);
    for (k, v) in &node.extra_env {
        env_vars.insert(k.clone(), v.clone());
    }

    let mut dep_entries: Vec<(&str, usize)> = transitive_dep_ids
        .iter()
        .map(|&dep_id| (all_nodes[dep_id].crate_name.as_str(), dep_id))
        .collect();
    dep_entries.sort();

    let mut source_files: Vec<(PathBuf, String)> = Vec::new();
    let root_src = fs::read_to_string(&node.root).map_err(|e| fail(format!("read {}: {e}", node.root.display())))?;
    source_files.push((node.root.clone(), root_src.clone()));
    if let Some(root_dir) = node.root.parent() {
        collect_rs_files(root_dir, &node.root, &mut source_files);
    }
    source_files.sort_by(|a, b| a.0.cmp(&b.0));

    let mut key_hasher = Hasher::new();
    key_hasher.field("v", b"nanorust-native-v2");
    key_hasher.field("standalone", &[u8::from(sysroot.standalone)]);
    key_hasher.field("crate", node.crate_name.as_bytes());
    key_hasher.field("kind", &[if node.kind == TargetKind::Bin { 1 } else { 0 }]);
    key_hasher.field("release", &[u8::from(release)]);
    key_hasher.field("edition", format!("{:?}", node.edition).as_bytes());
    if let Some(prefix) = &sysroot.alloc_prefix {
        key_hasher.field("alloc_prefix", prefix.as_bytes());
    }
    for (k, v) in &cfg {
        key_hasher.field("cfg_k", k.as_bytes());
        key_hasher.field("cfg_v", v.as_deref().unwrap_or("").as_bytes());
    }
    for (k, v) in &env_vars {
        key_hasher.field("env_k", k.as_bytes());
        key_hasher.field("env_v", v.as_bytes());
    }
    for (path, text) in &source_files {
        let rel = path.strip_prefix(&node.manifest_dir).unwrap_or(path);
        key_hasher.field("src_path", rel.to_string_lossy().as_bytes());
        key_hasher.field("src_bytes", text.as_bytes());
    }
    for (_, dep_id) in &dep_entries {
        if let Some(du) = compiled[*dep_id].as_ref() {
            key_hasher.field("dep_nrx", du.nrx_hash.as_bytes());
        }
    }
    let key = key_hasher.finish().hex();
    let short_key = &key[..24];
    let nrx_path = cache_dir.join(format!("{}-{short_key}.nrx", node.crate_name));
    let obj_path = cache_dir.join(format!("{}-{short_key}.o", node.crate_name));
    let rlib_path = cache_dir.join(format!("lib{}-{short_key}.rlib", node.crate_name));

    if nrx_path.is_file()
        && obj_path.is_file()
        && rlib_path.is_file()
        && let Ok(nrx_vec) = fs::read(&nrx_path)
        && nanorust_export::Record::parse(&nrx_vec).is_ok()
    {
        let nrx_hash = hash_bytes(&nrx_vec);
        let leaked: &'static [u8] = Box::leak(nrx_vec.into_boxed_slice());
        return Ok(CompiledUnit {
            nrx: leaked,
            nrx_hash,
            obj_path,
            rlib_path,
            cached: true,
            bodies: 0,
            lowered: 0,
            elapsed_ms: started.elapsed().as_millis(),
        });
    }

    let disk_read = |p: &str| fs::read(p).ok();
    let menv = MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    let root_dir = node.root.parent().unwrap_or(&node.manifest_dir);
    for (p, text) in &source_files {
        if text.contains("macro_rules!") {
            let rel = p.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
            let module = nanorust_syntax::expand::module_of(rel);
            macro_lib.add_crate_source_edition("crate", &module, text, node.edition);
        }
    }
    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let mut preloaded: HashMap<PathBuf, SourceFile> = HashMap::with_capacity(source_files.len());
    for (p, text) in &source_files {
        if *p == node.root {
            continue;
        }
        let ps = p.to_string_lossy().into_owned();
        let sf = if lib_ref.is_none()
            && !has_macro_invocation(text)
            && let Ok(parsed) = parse_file(&ps, text.clone())
        {
            parsed
        } else {
            expand_file_with_library(&ps, text, node.edition, true, Some(&cfg), &menv, lib_ref)
        };
        preloaded.insert(p.clone(), sf);
    }

    let root_str = node.root.to_string_lossy().into_owned();
    let root_sf = expand_file_with_library(&root_str, &root_src, node.edition, true, Some(&cfg), &menv, lib_ref);
    let cfg_clone = cfg.clone();
    let env_clone = env_vars.clone();
    let edition = node.edition;
    let mut load = |parent: &str, name: &str, _: &str| -> Option<SourceFile> {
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
            if let Ok(text) = fs::read_to_string(&candidate) {
                let ps = candidate.to_string_lossy().into_owned();
                let mod_read = |p: &str| fs::read(p).ok();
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

    let sys_nrx = sysroot.nrx_records().map_err(fail)?;
    let mut deps: Vec<&'static [u8]> = Vec::with_capacity(sys_nrx.len() + dep_entries.len());
    deps.extend_from_slice(sys_nrx);
    for (_, dep_id) in &dep_entries {
        if let Some(du) = compiled[*dep_id].as_ref() {
            deps.push(du.nrx);
        }
    }

    let panic_symbols = build_panic_symbols(sysroot);
    let cold_cfg = ColdConfig {
        crate_name: node.crate_name.clone(),
        cfg: Some(cfg),
        overflow_checks: !release,
        panic_symbols,
        workspace_deps: Vec::new(),
    };

    let (mut built, _) =
        build_crate_with_deps_timed(root_sf, &mut load, deps, cold_cfg).map_err(|err| fail(format!("front error: {err:?}")))?;

    if built.signature_errors > 0 || !built.refused.is_empty() || built.unresolved_extern_calls > 0 {
        return Err(fail(format_refusal_summary(&built)));
    }

    if node.kind == TargetKind::Bin {
        wrap_void_main_for_bin(&mut built.module);
    }

    let obj_bytes =
        nanorust_front::patch::compile_object_with_opt(&built.module, release).map_err(|err| fail(format!("codegen failed: {err}")))?;
    let rlib_bytes = build_gnu_archive(&node.crate_name, &obj_bytes);
    seed_local_def_hashes(&mut built.world, &node.crate_name);
    let mut nrx_bytes = Vec::new();
    emit_nrx_record_into(&mut built, &node.crate_name, &mut nrx_bytes);
    nanorust_export::Record::parse(&nrx_bytes).map_err(|err| fail(format!("invalid emitted .nrx: {err:?}")))?;

    write_atomic(&obj_path, &obj_bytes, 0o644).map_err(fail)?;
    write_atomic(&rlib_path, &rlib_bytes, 0o644).map_err(fail)?;
    write_atomic(&nrx_path, &nrx_bytes, 0o644).map_err(fail)?;

    let nrx_hash = hash_bytes(&nrx_bytes);
    let leaked: &'static [u8] = Box::leak(nrx_bytes.into_boxed_slice());

    Ok(CompiledUnit {
        nrx: leaked,
        nrx_hash,
        obj_path,
        rlib_path,
        cached: false,
        bodies: built.bodies,
        lowered: built.lowered,
        elapsed_ms: started.elapsed().as_millis(),
    })
}

fn format_refusal_summary(built: &ColdProgram) -> String {
    let mut msg = format!(
        "cold-front refused (sig_err={} refused={} unresolved_extern={})",
        built.signature_errors,
        built.refused.len(),
        built.unresolved_extern_calls
    );
    for (name, reason) in built.refused.iter().take(5) {
        msg.push_str(&format!(" | {name}: {reason:?}"));
    }
    msg
}

#[allow(clippy::too_many_arguments)]
fn run_native_build_script(
    pkg: &ResolvedPackage,
    bs_path: &Path,
    active_features: &BTreeSet<String>,
    bdep_nrx: &[&'static [u8]],
    bdep_rlibs: &[PathBuf],
    sysroot: &SysrootPaths,
    build_dir: &Path,
    config: &Config,
    release: bool,
    jobs: usize,
) -> Result<BuildScriptResult, String> {
    let source = fs::read_to_string(bs_path).map_err(|e| format!("read {}: {e}", bs_path.display()))?;
    let mut kh = Hasher::new();
    kh.field("v", b"nanorust-native-bs-v1");
    kh.field("pkg", pkg.name.as_bytes());
    kh.field("ver", pkg.version.as_bytes());
    kh.field("release", &[u8::from(release)]);
    kh.field("src", source.as_bytes());
    for f in active_features {
        kh.field("feat", f.as_bytes());
    }
    let key = &kh.finish().hex()[..20];
    let pkg_build_dir = build_dir.join(format!("{}-{key}", pkg.name));
    let out_dir = pkg_build_dir.join("out");
    let stamp_path = pkg_build_dir.join("stdout.txt");
    fs::create_dir_all(&out_dir).map_err(|e| format!("create {}: {e}", out_dir.display()))?;

    if stamp_path.is_file()
        && let Ok(stdout) = fs::read_to_string(&stamp_path)
    {
        let mut parsed = parse_build_script_stdout(&stdout, &out_dir);
        parsed.ran = false;
        return Ok(parsed);
    }

    let bs_bin = pkg_build_dir.join("build-script-build");
    if !bs_bin.is_file() {
        let cfg = default_host_cfg();
        let mut env_vars = BTreeMap::new();
        env_vars.insert("CARGO_MANIFEST_DIR".to_string(), pkg.dir.to_string_lossy().into_owned());
        env_vars.insert("CARGO_PKG_NAME".to_string(), pkg.name.clone());
        env_vars.insert("CARGO_PKG_VERSION".to_string(), pkg.version.clone());
        let disk_read = |p: &str| fs::read(p).ok();
        let menv = MacroEnv {
            env: Some(&env_vars),
            read_file: Some(&disk_read),
        };
        let bs_str = bs_path.to_string_lossy().into_owned();
        let root_sf = expand_file_with_library(&bs_str, &source, pkg.edition, true, Some(&cfg), &menv, None);
        let mut load = |_: &str, _: &str, _: &str| -> Option<SourceFile> { None };
        let sys_nrx = sysroot.nrx_records()?;
        let mut deps = Vec::with_capacity(sys_nrx.len() + bdep_nrx.len());
        deps.extend_from_slice(sys_nrx);
        deps.extend_from_slice(bdep_nrx);
        let cold_cfg = ColdConfig {
            crate_name: "build_script_build".to_string(),
            cfg: Some(cfg),
            overflow_checks: true,
            panic_symbols: build_panic_symbols(sysroot),
            workspace_deps: Vec::new(),
        };
        let (mut built, _) = build_crate_with_deps_timed(root_sf, &mut load, deps, cold_cfg)
            .map_err(|e| format!("build.rs {} front error: {e:?}", bs_path.display()))?;
        if built.signature_errors > 0 || !built.refused.is_empty() || built.unresolved_extern_calls > 0 {
            return Err(format!("build.rs {}: {}", bs_path.display(), format_refusal_summary(&built)));
        }
        wrap_void_main_for_bin(&mut built.module);
        let obj =
            nanorust_front::patch::compile_object(&built.module).map_err(|e| format!("build.rs {} codegen: {e}", bs_path.display()))?;
        let obj_path = pkg_build_dir.join("build_script_build.o");
        write_atomic(&obj_path, &obj, 0o644)?;
        link_native_executable(&obj_path, bdep_rlibs, &[], &[], sysroot, config, &bs_bin, &pkg_build_dir)?;
    }

    let host = invocation::host_triple();
    let mut cmd = Command::new(&bs_bin);
    cmd.current_dir(&pkg.dir)
        .env("CARGO_MANIFEST_DIR", &pkg.dir)
        .env("CARGO_MANIFEST_PATH", &pkg.manifest_path)
        .env("OUT_DIR", &out_dir)
        .env("CARGO_PKG_NAME", &pkg.name)
        .env("CARGO_PKG_VERSION", &pkg.version)
        .env("TARGET", host)
        .env("HOST", host)
        .env("OPT_LEVEL", if release { "3" } else { "0" })
        .env("PROFILE", if release { "release" } else { "debug" })
        .env("DEBUG", if release { "false" } else { "true" })
        .env("NUM_JOBS", jobs.to_string())
        .stdin(Stdio::null());
    for feat in active_features {
        let key_name = format!("CARGO_FEATURE_{}", feat.to_ascii_uppercase().replace('-', "_"));
        cmd.env(key_name, "1");
    }
    let output = cmd.output().map_err(|e| format!("run {}: {e}", bs_bin.display()))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "build.rs {} exited {:?}: {}",
            bs_path.display(),
            output.status.code(),
            stderr.trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let _ = write_atomic(&stamp_path, stdout.as_bytes(), 0o644);
    let mut parsed = parse_build_script_stdout(&stdout, &out_dir);
    parsed.ran = true;
    Ok(parsed)
}

fn parse_build_script_stdout(stdout: &str, out_dir: &Path) -> BuildScriptResult {
    let mut res = BuildScriptResult::default();
    res.envs.insert("OUT_DIR".to_string(), out_dir.to_string_lossy().into_owned());
    for line in stdout.lines() {
        let rest = if let Some(r) = line.strip_prefix("cargo::") {
            r
        } else if let Some(r) = line.strip_prefix("cargo:") {
            r
        } else {
            continue;
        };
        if let Some(cfg_raw) = rest.strip_prefix("rustc-cfg=") {
            let trimmed = cfg_raw.trim();
            if let Some((k, v)) = trimmed.split_once('=') {
                let unquoted = v.trim().trim_matches('"').to_string();
                res.cfgs.push((k.trim().to_string(), Some(unquoted)));
            } else if !trimmed.is_empty() {
                res.cfgs.push((trimmed.to_string(), None));
            }
        } else if let Some(env_raw) = rest.strip_prefix("rustc-env=") {
            if let Some((k, v)) = env_raw.split_once('=') {
                res.envs.insert(k.trim().to_string(), v.to_string());
            }
        } else if let Some(lib_raw) = rest.strip_prefix("rustc-link-lib=") {
            let name = lib_raw.rsplit_once('=').map_or(lib_raw, |(_, n)| n).trim();
            if !name.is_empty() {
                res.link_libs.push(name.to_string());
            }
        } else if let Some(search_raw) = rest.strip_prefix("rustc-link-search=") {
            let path = search_raw.rsplit_once('=').map_or(search_raw, |(_, p)| p).trim();
            if !path.is_empty() {
                res.link_search.push(PathBuf::from(path));
            }
        }
    }
    res
}

#[allow(clippy::too_many_arguments)]
fn link_native_executable(
    bin_obj: &Path,
    dep_rlibs: &[PathBuf],
    extra_libs: &[String],
    extra_search: &[PathBuf],
    sysroot: &SysrootPaths,
    config: &Config,
    bin_out: &Path,
    cache_dir: &Path,
) -> Result<bool, String> {
    let mut lh = Hasher::new();
    lh.field("v", b"nanorust-native-link-v2");
    lh.field("standalone", &[u8::from(sysroot.standalone)]);
    lh.field("bin_obj", bin_obj.to_string_lossy().as_bytes());
    if let Ok(m) = fs::metadata(bin_obj) {
        lh.field("bin_len", &m.len().to_le_bytes());
    }
    for r in dep_rlibs {
        lh.field("dep_rlib", r.to_string_lossy().as_bytes());
    }
    for l in extra_libs {
        lh.field("lib", l.as_bytes());
    }
    for s in extra_search {
        lh.field("search", s.to_string_lossy().as_bytes());
    }
    let link_key = lh.finish().hex();
    let key_file = cache_dir.join(format!("{}.linkkey", bin_out.file_name().and_then(|n| n.to_str()).unwrap_or("bin")));
    if bin_out.is_file() && fs::read_to_string(&key_file).ok().as_deref() == Some(link_key.as_str()) {
        return Ok(false);
    }

    let ld_bin = find_nanorust_ld().ok_or_else(|| "cannot locate sibling nanorust-ld binary".to_string())?;

    let tmp_out = bin_out.with_extension("native-tmp");
    let linked = if sysroot.standalone {
        let crt_path = ensure_standalone_crt_file(cache_dir)?;
        let rt_path = ensure_standalone_rt_file(cache_dir)?;
        let mut cmd = Command::new(&ld_bin);
        cmd.args(["-m", "elf_x86_64", "-pie", "-nostdlib", "--gc-sections", "-e", "_start"])
            .arg(&crt_path)
            .arg(&rt_path)
            .arg(bin_obj)
            .arg("--start-group");
        for rlib in dep_rlibs {
            cmd.arg(rlib);
        }
        cmd.arg("--end-group").arg("-o").arg(&tmp_out).stdin(Stdio::null());
        cmd.output().map_err(|e| format!("spawn nanorust-ld: {e}"))?
    } else if let Some(crt) = find_linux_x86_64_crt() {
        let shim_path = ensure_alloc_shim_file(sysroot, cache_dir)?;
        let mut cmd = Command::new(&ld_bin);
        cmd.args([
            "-m",
            "elf_x86_64",
            "-pie",
            "--eh-frame-hdr",
            "--gc-sections",
            "-dynamic-linker",
            crt.dynamic_linker,
        ])
        .arg(&crt.scrt1)
        .arg(&crt.crti)
        .arg(&crt.crtbegin)
        .arg(bin_obj)
        .arg(&shim_path)
        .arg("--start-group");
        for rlib in dep_rlibs {
            cmd.arg(rlib);
        }
        for rlib in &sysroot.rlibs {
            cmd.arg(rlib);
        }
        cmd.arg("--end-group");
        for sdir in extra_search {
            cmd.arg("-L").arg(sdir);
        }
        for sdir in &crt.search_dirs {
            cmd.arg("-L").arg(sdir);
        }
        cmd.arg("-Bdynamic");
        for lib in extra_libs {
            cmd.arg(format!("-l{lib}"));
        }
        cmd.args(["-lgcc_s", "-lutil", "-lrt", "-lpthread", "-lm", "-ldl", "-lc"])
            .arg(&crt.crtend)
            .arg(&crt.crtn)
            .arg("-o")
            .arg(&tmp_out)
            .stdin(Stdio::null());
        cmd.output().map_err(|e| format!("spawn nanorust-ld: {e}"))?
    } else {
        let shim_path = ensure_alloc_shim_file(sysroot, cache_dir)?;
        let ld_dir = config.home.join("native").join("cold-ld");
        fs::create_dir_all(&ld_dir).map_err(|e| format!("create {}: {e}", ld_dir.display()))?;
        let link = ld_dir.join("ld");
        if fs::read_link(&link).ok().as_deref() != Some(ld_bin.as_path()) {
            let _ = fs::remove_file(&link);
            let _ = std::os::unix::fs::symlink(&ld_bin, &link);
        }
        let mut cmd = Command::new("cc");
        cmd.arg(format!("-B{}", ld_dir.display()))
            .arg(bin_obj)
            .arg(&shim_path)
            .arg("-Wl,--start-group");
        for rlib in dep_rlibs {
            cmd.arg(rlib);
        }
        for rlib in &sysroot.rlibs {
            cmd.arg(rlib);
        }
        cmd.arg("-Wl,--end-group");
        for sdir in extra_search {
            cmd.arg("-L").arg(sdir);
        }
        cmd.arg("-Wl,-Bdynamic");
        for lib in extra_libs {
            cmd.arg(format!("-l{lib}"));
        }
        cmd.args(["-lgcc_s", "-lutil", "-lrt", "-lpthread", "-lm", "-ldl", "-lc", "-o"])
            .arg(&tmp_out)
            .stdin(Stdio::null());
        cmd.output().map_err(|e| format!("spawn cc: {e}"))?
    };

    if !linked.status.success() {
        let _ = fs::remove_file(&tmp_out);
        let stderr = String::from_utf8_lossy(&linked.stderr);
        let first = stderr.lines().take(8).collect::<Vec<_>>().join(" | ");
        return Err(format!("nanorust-ld failed linking {}: {first}", bin_out.display()));
    }
    let _ = fs::set_permissions(&tmp_out, fs::Permissions::from_mode(0o755));
    fs::rename(&tmp_out, bin_out).map_err(|e| format!("install {}: {e}", bin_out.display()))?;
    let _ = write_atomic(&key_file, link_key.as_bytes(), 0o644);
    Ok(true)
}

struct LinuxCrt {
    dynamic_linker: &'static str,
    scrt1: PathBuf,
    crti: PathBuf,
    crtn: PathBuf,
    crtbegin: PathBuf,
    crtend: PathBuf,
    search_dirs: Vec<PathBuf>,
}

fn find_linux_x86_64_crt() -> Option<LinuxCrt> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return None;
    }
    let lib_candidates = [
        PathBuf::from("/usr/lib/x86_64-linux-gnu"),
        PathBuf::from("/usr/lib64"),
        PathBuf::from("/usr/lib"),
    ];
    let lib_dir = lib_candidates
        .iter()
        .find(|d| d.join("Scrt1.o").is_file() && d.join("crti.o").is_file() && d.join("crtn.o").is_file())?
        .clone();
    let gcc_bases = [
        PathBuf::from("/usr/lib/gcc/x86_64-linux-gnu"),
        PathBuf::from("/usr/lib/gcc/x86_64-redhat-linux"),
        PathBuf::from("/usr/lib/gcc/x86_64-pc-linux-gnu"),
    ];
    let mut gcc_dir: Option<PathBuf> = None;
    for base in &gcc_bases {
        if let Ok(entries) = fs::read_dir(base) {
            let mut dirs: Vec<PathBuf> = entries
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.join("crtbeginS.o").is_file() && p.join("crtendS.o").is_file())
                .collect();
            dirs.sort();
            if let Some(last) = dirs.pop() {
                gcc_dir = Some(last);
                break;
            }
        }
    }
    let gcc_dir = gcc_dir?;
    let mut search_dirs = vec![gcc_dir.clone(), lib_dir.clone()];
    for extra in ["/lib/x86_64-linux-gnu", "/lib64", "/usr/lib"] {
        let p = PathBuf::from(extra);
        if p.is_dir() && !search_dirs.contains(&p) {
            search_dirs.push(p);
        }
    }
    Some(LinuxCrt {
        dynamic_linker: "/lib64/ld-linux-x86-64.so.2",
        scrt1: lib_dir.join("Scrt1.o"),
        crti: lib_dir.join("crti.o"),
        crtn: lib_dir.join("crtn.o"),
        crtbegin: gcc_dir.join("crtbeginS.o"),
        crtend: gcc_dir.join("crtendS.o"),
        search_dirs,
    })
}

fn find_nanorust_ld() -> Option<PathBuf> {
    if let Ok(env_ld) = env::var("NANORUST_LD")
        && !env_ld.is_empty()
    {
        let p = PathBuf::from(env_ld);
        if p.is_file() {
            return Some(p);
        }
    }
    if let Ok(exe) = env::current_exe()
        && let Some(dir) = exe.parent()
    {
        let cand = dir.join("nanorust-ld");
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn standalone_sysroot() -> SysrootPaths {
    SysrootPaths {
        standalone: true,
        lib_dir: PathBuf::new(),
        rlibs: Vec::new(),
        nrx_dir: None,
        nrx_cache: OnceLock::new(),
        alloc_prefix: None,
        catch_unwind_cleanup: None,
    }
}

fn discover_sysroot(opts: &NativeOpts, config: &Config) -> Result<SysrootPaths, String> {
    if opts.standalone {
        return Ok(standalone_sysroot());
    }
    let host = invocation::host_triple();
    let Some(lib_dir) = find_sysroot_lib_dir(opts.sysroot.as_deref(), host) else {
        if opts.sysroot.is_some() {
            return Err("cannot locate Rust sysroot lib directory at specified --sysroot path".to_string());
        }
        return Ok(standalone_sysroot());
    };
    let Some(nrx_dir) = find_sysroot_nrx_dir(opts.sysroot_nrx.as_deref(), config) else {
        if opts.sysroot_nrx.is_some() {
            return Err("cannot locate sysroot .nrx export directory at specified --sysroot-nrx path".to_string());
        }
        return Ok(standalone_sysroot());
    };
    let rlibs = ordered_sysroot_rlibs(&lib_dir);
    if rlibs.is_empty() {
        return Ok(standalone_sysroot());
    }
    let (alloc_prefix, catch_unwind_cleanup) = load_or_discover_std_symbols(&lib_dir, &config.home);
    Ok(SysrootPaths {
        standalone: false,
        lib_dir,
        rlibs,
        nrx_dir: Some(nrx_dir),
        nrx_cache: OnceLock::new(),
        alloc_prefix,
        catch_unwind_cleanup,
    })
}

fn load_or_discover_std_symbols(syslib: &Path, home: &Path) -> (Option<String>, Option<String>) {
    let std_rlib = fs::read_dir(syslib)
        .ok()
        .into_iter()
        .flatten()
        .flatten()
        .map(|e| e.path())
        .find(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("libstd-") && n.ends_with(".rlib"))
        });
    let Some(std_rlib) = std_rlib else {
        return (None, None);
    };
    let stamp = fs::metadata(&std_rlib)
        .ok()
        .map(|m| {
            let mtime = m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_nanos());
            format!("{}:{}:{mtime}", std_rlib.display(), m.len())
        })
        .unwrap_or_default();
    let mut kh = Hasher::new();
    kh.field("sysroot_meta_v1", stamp.as_bytes());
    let meta_path = home.join(format!("native-sysroot-{}.meta", &kh.finish().hex()[..16]));
    if let Ok(text) = fs::read_to_string(&meta_path) {
        let mut lines = text.lines();
        if lines.next() == Some(stamp.as_str()) {
            let alloc = lines.next().filter(|s| !s.is_empty()).map(str::to_string);
            let cleanup = lines.next().filter(|s| !s.is_empty()).map(str::to_string);
            return (alloc, cleanup);
        }
    }
    let Ok(bytes) = fs::read(&std_rlib) else {
        return (None, None);
    };
    let find_prefix = |needle: &[u8]| -> Option<String> {
        let pos = bytes.windows(needle.len()).position(|w| w == needle)?;
        let start = bytes[..pos]
            .iter()
            .rposition(|&b| b == 0 || b == b'\n' || b == b' ')
            .map_or(0, |idx| idx + 1);
        std::str::from_utf8(&bytes[start..pos]).ok().map(str::to_string)
    };
    let find_full = |needle: &[u8]| -> Option<String> {
        let pos = bytes.windows(needle.len()).position(|w| w == needle)?;
        let start = bytes[..pos]
            .iter()
            .rposition(|&b| b == 0 || b == b'\n' || b == b' ')
            .map_or(0, |idx| idx + 1);
        let end = pos + needle.len() - 1;
        std::str::from_utf8(&bytes[start..end]).ok().map(str::to_string)
    };
    let alloc = find_prefix(b"11___rdl_alloc\0");
    let cleanup = find_full(b"9panicking12catch_unwind7cleanup\0");
    if fs::create_dir_all(home).is_ok() {
        let body = format!(
            "{stamp}\n{}\n{}\n",
            alloc.as_deref().unwrap_or(""),
            cleanup.as_deref().unwrap_or("")
        );
        let _ = write_atomic(&meta_path, body.as_bytes(), 0o644);
    }
    (alloc, cleanup)
}

fn find_sysroot_lib_dir(explicit: Option<&Path>, host: &str) -> Option<PathBuf> {
    let resolve_candidate = |p: &Path| -> Option<PathBuf> {
        if has_libstd_rlib(p) {
            return Some(p.to_path_buf());
        }
        let nested = p.join("lib").join("rustlib").join(host).join("lib");
        if has_libstd_rlib(&nested) {
            return Some(nested);
        }
        None
    };
    if let Some(p) = explicit
        && let Some(found) = resolve_candidate(p)
    {
        return Some(found);
    }
    for var in ["NANORUST_SYSROOT", "NANORUST_CACHED_SYSROOT"] {
        if let Ok(val) = env::var(var)
            && !val.is_empty()
            && let Some(found) = resolve_candidate(Path::new(&val))
        {
            return Some(found);
        }
    }
    let mut rustup_homes: Vec<PathBuf> = Vec::new();
    if let Ok(rh) = env::var("RUSTUP_HOME")
        && !rh.is_empty()
    {
        rustup_homes.push(PathBuf::from(rh));
    }
    if let Ok(home) = env::var("HOME") {
        rustup_homes.push(PathBuf::from(home).join(".rustup"));
    }
    rustup_homes.push(PathBuf::from("/opt/hand-tools/.rustup"));
    for rh in rustup_homes {
        let tc_dir = rh.join("toolchains");
        let pinned = tc_dir.join(format!("{}-{host}", crate::config::PINNED_TOOLCHAIN));
        if let Some(found) = resolve_candidate(&pinned) {
            return Some(found);
        }
        if let Ok(entries) = fs::read_dir(&tc_dir) {
            let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            dirs.sort();
            for d in dirs.into_iter().rev() {
                if let Some(found) = resolve_candidate(&d) {
                    return Some(found);
                }
            }
        }
    }
    None
}

fn has_libstd_rlib(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };
    entries.flatten().any(|e| {
        e.file_name()
            .to_str()
            .is_some_and(|n| n.starts_with("libstd-") && n.ends_with(".rlib"))
    })
}

fn find_sysroot_nrx_dir(explicit: Option<&Path>, config: &Config) -> Option<PathBuf> {
    let has_core_std = |dir: &Path| -> bool {
        let Ok(entries) = fs::read_dir(dir) else {
            return false;
        };
        let mut has_core = false;
        let mut has_std = false;
        for e in entries.flatten() {
            if let Some(n) = e.file_name().to_str()
                && n.ends_with(".nrx")
            {
                if n.starts_with("core-") || n == "core.nrx" {
                    has_core = true;
                }
                if n.starts_with("std-") || n == "std.nrx" {
                    has_std = true;
                }
            }
        }
        has_core && has_std
    };
    if let Some(p) = explicit
        && has_core_std(p)
    {
        return Some(p.to_path_buf());
    }
    if let Ok(val) = env::var("NANORUST_SYSROOT_NRX")
        && !val.is_empty()
    {
        let p = PathBuf::from(val);
        if has_core_std(&p) {
            return Some(p);
        }
    }
    let base = config.home.join("sysroot-export");
    if let Ok(entries) = fs::read_dir(&base) {
        let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).filter(|p| has_core_std(p)).collect();
        dirs.sort();
        if let Some(last) = dirs.pop() {
            return Some(last);
        }
    }
    if let Ok(home) = env::var("HOME") {
        let fallback = PathBuf::from(home).join(".nanorust").join("sysroot-export");
        if fallback != base
            && let Ok(entries) = fs::read_dir(&fallback)
        {
            let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).filter(|p| has_core_std(p)).collect();
            dirs.sort();
            if let Some(last) = dirs.pop() {
                return Some(last);
            }
        }
    }
    None
}

fn load_nrx_dir(dir: &Path) -> Result<Vec<&'static [u8]>, String> {
    let mut paths: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("read {}: {e}", dir.display()))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("nrx"))
        .collect();
    paths.sort();
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let bytes = fs::read(&p).map_err(|e| format!("read {}: {e}", p.display()))?;
        out.push(Box::leak(bytes.into_boxed_slice()) as &'static [u8]);
    }
    Ok(out)
}

fn ordered_sysroot_rlibs(syslib: &Path) -> Vec<PathBuf> {
    let prefixes = [
        "libstd-",
        "libpanic_unwind-",
        "libobject-",
        "libmemchr-",
        "libaddr2line-",
        "libgimli-",
        "librustc_demangle-",
        "libstd_detect-",
        "libhashbrown-",
        "librustc_std_workspace_alloc-",
        "libminiz_oxide-",
        "libadler2-",
        "libunwind-",
        "libcfg_if-",
        "liblibc-",
        "liballoc-",
        "librustc_std_workspace_core-",
        "libcore-",
        "libcompiler_builtins-",
    ];
    let mut entries: Vec<PathBuf> = fs::read_dir(syslib)
        .ok()
        .into_iter()
        .flatten()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("rlib"))
        .collect();
    entries.sort();
    let mut out = Vec::with_capacity(prefixes.len());
    for prefix in prefixes {
        if let Some(found) = entries
            .iter()
            .find(|p| p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with(prefix)))
        {
            out.push(found.clone());
        }
    }
    out
}

fn build_panic_symbols(sysroot: &SysrootPaths) -> BTreeMap<String, (String, nanorust_ir::Signature)> {
    let mut map = BTreeMap::new();
    if sysroot.standalone {
        map.insert(
            "__rust_alloc".to_string(),
            (
                "__nanorust_alloc".to_string(),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::I64, nanorust_ir::Type::I64], &[nanorust_ir::Type::Ptr]),
            ),
        );
        map.insert(
            "__rust_dealloc".to_string(),
            (
                "__nanorust_dealloc".to_string(),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::Ptr, nanorust_ir::Type::I64, nanorust_ir::Type::I64], &[]),
            ),
        );
        map.insert(
            "__rust_realloc".to_string(),
            (
                "__nanorust_realloc".to_string(),
                nanorust_ir::Signature::new(
                    &[
                        nanorust_ir::Type::Ptr,
                        nanorust_ir::Type::I64,
                        nanorust_ir::Type::I64,
                        nanorust_ir::Type::I64,
                    ],
                    &[nanorust_ir::Type::Ptr],
                ),
            ),
        );
        map.insert(
            "__rust_alloc_zeroed".to_string(),
            (
                "__nanorust_alloc_zeroed".to_string(),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::I64, nanorust_ir::Type::I64], &[nanorust_ir::Type::Ptr]),
            ),
        );
        return map;
    }
    if let Some(prefix) = &sysroot.alloc_prefix {
        map.insert(
            "__rust_alloc".to_string(),
            (
                format!("{prefix}12___rust_alloc"),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::I64, nanorust_ir::Type::I64], &[nanorust_ir::Type::Ptr]),
            ),
        );
        map.insert(
            "__rust_dealloc".to_string(),
            (
                format!("{prefix}14___rust_dealloc"),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::Ptr, nanorust_ir::Type::I64, nanorust_ir::Type::I64], &[]),
            ),
        );
        map.insert(
            "__rust_realloc".to_string(),
            (
                format!("{prefix}14___rust_realloc"),
                nanorust_ir::Signature::new(
                    &[
                        nanorust_ir::Type::Ptr,
                        nanorust_ir::Type::I64,
                        nanorust_ir::Type::I64,
                        nanorust_ir::Type::I64,
                    ],
                    &[nanorust_ir::Type::Ptr],
                ),
            ),
        );
        map.insert(
            "__rust_alloc_zeroed".to_string(),
            (
                format!("{prefix}19___rust_alloc_zeroed"),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::I64, nanorust_ir::Type::I64], &[nanorust_ir::Type::Ptr]),
            ),
        );
    }
    if let Some(cleanup) = &sysroot.catch_unwind_cleanup {
        map.insert(
            "__std_catch_unwind_cleanup".to_string(),
            (
                cleanup.clone(),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::Ptr], &[nanorust_ir::Type::Ptr, nanorust_ir::Type::Ptr]),
            ),
        );
    }
    map
}

fn ensure_alloc_shim_file(sysroot: &SysrootPaths, cache_dir: &Path) -> Result<PathBuf, String> {
    let prefix = sysroot
        .alloc_prefix
        .as_deref()
        .ok_or_else(|| format!("cannot locate ___rdl_alloc prefix in {}", sysroot.lib_dir.display()))?;
    let mut h = Hasher::new();
    h.field("alloc_shim_v1", prefix.as_bytes());
    let path = cache_dir.join(format!("alloc-shim-{}.o", &h.finish().hex()[..16]));
    if path.is_file() {
        return Ok(path);
    }
    let mut module = nanorust_ir::Module::new();
    let add_forward = |module: &mut nanorust_ir::Module,
                       import_name: String,
                       export_name: String,
                       params: &[nanorust_ir::Type],
                       ret: &[nanorust_ir::Type]| {
        let sig = nanorust_ir::Signature::new(params, ret);
        let import_id = nanorust_ir::FuncId::new(module.funcs.len());
        module.funcs.push(nanorust_ir::Function {
            name: import_name,
            sig: sig.clone(),
            linkage: nanorust_ir::Linkage::Import,
            visibility: nanorust_ir::Visibility::Default,
            target_features: 0,
            inline: nanorust_ir::InlineHint::None,
            cold: false,
            body: None,
        });
        let mut builder = nanorust_ir::FunctionBuilder::new(&sig);
        let args = builder.block_params(builder.entry_block()).to_vec();
        let results = builder.call(import_id, &args, ret);
        builder.ret(&results);
        module.funcs.push(nanorust_ir::Function {
            name: export_name,
            sig,
            linkage: nanorust_ir::Linkage::Export,
            visibility: nanorust_ir::Visibility::Default,
            target_features: 0,
            inline: nanorust_ir::InlineHint::None,
            cold: false,
            body: Some(builder.finish()),
        });
    };
    add_forward(
        &mut module,
        format!("{prefix}11___rdl_alloc"),
        format!("{prefix}12___rust_alloc"),
        &[nanorust_ir::Type::I64, nanorust_ir::Type::I64],
        &[nanorust_ir::Type::I64],
    );
    add_forward(
        &mut module,
        format!("{prefix}13___rdl_dealloc"),
        format!("{prefix}14___rust_dealloc"),
        &[nanorust_ir::Type::I64, nanorust_ir::Type::I64, nanorust_ir::Type::I64],
        &[],
    );
    add_forward(
        &mut module,
        format!("{prefix}13___rdl_realloc"),
        format!("{prefix}14___rust_realloc"),
        &[
            nanorust_ir::Type::I64,
            nanorust_ir::Type::I64,
            nanorust_ir::Type::I64,
            nanorust_ir::Type::I64,
        ],
        &[nanorust_ir::Type::I64],
    );
    add_forward(
        &mut module,
        format!("{prefix}18___rdl_alloc_zeroed"),
        format!("{prefix}19___rust_alloc_zeroed"),
        &[nanorust_ir::Type::I64, nanorust_ir::Type::I64],
        &[nanorust_ir::Type::I64],
    );
    for panic_name in [
        "panic_const_add_overflow",
        "panic_const_sub_overflow",
        "panic_const_mul_overflow",
        "panic_const_div_overflow",
        "panic_const_rem_overflow",
        "panic_const_div_by_zero",
        "panic_const_rem_by_zero",
        "panic_const_neg_overflow",
        "panic_const_shl_overflow",
        "panic_const_shr_overflow",
        "panic_bounds_check",
        "panic_nounwind",
        "panic_fmt",
        "panic",
    ] {
        let sig = nanorust_ir::Signature::new(&[], &[]);
        let mut builder = nanorust_ir::FunctionBuilder::new(&sig);
        builder.trap();
        module.funcs.push(nanorust_ir::Function {
            name: panic_name.to_string(),
            sig,
            linkage: nanorust_ir::Linkage::Export,
            visibility: nanorust_ir::Visibility::Default,
            target_features: 0,
            inline: nanorust_ir::InlineHint::None,
            cold: true,
            body: Some(builder.finish()),
        });
    }
    let sig = nanorust_ir::Signature::new(&[], &[]);
    let mut builder = nanorust_ir::FunctionBuilder::new(&sig);
    builder.ret(&[]);
    module.funcs.push(nanorust_ir::Function {
        name: format!("{prefix}35___rust_no_alloc_shim_is_unstable_v2"),
        sig,
        linkage: nanorust_ir::Linkage::Export,
        visibility: nanorust_ir::Visibility::Default,
        target_features: 0,
        inline: nanorust_ir::InlineHint::None,
        cold: false,
        body: Some(builder.finish()),
    });
    let obj = nanorust_front::patch::compile_object(&module)?;
    write_atomic(&path, &obj, 0o644)?;
    Ok(path)
}

fn wrap_void_main_for_bin(module: &mut nanorust_ir::Module) {
    let Some(main_idx) = module
        .funcs
        .iter()
        .position(|f| f.name == "main" && f.linkage == nanorust_ir::Linkage::Export && f.body.is_some())
    else {
        return;
    };
    if !module.funcs[FuncId::new(main_idx)].sig.returns.is_empty() || !module.funcs[FuncId::new(main_idx)].sig.params.is_empty() {
        return;
    }
    module.funcs[FuncId::new(main_idx)].name = "__nanorust_user_main".to_string();
    module.funcs[FuncId::new(main_idx)].linkage = nanorust_ir::Linkage::Local;
    let user_main_id = nanorust_ir::FuncId::new(main_idx);
    let wrapper_sig = nanorust_ir::Signature::new(&[], &[nanorust_ir::Type::I32]);
    let mut builder = nanorust_ir::FunctionBuilder::new(&wrapper_sig);
    builder.call(user_main_id, &[], &[]);
    let zero = builder.iconst(nanorust_ir::Type::I32, 0);
    builder.ret(&[zero]);
    module.funcs.push(nanorust_ir::Function {
        name: "main".to_string(),
        sig: wrapper_sig,
        linkage: nanorust_ir::Linkage::Export,
        visibility: nanorust_ir::Visibility::Default,
        target_features: 0,
        inline: nanorust_ir::InlineHint::None,
        cold: false,
        body: Some(builder.finish()),
    });
}

fn build_gnu_archive(crate_name: &str, obj: &[u8]) -> Vec<u8> {
    let syms = extract_elf64_defined_globals(obj);
    let mut symtab = Vec::new();
    let mut names_bytes = Vec::new();
    for s in &syms {
        names_bytes.extend_from_slice(s.as_bytes());
        names_bytes.push(0);
    }
    let sym_header_size = 60usize;
    let sym_body_len = 4 + syms.len() * 4 + names_bytes.len();
    let sym_pad = sym_body_len & 1;
    let member_offset = 8 + sym_header_size + sym_body_len + sym_pad;
    symtab.extend_from_slice(&(syms.len() as u32).to_be_bytes());
    for _ in &syms {
        symtab.extend_from_slice(&(member_offset as u32).to_be_bytes());
    }
    symtab.extend_from_slice(&names_bytes);

    let mut out = Vec::with_capacity(member_offset + 60 + obj.len() + 2);
    out.extend_from_slice(b"!<arch>\n");
    write_ar_header(&mut out, "/", symtab.len());
    out.extend_from_slice(&symtab);
    if symtab.len() & 1 == 1 {
        out.push(b'\n');
    }
    let member_name = format!("{}.o/", &crate_name[..crate_name.len().min(13)]);
    write_ar_header(&mut out, &member_name, obj.len());
    out.extend_from_slice(obj);
    if obj.len() & 1 == 1 {
        out.push(b'\n');
    }
    out
}

fn write_ar_header(out: &mut Vec<u8>, name: &str, size: usize) {
    let mut hdr = [b' '; 60];
    let nb = name.as_bytes();
    let nlen = nb.len().min(16);
    hdr[..nlen].copy_from_slice(&nb[..nlen]);
    hdr[16] = b'0';
    hdr[28] = b'0';
    hdr[34] = b'0';
    let mode = b"100644";
    hdr[40..46].copy_from_slice(mode);
    let sz = size.to_string();
    let sb = sz.as_bytes();
    let slen = sb.len().min(10);
    hdr[48..48 + slen].copy_from_slice(&sb[..slen]);
    hdr[58] = b'\x60';
    hdr[59] = b'\n';
    out.extend_from_slice(&hdr);
}

fn extract_elf64_defined_globals(obj: &[u8]) -> Vec<String> {
    if obj.len() < 64 || &obj[0..4] != b"\x7fELF" || obj[4] != 2 || obj[5] != 1 {
        return Vec::new();
    }
    let r16 = |o: usize| u16::from_le_bytes([obj[o], obj[o + 1]]);
    let r32 = |o: usize| u32::from_le_bytes([obj[o], obj[o + 1], obj[o + 2], obj[o + 3]]);
    let r64 = |o: usize| {
        u64::from_le_bytes([
            obj[o],
            obj[o + 1],
            obj[o + 2],
            obj[o + 3],
            obj[o + 4],
            obj[o + 5],
            obj[o + 6],
            obj[o + 7],
        ])
    };
    let shoff = r64(40) as usize;
    let shentsize = r16(58) as usize;
    let shnum = r16(60) as usize;
    if shentsize < 64 || shoff.saturating_add(shentsize.saturating_mul(shnum)) > obj.len() {
        return Vec::new();
    }
    let mut syms = Vec::new();
    for i in 0..shnum {
        let sh = shoff + i * shentsize;
        if r32(sh + 4) != 2 {
            continue;
        }
        let link = r32(sh + 40) as usize;
        if link >= shnum {
            continue;
        }
        let str_sh = shoff + link * shentsize;
        let str_off = r64(str_sh + 24) as usize;
        let str_size = r64(str_sh + 32) as usize;
        if str_off.saturating_add(str_size) > obj.len() {
            continue;
        }
        let sym_off = r64(sh + 24) as usize;
        let sym_size = r64(sh + 32) as usize;
        let entsize = (r64(sh + 56) as usize).max(24);
        if sym_off.saturating_add(sym_size) > obj.len() {
            continue;
        }
        let count = sym_size / entsize;
        for si in 0..count {
            let so = sym_off + si * entsize;
            let st_name = r32(so) as usize;
            let st_info = obj[so + 4];
            let st_shndx = r16(so + 6);
            let bind = st_info >> 4;
            if (bind == 1 || bind == 2) && st_shndx != 0 && st_name < str_size {
                let tail = &obj[str_off + st_name..str_off + str_size];
                if let Some(nul) = tail.iter().position(|&b| b == 0)
                    && nul > 0
                    && let Ok(name) = std::str::from_utf8(&tail[..nul])
                {
                    syms.push(name.to_string());
                }
            }
        }
    }
    syms.sort();
    syms.dedup();
    syms
}

fn default_host_cfg() -> Vec<(String, Option<String>)> {
    let mut cfg = Vec::new();
    if cfg!(target_os = "linux") {
        cfg.push(("unix".to_string(), None));
        cfg.push(("target_os".to_string(), Some("linux".to_string())));
        cfg.push(("target_family".to_string(), Some("unix".to_string())));
        cfg.push(("target_env".to_string(), Some("gnu".to_string())));
    } else if cfg!(target_os = "macos") {
        cfg.push(("unix".to_string(), None));
        cfg.push(("target_os".to_string(), Some("macos".to_string())));
        cfg.push(("target_family".to_string(), Some("unix".to_string())));
        cfg.push(("target_env".to_string(), Some(String::new())));
    }
    if cfg!(target_arch = "x86_64") {
        cfg.push(("target_arch".to_string(), Some("x86_64".to_string())));
    } else if cfg!(target_arch = "aarch64") {
        cfg.push(("target_arch".to_string(), Some("aarch64".to_string())));
    }
    cfg.push(("target_pointer_width".to_string(), Some("64".to_string())));
    cfg.push(("target_endian".to_string(), Some("little".to_string())));
    cfg.push(("target_has_atomic".to_string(), Some("8".to_string())));
    cfg.push(("target_has_atomic".to_string(), Some("16".to_string())));
    cfg.push(("target_has_atomic".to_string(), Some("32".to_string())));
    cfg.push(("target_has_atomic".to_string(), Some("64".to_string())));
    cfg.push(("target_has_atomic".to_string(), Some("ptr".to_string())));
    cfg
}

fn build_cargo_env(node: &DagNode) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    out.insert("CARGO_MANIFEST_DIR".to_string(), node.manifest_dir.to_string_lossy().into_owned());
    out.insert("CARGO_PKG_NAME".to_string(), node.pkg_name.clone());
    out.insert("CARGO_CRATE_NAME".to_string(), node.crate_name.clone());
    out.insert("CARGO_PKG_VERSION".to_string(), node.version.clone());
    let mut parts = node.version.split('.');
    out.insert("CARGO_PKG_VERSION_MAJOR".to_string(), parts.next().unwrap_or("0").to_string());
    out.insert("CARGO_PKG_VERSION_MINOR".to_string(), parts.next().unwrap_or("0").to_string());
    out.insert(
        "CARGO_PKG_VERSION_PATCH".to_string(),
        parts.next().unwrap_or("0").split('-').next().unwrap_or("0").to_string(),
    );
    out.insert("CARGO_PKG_VERSION_PRE".to_string(), String::new());
    out
}

fn collect_rs_files(dir: &Path, root: &Path, out: &mut Vec<(PathBuf, String)>) {
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(entries) = fs::read_dir(&d) else {
            continue;
        };
        let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        paths.sort();
        for p in paths {
            if p.is_dir() {
                stack.push(p);
            } else if p != root
                && p.extension().and_then(|e| e.to_str()) == Some("rs")
                && let Ok(text) = fs::read_to_string(&p)
            {
                out.push((p, text));
            }
        }
    }
}

fn locate_manifest(explicit: Option<&Path>, cwd: &Path) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        let resolved = if p.is_absolute() { p.to_path_buf() } else { cwd.join(p) };
        if resolved.is_file() {
            return Ok(resolved);
        }
        return Err(format!("manifest not found: {}", resolved.display()));
    }
    let mut cur = cwd.to_path_buf();
    loop {
        let cand = cur.join("Cargo.toml");
        if cand.is_file() {
            return Ok(cand);
        }
        if !cur.pop() {
            return Err(format!("no Cargo.toml found in {} or any parent directory", cwd.display()));
        }
    }
}

fn load_workspace(manifest_file: &Path) -> Result<(PathBuf, WorkspaceManifest, Vec<PathBuf>), String> {
    let start_dir = manifest_file.parent().unwrap_or_else(|| Path::new(".")).to_path_buf();
    let mut ws_dir = start_dir.clone();
    let mut ws_manifest = WorkspaceManifest::default();

    let mut cur = start_dir.clone();
    loop {
        let cand = cur.join("Cargo.toml");
        if let Ok(text) = fs::read_to_string(&cand) {
            let parsed = parse_workspace_manifest(&text);
            if parsed.has_workspace {
                ws_dir = cur.clone();
                ws_manifest = parsed;
                break;
            }
        }
        if !cur.pop() {
            break;
        }
    }

    let mut members: Vec<PathBuf> = Vec::new();
    if ws_manifest.has_workspace {
        let excluded: Vec<PathBuf> = ws_manifest
            .exclude
            .iter()
            .flat_map(|pat| expand_member_pattern(&ws_dir, pat))
            .filter_map(|p| fs::canonicalize(p).ok())
            .collect();
        for pat in &ws_manifest.members {
            for dir in expand_member_pattern(&ws_dir, pat) {
                let canon = fs::canonicalize(&dir).unwrap_or(dir);
                if !excluded.contains(&canon) && canon.join("Cargo.toml").is_file() {
                    members.push(canon);
                }
            }
        }
        let root_pm = fs::read_to_string(ws_dir.join("Cargo.toml"))
            .ok()
            .map(|t| parse_package_manifest(&t));
        if root_pm.is_some_and(|p| !p.name.is_empty()) {
            let canon = fs::canonicalize(&ws_dir).unwrap_or_else(|_| ws_dir.clone());
            if !members.contains(&canon) {
                members.push(canon);
            }
        }
    } else {
        members.push(fs::canonicalize(&start_dir).unwrap_or(start_dir));
    }
    members.sort();
    members.dedup();
    Ok((ws_dir, ws_manifest, members))
}

fn resolve_package(
    dir: &Path,
    manifest_path: &Path,
    pm: PackageManifest,
    ws: &WorkspaceManifest,
    is_workspace_member: bool,
) -> ResolvedPackage {
    let edition = if pm.edition_workspace {
        ws.edition.unwrap_or(Edition::E2021)
    } else {
        pm.edition.or(ws.edition).unwrap_or(Edition::E2021)
    };
    let version = if pm.version_workspace || pm.version.is_empty() {
        ws.version.clone().unwrap_or_else(|| "0.1.0".to_string())
    } else {
        pm.version
    };

    let lib_target = if let Some(lp) = &pm.lib_path {
        let p = dir.join(lp);
        if p.is_file() {
            let name = pm.lib_name.clone().unwrap_or_else(|| pm.name.replace('-', "_"));
            Some((name.replace('-', "_"), p))
        } else {
            None
        }
    } else {
        let p = dir.join("src/lib.rs");
        if p.is_file() {
            let name = pm.lib_name.clone().unwrap_or_else(|| pm.name.replace('-', "_"));
            Some((name.replace('-', "_"), p))
        } else {
            None
        }
    };

    let mut bin_targets: Vec<BinTarget> = Vec::new();
    for (bname, bpath) in &pm.bins {
        let p = dir.join(bpath);
        if p.is_file() {
            bin_targets.push(BinTarget {
                name: bname.clone(),
                path: p,
            });
        }
    }
    if bin_targets.is_empty() {
        let main_rs = dir.join("src/main.rs");
        if main_rs.is_file() {
            bin_targets.push(BinTarget {
                name: pm.name.clone(),
                path: main_rs,
            });
        }
    }
    let src_bin = dir.join("src/bin");
    if let Ok(entries) = fs::read_dir(&src_bin) {
        let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        paths.sort();
        for p in paths {
            if p.is_file() && p.extension().and_then(|e| e.to_str()) == Some("rs") {
                if let Some(stem) = p.file_stem().and_then(|s| s.to_str())
                    && !bin_targets.iter().any(|b| b.name == stem)
                {
                    bin_targets.push(BinTarget {
                        name: stem.to_string(),
                        path: p,
                    });
                }
            } else if p.is_dir()
                && p.join("main.rs").is_file()
                && let Some(stem) = p.file_name().and_then(|s| s.to_str())
                && !bin_targets.iter().any(|b| b.name == stem)
            {
                bin_targets.push(BinTarget {
                    name: stem.to_string(),
                    path: p.join("main.rs"),
                });
            }
        }
    }

    let build_script = if pm.build_disabled {
        None
    } else if let Some(b) = &pm.build_script {
        let p = dir.join(b);
        p.is_file().then_some(p)
    } else {
        let p = dir.join("build.rs");
        p.is_file().then_some(p)
    };

    ResolvedPackage {
        name: pm.name,
        version,
        edition,
        dir: dir.to_path_buf(),
        manifest_path: manifest_path.to_path_buf(),
        lib_target,
        bin_targets,
        build_script,
        deps: pm.deps,
        build_deps: pm.build_deps,
        features_table: pm.features,
        is_workspace_member,
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_dep_package(
    dep: &DepSpec,
    pkg_dir: &Path,
    ws_root: &Path,
    ws_manifest: &WorkspaceManifest,
    lock_pkgs: &[LockPackage],
    registry_roots: &[PathBuf],
    packages: &mut Vec<ResolvedPackage>,
    pkg_by_dir: &mut HashMap<PathBuf, usize>,
    member_by_name: &BTreeMap<String, usize>,
) -> Result<usize, String> {
    let target_name = dep.package.as_deref().unwrap_or(&dep.dep_key);
    let path_rel = dep.path.clone();
    let mut version_req = dep.version.clone();
    if dep.workspace
        && let Some(wspec) = ws_manifest.deps.get(&dep.dep_key).or_else(|| ws_manifest.deps.get(target_name))
    {
        if path_rel.is_none()
            && let Some(wp) = &wspec.path
        {
            let abs = ws_root.join(wp);
            let canon = fs::canonicalize(&abs).unwrap_or(abs);
            return load_or_get_package(&canon, ws_manifest, packages, pkg_by_dir);
        }
        if version_req.is_none() {
            version_req = wspec.version.clone();
        }
    }
    if let Some(rel) = path_rel {
        let abs = pkg_dir.join(rel);
        let canon = fs::canonicalize(&abs).unwrap_or(abs);
        return load_or_get_package(&canon, ws_manifest, packages, pkg_by_dir);
    }
    if let Some(&idx) = member_by_name.get(target_name) {
        return Ok(idx);
    }
    let locked_ver = lock_pkgs
        .iter()
        .find(|lp| lp.name == target_name && lp.source.as_deref().is_some_and(|s| s.starts_with("registry+")))
        .map(|lp| lp.version.as_str());
    if let Some(reg_dir) = find_registry_package_dir(registry_roots, target_name, locked_ver, version_req.as_deref()) {
        return load_or_get_package(&reg_dir, ws_manifest, packages, pkg_by_dir);
    }
    Err(format!(
        "cannot resolve dependency '{target_name}' (version {:?}) from workspace or local cargo registry",
        locked_ver.or(version_req.as_deref())
    ))
}

fn load_or_get_package(
    dir: &Path,
    ws_manifest: &WorkspaceManifest,
    packages: &mut Vec<ResolvedPackage>,
    pkg_by_dir: &mut HashMap<PathBuf, usize>,
) -> Result<usize, String> {
    let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    if let Some(&idx) = pkg_by_dir.get(&canon) {
        return Ok(idx);
    }
    let mpath = canon.join("Cargo.toml");
    let text = fs::read_to_string(&mpath).map_err(|e| format!("read {}: {e}", mpath.display()))?;
    let pm = parse_package_manifest(&text);
    let resolved = resolve_package(&canon, &mpath, pm, ws_manifest, false);
    let idx = packages.len();
    pkg_by_dir.insert(canon, idx);
    packages.push(resolved);
    Ok(idx)
}

fn discover_registry_roots() -> Vec<PathBuf> {
    let mut roots = Vec::new();
    let cargo_home = env::var_os("CARGO_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".cargo")));
    if let Some(ch) = cargo_home {
        let src_dir = ch.join("registry").join("src");
        if let Ok(entries) = fs::read_dir(&src_dir) {
            let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
            dirs.sort();
            roots.extend(dirs);
        }
    }
    roots
}

fn find_registry_package_dir(roots: &[PathBuf], name: &str, locked_ver: Option<&str>, version_req: Option<&str>) -> Option<PathBuf> {
    if let Some(ver) = locked_ver {
        let folder = format!("{name}-{ver}");
        for root in roots {
            let cand = root.join(&folder);
            if cand.join("Cargo.toml").is_file() {
                return Some(cand);
            }
        }
    }
    let prefix = format!("{name}-");
    let clean_req = version_req.map(|r| r.trim_start_matches(['^', '~', '=', '>', '<', ' ']));
    let mut matches: Vec<PathBuf> = Vec::new();
    for root in roots {
        if let Ok(entries) = fs::read_dir(root) {
            for e in entries.flatten() {
                let p = e.path();
                if let Some(fname) = p.file_name().and_then(|s| s.to_str())
                    && let Some(ver) = fname.strip_prefix(&prefix)
                    && ver.as_bytes().first().is_some_and(u8::is_ascii_digit)
                    && p.join("Cargo.toml").is_file()
                    && clean_req.is_none_or(|req| ver.starts_with(req))
                {
                    matches.push(p);
                }
            }
        }
    }
    matches.sort();
    matches.pop()
}

fn load_cargo_lock(ws_root: &Path) -> Vec<LockPackage> {
    let Ok(text) = fs::read_to_string(ws_root.join("Cargo.lock")) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut cur: Option<LockPackage> = None;
    let mut in_deps = false;
    for raw in text.lines() {
        let line = raw.trim();
        if line == "[[package]]" {
            if let Some(pkg) = cur.take() {
                out.push(pkg);
            }
            cur = Some(LockPackage {
                name: String::new(),
                version: String::new(),
                source: None,
                deps: Vec::new(),
            });
            in_deps = false;
            continue;
        }
        let Some(pkg) = cur.as_mut() else {
            continue;
        };
        if in_deps {
            extract_quoted_strings(line, &mut pkg.deps);
            if line.contains(']') {
                in_deps = false;
            }
            continue;
        }
        if let Some((k, v)) = line.split_once('=') {
            let k = k.trim();
            let v = v.trim();
            match k {
                "name" => {
                    if let Some(s) = unquote_toml_str(v) {
                        pkg.name = s;
                    }
                }
                "version" => {
                    if let Some(s) = unquote_toml_str(v) {
                        pkg.version = s;
                    }
                }
                "source" => {
                    pkg.source = unquote_toml_str(v);
                }
                "dependencies" => {
                    extract_quoted_strings(v, &mut pkg.deps);
                    if v.contains('[') && !v.contains(']') {
                        in_deps = true;
                    }
                }
                _ => {}
            }
        }
    }
    if let Some(pkg) = cur {
        out.push(pkg);
    }
    out
}

fn expand_local_features(pkg: &ResolvedPackage, active: &mut BTreeSet<String>) {
    for _ in 0..MAX_FEATURE_ROUNDS {
        let snapshot: Vec<String> = active.iter().cloned().collect();
        let before = active.len();
        for f in snapshot {
            if let Some(items) = pkg.features_table.get(&f) {
                for item in items {
                    if !item.contains('/') {
                        let clean = item.strip_prefix("dep:").unwrap_or(item);
                        active.insert(clean.to_string());
                    }
                }
            }
        }
        if active.len() == before {
            break;
        }
    }
}

fn is_optional_dep_enabled(dep: &DepSpec, active: &BTreeSet<String>) -> bool {
    if active.contains(&dep.dep_key) {
        return true;
    }
    let dep_prefix = format!("{}/", dep.dep_key);
    let q_prefix = format!("{}?/", dep.dep_key);
    active.iter().any(|f| f.starts_with(&dep_prefix) || f.starts_with(&q_prefix))
}

fn apply_dep_features(dep: &DepSpec, parent_active: &BTreeSet<String>, dep_pkg: &ResolvedPackage, dep_active: &mut BTreeSet<String>) {
    if dep.default_features && dep_pkg.features_table.contains_key("default") {
        dep_active.insert("default".to_string());
    }
    for f in &dep.features {
        dep_active.insert(f.clone());
    }
    let slash_prefix = format!("{}/", dep.dep_key);
    let q_prefix = format!("{}?/", dep.dep_key);
    for pf in parent_active {
        if let Some(sub) = pf.strip_prefix(&slash_prefix).or_else(|| pf.strip_prefix(&q_prefix)) {
            dep_active.insert(sub.to_string());
        }
    }
}

fn topo_sort_levels(nodes: &[DagNode]) -> Result<Vec<Vec<usize>>, String> {
    let n = nodes.len();
    let mut indeg = vec![0usize; n];
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (id, node) in nodes.iter().enumerate() {
        indeg[id] = node.deps.len();
        for &d in &node.deps {
            rev[d].push(id);
        }
    }
    let mut current: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    current.sort_by(|&a, &b| nodes[a].crate_name.cmp(&nodes[b].crate_name).then(a.cmp(&b)));
    let mut levels = Vec::new();
    let mut placed = 0usize;
    while !current.is_empty() {
        placed += current.len();
        let mut next = Vec::new();
        for &u in &current {
            for &v in &rev[u] {
                indeg[v] -= 1;
                if indeg[v] == 0 {
                    next.push(v);
                }
            }
        }
        levels.push(current);
        next.sort_by(|&a, &b| nodes[a].crate_name.cmp(&nodes[b].crate_name).then(a.cmp(&b)));
        current = next;
    }
    if placed != n {
        return Err("cycle detected in workspace dependency graph".to_string());
    }
    Ok(levels)
}

fn compute_transitive_deps(nodes: &[DagNode]) -> Vec<Vec<usize>> {
    let n = nodes.len();
    let mut out = vec![Vec::new(); n];
    for i in 0..n {
        let mut seen = vec![false; n];
        let mut stack = nodes[i].deps.clone();
        while let Some(d) = stack.pop() {
            if seen[d] {
                continue;
            }
            seen[d] = true;
            out[i].push(d);
            for &dd in &nodes[d].deps {
                if !seen[dd] {
                    stack.push(dd);
                }
            }
        }
        out[i].sort_unstable();
    }
    out
}

fn expand_member_pattern(root: &Path, pattern: &str) -> Vec<PathBuf> {
    if !pattern.contains('*') {
        let p = root.join(pattern);
        return if p.is_dir() { vec![p] } else { Vec::new() };
    }
    let parts: Vec<&str> = pattern.split('/').filter(|s| !s.is_empty()).collect();
    let mut cur = vec![root.to_path_buf()];
    for part in parts {
        let mut next = Vec::new();
        if part.contains('*') {
            for dir in cur {
                if let Ok(entries) = fs::read_dir(&dir) {
                    for e in entries.flatten() {
                        let p = e.path();
                        if p.is_dir() && p.file_name().and_then(|n| n.to_str()).is_some_and(|n| wildcard_match(part, n)) {
                            next.push(p);
                        }
                    }
                }
            }
        } else {
            for dir in cur {
                let p = dir.join(part);
                if p.is_dir() {
                    next.push(p);
                }
            }
        }
        cur = next;
    }
    cur.sort();
    cur
}

fn wildcard_match(pattern: &str, text: &str) -> bool {
    let p = pattern.as_bytes();
    let t = text.as_bytes();
    let (mut pi, mut ti) = (0usize, 0usize);
    let (mut star, mut m) = (None, 0usize);
    while ti < t.len() {
        if pi < p.len() && (p[pi] == b'?' || p[pi] == t[ti]) {
            pi += 1;
            ti += 1;
        } else if pi < p.len() && p[pi] == b'*' {
            star = Some(pi);
            pi += 1;
            m = ti;
        } else if let Some(sp) = star {
            pi = sp + 1;
            m += 1;
            ti = m;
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
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    for (idx, b) in line.bytes().enumerate() {
        if esc {
            esc = false;
            continue;
        }
        if b == b'\\' && in_dq {
            esc = true;
            continue;
        }
        if b == b'"' && !in_sq {
            in_dq = !in_dq;
        } else if b == b'\'' && !in_dq {
            in_sq = !in_sq;
        } else if b == b'#' && !in_dq && !in_sq {
            return &line[..idx];
        }
    }
    line
}

fn unquote_toml_str(raw: &str) -> Option<String> {
    let t = raw.trim();
    if t.len() >= 2 && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\''))) {
        Some(t[1..t.len() - 1].to_string())
    } else {
        None
    }
}

fn extract_quoted_strings(text: &str, out: &mut Vec<String>) {
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' || bytes[i] == b'\'' {
            let q = bytes[i];
            i += 1;
            let start = i;
            while i < bytes.len() && bytes[i] != q {
                if bytes[i] == b'\\' && q == b'"' && i + 1 < bytes.len() {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if let Ok(s) = std::str::from_utf8(&bytes[start..i]) {
                out.push(s.to_string());
            }
            if i < bytes.len() {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
}

fn parse_edition_str(s: &str) -> Option<Edition> {
    match s.trim() {
        "2015" => Some(Edition::E2015),
        "2018" => Some(Edition::E2018),
        "2021" => Some(Edition::E2021),
        "2024" => Some(Edition::E2024),
        _ => None,
    }
}

fn parse_inline_dep(dep_key: &str, val: &str) -> DepSpec {
    let mut spec = DepSpec {
        dep_key: dep_key.to_string(),
        default_features: true,
        ..DepSpec::default()
    };
    let trimmed = val.trim();
    if let Some(ver) = unquote_toml_str(trimmed) {
        spec.version = Some(ver);
        return spec;
    }
    let inner = trimmed.strip_prefix('{').and_then(|s| s.strip_suffix('}')).unwrap_or(trimmed);
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut depth = 0usize;
    let mut in_q = false;
    for (i, b) in inner.bytes().enumerate() {
        match b {
            b'"' | b'\'' => in_q = !in_q,
            b'[' | b'{' if !in_q => depth += 1,
            b']' | b'}' if !in_q => depth = depth.saturating_sub(1),
            b',' if !in_q && depth == 0 => {
                parts.push(&inner[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < inner.len() {
        parts.push(&inner[start..]);
    }
    for part in parts {
        let Some((k, v)) = part.split_once('=') else {
            continue;
        };
        let k = k.trim();
        let v = v.trim();
        match k {
            "path" => spec.path = unquote_toml_str(v),
            "version" => spec.version = unquote_toml_str(v),
            "package" => spec.package = unquote_toml_str(v),
            "workspace" => spec.workspace = v == "true",
            "optional" => spec.optional = v == "true",
            "default-features" | "default_features" => spec.default_features = v != "false",
            "features" => extract_quoted_strings(v, &mut spec.features),
            _ => {}
        }
    }
    spec
}

fn parse_workspace_manifest(text: &str) -> WorkspaceManifest {
    let mut ws = WorkspaceManifest::default();
    let mut section = String::new();
    let mut in_array: Option<&str> = None;
    for raw in text.lines() {
        let line = strip_toml_comment(raw).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(arr) = in_array {
            match arr {
                "members" => extract_quoted_strings(line, &mut ws.members),
                "exclude" => extract_quoted_strings(line, &mut ws.exclude),
                _ => {}
            }
            if line.contains(']') {
                in_array = None;
            }
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line.trim_matches(|c| c == '[' || c == ']').trim().to_string();
            if section == "workspace" || section.starts_with("workspace.") {
                ws.has_workspace = true;
            }
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let k = k.trim();
        let v = v.trim();
        match section.as_str() {
            "workspace" => match k {
                "members" => {
                    extract_quoted_strings(v, &mut ws.members);
                    if v.contains('[') && !v.contains(']') {
                        in_array = Some("members");
                    }
                }
                "exclude" => {
                    extract_quoted_strings(v, &mut ws.exclude);
                    if v.contains('[') && !v.contains(']') {
                        in_array = Some("exclude");
                    }
                }
                _ => {}
            },
            "workspace.package" => match k {
                "edition" => {
                    if let Some(s) = unquote_toml_str(v) {
                        ws.edition = parse_edition_str(&s);
                    }
                }
                "version" => {
                    ws.version = unquote_toml_str(v);
                }
                _ => {}
            },
            "workspace.dependencies" => {
                let spec = parse_inline_dep(k, v);
                ws.deps.insert(k.to_string(), spec);
            }
            _ => {}
        }
    }
    ws
}

fn target_cfg_matches_host(section: &str) -> bool {
    let lower = section.to_ascii_lowercase();
    if lower.contains("windows")
        || lower.contains("macos")
        || lower.contains("apple")
        || lower.contains("wasm")
        || lower.contains("freebsd")
    {
        if lower.contains("not(") {
            return true;
        }
        return false;
    }
    true
}

fn parse_package_manifest(text: &str) -> PackageManifest {
    let mut pm = PackageManifest::default();
    let mut section = String::new();
    let mut is_array_table = false;
    let mut cur_bin_name = String::new();
    let mut cur_bin_path = String::new();
    let mut in_feature: Option<String> = None;

    let flush_bin = |pm: &mut PackageManifest, name: &mut String, path: &mut String| {
        if !name.is_empty() {
            let p = if path.is_empty() {
                format!("src/bin/{name}.rs")
            } else {
                path.clone()
            };
            pm.bins.push((std::mem::take(name), p));
            path.clear();
        }
    };

    for raw in text.lines() {
        let line = strip_toml_comment(raw).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(feat_key) = in_feature.as_ref() {
            let entry = pm.features.entry(feat_key.clone()).or_default();
            extract_quoted_strings(line, entry);
            if line.contains(']') {
                in_feature = None;
            }
            continue;
        }
        if line.starts_with("[[") && line.ends_with("]]") {
            if is_array_table && section == "bin" {
                flush_bin(&mut pm, &mut cur_bin_name, &mut cur_bin_path);
            }
            section = line[2..line.len() - 2].trim().to_string();
            is_array_table = true;
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            if is_array_table && section == "bin" {
                flush_bin(&mut pm, &mut cur_bin_name, &mut cur_bin_path);
            }
            section = line[1..line.len() - 1].trim().to_string();
            is_array_table = false;
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let k = k.trim();
        let v = v.trim();
        if is_array_table && section == "bin" {
            match k {
                "name" => {
                    if let Some(s) = unquote_toml_str(v) {
                        cur_bin_name = s;
                    }
                }
                "path" => {
                    if let Some(s) = unquote_toml_str(v) {
                        cur_bin_path = s;
                    }
                }
                _ => {}
            }
            continue;
        }
        match section.as_str() {
            "package" => match k {
                "name" => {
                    if let Some(s) = unquote_toml_str(v) {
                        pm.name = s;
                    }
                }
                "version" => {
                    if let Some(s) = unquote_toml_str(v) {
                        pm.version = s;
                    } else if v.contains("workspace") && v.contains("true") {
                        pm.version_workspace = true;
                    }
                }
                "version.workspace" => {
                    if v == "true" {
                        pm.version_workspace = true;
                    }
                }
                "edition" => {
                    if let Some(s) = unquote_toml_str(v) {
                        pm.edition = parse_edition_str(&s);
                    } else if v.contains("workspace") && v.contains("true") {
                        pm.edition_workspace = true;
                    }
                }
                "edition.workspace" => {
                    if v == "true" {
                        pm.edition_workspace = true;
                    }
                }
                "build" => {
                    if v == "false" {
                        pm.build_disabled = true;
                    } else if let Some(s) = unquote_toml_str(v) {
                        pm.build_script = Some(s);
                    }
                }
                _ => {}
            },
            "lib" => match k {
                "name" => pm.lib_name = unquote_toml_str(v),
                "path" => pm.lib_path = unquote_toml_str(v),
                _ => {}
            },
            "features" => {
                let fkey = unquote_toml_str(k).unwrap_or_else(|| k.to_string());
                let entry = pm.features.entry(fkey.clone()).or_default();
                extract_quoted_strings(v, entry);
                if v.contains('[') && !v.contains(']') {
                    in_feature = Some(fkey);
                }
            }
            "dependencies" => {
                pm.deps.push(parse_inline_dep(k, v));
            }
            "build-dependencies" => {
                pm.build_deps.push(parse_inline_dep(k, v));
            }
            other if other.starts_with("dependencies.") => {
                let dep_key = &other["dependencies.".len()..];
                update_subtable_dep(&mut pm.deps, dep_key, k, v);
            }
            other if other.starts_with("build-dependencies.") => {
                let dep_key = &other["build-dependencies.".len()..];
                update_subtable_dep(&mut pm.build_deps, dep_key, k, v);
            }
            other if other.starts_with("target.") && other.ends_with(".dependencies") && target_cfg_matches_host(other) => {
                pm.deps.push(parse_inline_dep(k, v));
            }
            _ => {}
        }
    }
    if is_array_table && section == "bin" {
        flush_bin(&mut pm, &mut cur_bin_name, &mut cur_bin_path);
    }
    pm
}

fn update_subtable_dep(list: &mut Vec<DepSpec>, dep_key: &str, k: &str, v: &str) {
    let spec = if let Some(pos) = list.iter().position(|d| d.dep_key == dep_key) {
        &mut list[pos]
    } else {
        list.push(DepSpec {
            dep_key: dep_key.to_string(),
            default_features: true,
            ..DepSpec::default()
        });
        list.last_mut().expect("pushed dep")
    };
    match k {
        "path" => spec.path = unquote_toml_str(v),
        "version" => spec.version = unquote_toml_str(v),
        "package" => spec.package = unquote_toml_str(v),
        "workspace" => spec.workspace = v == "true",
        "optional" => spec.optional = v == "true",
        "default-features" | "default_features" => spec.default_features = v != "false",
        "features" => extract_quoted_strings(v, &mut spec.features),
        _ => {}
    }
}

fn hash_bytes(bytes: &[u8]) -> String {
    let mut h = Hasher::new();
    h.field("b", bytes);
    h.finish().hex()
}

fn write_atomic(path: &Path, bytes: &[u8], mode: u32) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
    }
    let tmp = path.with_extension(format!("tmp-{}", std::process::id()));
    let mut f = fs::File::create(&tmp).map_err(|e| format!("create {}: {e}", tmp.display()))?;
    f.write_all(bytes).map_err(|e| format!("write {}: {e}", tmp.display()))?;
    drop(f);
    let _ = fs::set_permissions(&tmp, fs::Permissions::from_mode(mode));
    fs::rename(&tmp, path).map_err(|e| format!("rename {}: {e}", path.display()))
}

fn fnv1a_64_native(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn seed_local_def_hashes(world: &mut nanorust_front::world::World, crate_name: &str) {
    let stable_crate_id = fnv1a_64_native(crate_name.as_bytes());
    let total = world.def_kind.len();
    if let Some(p0) = world.def_parent.first_mut()
        && *p0 == 0
    {
        *p0 = u32::MAX;
    }
    for def in 0..total {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) || world.def_hash.contains_key(&def_u32) {
            continue;
        }
        let path = if def == 0 {
            crate_name.to_string()
        } else {
            let raw = world.path(def_u32);
            if let Some(rest) = raw.strip_prefix("crate::") {
                format!("{crate_name}::{rest}")
            } else if raw == "crate" {
                crate_name.to_string()
            } else {
                raw
            }
        };
        let mut lo = 0xcbf2_9ce4_8422_2325u64;
        for &b in path.as_bytes() {
            lo = (lo ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
        }
        lo = (lo ^ (world.kind(def_u32) as u8 as u64)).wrapping_mul(0x0000_0100_0000_01b3);
        lo = (lo ^ (def_u32 as u64)).wrapping_mul(0x0000_0100_0000_01b3);
        world.def_hash.insert(def_u32, ((stable_crate_id as u128) << 64) | (lo as u128));
    }
}

fn has_macro_invocation(text: &str) -> bool {
    let b = text.as_bytes();
    for i in 1..b.len() {
        if b[i] == b'!' {
            let prev = b[i - 1];
            let next = b.get(i + 1).copied().unwrap_or(0);
            if (prev.is_ascii_alphanumeric() || prev == b'_') && next != b'=' {
                return true;
            }
        }
    }
    false
}

fn compute_node_heights(nodes: &[DagNode]) -> Vec<usize> {
    let n = nodes.len();
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut out_deg: Vec<usize> = vec![0; n];
    for (nid, node) in nodes.iter().enumerate() {
        for &dep in &node.deps {
            children[dep].push(nid);
            out_deg[dep] += 1;
        }
    }
    let mut heights = vec![0usize; n];
    let mut queue: Vec<usize> = (0..n).filter(|&i| out_deg[i] == 0).collect();
    while let Some(u) = queue.pop() {
        let h = heights[u] + 1;
        for &dep in &nodes[u].deps {
            if h > heights[dep] {
                heights[dep] = h;
            }
            if out_deg[dep] > 0 {
                out_deg[dep] -= 1;
                if out_deg[dep] == 0 {
                    queue.push(dep);
                }
            }
        }
    }
    heights
}

fn sort_ready_queue(ready: &mut [usize], heights: &[usize]) {
    ready.sort_unstable_by(|&a, &b| heights[a].cmp(&heights[b]).then_with(|| b.cmp(&a)));
}

fn ensure_standalone_crt_file(cache_dir: &Path) -> Result<PathBuf, String> {
    let path = cache_dir.join("nanorust_standalone_crt_v3.o");
    if path.is_file() {
        return Ok(path);
    }
    let bytes = build_standalone_crt_x86_64_elf();
    write_atomic(&path, &bytes, 0o644)?;
    Ok(path)
}

fn ensure_standalone_rt_file(cache_dir: &Path) -> Result<PathBuf, String> {
    let path = cache_dir.join("nanorust_standalone_rt_v1.o");
    if path.is_file() {
        return Ok(path);
    }
    let bytes = build_standalone_rt_obj()?;
    write_atomic(&path, &bytes, 0o644)?;
    Ok(path)
}

fn build_standalone_rt_obj() -> Result<Vec<u8>, String> {
    use nanorust_ir::{
        BinaryOp, CastOp, FuncId, Function, FunctionBuilder, InlineHint, IntCC, Linkage, MemFlags, Module, Signature, Type, Visibility,
    };
    let mut module = Module::new();

    let mmap_sig = Signature::new(&[Type::I64], &[Type::Ptr]);
    let mmap_id = FuncId::new(module.funcs.len());
    module.funcs.push(Function {
        name: "__nanorust_mmap".to_string(),
        sig: mmap_sig,
        linkage: Linkage::Import,
        visibility: Visibility::Default,
        target_features: 0,
        inline: InlineHint::None,
        cold: false,
        body: None,
    });

    let munmap_sig = Signature::new(&[Type::Ptr, Type::I64], &[Type::I64]);
    let munmap_id = FuncId::new(module.funcs.len());
    module.funcs.push(Function {
        name: "__nanorust_munmap".to_string(),
        sig: munmap_sig,
        linkage: Linkage::Import,
        visibility: Visibility::Default,
        target_features: 0,
        inline: InlineHint::None,
        cold: false,
        body: None,
    });

    let memcpy_sig = Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::Ptr]);
    let memcpy_id = FuncId::new(module.funcs.len());
    {
        let mut b = FunctionBuilder::new(&memcpy_sig);
        let dst = b.block_params(b.entry_block())[0];
        let src = b.block_params(b.entry_block())[1];
        let n = b.block_params(b.entry_block())[2];
        let zero = b.iconst(Type::I64, 0);
        let one = b.iconst(Type::I64, 1);
        let loop_bb = b.create_block();
        let body_bb = b.create_block();
        let done_bb = b.create_block();
        let i_var = b.declare_var(Type::I64);
        b.def_var(i_var, zero);
        b.jump(loop_bb, &[]);
        b.switch_to_block(loop_bb);
        let iv = b.use_var(i_var);
        let cond = b.icmp(IntCC::Ult, iv, n);
        b.brif(cond, body_bb, &[], done_bb, &[]);
        b.switch_to_block(body_bb);
        let iv_p = b.cast(CastOp::Bitcast, Type::Ptr, iv);
        let s_addr = b.binary(BinaryOp::Iadd, src, iv_p);
        let d_addr = b.binary(BinaryOp::Iadd, dst, iv_p);
        let byte = b.load(Type::I8, MemFlags::aligned(1), s_addr, 0);
        b.store(MemFlags::aligned(1), byte, d_addr, 0);
        let next_i = b.binary(BinaryOp::Iadd, iv, one);
        b.def_var(i_var, next_i);
        b.jump(loop_bb, &[]);
        b.switch_to_block(done_bb);
        b.ret(&[dst]);
        module.funcs.push(Function {
            name: "memcpy".to_string(),
            sig: memcpy_sig.clone(),
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    {
        let mut b = FunctionBuilder::new(&memcpy_sig);
        let dst = b.block_params(b.entry_block())[0];
        let src = b.block_params(b.entry_block())[1];
        let n = b.block_params(b.entry_block())[2];
        let zero = b.iconst(Type::I64, 0);
        let one = b.iconst(Type::I64, 1);
        let dst_i = b.cast(CastOp::Bitcast, Type::I64, dst);
        let src_i = b.cast(CastOp::Bitcast, Type::I64, src);
        let rev = b.icmp(IntCC::Ugt, dst_i, src_i);
        let fwd_init = b.create_block();
        let fwd_loop = b.create_block();
        let fwd_body = b.create_block();
        let bwd_init = b.create_block();
        let bwd_loop = b.create_block();
        let bwd_body = b.create_block();
        let done_bb = b.create_block();
        let i_var = b.declare_var(Type::I64);
        b.brif(rev, bwd_init, &[], fwd_init, &[]);

        b.switch_to_block(fwd_init);
        b.def_var(i_var, zero);
        b.jump(fwd_loop, &[]);
        b.switch_to_block(fwd_loop);
        let iv = b.use_var(i_var);
        let c1 = b.icmp(IntCC::Ult, iv, n);
        b.brif(c1, fwd_body, &[], done_bb, &[]);
        b.switch_to_block(fwd_body);
        let iv_p = b.cast(CastOp::Bitcast, Type::Ptr, iv);
        let s_addr = b.binary(BinaryOp::Iadd, src, iv_p);
        let d_addr = b.binary(BinaryOp::Iadd, dst, iv_p);
        let byte = b.load(Type::I8, MemFlags::aligned(1), s_addr, 0);
        b.store(MemFlags::aligned(1), byte, d_addr, 0);
        let next_i = b.binary(BinaryOp::Iadd, iv, one);
        b.def_var(i_var, next_i);
        b.jump(fwd_loop, &[]);

        b.switch_to_block(bwd_init);
        b.def_var(i_var, n);
        b.jump(bwd_loop, &[]);
        b.switch_to_block(bwd_loop);
        let bv = b.use_var(i_var);
        let c2 = b.icmp(IntCC::Ne, bv, zero);
        b.brif(c2, bwd_body, &[], done_bb, &[]);
        b.switch_to_block(bwd_body);
        let idx = b.binary(BinaryOp::Isub, bv, one);
        let idx_p = b.cast(CastOp::Bitcast, Type::Ptr, idx);
        let s_addr2 = b.binary(BinaryOp::Iadd, src, idx_p);
        let d_addr2 = b.binary(BinaryOp::Iadd, dst, idx_p);
        let byte2 = b.load(Type::I8, MemFlags::aligned(1), s_addr2, 0);
        b.store(MemFlags::aligned(1), byte2, d_addr2, 0);
        b.def_var(i_var, idx);
        b.jump(bwd_loop, &[]);

        b.switch_to_block(done_bb);
        b.ret(&[dst]);
        module.funcs.push(Function {
            name: "memmove".to_string(),
            sig: memcpy_sig,
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    {
        let memset_sig = Signature::new(&[Type::Ptr, Type::I32, Type::I64], &[Type::Ptr]);
        let mut b = FunctionBuilder::new(&memset_sig);
        let dst = b.block_params(b.entry_block())[0];
        let val = b.block_params(b.entry_block())[1];
        let n = b.block_params(b.entry_block())[2];
        let byte = b.cast(CastOp::Trunc, Type::I8, val);
        let zero = b.iconst(Type::I64, 0);
        let one = b.iconst(Type::I64, 1);
        let loop_bb = b.create_block();
        let body_bb = b.create_block();
        let done_bb = b.create_block();
        let i_var = b.declare_var(Type::I64);
        b.def_var(i_var, zero);
        b.jump(loop_bb, &[]);
        b.switch_to_block(loop_bb);
        let iv = b.use_var(i_var);
        let cond = b.icmp(IntCC::Ult, iv, n);
        b.brif(cond, body_bb, &[], done_bb, &[]);
        b.switch_to_block(body_bb);
        let iv_p = b.cast(CastOp::Bitcast, Type::Ptr, iv);
        let d_addr = b.binary(BinaryOp::Iadd, dst, iv_p);
        b.store(MemFlags::aligned(1), byte, d_addr, 0);
        let next_i = b.binary(BinaryOp::Iadd, iv, one);
        b.def_var(i_var, next_i);
        b.jump(loop_bb, &[]);
        b.switch_to_block(done_bb);
        b.ret(&[dst]);
        module.funcs.push(Function {
            name: "memset".to_string(),
            sig: memset_sig,
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    {
        let memcmp_sig = Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]);
        let mut b = FunctionBuilder::new(&memcmp_sig);
        let pa = b.block_params(b.entry_block())[0];
        let pb = b.block_params(b.entry_block())[1];
        let n = b.block_params(b.entry_block())[2];
        let zero64 = b.iconst(Type::I64, 0);
        let one64 = b.iconst(Type::I64, 1);
        let zero32 = b.iconst(Type::I32, 0);
        let loop_bb = b.create_block();
        let body_bb = b.create_block();
        let diff_bb = b.create_block();
        let next_bb = b.create_block();
        let done_bb = b.create_block();
        let i_var = b.declare_var(Type::I64);
        b.def_var(i_var, zero64);
        b.jump(loop_bb, &[]);
        b.switch_to_block(loop_bb);
        let iv = b.use_var(i_var);
        let cond = b.icmp(IntCC::Ult, iv, n);
        b.brif(cond, body_bb, &[], done_bb, &[]);
        b.switch_to_block(body_bb);
        let iv_p = b.cast(CastOp::Bitcast, Type::Ptr, iv);
        let aa = b.binary(BinaryOp::Iadd, pa, iv_p);
        let ba = b.binary(BinaryOp::Iadd, pb, iv_p);
        let ba8 = b.load(Type::I8, MemFlags::aligned(1), aa, 0);
        let bb8 = b.load(Type::I8, MemFlags::aligned(1), ba, 0);
        let eq = b.icmp(IntCC::Eq, ba8, bb8);
        b.brif(eq, next_bb, &[], diff_bb, &[]);
        b.switch_to_block(diff_bb);
        let a32 = b.cast(CastOp::Zext, Type::I32, ba8);
        let b32 = b.cast(CastOp::Zext, Type::I32, bb8);
        let d32 = b.binary(BinaryOp::Isub, a32, b32);
        b.ret(&[d32]);
        b.switch_to_block(next_bb);
        let next_i = b.binary(BinaryOp::Iadd, iv, one64);
        b.def_var(i_var, next_i);
        b.jump(loop_bb, &[]);
        b.switch_to_block(done_bb);
        b.ret(&[zero32]);
        module.funcs.push(Function {
            name: "memcmp".to_string(),
            sig: memcmp_sig,
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    {
        let strlen_sig = Signature::new(&[Type::Ptr], &[Type::I64]);
        let mut b = FunctionBuilder::new(&strlen_sig);
        let s = b.block_params(b.entry_block())[0];
        let zero64 = b.iconst(Type::I64, 0);
        let one64 = b.iconst(Type::I64, 1);
        let zero8 = b.iconst(Type::I8, 0);
        let loop_bb = b.create_block();
        let next_bb = b.create_block();
        let done_bb = b.create_block();
        let i_var = b.declare_var(Type::I64);
        b.def_var(i_var, zero64);
        b.jump(loop_bb, &[]);
        b.switch_to_block(loop_bb);
        let iv = b.use_var(i_var);
        let iv_p = b.cast(CastOp::Bitcast, Type::Ptr, iv);
        let addr = b.binary(BinaryOp::Iadd, s, iv_p);
        let ch = b.load(Type::I8, MemFlags::aligned(1), addr, 0);
        let is_nul = b.icmp(IntCC::Eq, ch, zero8);
        b.brif(is_nul, done_bb, &[], next_bb, &[]);
        b.switch_to_block(next_bb);
        let next_i = b.binary(BinaryOp::Iadd, iv, one64);
        b.def_var(i_var, next_i);
        b.jump(loop_bb, &[]);
        b.switch_to_block(done_bb);
        b.ret(&[iv]);
        module.funcs.push(Function {
            name: "strlen".to_string(),
            sig: strlen_sig,
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    let alloc_sig = Signature::new(&[Type::I64, Type::I64], &[Type::Ptr]);
    let alloc_id = FuncId::new(module.funcs.len());
    {
        let mut b = FunctionBuilder::new(&alloc_sig);
        let size = b.block_params(b.entry_block())[0];
        let align = b.block_params(b.entry_block())[1];
        let zero64 = b.iconst(Type::I64, 0);
        let sixteen = b.iconst(Type::I64, 16);
        let page_add = b.iconst(Type::I64, 4095);
        let page_mask = b.iconst(Type::I64, !4095u64 as u128);
        let err_limit = b.iconst(Type::I64, (u64::MAX - 4095) as u128);
        let null_p = b.iconst(Type::Ptr, 0);

        let is_zst = b.icmp(IntCC::Eq, size, zero64);
        let zst_bb = b.create_block();
        let alloc_bb = b.create_block();
        let err_bb = b.create_block();
        let ok_bb = b.create_block();
        let al_gt16 = b.icmp(IntCC::Ugt, align, sixteen);
        let hdr = b.select(al_gt16, align, sixteen);
        b.brif(is_zst, zst_bb, &[], alloc_bb, &[]);

        b.switch_to_block(zst_bb);
        let zst_ptr = b.cast(CastOp::Bitcast, Type::Ptr, hdr);
        b.ret(&[zst_ptr]);

        b.switch_to_block(alloc_bb);
        let raw = b.binary(BinaryOp::Iadd, size, hdr);
        let padded = b.binary(BinaryOp::Iadd, raw, page_add);
        let total = b.binary(BinaryOp::Band, padded, page_mask);
        let base = b.call(mmap_id, &[total], &[Type::Ptr])[0];
        let base_i = b.cast(CastOp::Bitcast, Type::I64, base);
        let failed = b.icmp(IntCC::Uge, base_i, err_limit);
        b.brif(failed, err_bb, &[], ok_bb, &[]);

        b.switch_to_block(err_bb);
        b.ret(&[null_p]);

        b.switch_to_block(ok_bb);
        let hdr_p = b.cast(CastOp::Bitcast, Type::Ptr, hdr);
        let ret_p = b.binary(BinaryOp::Iadd, base, hdr_p);
        b.store(MemFlags::aligned(8), base, ret_p, -8);
        b.store(MemFlags::aligned(8), total, ret_p, -16);
        b.ret(&[ret_p]);
        module.funcs.push(Function {
            name: "__nanorust_alloc".to_string(),
            sig: alloc_sig.clone(),
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    {
        let mut b = FunctionBuilder::new(&alloc_sig);
        let size = b.block_params(b.entry_block())[0];
        let align = b.block_params(b.entry_block())[1];
        let res = b.call(alloc_id, &[size, align], &[Type::Ptr])[0];
        b.ret(&[res]);
        module.funcs.push(Function {
            name: "__nanorust_alloc_zeroed".to_string(),
            sig: alloc_sig,
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    let dealloc_sig = Signature::new(&[Type::Ptr, Type::I64, Type::I64], &[]);
    let dealloc_id = FuncId::new(module.funcs.len());
    {
        let mut b = FunctionBuilder::new(&dealloc_sig);
        let ptr = b.block_params(b.entry_block())[0];
        let size = b.block_params(b.entry_block())[1];
        let zero64 = b.iconst(Type::I64, 0);
        let ptr_i = b.cast(CastOp::Bitcast, Type::I64, ptr);
        let min_addr = b.iconst(Type::I64, 4096);
        let sz_nz = b.icmp(IntCC::Ne, size, zero64);
        let ptr_ok = b.icmp(IntCC::Uge, ptr_i, min_addr);
        let both = b.binary(BinaryOp::Band, sz_nz, ptr_ok);
        let free_bb = b.create_block();
        let done_bb = b.create_block();
        b.brif(both, free_bb, &[], done_bb, &[]);
        b.switch_to_block(free_bb);
        let base = b.load(Type::Ptr, MemFlags::aligned(8), ptr, -8);
        let total = b.load(Type::I64, MemFlags::aligned(8), ptr, -16);
        let _ = b.call(munmap_id, &[base, total], &[Type::I64]);
        b.jump(done_bb, &[]);
        b.switch_to_block(done_bb);
        b.ret(&[]);
        module.funcs.push(Function {
            name: "__nanorust_dealloc".to_string(),
            sig: dealloc_sig,
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    {
        let realloc_sig = Signature::new(&[Type::Ptr, Type::I64, Type::I64, Type::I64], &[Type::Ptr]);
        let mut b = FunctionBuilder::new(&realloc_sig);
        let ptr = b.block_params(b.entry_block())[0];
        let old_size = b.block_params(b.entry_block())[1];
        let align = b.block_params(b.entry_block())[2];
        let new_size = b.block_params(b.entry_block())[3];
        let zero64 = b.iconst(Type::I64, 0);
        let new_ptr = b.call(alloc_id, &[new_size, align], &[Type::Ptr])[0];
        let old_lt = b.icmp(IntCC::Ult, old_size, new_size);
        let copy_len = b.select(old_lt, old_size, new_size);
        let copy_nz = b.icmp(IntCC::Ne, copy_len, zero64);
        let cp_bb = b.create_block();
        let after_cp = b.create_block();
        b.brif(copy_nz, cp_bb, &[], after_cp, &[]);
        b.switch_to_block(cp_bb);
        let _ = b.call(memcpy_id, &[new_ptr, ptr, copy_len], &[Type::Ptr]);
        b.jump(after_cp, &[]);
        b.switch_to_block(after_cp);
        b.call(dealloc_id, &[ptr, old_size, align], &[]);
        b.ret(&[new_ptr]);
        module.funcs.push(Function {
            name: "__nanorust_realloc".to_string(),
            sig: realloc_sig,
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    nanorust_front::patch::compile_object(&module)
}

fn build_standalone_crt_x86_64_elf() -> Vec<u8> {
    let mut text = Vec::with_capacity(200);
    text.extend_from_slice(&[
        0x48, 0x83, 0xe4, 0xf0, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x89, 0xc7, 0xb8, 0xe7, 0x00, 0x00, 0x00, 0x0f, 0x05, 0x0f, 0x0b,
    ]);
    while text.len() < 32 {
        text.push(0x90);
    }
    let write_off = text.len() as u64;
    text.extend_from_slice(&[
        0x48, 0x89, 0xf2, 0x48, 0x89, 0xfe, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3,
    ]);
    while text.len() < 64 {
        text.push(0x90);
    }
    let stderr_off = text.len() as u64;
    text.extend_from_slice(&[
        0x48, 0x89, 0xf2, 0x48, 0x89, 0xfe, 0xbf, 0x02, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3,
    ]);
    while text.len() < 96 {
        text.push(0x90);
    }
    let mmap_off = text.len() as u64;
    text.extend_from_slice(&[
        0x48, 0x89, 0xfe, 0x31, 0xff, 0xba, 0x03, 0x00, 0x00, 0x00, 0x41, 0xba, 0x22, 0x00, 0x00, 0x00, 0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff,
        0xff, 0x45, 0x31, 0xc9, 0xb8, 0x09, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3,
    ]);
    let mmap_size = (text.len() as u64) - mmap_off;
    while text.len() < 144 {
        text.push(0x90);
    }
    let munmap_off = text.len() as u64;
    text.extend_from_slice(&[0xb8, 0x0b, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]);
    let munmap_size = (text.len() as u64) - munmap_off;
    while text.len() < 160 {
        text.push(0x90);
    }
    let panic_off = text.len() as u64;
    text.extend_from_slice(&[0xbf, 0x65, 0x00, 0x00, 0x00, 0xb8, 0xe7, 0x00, 0x00, 0x00, 0x0f, 0x05, 0x0f, 0x0b]);
    let panic_size = (text.len() as u64) - panic_off;

    let shstrtab: Vec<u8> = b"\0.text\0.rela.text\0.symtab\0.strtab\0.shstrtab\0".to_vec();
    let sh_text_name = 1u32;
    let sh_rela_name = 7u32;
    let sh_symtab_name = 18u32;
    let sh_strtab_name = 26u32;
    let sh_shstrtab_name = 34u32;

    let mut strtab = vec![0u8];
    let mut add_str = |s: &str| -> u32 {
        let off = strtab.len() as u32;
        strtab.extend_from_slice(s.as_bytes());
        strtab.push(0);
        off
    };

    let sym_main_name = add_str("main");
    let sym_start_name = add_str("_start");
    let sym_write_name = add_str("__nanorust_write_stdout");
    let sym_stderr_name = add_str("__nanorust_write_stderr");
    let sym_mmap_name = add_str("__nanorust_mmap");
    let sym_munmap_name = add_str("__nanorust_munmap");
    let panic_names = [
        "__nanorust_panic_abort",
        "panic_bounds_check",
        "panic_const_add_overflow",
        "panic_const_sub_overflow",
        "panic_const_mul_overflow",
        "panic_const_div_overflow",
        "panic_const_rem_overflow",
        "panic_const_div_by_zero",
        "panic_const_rem_by_zero",
        "panic_const_shl_overflow",
        "panic_const_shr_overflow",
        "panic_const_neg_overflow",
        "panic_misaligned_pointer_dereference",
    ];
    let mut panic_name_offs = Vec::with_capacity(panic_names.len());
    for name in panic_names {
        panic_name_offs.push(add_str(name));
    }

    let mut symtab = Vec::<u8>::new();
    let push_sym = |buf: &mut Vec<u8>, name: u32, info: u8, shndx: u16, value: u64, size: u64| {
        buf.extend_from_slice(&name.to_le_bytes());
        buf.push(info);
        buf.push(0);
        buf.extend_from_slice(&shndx.to_le_bytes());
        buf.extend_from_slice(&value.to_le_bytes());
        buf.extend_from_slice(&size.to_le_bytes());
    };
    push_sym(&mut symtab, 0, 0, 0, 0, 0);
    let main_sym_idx = 1u64;
    push_sym(&mut symtab, sym_main_name, 0x10, 0, 0, 0);
    push_sym(&mut symtab, sym_start_name, 0x12, 1, 0, 20);
    push_sym(&mut symtab, sym_write_name, 0x12, 1, write_off, 19);
    push_sym(&mut symtab, sym_stderr_name, 0x12, 1, stderr_off, 19);
    push_sym(&mut symtab, sym_mmap_name, 0x12, 1, mmap_off, mmap_size);
    push_sym(&mut symtab, sym_munmap_name, 0x12, 1, munmap_off, munmap_size);
    for off in panic_name_offs {
        push_sym(&mut symtab, off, 0x12, 1, panic_off, panic_size);
    }

    let mut rela = Vec::<u8>::with_capacity(24);
    rela.extend_from_slice(&5u64.to_le_bytes());
    let r_info = (main_sym_idx << 32) | 4u64;
    rela.extend_from_slice(&r_info.to_le_bytes());
    rela.extend_from_slice(&(-4i64).to_le_bytes());

    let mut out = Vec::with_capacity(1024);
    out.resize(64, 0);
    let align8 = |buf: &mut Vec<u8>| {
        while !buf.len().is_multiple_of(8) {
            buf.push(0);
        }
    };
    let text_off = out.len() as u64;
    out.extend_from_slice(&text);
    align8(&mut out);
    let rela_off = out.len() as u64;
    out.extend_from_slice(&rela);
    align8(&mut out);
    let symtab_off = out.len() as u64;
    out.extend_from_slice(&symtab);
    align8(&mut out);
    let strtab_off = out.len() as u64;
    out.extend_from_slice(&strtab);
    align8(&mut out);
    let shstrtab_off = out.len() as u64;
    out.extend_from_slice(&shstrtab);
    align8(&mut out);
    let shoff = out.len() as u64;

    let push_shdr =
        |buf: &mut Vec<u8>, name: u32, sh_type: u32, flags: u64, off: u64, size: u64, link: u32, info: u32, align: u64, entsize: u64| {
            buf.extend_from_slice(&name.to_le_bytes());
            buf.extend_from_slice(&sh_type.to_le_bytes());
            buf.extend_from_slice(&flags.to_le_bytes());
            buf.extend_from_slice(&0u64.to_le_bytes());
            buf.extend_from_slice(&off.to_le_bytes());
            buf.extend_from_slice(&size.to_le_bytes());
            buf.extend_from_slice(&link.to_le_bytes());
            buf.extend_from_slice(&info.to_le_bytes());
            buf.extend_from_slice(&align.to_le_bytes());
            buf.extend_from_slice(&entsize.to_le_bytes());
        };
    push_shdr(&mut out, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    push_shdr(&mut out, sh_text_name, 1, 6, text_off, text.len() as u64, 0, 0, 16, 0);
    push_shdr(&mut out, sh_rela_name, 4, 0x40, rela_off, rela.len() as u64, 3, 1, 8, 24);
    push_shdr(&mut out, sh_symtab_name, 2, 0, symtab_off, symtab.len() as u64, 4, 1, 8, 24);
    push_shdr(&mut out, sh_strtab_name, 3, 0, strtab_off, strtab.len() as u64, 0, 0, 1, 0);
    push_shdr(&mut out, sh_shstrtab_name, 3, 0, shstrtab_off, shstrtab.len() as u64, 0, 0, 1, 0);

    out[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    out[4] = 2;
    out[5] = 1;
    out[6] = 1;
    out[16..18].copy_from_slice(&1u16.to_le_bytes());
    out[18..20].copy_from_slice(&62u16.to_le_bytes());
    out[20..24].copy_from_slice(&1u32.to_le_bytes());
    out[40..48].copy_from_slice(&shoff.to_le_bytes());
    out[52..54].copy_from_slice(&64u16.to_le_bytes());
    out[58..60].copy_from_slice(&64u16.to_le_bytes());
    out[60..62].copy_from_slice(&6u16.to_le_bytes());
    out[62..64].copy_from_slice(&5u16.to_le_bytes());
    out
}

struct DiscoveredTest {
    full_name: String,
    call_path: String,
    ignored: bool,
}

fn scan_tests_in_source(src: &str, prefix: &str, out: &mut Vec<DiscoveredTest>) {
    let mut mod_stack: Vec<(String, i32)> = Vec::new();
    let mut brace_depth = 0i32;
    let mut pending_test = false;
    let mut pending_ignore = false;
    let test_attr = concat!("#", "[test]");
    let ignore_attr = concat!("#", "[ignore");
    for raw_line in src.lines() {
        let line = raw_line.trim();
        if line.starts_with(test_attr) || line.contains(test_attr) {
            pending_test = true;
        }
        if line.starts_with(ignore_attr) || line.contains(ignore_attr) {
            pending_ignore = true;
        }
        if let Some(after_mod) = line.strip_prefix("mod ").or_else(|| line.strip_prefix("pub mod ")) {
            let name: String = after_mod.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
            if !name.is_empty() && line.contains('{') {
                mod_stack.push((name, brace_depth + 1));
            }
        }
        if pending_test {
            let fn_part = line
                .strip_prefix("fn ")
                .or_else(|| line.strip_prefix("pub fn "))
                .or_else(|| line.strip_prefix("pub(crate) fn "));
            if let Some(rest) = fn_part {
                let name: String = rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
                if !name.is_empty() {
                    let mut parts: Vec<&str> = Vec::new();
                    if !prefix.is_empty() {
                        parts.push(prefix);
                    }
                    for (m, _) in &mod_stack {
                        parts.push(m.as_str());
                    }
                    parts.push(name.as_str());
                    let full_name = parts.join("::");
                    let call_path = if mod_stack.is_empty() {
                        name
                    } else {
                        let mods: Vec<&str> = mod_stack.iter().map(|(m, _)| m.as_str()).collect();
                        format!("{}::{name}", mods.join("::"))
                    };
                    out.push(DiscoveredTest {
                        full_name,
                        call_path,
                        ignored: pending_ignore,
                    });
                    pending_test = false;
                    pending_ignore = false;
                }
            }
        }
        for ch in line.chars() {
            if ch == '{' {
                brace_depth += 1;
            } else if ch == '}' {
                brace_depth -= 1;
                while let Some(&(_, d)) = mod_stack.last() {
                    if brace_depth < d {
                        mod_stack.pop();
                    } else {
                        break;
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_native_tests(
    opts: &NativeOpts,
    selected_roots: &[usize],
    packages: &[ResolvedPackage],
    lib_node_for_pkg: &HashMap<usize, usize>,
    nodes: &[DagNode],
    transitive_deps: &[Vec<usize>],
    compiled: &[Option<CompiledUnit>],
    sysroot: &SysrootPaths,
    config: &Config,
    profile_dir: &Path,
    cache_dir: &Path,
    cwd: &Path,
    started: Instant,
) -> Result<i32, String> {
    let mut total_suites = 0usize;
    let mut total_tests = 0usize;
    for &pkg_idx in selected_roots {
        let pkg = &packages[pkg_idx];
        let mut test_sources: Vec<(String, PathBuf, Option<usize>)> = Vec::new();
        if let Some((_, lib_path)) = &pkg.lib_target {
            test_sources.push((format!("{}_unit", pkg.name.replace('-', "_")), lib_path.clone(), None));
        } else if let Some(first_bin) = pkg.bin_targets.first() {
            test_sources.push((format!("{}_bin_unit", pkg.name.replace('-', "_")), first_bin.path.clone(), None));
        }
        let tests_dir = pkg.dir.join("tests");
        if tests_dir.is_dir()
            && let Ok(entries) = fs::read_dir(&tests_dir)
        {
            let mut files: Vec<PathBuf> = entries
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("rs"))
                .collect();
            files.sort();
            let own_lib = lib_node_for_pkg.get(&pkg_idx).copied();
            for f in files {
                let stem = f.file_stem().and_then(|s| s.to_str()).unwrap_or("test").replace('-', "_");
                test_sources.push((format!("{}_{stem}", pkg.name.replace('-', "_")), f, own_lib));
            }
        }

        for (suite_name, root_file, extra_lib_dep) in test_sources {
            let src_text = fs::read_to_string(&root_file).map_err(|e| format!("read {}: {e}", root_file.display()))?;
            let mut tests = Vec::new();
            scan_tests_in_source(&src_text, "", &mut tests);
            if tests.is_empty() {
                continue;
            }
            let mut selected: Vec<&DiscoveredTest> = Vec::new();
            let mut ignored_count = 0usize;
            for t in &tests {
                if !opts.test_filters.is_empty() && !opts.test_filters.iter().any(|f| t.full_name.contains(f.as_str())) {
                    continue;
                }
                if t.ignored && !opts.test_ignored {
                    ignored_count += 1;
                    continue;
                }
                if !t.ignored && opts.test_ignored {
                    continue;
                }
                selected.push(t);
            }
            if opts.test_list {
                for t in &selected {
                    println!("{}: test", t.full_name);
                }
                total_tests += selected.len();
                continue;
            }
            let mut harness = src_text.clone();
            harness.push('\n');
            if sysroot.standalone {
                harness.push_str("unsafe extern \"C\" { fn __nanorust_write_stdout(ptr: *const u8, len: usize) -> isize; }\n");
                harness.push_str("fn main() -> i32 {\n");
                for (ti, t) in selected.iter().enumerate() {
                    harness.push_str(&format!("    {}();\n", t.call_path));
                    let msg = format!("test {} ... ok\n", t.full_name);
                    harness.push_str(&format!(
                        "    let m{ti} = b{msg:?};\n    unsafe {{ __nanorust_write_stdout(&m{ti}[0] as *const u8, {}); }}\n",
                        msg.len()
                    ));
                }
                let summary = format!("test result: ok. {} passed; 0 failed; {ignored_count} ignored\n", selected.len());
                harness.push_str(&format!(
                    "    let ms = b{summary:?};\n    unsafe {{ __nanorust_write_stdout(&ms[0] as *const u8, {}); }}\n",
                    summary.len()
                ));
                harness.push_str("    0\n}\n");
            } else {
                harness.push_str("fn main() {\n");
                harness.push_str(&format!("    println!(\"running {} tests\");\n", selected.len()));
                for t in &selected {
                    harness.push_str(&format!("    {}();\n", t.call_path));
                    harness.push_str(&format!("    println!(\"test {} ... ok\");\n", t.full_name));
                }
                harness.push_str(&format!(
                    "    println!(\"test result: ok. {} passed; 0 failed; {ignored_count} ignored\");\n",
                    selected.len()
                ));
                harness.push_str("}\n");
            }
            let mut dep_ids: Vec<usize> = Vec::new();
            if let Some(&own_lib) = lib_node_for_pkg.get(&pkg_idx) {
                dep_ids.extend_from_slice(&transitive_deps[own_lib]);
                if extra_lib_dep.is_some() {
                    dep_ids.push(own_lib);
                }
            }
            dep_ids.sort_unstable();
            dep_ids.dedup();
            let mut cfg = default_host_cfg();
            cfg.push(("test".to_string(), None));
            cfg.sort();
            cfg.dedup();
            let env_vars: BTreeMap<String, String> = BTreeMap::new();
            let disk_read = |p: &str| fs::read(p).ok();
            let menv = MacroEnv {
                env: Some(&env_vars),
                read_file: Some(&disk_read),
            };
            let harness_path = cache_dir.join(format!("test_{suite_name}.rs"));
            write_atomic(&harness_path, harness.as_bytes(), 0o644)?;
            let hs = harness_path.to_string_lossy().into_owned();
            let root_sf = expand_file_with_library(&hs, &harness, pkg.edition, true, Some(&cfg), &menv, None);
            let mut load = |_: &str, _: &str, _: &str| -> Option<SourceFile> { None };
            let sys_nrx = sysroot.nrx_records()?;
            let mut deps: Vec<&'static [u8]> = Vec::with_capacity(sys_nrx.len() + dep_ids.len());
            deps.extend_from_slice(sys_nrx);
            let mut dep_rlibs: Vec<PathBuf> = Vec::new();
            for &did in &dep_ids {
                if let Some(du) = compiled[did].as_ref() {
                    deps.push(du.nrx);
                    dep_rlibs.push(du.rlib_path.clone());
                }
            }
            let cold_cfg = ColdConfig {
                crate_name: suite_name.clone(),
                cfg: Some(cfg),
                overflow_checks: !opts.release,
                panic_symbols: build_panic_symbols(sysroot),
                workspace_deps: Vec::new(),
            };
            let (mut built, _) = build_crate_with_deps_timed(root_sf, &mut load, deps, cold_cfg)
                .map_err(|e| format!("test suite '{suite_name}' front error: {e:?}"))?;
            if built.signature_errors > 0 || !built.refused.is_empty() || built.unresolved_extern_calls > 0 {
                return Err(format!("test suite '{suite_name}': {}", format_refusal_summary(&built)));
            }
            wrap_void_main_for_bin(&mut built.module);
            let obj = nanorust_front::patch::compile_object_with_opt(&built.module, opts.release)
                .map_err(|e| format!("test suite '{suite_name}' codegen: {e}"))?;
            let mut oh = Hasher::new();
            oh.field("obj", &obj);
            let obj_hex = oh.finish().hex();
            let obj_path = cache_dir.join(format!("test_{suite_name}_{}.o", &obj_hex[..16]));
            write_atomic(&obj_path, &obj, 0o644)?;
            let status = if opts.jit
                && sysroot.standalone
                && let Some(jit_bin) = find_sibling_tool("nanorust-jit")
            {
                let crt_path = ensure_standalone_crt_file(cache_dir)?;
                let rt_path = ensure_standalone_rt_file(cache_dir)?;
                let mut cmd = Command::new(&jit_bin);
                cmd.arg("run-elf").arg(&crt_path).arg(&rt_path);
                for &did in &dep_ids {
                    if let Some(du) = compiled[did].as_ref() {
                        cmd.arg(&du.obj_path);
                    }
                }
                cmd.arg(&obj_path)
                    .args(["--fn", "main"])
                    .current_dir(cwd)
                    .status()
                    .map_err(|e| format!("execute nanorust-jit {}: {e}", jit_bin.display()))?
            } else {
                let test_bin = profile_dir.join(format!("test_{suite_name}"));
                link_native_executable(&obj_path, &dep_rlibs, &[], &[], sysroot, config, &test_bin, cache_dir)?;
                Command::new(&test_bin)
                    .current_dir(cwd)
                    .status()
                    .map_err(|e| format!("execute test binary {}: {e}", test_bin.display()))?
            };
            total_suites += 1;
            total_tests += selected.len();
            if !status.success() {
                return Ok(status.code().unwrap_or(1));
            }
        }
    }
    let _ = nodes;
    if !opts.quiet {
        let wall_ms = started.elapsed().as_secs_f64() * 1000.0;
        eprintln!("nanorust-native test: {total_suites} suites, {total_tests} tests; wall {wall_ms:.1}ms");
    }
    Ok(0)
}

fn find_sibling_tool(name: &str) -> Option<PathBuf> {
    if let Ok(exe) = env::current_exe() {
        if let Some(dir) = exe.parent() {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
        if let Ok(real) = fs::canonicalize(&exe)
            && let Some(dir) = real.parent()
        {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    None
}

pub fn run_bootstrap(args: &[String]) -> i32 {
    let started = Instant::now();
    let mut verify = false;
    let mut jobs = max_threads();
    let mut out_dir: Option<PathBuf> = None;
    let mut manifest_path: Option<PathBuf> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--verify" => verify = true,
            "-j" | "--jobs" => {
                i += 1;
                if let Some(val) = args.get(i)
                    && let Ok(n) = val.parse::<usize>()
                {
                    jobs = n.max(1);
                } else {
                    eprintln!("nanorust bootstrap: invalid --jobs value");
                    return 2;
                }
            }
            "--out-dir" => {
                i += 1;
                if let Some(val) = args.get(i) {
                    out_dir = Some(PathBuf::from(val));
                } else {
                    eprintln!("nanorust bootstrap: --out-dir requires a value");
                    return 2;
                }
            }
            "--manifest-path" => {
                i += 1;
                if let Some(val) = args.get(i) {
                    manifest_path = Some(PathBuf::from(val));
                } else {
                    eprintln!("nanorust bootstrap: --manifest-path requires a value");
                    return 2;
                }
            }
            other => {
                eprintln!("nanorust bootstrap: unsupported flag '{other}'");
                return 2;
            }
        }
        i += 1;
    }
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let manifest = match locate_manifest(manifest_path.as_deref(), &cwd) {
        Ok(p) => p,
        Err(err) => {
            eprintln!("nanorust bootstrap: {err}");
            return 1;
        }
    };
    let ws_root = manifest.parent().unwrap_or(&cwd).to_path_buf();
    let Some(front_bin) = find_sibling_tool("nanorust-front") else {
        eprintln!("nanorust bootstrap: cannot locate sibling nanorust-front binary");
        return 1;
    };
    let config = Config::from_env();
    let base_out = out_dir.unwrap_or_else(|| ws_root.join("target").join("nanorust-bootstrap"));
    let stage1_dir = base_out.join("stage1");
    let stage2_dir = base_out.join("stage2");
    let _ = fs::remove_dir_all(&stage1_dir);
    let _ = fs::create_dir_all(&stage1_dir);

    let sysroot_nrx = find_sysroot_nrx_dir(None, &config);
    let run_stage = |out: &Path, j: usize| -> Result<String, String> {
        let mut cmd = Command::new(&front_bin);
        cmd.arg("compile-graph")
            .arg(&ws_root)
            .arg("--emit-dir")
            .arg(out)
            .arg("--jobs")
            .arg(j.to_string());
        if let Some(ref sdir) = sysroot_nrx {
            cmd.arg("--deps").arg(sdir);
        }
        let output = cmd.output().map_err(|e| format!("spawn nanorust-front: {e}"))?;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        if !output.status.success() {
            return Err(format!("compile-graph failed: {}", text.trim()));
        }
        Ok(text)
    };

    let t1 = Instant::now();
    let s1_log = match run_stage(&stage1_dir, jobs) {
        Ok(log) => log,
        Err(err) => {
            eprintln!("nanorust bootstrap: stage1 failed: {err}");
            return 1;
        }
    };
    let s1_ms = t1.elapsed().as_secs_f64() * 1000.0;
    let s1_line = s1_log.lines().last().unwrap_or("").trim();

    if verify {
        let _ = fs::remove_dir_all(&stage2_dir);
        let _ = fs::create_dir_all(&stage2_dir);
        let t2 = Instant::now();
        if let Err(err) = run_stage(&stage2_dir, 1) {
            eprintln!("nanorust bootstrap: stage2 verify failed: {err}");
            return 1;
        }
        let s2_ms = t2.elapsed().as_secs_f64() * 1000.0;
        let collect_hashes = |dir: &Path| -> Result<BTreeMap<String, String>, String> {
            let mut map = BTreeMap::new();
            let entries = fs::read_dir(dir).map_err(|e| format!("read {}: {e}", dir.display()))?;
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_file()
                    && let Some(name) = path.file_name().and_then(|n| n.to_str())
                {
                    let bytes = fs::read(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
                    map.insert(name.to_string(), hash_bytes(&bytes));
                }
            }
            Ok(map)
        };
        let (h1, h2) = match (collect_hashes(&stage1_dir), collect_hashes(&stage2_dir)) {
            (Ok(a), Ok(b)) => (a, b),
            (Err(e), _) | (_, Err(e)) => {
                eprintln!("nanorust bootstrap: {e}");
                return 1;
            }
        };
        let mut mismatches = Vec::new();
        for (k, v) in &h1 {
            if h2.get(k) != Some(v) {
                mismatches.push(k.clone());
            }
        }
        for k in h2.keys() {
            if !h1.contains_key(k) {
                mismatches.push(k.clone());
            }
        }
        if !mismatches.is_empty() {
            eprintln!(
                "nanorust bootstrap: fixed-point mismatch in {} files: {:?}",
                mismatches.len(),
                mismatches
            );
            return 1;
        }
        let total_ms = started.elapsed().as_secs_f64() * 1000.0;
        println!(
            "BOOTSTRAP_FIXED_POINT_OK files={} stage1_j{jobs}={s1_ms:.1}ms stage2_j1={s2_ms:.1}ms total={total_ms:.1}ms | {s1_line}",
            h1.len()
        );
    } else {
        println!("BOOTSTRAP_STAGE1_OK stage1_j{jobs}={s1_ms:.1}ms | {s1_line}");
    }
    0
}
