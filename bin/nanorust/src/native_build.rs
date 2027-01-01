use crate::config::Config;
use crate::store::Store;
use nanorust::sha256::Sha256 as Hasher;
use nanorust_export::{Builder as NrxBuilder, S as NrxS, schema as nrx_schema};
use nanorust_front::collect::SourceFile;
use nanorust_front::lower::{cold_fn_symbol, fn_abi};
use nanorust_front::macros::MacroEnv;
use nanorust_front::program::{
    ColdConfig, ColdProgram, LazyConfig, SharedBaseDeps, SharedDepRecord, WorkspaceDep, build_crate_with_deps_timed_aliases,
    build_crate_with_deps_timed_aliases_lazy, build_crate_with_deps_timed_cached_lazy, build_crate_with_shared_deps_timed_lazy,
    expand_file_with_library, max_threads, parse_file,
};
use nanorust_front::ty::{K as FrontK, Ty as FrontTy};
use nanorust_front::world::{
    DefKind as FrontDefKind, Encoding as FrontEncoding, NONE as FRONT_NONE, Pass as FrontPass, Prim as FrontPrim, Repr as FrontRepr,
    Scalar as FrontScalar, World as FrontWorld,
};
use nanorust_ir::{FastMap, FastSet, FuncId, Linkage as IrLinkage, ParamKind as IrParamKind, Signature as IrSignature, Type as IrType};
use nanorust_syntax::Edition;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::env;
use std::fs;
use std::io::{Read, Write};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::{Instant, UNIX_EPOCH};

const MAX_FEATURE_ROUNDS: usize = 128;
const MAX_GRAPH_NODES: usize = 4096;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NativeAction {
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
pub(crate) struct NativeOpts {
    pub(crate) action: NativeAction,
    pub(crate) manifest_path: Option<PathBuf>,
    pub(crate) target_dir: Option<PathBuf>,
    pub(crate) sysroot: Option<PathBuf>,
    pub(crate) sysroot_nrx: Option<PathBuf>,
    pub(crate) packages: Vec<String>,
    pub(crate) bins: Vec<String>,
    pub(crate) lib_only: bool,
    pub(crate) release: bool,
    pub(crate) no_default_features: bool,
    pub(crate) all_features: bool,
    pub(crate) features: Vec<String>,
    pub(crate) jobs: usize,
    pub(crate) verbose: bool,
    pub(crate) quiet: bool,
    pub(crate) standalone: bool,
    pub(crate) jit: bool,
    pub(crate) test_list: bool,
    pub(crate) test_ignored: bool,
    pub(crate) test_filters: Vec<String>,
    pub(crate) run_args: Vec<String>,
}

#[derive(Clone, Debug, Default)]
struct DepSpec {
    dep_key: String,
    package: Option<String>,
    path: Option<String>,
    resolved_path: Option<PathBuf>,
    version: Option<String>,
    git: Option<String>,
    rev: Option<String>,
    branch: Option<String>,
    tag: Option<String>,
    workspace: bool,
    optional: bool,
    default_features: Option<bool>,
    features: Vec<String>,
}

impl DepSpec {
    fn effective_default_features(&self) -> bool {
        self.default_features.unwrap_or(true)
    }
}

#[derive(Clone, Debug)]
struct BinTarget {
    name: String,
    path: PathBuf,
}

#[derive(Clone, Debug)]
struct PackageManifest {
    name: String,
    version: String,
    edition: Option<Edition>,
    edition_workspace: bool,
    version_workspace: bool,
    build_script: Option<String>,
    build_disabled: bool,
    links: Option<String>,
    lib_name: Option<String>,
    lib_path: Option<String>,
    lib_proc_macro: bool,
    has_lib_table: bool,
    autolib: bool,
    autobins: bool,
    bins: Vec<(String, String)>,
    deps: Vec<DepSpec>,
    build_deps: Vec<DepSpec>,
    features: BTreeMap<String, Vec<String>>,
}

impl Default for PackageManifest {
    fn default() -> Self {
        Self {
            name: String::new(),
            version: String::new(),
            edition: None,
            edition_workspace: false,
            version_workspace: false,
            build_script: None,
            build_disabled: false,
            links: None,
            lib_name: None,
            lib_path: None,
            lib_proc_macro: false,
            has_lib_table: false,
            autolib: true,
            autobins: true,
            bins: Vec::new(),
            deps: Vec::new(),
            build_deps: Vec::new(),
            features: BTreeMap::new(),
        }
    }
}

impl PackageManifest {
    fn needs_workspace(&self) -> bool {
        self.edition_workspace
            || self.version_workspace
            || self.deps.iter().any(|d| d.workspace)
            || self.build_deps.iter().any(|d| d.workspace)
    }
}

#[derive(Clone, Debug, Default)]
struct WorkspaceManifest {
    members: Vec<String>,
    default_members: Vec<String>,
    exclude: Vec<String>,
    edition: Option<Edition>,
    version: Option<String>,
    deps: BTreeMap<String, DepSpec>,
    patches: BTreeMap<String, BTreeMap<String, DepSpec>>,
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
    is_proc_macro: bool,
    bin_targets: Vec<BinTarget>,
    build_script: Option<PathBuf>,
    links: Option<String>,
    deps: Vec<DepSpec>,
    build_deps: Vec<DepSpec>,
    features_table: BTreeMap<String, Vec<String>>,
    explicit_dep_features: BTreeSet<String>,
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
    dep_aliases: BTreeMap<String, String>,
    active_features: BTreeSet<String>,
    extra_cfgs: Vec<(String, Option<String>)>,
    extra_env: BTreeMap<String, String>,
    link_libs: Vec<String>,
    link_search: Vec<PathBuf>,
}

struct ResolvedGraph {
    ws_root: PathBuf,
    packages: Vec<ResolvedPackage>,
    selected_roots: Vec<usize>,
    visited_list: Vec<usize>,
    pkg_features: Vec<BTreeSet<String>>,
    resolved_edges: Vec<Vec<(String, usize)>>,
    resolved_build_edges: Vec<Vec<(String, usize)>>,
}

#[derive(Clone, Debug, Default)]
struct BuildScriptResult {
    cfgs: Vec<(String, Option<String>)>,
    envs: BTreeMap<String, String>,
    metadata: BTreeMap<String, String>,
    link_libs: Vec<String>,
    link_search: Vec<PathBuf>,
    rerun_if_changed: Vec<PathBuf>,
    rerun_if_env_changed: Vec<String>,
    ran: bool,
}

struct CompiledUnit {
    macro_exports: Arc<str>,
    nrx: &'static [u8],
    dep_rec: Option<Arc<SharedDepRecord>>,
    nrx_hash: String,
    nrx_path: PathBuf,
    obj_path: PathBuf,
    rlib_path: PathBuf,
    cached: bool,
    bodies: usize,
    lowered: usize,
    elapsed_ms: u128,
    parse_ms: u64,
    front_ms: u64,
    codegen_ms: u64,
    bytes_out: u64,
}

struct NodeError {
    crate_name: String,
    message: String,
}

struct SysrootSymMap {
    exact: HashSet<String>,
    by_canon: HashMap<String, String>,
}

struct SysrootPaths {
    crt: Option<LinuxCrt>,
    standalone: bool,
    lib_dir: PathBuf,
    rlibs: Vec<PathBuf>,
    nrx_dir: Option<PathBuf>,
    nrx_cache: OnceLock<Result<Vec<&'static [u8]>, String>>,
    shared_base: OnceLock<Result<SharedBaseDeps, String>>,
    alloc_prefix: Option<String>,
    catch_unwind_cleanup: Option<String>,
    pointer_fmt_inner: Option<String>,
    needs_remap: bool,
    home: PathBuf,
    sym_map: OnceLock<SysrootSymMap>,
}

impl SysrootPaths {
    fn hash_pointer_formatter(&self, key: &mut Hasher) {
        if let Some(symbol) = &self.pointer_fmt_inner {
            key.field("pointer_fmt_inner", symbol.as_bytes());
        }
    }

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

    fn base_deps(&self, jobs: usize) -> Result<&SharedBaseDeps, String> {
        let cached = self.shared_base.get_or_init(|| {
            let recs = self.nrx_records()?;
            SharedBaseDeps::from_blobs(recs, false, jobs)
        });
        match cached {
            Ok(base) => Ok(base),
            Err(err) => Err(err.clone()),
        }
    }

    fn remap_module_imports(&self, module: &mut nanorust_ir::Module) {
        if self.standalone || !self.needs_remap {
            return;
        }
        let map = self.sym_map.get_or_init(|| load_or_build_sysroot_sym_map(&self.rlibs, &self.home));
        for func in &mut module.funcs {
            if func.body.is_none() && func.name.starts_with("_R") && !map.exact.contains(&func.name) {
                let c = canonicalize_v0_sym(&func.name);
                if let Some(mapped) = map.by_canon.get(&c) {
                    func.name = mapped.clone();
                }
            }
        }
        for data in &mut module.datas {
            if data.init.is_none() && data.name.starts_with("_R") && !map.exact.contains(&data.name) {
                let c = canonicalize_v0_sym(&data.name);
                if let Some(mapped) = map.by_canon.get(&c) {
                    data.name = mapped.clone();
                }
            }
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
            eprintln!("nanorust: unsupported subcommand '{other}' (supported: build, check, run, test)");
            return 2;
        }
    };
    let opts = match parse_opts(action, args, force_standalone, force_jit) {
        Ok(o) => o,
        Err(err) => {
            eprintln!("nanorust: {err}");
            return 2;
        }
    };
    match execute(&opts, cwd, started) {
        Ok(code) => code,
        Err(err) => {
            eprintln!("nanorust: {err}");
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
        standalone: force_standalone || crate::config::env_flag("NANORUST_STANDALONE"),
        jit: force_jit || crate::config::env_flag("NANORUST_TEST_JIT"),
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
            "--native" | "--cold-front" | "--lazy" | "--no-store" | "--no-rustc" | "--trace-rustc" | "--all-targets" => {}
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
                return Err(format!("unsupported flag '{arg}'"));
            }
            _ if action == NativeAction::Test => {
                opts.test_filters.push(arg.to_string());
            }
            _ => {
                return Err(format!("unexpected argument '{arg}'"));
            }
        }
        i += 1;
    }
    Ok(opts)
}

fn auto_tier_enabled() -> bool {
    env::var("NANORUST_TIER").as_deref() == Ok("auto")
}

fn host_target_features() -> u64 {
    static FEATS: OnceLock<u64> = OnceLock::new();
    *FEATS.get_or_init(|| {
        #[cfg(target_arch = "x86_64")]
        {
            use nanorust_ir::features;
            let mut mask = 0u64;
            if std::arch::is_x86_feature_detected!("sse3") {
                mask |= features::SSE3;
            }
            if std::arch::is_x86_feature_detected!("ssse3") {
                mask |= features::SSSE3;
            }
            if std::arch::is_x86_feature_detected!("sse4.1") {
                mask |= features::SSE41;
            }
            if std::arch::is_x86_feature_detected!("sse4.2") {
                mask |= features::SSE42;
            }
            if std::arch::is_x86_feature_detected!("popcnt") {
                mask |= features::POPCNT;
            }
            if std::arch::is_x86_feature_detected!("avx") {
                mask |= features::AVX;
            }
            if std::arch::is_x86_feature_detected!("avx2") {
                mask |= features::AVX2;
            }
            if std::arch::is_x86_feature_detected!("bmi1") {
                mask |= features::BMI1;
            }
            if std::arch::is_x86_feature_detected!("bmi2") {
                mask |= features::BMI2;
            }
            if std::arch::is_x86_feature_detected!("lzcnt") {
                mask |= features::LZCNT;
            }
            if std::arch::is_x86_feature_detected!("sha") {
                mask |= features::SHA;
            }
            if std::arch::is_x86_feature_detected!("aes") {
                mask |= features::AES;
            }
            if std::arch::is_x86_feature_detected!("pclmulqdq") {
                mask |= features::PCLMULQDQ;
            }
            if std::arch::is_x86_feature_detected!("fma") {
                mask |= features::FMA;
            }
            if std::arch::is_x86_feature_detected!("cmpxchg16b") {
                mask |= features::CX16;
            }
            mask
        }
        #[cfg(target_arch = "aarch64")]
        {
            nanorust_ir::features::NEON
        }
        #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
        {
            0
        }
    })
}

fn apply_host_target_features(module: &mut nanorust_ir::Module) {
    let feats = host_target_features();
    if feats == 0 {
        return;
    }
    for func in &mut module.funcs {
        func.target_features |= feats;
    }
}

fn guard_fast_tier_brif_pending(module: &mut nanorust_ir::Module) {
    if !auto_tier_enabled() {
        return;
    }
    for func in &mut module.funcs {
        let Some(body) = func.body.as_mut() else {
            continue;
        };
        let n_blocks = body.blocks.len();
        for bi in 0..n_blocks {
            let len = body.blocks.raw[bi].insts.len();
            if len < 2 {
                continue;
            }
            let brif_inst = body.blocks.raw[bi].insts[len - 1];
            let prev_inst = body.blocks.raw[bi].insts[len - 2];
            let nanorust_ir::InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } = body.insts[brif_inst]
            else {
                continue;
            };
            let prev_res = body.inst_results(prev_inst);
            if prev_res.is_empty() {
                continue;
            }
            let needs_guard = prev_res
                .iter()
                .any(|&r| r != cond || body.block_call_args(then_dest).contains(&r) || body.block_call_args(else_dest).contains(&r));
            if !needs_guard {
                continue;
            }
            let cond_ty = body.value_type(cond);
            if !matches!(
                cond_ty,
                nanorust_ir::Type::I8 | nanorust_ir::Type::I16 | nanorust_ir::Type::I32 | nanorust_ir::Type::I64
            ) {
                continue;
            }
            let copy_inst = nanorust_ir::Inst::new(body.insts.len());
            let copy_val = body.make_value(cond_ty, nanorust_ir::ValueDef::Result(copy_inst, 0));
            let res_list = body.make_list(&[copy_val]);
            body.insts.push(nanorust_ir::InstData::Binary {
                op: nanorust_ir::BinaryOp::Band,
                args: [cond, cond],
            });
            body.results.push(res_list);
            body.insts[brif_inst] = nanorust_ir::InstData::Brif {
                cond: copy_val,
                then_dest,
                else_dest,
            };
            body.blocks.raw[bi].insts.insert(len - 1, copy_inst);
        }
    }
}

pub(crate) fn probe_sysroot_lib_dir() -> Option<PathBuf> {
    find_sysroot_lib_dirs(None, host_triple()).into_iter().next()
}

pub(crate) fn probe_check_source(
    source_name: &str,
    source: &str,
    crate_name: &str,
    edition: Edition,
    extra_cfgs: &[(String, Option<String>)],
) -> Result<(), String> {
    let config = Config::from_env();
    let probe_opts = NativeOpts {
        action: NativeAction::Check,
        manifest_path: None,
        target_dir: None,
        sysroot: None,
        sysroot_nrx: None,
        packages: Vec::new(),
        bins: Vec::new(),
        lib_only: true,
        release: false,
        no_default_features: false,
        all_features: false,
        features: Vec::new(),
        jobs: 1,
        verbose: false,
        quiet: true,
        standalone: false,
        jit: false,
        test_list: false,
        test_ignored: false,
        test_filters: Vec::new(),
        run_args: Vec::new(),
    };
    let sysroot = discover_sysroot(&probe_opts, &config)?;
    let mut cfg = default_host_cfg();
    cfg.extend(extra_cfgs.iter().cloned());
    cfg.sort();
    cfg.dedup();
    let env_vars = BTreeMap::new();
    let disk_read = |p: &str| fs::read(p).ok();
    let menv = MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    if source.contains("macro_rules!") {
        let pairs = cfg.iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect::<Vec<_>>();
        macro_lib.add_local_source("", source, edition, &pairs);
    }
    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let root_sf = expand_file_with_library(source_name, source, edition, true, Some(&cfg), &menv, lib_ref);
    if root_sf.source.contains("compile_error!") {
        return Err("probe triggered compile_error!".to_string());
    }
    let cfg_clone = cfg.clone();
    let env_clone = env_vars.clone();
    let mut load = |parent: &str, name: &str, _: &str| -> Option<SourceFile> {
        let parent_path = Path::new(parent);
        let dir = parent_path.parent()?;
        let stem = parent_path.file_stem()?.to_str()?;
        let candidates = if matches!(stem, "lib" | "main" | "mod" | "probe") {
            [dir.join(format!("{name}.rs")), dir.join(name).join("mod.rs")]
        } else {
            [dir.join(stem).join(format!("{name}.rs")), dir.join(stem).join(name).join("mod.rs")]
        };
        for candidate in candidates {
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
    let cold_cfg = ColdConfig {
        crate_name: crate_name.to_string(),
        cfg: Some(cfg),
        overflow_checks: false,
        panic_symbols: build_panic_symbols(&sysroot),
        workspace_deps: Vec::new(),
    };
    let base_deps = sysroot.base_deps(1)?;
    let (built, _) = build_crate_with_shared_deps_timed_lazy(root_sf, &mut load, base_deps, &[], cold_cfg, None, None, None)
        .map_err(|e| format!("probe front error: {e:?}"))?;
    if built.signature_errors > 0 || !built.refused.is_empty() || built.unresolved_extern_calls > 0 {
        return Err(format_refusal_summary(&built));
    }
    Ok(())
}

fn execute(opts: &NativeOpts, cwd: &Path, started: Instant) -> Result<i32, String> {
    let manifest_file = locate_manifest(opts.manifest_path.as_deref(), cwd)?;
    if let Some(code) = try_fast_warm_path(opts, &manifest_file, cwd, started)? {
        return Ok(code);
    }
    let config_owned = Config::from_env();
    let config = &config_owned;
    let ResolvedGraph {
        ws_root,
        packages,
        selected_roots,
        visited_list,
        pkg_features,
        resolved_edges,
        resolved_build_edges,
    } = resolve_workspace_graph(opts, &manifest_file, cwd, true)?;
    let sysroot = discover_sysroot(opts, config)?;

    let target_dir = opts
        .target_dir
        .clone()
        .or_else(|| env::var_os("CARGO_TARGET_DIR").filter(|v| !v.is_empty()).map(PathBuf::from))
        .unwrap_or_else(|| ws_root.join("target"));
    let store = Store::open(&config.store).ok();
    let profile_name = if opts.release { "release" } else { "debug" };
    let profile_dir = target_dir.join(profile_name);
    let cache_dir = target_dir.join("native").join("debug").join("cache");
    let build_dir = target_dir.join("native").join("debug").join("build");
    let skip_extra_dirs = opts.jit && sysroot.standalone && matches!(opts.action, NativeAction::Test | NativeAction::Run);
    fs::create_dir_all(&cache_dir).map_err(|e| format!("create {}: {e}", cache_dir.display()))?;
    if !skip_extra_dirs {
        fs::create_dir_all(&profile_dir).map_err(|e| format!("create {}: {e}", profile_dir.display()))?;
        fs::create_dir_all(&build_dir).map_err(|e| format!("create {}: {e}", build_dir.display()))?;
    }

    let mut nodes: Vec<DagNode> = Vec::new();
    let mut lib_node_for_pkg: HashMap<usize, usize> = HashMap::new();
    let mut proc_macro_count = 0usize;

    for &pkg_idx in &visited_list {
        let pkg = &packages[pkg_idx];
        if pkg.is_proc_macro {
            proc_macro_count += 1;
            continue;
        }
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
                dep_aliases: BTreeMap::new(),
                active_features: pkg_features[pkg_idx].clone(),
                extra_cfgs: Vec::new(),
                extra_env: BTreeMap::new(),
                link_libs: Vec::new(),
                link_search: Vec::new(),
            });
        }
    }

    let node_crate_names: Vec<String> = nodes.iter().map(|n| n.crate_name.clone()).collect();
    for node in &mut nodes {
        let pkg_idx = node.pkg_idx;
        let mut dep_ids: Vec<usize> = Vec::new();
        for (dep_key, dep_pkg) in &resolved_edges[pkg_idx] {
            if let Some(&dnid) = lib_node_for_pkg.get(dep_pkg) {
                dep_ids.push(dnid);
                let alias = dep_key.replace('-', "_");
                if alias != node_crate_names[dnid] {
                    node.dep_aliases.insert(alias, node_crate_names[dnid].clone());
                }
            }
        }
        dep_ids.sort_unstable();
        dep_ids.dedup();
        node.deps = dep_ids;
    }

    let mut bin_node_ids: Vec<(String, usize)> = Vec::new();
    if !opts.lib_only && opts.action != NativeAction::Test {
        for &pkg_idx in &selected_roots {
            let pkg = &packages[pkg_idx];
            if pkg.is_proc_macro {
                continue;
            }
            for bin in &pkg.bin_targets {
                if !opts.bins.is_empty() && !opts.bins.iter().any(|b| b == &bin.name) {
                    continue;
                }
                let mut dep_ids: Vec<usize> = Vec::new();
                let mut dep_aliases: BTreeMap<String, String> = BTreeMap::new();
                for (dep_key, dep_pkg) in &resolved_edges[pkg_idx] {
                    if let Some(&dnid) = lib_node_for_pkg.get(dep_pkg) {
                        dep_ids.push(dnid);
                        let alias = dep_key.replace('-', "_");
                        if alias != node_crate_names[dnid] {
                            dep_aliases.insert(alias, node_crate_names[dnid].clone());
                        }
                    }
                }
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
                    dep_aliases,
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

    let bs_total = visited_list
        .iter()
        .filter(|&&i| !packages[i].is_proc_macro && packages[i].build_script.is_some())
        .count();
    if opts.verbose {
        eprintln!(
            "nanorust-native: resolved {} packages ({} targets, {bs_total} build-scripts, {proc_macro_count} proc-macros)",
            visited_list.len(),
            nodes.len()
        );
    }

    let topo_levels = topo_sort_levels(&nodes)?;
    let mut topo_rank: Vec<usize> = vec![0; nodes.len()];
    for (rank, nid) in topo_levels.into_iter().flatten().enumerate() {
        topo_rank[nid] = rank;
    }
    let transitive_deps = compute_transitive_deps(&nodes);

    let mut build_scripts_run = 0usize;
    let mut pkg_build_results: HashMap<usize, BuildScriptResult> = HashMap::new();
    let mut compiled: Vec<Option<CompiledUnit>> = (0..nodes.len()).map(|_| None).collect();
    let mut bs_in_progress: HashSet<usize> = HashSet::new();

    for &pkg_idx in &visited_list {
        if packages[pkg_idx].is_proc_macro || packages[pkg_idx].build_script.is_none() {
            continue;
        }
        ensure_pkg_build_script(
            pkg_idx,
            &packages,
            &pkg_features,
            &resolved_edges,
            &resolved_build_edges,
            &lib_node_for_pkg,
            &topo_rank,
            &mut nodes,
            &transitive_deps,
            &mut compiled,
            &mut pkg_build_results,
            &mut bs_in_progress,
            &mut build_scripts_run,
            &sysroot,
            &cache_dir,
            &build_dir,
            config,
            opts.release,
            opts.jobs,
            opts.verbose,
        )?;
    }

    let trace_file = nanorust::trace::trace_file_from_env();
    let has_selected_lib =
        opts.action != NativeAction::Run && opts.bins.is_empty() && selected_roots.iter().any(|&p| lib_node_for_pkg.contains_key(&p));
    if matches!(opts.action, NativeAction::Build | NativeAction::Run | NativeAction::Check)
        && bin_node_ids.len() == 1
        && !has_selected_lib
        && trace_file.is_none()
        && !sysroot.standalone
        && !opts.jit
        && build_scripts_run == 0
        && let Some(rc) = try_whole_workspace_lazy_bin(
            opts,
            &manifest_file,
            &ws_root,
            &target_dir,
            &profile_dir,
            &cache_dir,
            &packages,
            &visited_list,
            &nodes,
            &transitive_deps,
            &pkg_build_results,
            &bin_node_ids[0],
            &sysroot,
            config,
            store.as_ref(),
            cwd,
            started,
        )?
    {
        return Ok(rc);
    }

    let crate_times_path = config.home.join("crate_times.json");
    let mut crate_times = nanorust::trace::CrateTimeHistory::load(&crate_times_path);
    let dag_deps: Vec<Vec<usize>> = nodes.iter().map(|n| n.deps.clone()).collect();
    let self_est_ms: Vec<u64> = nodes
        .iter()
        .map(|n| crate_times.estimate_ms(&n.crate_name, nanorust::trace::estimate_crate_source_bytes(&n.root)))
        .collect();
    let lpt_priorities = nanorust::trace::compute_lpt_priorities(&dag_deps, &self_est_ms);
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    let mut remaining_deps: Vec<usize> = vec![0; nodes.len()];
    let needed_nodes: Option<Vec<bool>> = if opts.action == NativeAction::Test {
        let mut need = vec![false; nodes.len()];
        for &pkg_idx in &selected_roots {
            let pkg = &packages[pkg_idx];
            let has_integ = pkg.dir.join("tests").is_dir()
                && fs::read_dir(pkg.dir.join("tests"))
                    .ok()
                    .into_iter()
                    .flatten()
                    .flatten()
                    .any(|e| e.path().extension().and_then(|x| x.to_str()) == Some("rs"));
            if let Some(&own_lib) = lib_node_for_pkg.get(&pkg_idx) {
                for &d in &transitive_deps[own_lib] {
                    need[d] = true;
                }
                if has_integ {
                    need[own_lib] = true;
                }
            }
        }
        Some(need)
    } else {
        None
    };
    let mut initial_ready: Vec<usize> = Vec::new();
    let mut total_pending = 0usize;
    for (nid, node) in nodes.iter().enumerate() {
        if compiled[nid].is_some() {
            continue;
        }
        if let Some(ref need) = needed_nodes
            && !need[nid]
        {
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
    nanorust::trace::sort_ready_queue_lpt(&mut initial_ready, &lpt_priorities);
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
        let _ = sysroot.base_deps(opts.jobs)?;
        let workers = opts.jobs.min(total_pending).max(1);
        let intra_pool_lock = Mutex::new(());
        let busy_crates = AtomicUsize::new(0);
        let max_jobs = opts.jobs;
        let worker_cap = |_min_heavy: usize| -> usize {
            if max_jobs <= 1 {
                return 1;
            }
            let busy = busy_crates.load(Ordering::Relaxed);
            if busy < max_jobs { (max_jobs - busy + 1).min(max_jobs) } else { 1 }
        };
        std::thread::scope(|scope| {
            for idx in 0..workers {
                let _ = std::thread::Builder::new()
                    .name(format!("native-dag-{idx}"))
                    .stack_size(nanorust_front::pool::WORKER_STACK_BYTES_MAX)
                    .spawn_scoped(scope, || {
                        loop {
                            let (nid, dep_units) = {
                                let mut st = shared.0.lock().unwrap();
                                loop {
                                    if st.first_err.is_some() || st.completed >= total_pending {
                                        return;
                                    }
                                    if let Some(nid) = st.ready.pop() {
                                        busy_crates.fetch_add(1, Ordering::Relaxed);
                                        type DepSnap = (usize, &'static [u8], Option<Arc<SharedDepRecord>>, String, Arc<str>);
                                        let snap: Vec<DepSnap> = transitive_deps[nid]
                                            .iter()
                                            .filter_map(|&d| {
                                                st.compiled[d].as_ref().map(|u| {
                                                    (d, u.nrx, u.dep_rec.clone(), u.nrx_hash.clone(), Arc::clone(&u.macro_exports))
                                                })
                                            })
                                            .collect();
                                        break (nid, snap);
                                    }
                                    st = shared.1.wait(st).unwrap();
                                }
                            };
                            let mut dep_view: Vec<Option<CompiledUnit>> = (0..nodes.len()).map(|_| None).collect();
                            for (d, nrx, dep_rec, nrx_hash, macro_exports) in dep_units {
                                dep_view[d] = Some(CompiledUnit {
                                    macro_exports,
                                    nrx,
                                    dep_rec,
                                    nrx_hash,
                                    nrx_path: PathBuf::new(),
                                    obj_path: PathBuf::new(),
                                    rlib_path: PathBuf::new(),
                                    cached: true,
                                    bodies: 0,
                                    lowered: 0,
                                    elapsed_ms: 0,
                                    parse_ms: 0,
                                    front_ms: 0,
                                    codegen_ms: 0,
                                    bytes_out: 0,
                                });
                            }
                            struct PanicWake<'a> {
                                shared: &'a (Mutex<SchedState>, Condvar),
                                busy: &'a AtomicUsize,
                                crate_name: &'a str,
                                armed: bool,
                            }
                            impl Drop for PanicWake<'_> {
                                fn drop(&mut self) {
                                    if self.armed {
                                        self.busy.fetch_sub(1, Ordering::Relaxed);
                                        if let Ok(mut st) = self.shared.0.lock() {
                                            if st.first_err.is_none() {
                                                st.first_err = Some(NodeError {
                                                    crate_name: self.crate_name.to_string(),
                                                    message: "worker panicked during compilation".to_string(),
                                                });
                                            }
                                            self.shared.1.notify_all();
                                        }
                                    }
                                }
                            }
                            let mut guard = PanicWake {
                                shared: &shared,
                                busy: &busy_crates,
                                crate_name: &nodes[nid].crate_name,
                                armed: true,
                            };
                            let unit_start_ms = trace_file.as_ref().map_or(0, |_| nanorust::trace::unix_now_ms());
                            let outcome = compile_unit(
                                &nodes[nid],
                                &nodes,
                                &transitive_deps[nid],
                                &dep_view,
                                &sysroot,
                                &cache_dir,
                                store.as_ref(),
                                opts.jobs,
                                Some(&worker_cap),
                                Some(&intra_pool_lock),
                            );
                            guard.armed = false;
                            busy_crates.fetch_sub(1, Ordering::Relaxed);
                            if let (Some(tf), Ok(unit)) = (&trace_file, &outcome) {
                                let kind = if nodes[nid].kind == TargetKind::Bin { "bin" } else { "lib" };
                                let _ = nanorust::trace::append_trace_event(
                                    tf,
                                    &nanorust::trace::TraceEvent {
                                        crate_name: nodes[nid].crate_name.clone(),
                                        kind: kind.to_string(),
                                        start_ms: unit_start_ms,
                                        wall_ms: unit.elapsed_ms as u64,
                                        cache_hit: unit.cached,
                                        build_script_ms: 0,
                                        parse_ms: unit.parse_ms,
                                        front_ms: unit.front_ms,
                                        codegen_ms: unit.codegen_ms,
                                        link_ms: 0,
                                        bytes_out: unit.bytes_out,
                                        priority_ms: lpt_priorities[nid].critical_path_ms,
                                        pid: std::process::id(),
                                    },
                                );
                            }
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
                                        nanorust::trace::sort_ready_queue_lpt(&mut st.ready, &lpt_priorities);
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
    }
    let mut cached_count = 0usize;
    let mut compiled_count = 0usize;
    for (nid, slot) in compiled.iter().enumerate() {
        if let Some(unit) = slot {
            if unit.cached {
                cached_count += 1;
            } else {
                compiled_count += 1;
                crate_times.record(&nodes[nid].crate_name, unit.elapsed_ms as u64, 1.0);
            }
        }
    }
    if compiled_count > 0 {
        crate_times.save_atomic(&crate_times_path);
    }

    if opts.action == NativeAction::Test {
        return run_native_tests(
            opts,
            &manifest_file,
            &ws_root,
            &target_dir,
            &selected_roots,
            &packages,
            &pkg_features,
            &pkg_build_results,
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

    if opts.action == NativeAction::Run && opts.jit && sysroot.standalone {
        let (bin_name, nid) = match bin_node_ids.as_slice() {
            [] => return Err("no binary target selected to run".to_string()),
            [only] => only,
            many => {
                let names: Vec<&str> = many.iter().map(|(n, _)| n.as_str()).collect();
                return Err(format!("multiple binary targets ({}); pass --bin <name>", names.join(", ")));
            }
        };
        let unit = compiled[*nid].as_ref().ok_or_else(|| "missing compiled binary".to_string())?;
        let mut run_objs: Vec<PathBuf> = Vec::new();
        for &dep_id in &transitive_deps[*nid] {
            if let Some(du) = compiled[dep_id].as_ref() {
                run_objs.push(du.obj_path.clone());
            }
        }
        run_objs.push(unit.obj_path.clone());
        if let Some(watched) = collect_fast_inputs(
            &manifest_file,
            &ws_root,
            &packages,
            &visited_list,
            &nodes,
            &pkg_build_results,
            false,
        ) {
            write_fast_run_stamp(opts, &manifest_file, &target_dir, &watched, &run_objs, bin_name);
        }
        let rc = run_standalone_with_args(&run_objs, bin_name, &opts.run_args)?;
        if !opts.quiet && rc == 0 {
            let wall_ms = started.elapsed().as_secs_f64() * 1000.0;
            eprintln!("nanorust-native run (jit): wall {wall_ms:.1}ms");
        }
        return Ok(rc);
    }

    let mut linked_bins: Vec<(String, PathBuf)> = Vec::new();
    let mut linked_count = 0usize;
    if opts.action != NativeAction::Check {
        struct LinkJob {
            nid: usize,
            bin_name: String,
            bin_obj: PathBuf,
            dep_objs: Vec<(String, PathBuf)>,
            dep_rlibs: Vec<PathBuf>,
            extra_libs: Vec<String>,
            extra_search: Vec<PathBuf>,
            out_bin: PathBuf,
        }
        let mut jobs_list: Vec<LinkJob> = Vec::with_capacity(bin_node_ids.len());
        for (bin_name, nid) in &bin_node_ids {
            let unit = compiled[*nid]
                .as_ref()
                .ok_or_else(|| format!("missing compiled binary '{bin_name}'"))?;
            let mut dep_rlibs: Vec<PathBuf> = Vec::new();
            let mut dep_objs: Vec<(String, PathBuf)> = Vec::new();
            let mut extra_libs: Vec<String> = nodes[*nid].link_libs.clone();
            let mut extra_search: Vec<PathBuf> = nodes[*nid].link_search.clone();
            let mut trans_sorted: Vec<(&str, usize)> = transitive_deps[*nid].iter().map(|&d| (nodes[d].crate_name.as_str(), d)).collect();
            trans_sorted.sort();
            for (_, dep_id) in trans_sorted {
                if let Some(du) = compiled[dep_id].as_ref() {
                    dep_rlibs.push(du.rlib_path.clone());
                    dep_objs.push((nodes[dep_id].crate_name.clone(), du.obj_path.clone()));
                }
                extra_libs.extend(nodes[dep_id].link_libs.iter().cloned());
                extra_search.extend(nodes[dep_id].link_search.iter().cloned());
            }
            jobs_list.push(LinkJob {
                nid: *nid,
                bin_name: bin_name.clone(),
                bin_obj: unit.obj_path.clone(),
                dep_objs,
                dep_rlibs,
                extra_libs,
                extra_search,
                out_bin: profile_dir.join(bin_name),
            });
        }
        if jobs_list.len() > 1 && opts.jobs > 1 {
            if !sysroot.standalone {
                let _ = ensure_alloc_shim_file(&sysroot, &cache_dir);
            }
            let next_job = AtomicUsize::new(0);
            type LinkJobResult = Result<(bool, u64, u64), String>;
            let results: Mutex<Vec<Option<LinkJobResult>>> = Mutex::new((0..jobs_list.len()).map(|_| None).collect());
            let link_workers = opts.jobs.min(jobs_list.len());
            std::thread::scope(|scope| {
                for _ in 0..link_workers {
                    scope.spawn(|| {
                        loop {
                            let idx = next_job.fetch_add(1, Ordering::Relaxed);
                            if idx >= jobs_list.len() {
                                break;
                            }
                            let job = &jobs_list[idx];
                            let link_start_ms = trace_file.as_ref().map_or(0, |_| nanorust::trace::unix_now_ms());
                            let link_clock = Instant::now();
                            let res = link_native_executable(
                                &job.bin_obj,
                                &job.dep_objs,
                                &job.dep_rlibs,
                                &job.extra_libs,
                                &job.extra_search,
                                &sysroot,
                                config,
                                &job.out_bin,
                                &cache_dir,
                            )
                            .map(|did| (did, link_start_ms, link_clock.elapsed().as_millis() as u64));
                            results.lock().unwrap()[idx] = Some(res);
                        }
                    });
                }
            });
            let mut results = results.into_inner().unwrap();
            for (idx, job) in jobs_list.into_iter().enumerate() {
                let (did_link, link_start_ms, link_ms) = results[idx].take().unwrap()?;
                if let Some(tf) = &trace_file {
                    let bin_bytes = fs::metadata(&job.out_bin).map_or(0, |m| m.len());
                    let _ = nanorust::trace::append_trace_event(
                        tf,
                        &nanorust::trace::TraceEvent {
                            crate_name: job.bin_name.clone(),
                            kind: "link".to_string(),
                            start_ms: link_start_ms,
                            wall_ms: link_ms,
                            cache_hit: !did_link,
                            build_script_ms: 0,
                            parse_ms: 0,
                            front_ms: 0,
                            codegen_ms: 0,
                            link_ms,
                            bytes_out: bin_bytes,
                            priority_ms: lpt_priorities[job.nid].critical_path_ms,
                            pid: std::process::id(),
                        },
                    );
                }
                if did_link {
                    linked_count += 1;
                }
                linked_bins.push((job.bin_name, job.out_bin));
            }
        } else {
            for job in jobs_list {
                let link_start_ms = trace_file.as_ref().map_or(0, |_| nanorust::trace::unix_now_ms());
                let link_clock = Instant::now();
                let did_link = link_native_executable(
                    &job.bin_obj,
                    &job.dep_objs,
                    &job.dep_rlibs,
                    &job.extra_libs,
                    &job.extra_search,
                    &sysroot,
                    config,
                    &job.out_bin,
                    &cache_dir,
                )?;
                if let Some(tf) = &trace_file {
                    let link_ms = link_clock.elapsed().as_millis() as u64;
                    let bin_bytes = fs::metadata(&job.out_bin).map_or(0, |m| m.len());
                    let _ = nanorust::trace::append_trace_event(
                        tf,
                        &nanorust::trace::TraceEvent {
                            crate_name: job.bin_name.clone(),
                            kind: "link".to_string(),
                            start_ms: link_start_ms,
                            wall_ms: link_ms,
                            cache_hit: !did_link,
                            build_script_ms: 0,
                            parse_ms: 0,
                            front_ms: 0,
                            codegen_ms: 0,
                            link_ms,
                            bytes_out: bin_bytes,
                            priority_ms: lpt_priorities[job.nid].critical_path_ms,
                            pid: std::process::id(),
                        },
                    );
                }
                if did_link {
                    linked_count += 1;
                }
                linked_bins.push((job.bin_name, job.out_bin));
            }
        }
    }

    if matches!(opts.action, NativeAction::Build | NativeAction::Check | NativeAction::Run) && build_scripts_run == 0 {
        let out_paths: Vec<PathBuf> = linked_bins.iter().map(|(_, p)| p.clone()).collect();
        if let Some(watched) = collect_fast_inputs(
            &manifest_file,
            &ws_root,
            &packages,
            &visited_list,
            &nodes,
            &pkg_build_results,
            false,
        ) {
            write_fast_build_stamp(opts, &manifest_file, &target_dir, nodes.len() as u32, &watched, &out_paths);
            if matches!(opts.action, NativeAction::Build | NativeAction::Run)
                && !sysroot.standalone
                && !opts.jit
                && !linked_bins.is_empty()
                && cfg!(all(target_os = "linux", target_arch = "x86_64"))
            {
                write_patch_meta(
                    opts,
                    &manifest_file,
                    &target_dir,
                    &cache_dir,
                    &sysroot,
                    &nodes,
                    &transitive_deps,
                    &compiled,
                    &bin_node_ids,
                    &linked_bins,
                );
            }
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

fn collect_pub_macro_reexports(
    text: &str,
    edition: Edition,
    cfg: &[(String, Option<String>)],
    dep_macro_crates: &BTreeSet<String>,
    exports: &mut String,
) {
    use nanorust_syntax::{N, T};
    if dep_macro_crates.is_empty() {
        return;
    }
    let mentions_dep = dep_macro_crates.iter().any(|k| text.contains(k.as_str()));
    if !mentions_dep {
        return;
    }
    let expanded;
    let source = if text.contains("macro_rules") {
        let pairs = cfg.iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect::<Vec<_>>();
        let options = nanorust_syntax::expand::Options {
            edition,
            file_name: "",
            crate_name: "",
            cfg: &pairs,
            env: None,
            library: None,
            read: None,
        };
        if let Ok(exp) = nanorust_syntax::expand::expand_with(text, &options) {
            expanded = exp.source;
            expanded.as_str()
        } else {
            text
        }
    } else {
        text
    };
    let Ok(file) = nanorust_front::program::parse_edition("", source.to_string(), edition) else {
        return;
    };
    let src = file.src();
    for item in src.children(file.file.ast.root()) {
        if src.kind(item) != N::ItemUse || nanorust_front::collect::cfg_off(&src, Some(cfg), item) {
            continue;
        }
        let at = nanorust_syntax::spans::skip_outer_attrs(src.tokens, src.lo(item), src.hi(item)) as usize;
        if src.tokens.kind.get(at) != Some(&T::KwPub) || src.tokens.kind.get(at + 1) != Some(&T::KwUse) {
            continue;
        }
        let lo = src.tokens.start[at] as usize;
        let hi = src.tokens.end[src.hi(item) as usize - 1] as usize;
        let slice = &source[lo..hi];
        if dep_macro_crates.iter().any(|k| slice.contains(k.as_str())) {
            exports.push_str(slice);
            exports.push('\n');
        }
    }
}

fn macro_exports(
    node: &DagNode,
    files: &[(PathBuf, String)],
    cfg: &[(String, Option<String>)],
    dep_macro_crates: &BTreeSet<String>,
) -> Arc<str> {
    use nanorust_syntax::{N, T};
    if node.kind != TargetKind::Lib {
        return Arc::default();
    }
    let has_local_export = files.iter().any(|(_, text)| text.contains("macro_export"));
    if !has_local_export && dep_macro_crates.is_empty() {
        return Arc::default();
    }
    let mut exports = String::new();
    if has_local_export {
        let mut pending = vec![node.root.clone()];
        let mut seen = BTreeSet::new();
        while let Some(path) = pending.pop() {
            if !seen.insert(path.clone()) {
                continue;
            }
            let Ok(index) = files.binary_search_by(|(p, _)| p.cmp(&path)) else {
                continue;
            };
            let text = &files[index].1;
            if !text.contains("macro_export") && !text.contains("mod") {
                continue;
            }
            let Ok(file) = nanorust_front::program::parse_edition("", text.clone(), node.edition) else {
                continue;
            };
            let src = file.src();
            let generates_exports = file.file.ast.kind.iter().enumerate().any(|(index, &kind)| {
                let item = index as u32;
                kind == N::ItemMacroRules
                    && (src.after_attrs(item)..src.hi(item)).any(|tok| src.tok(tok) == T::Ident && src.ident(tok) == "macro_export")
            });
            let file = if generates_exports {
                let pairs = cfg.iter().map(|(key, value)| (key.as_str(), value.as_deref())).collect::<Vec<_>>();
                let options = nanorust_syntax::expand::Options {
                    edition: node.edition,
                    file_name: path.to_str().unwrap_or_default(),
                    crate_name: &node.crate_name,
                    cfg: &pairs,
                    env: None,
                    library: None,
                    read: None,
                };
                nanorust_syntax::expand::expand_with(text, &options)
                    .ok()
                    .and_then(|expanded| nanorust_front::program::parse_edition("", expanded.source, node.edition).ok())
                    .unwrap_or(file)
            } else {
                file
            };
            let text = &file.source;
            let src = file.src();
            let mut dir = path.parent().unwrap_or(&node.manifest_dir).to_owned();
            if path != node.root
                && let Some(stem) = path.file_stem()
                && stem != "mod"
            {
                dir.push(stem);
            }
            let mut scopes = vec![(file.file.ast.root(), dir)];
            while let Some((scope, dir)) = scopes.pop() {
                for item in src.children(scope) {
                    if nanorust_front::collect::cfg_off(&src, Some(cfg), item) {
                        continue;
                    }
                    if src.kind(item) == N::ItemMacroRules && src.attrs_contain(item, "macro_export") {
                        let lo = src.tokens.start[src.lo(item) as usize] as usize;
                        let hi = src.tokens.end[src.hi(item) as usize - 1] as usize;
                        exports.push_str(&text[lo..hi]);
                        exports.push('\n');
                    } else if src.kind(item) == N::ItemMod
                        && let Some(token) = src.keyword_ident(item, T::KwMod)
                    {
                        let name = src.ident(token);
                        if src.tok(token + 1) == T::Semi {
                            let flat = dir.join(format!("{name}.rs"));
                            if files.binary_search_by(|(p, _)| p.cmp(&flat)).is_ok() {
                                pending.push(flat);
                            } else {
                                pending.push(dir.join(name).join("mod.rs"));
                            }
                        } else {
                            scopes.push((item, dir.join(name)));
                        }
                    }
                }
            }
        }
    }
    if let Ok(index) = files.binary_search_by(|(p, _)| p.cmp(&node.root)) {
        collect_pub_macro_reexports(&files[index].1, node.edition, cfg, dep_macro_crates, &mut exports);
    }
    exports.into()
}

#[allow(clippy::too_many_arguments)]
fn compile_unit(
    node: &DagNode,
    all_nodes: &[DagNode],
    transitive_dep_ids: &[usize],
    compiled: &[Option<CompiledUnit>],
    sysroot: &SysrootPaths,
    cache_dir: &Path,
    store: Option<&Store>,
    jobs: usize,
    worker_cap: Option<&(dyn Fn(usize) -> usize + Sync)>,
    pool_lock: Option<&Mutex<()>>,
) -> Result<CompiledUnit, NodeError> {
    let started = Instant::now();
    let fail = |msg: String| NodeError {
        crate_name: node.crate_name.clone(),
        message: msg,
    };

    let mut cfg = default_host_cfg();
    if sysroot.standalone {
        cfg.push(("nanorust_standalone".to_string(), None));
    }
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
        collect_rs_files_for_target(root_dir, &node.root, node.kind, &root_src, &mut source_files);
    }
    source_files.sort_by(|a, b| a.0.cmp(&b.0));

    let mut dep_macro_crates = BTreeSet::new();
    for &id in &node.deps {
        if compiled[id].as_ref().is_some_and(|u| !u.macro_exports.is_empty()) {
            let dep_name = &all_nodes[id].crate_name;
            dep_macro_crates.insert(dep_name.clone());
            for (alias, target) in &node.dep_aliases {
                if target == dep_name {
                    dep_macro_crates.insert(alias.clone());
                }
            }
        }
    }
    let macro_exports = macro_exports(node, &source_files, &cfg, &dep_macro_crates);
    let mut key_hasher = Hasher::new();
    key_hasher.field("v", b"nanorust-native-v39");
    key_hasher.field("compiler_exe", compiler_exe_fingerprint().as_bytes());
    key_hasher.field("host", host_triple().as_bytes());
    key_hasher.field("target_features", &host_target_features().to_le_bytes());
    key_hasher.field("auto_tier", &[u8::from(auto_tier_enabled())]);
    key_hasher.field("standalone", &[u8::from(sysroot.standalone)]);
    key_hasher.field("crate", node.crate_name.as_bytes());
    key_hasher.field("kind", &[if node.kind == TargetKind::Bin { 1 } else { 0 }]);
    key_hasher.field("edition", format!("{:?}", node.edition).as_bytes());
    if let Some(prefix) = &sysroot.alloc_prefix {
        key_hasher.field("alloc_prefix", prefix.as_bytes());
    }
    if let Some(cleanup) = &sysroot.catch_unwind_cleanup {
        key_hasher.field("std_cleanup", cleanup.as_bytes());
    }
    sysroot.hash_pointer_formatter(&mut key_hasher);
    for (k, v) in &cfg {
        key_hasher.field("cfg_k", k.as_bytes());
        key_hasher.field("cfg_v", v.as_deref().unwrap_or("").as_bytes());
    }
    let uses_out_dir = source_files.iter().any(|(_, text)| text.contains("OUT_DIR"));
    for (k, v) in &env_vars {
        if k == "OUT_DIR" && !uses_out_dir {
            continue;
        }
        key_hasher.field("env_k", k.as_bytes());
        key_hasher.field("env_v", v.as_bytes());
    }
    if uses_out_dir && let Some(out_dir_str) = env_vars.get("OUT_DIR") {
        hash_dir_contents_into(&mut key_hasher, Path::new(out_dir_str), "out_dir");
    }
    for (path, text) in &source_files {
        let rel = path.strip_prefix(&node.manifest_dir).unwrap_or(path);
        key_hasher.field("src_path", rel.to_string_lossy().as_bytes());
        key_hasher.field("src_bytes", text.as_bytes());
    }
    for (alias, target) in &node.dep_aliases {
        key_hasher.field("alias_k", alias.as_bytes());
        key_hasher.field("alias_v", target.as_bytes());
    }
    for (_, dep_id) in &dep_entries {
        if let Some(du) = compiled[*dep_id].as_ref() {
            key_hasher.field("dep_nrx", du.nrx_hash.as_bytes());
            if !du.macro_exports.is_empty() {
                key_hasher.field("macro_crate", all_nodes[*dep_id].crate_name.as_bytes());
                key_hasher.field("macro_edition", format!("{:?}", all_nodes[*dep_id].edition).as_bytes());
                key_hasher.field("macro_exports", du.macro_exports.as_bytes());
            }
        }
    }
    let key = key_hasher.finish().hex();
    let short_key = &key[..24];
    let nrx_path = cache_dir.join(format!("{}-{short_key}.nrx", node.crate_name));
    let obj_path = cache_dir.join(format!("{}-{short_key}.o", node.crate_name));
    let rlib_path = cache_dir.join(format!("lib{}-{short_key}.rlib", node.crate_name));

    if node.kind == TargetKind::Bin {
        if obj_path.is_file() || store.is_some_and(|st| st.restore_native_entry(&key, &obj_path, None, None)) {
            let bytes_out = fs::metadata(&obj_path).map_or(0, |m| m.len());
            return Ok(CompiledUnit {
                macro_exports,
                nrx: &[],
                dep_rec: None,
                nrx_hash: String::new(),
                nrx_path,
                obj_path,
                rlib_path,
                cached: true,
                bodies: 0,
                lowered: 0,
                elapsed_ms: started.elapsed().as_millis(),
                parse_ms: 0,
                front_ms: 0,
                codegen_ms: 0,
                bytes_out,
            });
        }
    } else {
        let local_ready = nrx_path.is_file() && obj_path.is_file() && rlib_path.is_file();
        let ready = local_ready || store.is_some_and(|st| st.restore_native_entry(&key, &obj_path, Some(&nrx_path), Some(&rlib_path)));
        if ready && let Ok(nrx_vec) = fs::read(&nrx_path) {
            let nrx_len = nrx_vec.len() as u64;
            let nrx_hash = hash_bytes(&nrx_vec);
            let leaked: &'static [u8] = Box::leak(nrx_vec.into_boxed_slice());
            if let Ok(parsed) = SharedDepRecord::from_bytes(leaked, false) {
                let bytes_out = nrx_len + fs::metadata(&obj_path).map_or(0, |m| m.len()) + fs::metadata(&rlib_path).map_or(0, |m| m.len());
                return Ok(CompiledUnit {
                    macro_exports,
                    nrx: leaked,
                    dep_rec: Some(Arc::new(parsed)),
                    nrx_hash,
                    nrx_path,
                    obj_path,
                    rlib_path,
                    cached: true,
                    bodies: 0,
                    lowered: 0,
                    elapsed_ms: started.elapsed().as_millis(),
                    parse_ms: 0,
                    front_ms: 0,
                    codegen_ms: 0,
                    bytes_out,
                });
            }
        }
    }

    let parse_started = Instant::now();
    let disk_read = |p: &str| fs::read(p).ok();
    let menv = MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    let root_dir = node.root.parent().unwrap_or(&node.manifest_dir);
    let mut aliases = node.dep_aliases.clone();
    let mut macro_uses = Vec::new();
    if root_src.contains("extern")
        && let Ok(root) = nanorust_front::program::parse_edition("", root_src.clone(), node.edition)
    {
        use nanorust_syntax::{N, T};
        let src = root.src();
        for item in src.children(root.file.ast.root()) {
            if src.kind(item) == N::ItemExternCrate
                && !nanorust_front::collect::cfg_off(&src, Some(&cfg), item)
                && let Some(original) = src.keyword_ident(item, T::KwCrate)
            {
                let name = src.ident(original);
                let target = node.dep_aliases.get(name).map_or(name, String::as_str);
                if let Some(alias) = src.keyword_ident(item, T::KwAs) {
                    aliases.insert(src.ident(alias).to_owned(), target.to_owned());
                }
                for attr in src.children(item) {
                    if src.kind(attr) != N::Attr {
                        continue;
                    }
                    let Some(token) = (src.lo(attr)..src.hi(attr))
                        .find(|&t| src.tok(t) == T::Ident)
                        .filter(|&t| src.ident(t) == "macro_use")
                    else {
                        continue;
                    };
                    let names = (src.tok(token + 1) == T::OpenParen).then(|| {
                        (token + 2..src.hi(attr))
                            .filter(|&t| src.tok(t) == T::Ident)
                            .map(|t| src.ident(t).to_owned())
                            .collect::<BTreeSet<_>>()
                    });
                    macro_uses.push((name.to_owned(), names));
                }
            }
        }
    }
    let mut macro_imports = Vec::new();
    let mut seen_macro_imports = BTreeSet::new();
    for &(_, id) in &dep_entries {
        let Some(unit) = &compiled[id] else { continue };
        if unit.macro_exports.is_empty() {
            continue;
        }
        let dep = &all_nodes[id];
        let is_direct = node.deps.contains(&id);
        let aliased_only = is_direct && node.dep_aliases.values().any(|name| name == &dep.crate_name);
        if !aliased_only && seen_macro_imports.insert(dep.crate_name.as_str()) {
            macro_imports.push((dep.crate_name.as_str(), dep.edition, unit.macro_exports.as_ref()));
        }
        if is_direct {
            for (alias, name) in &aliases {
                if name == &dep.crate_name && seen_macro_imports.insert(alias.as_str()) {
                    macro_imports.push((alias.as_str(), dep.edition, unit.macro_exports.as_ref()));
                }
            }
        }
    }
    for &(name, edition, source) in &macro_imports {
        macro_lib.add_source_edition(name, "", source, edition);
    }
    for (name, names) in &macro_uses {
        macro_lib.use_exported_macros(name, names.as_ref());
    }
    let pairs = cfg.iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect::<Vec<_>>();
    if !macro_lib.is_empty() || source_files.iter().any(|(_, text)| text.contains("macro_rules")) {
        for (p, text) in &source_files {
            let module = if p == &node.root {
                String::new()
            } else {
                let rel = p.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                nanorust_syntax::expand::module_of(rel)
            };
            macro_lib.add_local_file(&p.to_string_lossy(), &module, text, node.edition, &pairs);
        }
    }
    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let mut preloaded: HashMap<PathBuf, SourceFile> = HashMap::with_capacity(source_files.len());
    let extra_files: Vec<&(PathBuf, String)> = source_files.iter().filter(|(p, _)| *p != node.root).collect();
    let parse_workers = worker_cap.map_or(jobs, |f| f(1)).min(extra_files.len());
    if extra_files.len() >= 6 && parse_workers > 1 {
        let next_idx = AtomicUsize::new(0);
        let slots: Mutex<Vec<Option<(PathBuf, SourceFile)>>> = Mutex::new((0..extra_files.len()).map(|_| None).collect());
        let env_ref = &env_vars;
        let cfg_ref = &cfg;
        let edition_val = node.edition;
        let standalone_flag = sysroot.standalone;
        std::thread::scope(|scope| {
            for _ in 0..parse_workers {
                scope.spawn(|| {
                    let local_read = |p: &str| fs::read(p).ok();
                    let local_menv = MacroEnv {
                        env: Some(env_ref),
                        read_file: Some(&local_read),
                    };
                    loop {
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx >= extra_files.len() {
                            break;
                        }
                        let (p, text) = extra_files[idx];
                        let ps = p.to_string_lossy().into_owned();
                        let sf = if !standalone_flag
                            && lib_ref.is_none()
                            && !has_macro_invocation(text)
                            && !text.contains("cfg_attr")
                            && let Ok(parsed) = parse_file(&ps, text.clone())
                        {
                            parsed
                        } else {
                            expand_file_with_library(&ps, text, edition_val, true, Some(cfg_ref), &local_menv, lib_ref)
                        };
                        slots.lock().unwrap()[idx] = Some((p.clone(), sf));
                    }
                });
            }
        });
        for item in slots.into_inner().unwrap().into_iter().flatten() {
            preloaded.insert(item.0, item.1);
        }
    } else {
        for &(p, text) in &extra_files {
            let ps = p.to_string_lossy().into_owned();
            let sf = if !sysroot.standalone
                && lib_ref.is_none()
                && !has_macro_invocation(text)
                && !text.contains("cfg_attr")
                && let Ok(parsed) = parse_file(&ps, text.clone())
            {
                parsed
            } else {
                expand_file_with_library(&ps, text, node.edition, true, Some(&cfg), &menv, lib_ref)
            };
            preloaded.insert(p.clone(), sf);
        }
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

    let base_deps = sysroot.base_deps(jobs).map_err(fail)?;
    let mut extra_deps: Vec<Arc<SharedDepRecord>> = Vec::with_capacity(dep_entries.len());
    for (_, dep_id) in &dep_entries {
        if let Some(du) = compiled[*dep_id].as_ref() {
            if let Some(rec) = &du.dep_rec {
                extra_deps.push(Arc::clone(rec));
            } else {
                let parsed = SharedDepRecord::from_bytes(du.nrx, false).map_err(|err| fail(format!("parse dep .nrx: {err:?}")))?;
                extra_deps.push(Arc::new(parsed));
            }
        }
    }

    let panic_symbols = build_panic_symbols(sysroot);
    let compile_crate_name = if node.kind == TargetKind::Bin && dep_entries.iter().any(|(name, _)| *name == node.crate_name) {
        format!("{}__bin", node.crate_name)
    } else {
        node.crate_name.clone()
    };
    let cold_cfg = ColdConfig {
        crate_name: compile_crate_name,
        cfg: Some(cfg),
        overflow_checks: false,
        panic_symbols,
        workspace_deps: Vec::new(),
    };
    let bin_lazy = LazyConfig {
        enabled: true,
        whole_workspace: false,
        include_pub_roots: false,
        roots: Vec::new(),
    };
    let lazy_opt = (node.kind == TargetKind::Bin).then_some(&bin_lazy);

    let parse_ms = parse_started.elapsed().as_millis() as u64;
    let front_started = Instant::now();
    let shadows_sysroot = extra_deps.iter().any(|dep| base_deps.krates.contains(&dep.krate));
    let (mut built, _) = if node.dep_aliases.is_empty() && !shadows_sysroot {
        build_crate_with_shared_deps_timed_lazy(
            root_sf,
            &mut load,
            base_deps,
            &extra_deps,
            cold_cfg,
            worker_cap,
            pool_lock,
            lazy_opt,
        )
        .map_err(|err| fail(format!("front error: {err:?}")))?
    } else {
        let sys_nrx = sysroot.nrx_records().map_err(fail)?;
        let mut all_nrx: Vec<&'static [u8]> = Vec::with_capacity(sys_nrx.len() + dep_entries.len());
        all_nrx.extend(extra_deps.iter().map(|dep| dep.bytes));
        all_nrx.extend_from_slice(sys_nrx);
        build_crate_with_deps_timed_aliases_lazy(
            root_sf,
            &mut load,
            all_nrx,
            cold_cfg,
            &node.dep_aliases,
            worker_cap,
            pool_lock,
            None,
        )
        .map_err(|err| fail(format!("front error: {err:?}")))?
    };

    if built.signature_errors > 0 || !built.refused.is_empty() || built.unresolved_extern_calls > 0 {
        return Err(fail(format_refusal_summary(&built)));
    }

    let emit_bin_nrx = node.kind == TargetKind::Bin && !sysroot.standalone && cfg!(all(target_os = "linux", target_arch = "x86_64"));
    if node.kind == TargetKind::Bin {
        wrap_void_main_for_bin(&mut built.module);
    }
    sysroot.remap_module_imports(&mut built.module);
    apply_host_target_features(&mut built.module);
    guard_fast_tier_brif_pending(&mut built.module);

    let front_ms = front_started.elapsed().as_millis() as u64;
    let codegen_started = Instant::now();
    let want_nrx = node.kind != TargetKind::Bin || emit_bin_nrx;
    let nrx_crate_name = if node.kind == TargetKind::Bin && dep_entries.iter().any(|(name, _)| *name == node.crate_name) {
        format!("{}__bin", node.crate_name)
    } else {
        node.crate_name.clone()
    };
    let precompiled_exports: Vec<String> = if want_nrx {
        built
            .precompiled
            .iter()
            .filter(|(_, asm)| asm.linkage == IrLinkage::Export)
            .map(|(name, _)| name.clone())
            .collect()
    } else {
        Vec::new()
    };
    let mut nrx_bytes = Vec::new();
    let obj_bytes = if want_nrx && jobs >= 2 {
        let module_ref = &built.module;
        let precompiled_ref = &built.precompiled;
        let pre_exp_ref = &precompiled_exports;
        let items_ref = &built.items;
        let world_ref = &mut built.world;
        let root_ref = &node.root;
        let macro_ref = &macro_imports;
        let nrx_crate_ref = nrx_crate_name.as_str();
        std::thread::scope(|scope| {
            let cg_handle = scope.spawn(|| {
                nanorust_front::patch::compile_host_object_with_helpers(module_ref, true, precompiled_ref)
                    .map_err(|err| fail(format!("codegen failed: {err}")))
            });
            emit_native_nrx_parts(
                nrx_crate_ref,
                root_ref,
                world_ref,
                items_ref,
                module_ref,
                pre_exp_ref,
                macro_ref,
                &mut nrx_bytes,
            );
            cg_handle
                .join()
                .unwrap_or_else(|_| Err(fail("codegen worker panicked".to_string())))
        })?
    } else {
        let cg = nanorust_front::patch::compile_host_object_with_helpers(&built.module, true, &built.precompiled)
            .map_err(|err| fail(format!("codegen failed: {err}")))?;
        if want_nrx {
            emit_native_nrx_parts(
                &nrx_crate_name,
                &node.root,
                &mut built.world,
                &built.items,
                &built.module,
                &precompiled_exports,
                &macro_imports,
                &mut nrx_bytes,
            );
        }
        cg
    };
    let codegen_ms = codegen_started.elapsed().as_millis() as u64;
    write_atomic(&obj_path, &obj_bytes, 0o644).map_err(fail)?;
    if node.kind == TargetKind::Bin {
        if emit_bin_nrx && !nrx_bytes.is_empty() {
            let _ = write_atomic(&nrx_path, &nrx_bytes, 0o644);
        }
        if let Some(st) = store {
            st.record_native_entry(&key, &obj_bytes, None, None);
        }
        return Ok(CompiledUnit {
            macro_exports,
            nrx: &[],
            dep_rec: None,
            nrx_hash: String::new(),
            nrx_path,
            obj_path,
            rlib_path,
            cached: false,
            bodies: built.bodies,
            lowered: built.lowered,
            elapsed_ms: started.elapsed().as_millis(),
            parse_ms,
            front_ms,
            codegen_ms,
            bytes_out: obj_bytes.len() as u64,
        });
    }
    let rlib_bytes = build_gnu_archive(&node.crate_name, &obj_bytes);
    let bytes_out = (obj_bytes.len() + rlib_bytes.len() + nrx_bytes.len()) as u64;

    write_atomic(&rlib_path, &rlib_bytes, 0o644).map_err(fail)?;
    write_atomic(&nrx_path, &nrx_bytes, 0o644).map_err(fail)?;
    if let Some(st) = store {
        st.record_native_entry(&key, &obj_bytes, Some(&nrx_bytes), Some(&rlib_bytes));
    }

    let nrx_hash = hash_bytes(&nrx_bytes);
    let leaked: &'static [u8] = Box::leak(nrx_bytes.into_boxed_slice());
    let parsed = SharedDepRecord::from_bytes(leaked, false).map_err(|err| fail(format!("invalid emitted .nrx: {err:?}")))?;

    Ok(CompiledUnit {
        macro_exports,
        nrx: leaked,
        dep_rec: Some(Arc::new(parsed)),
        nrx_hash,
        nrx_path,
        obj_path,
        rlib_path,
        cached: false,
        bodies: built.bodies,
        lowered: built.lowered,
        elapsed_ms: started.elapsed().as_millis(),
        parse_ms,
        front_ms,
        codegen_ms,
        bytes_out,
    })
}

fn unresolved_lookup(built: &ColdProgram, error: &nanorust_front::Error) -> Option<String> {
    use nanorust_front::collect::{seg_name, segments};
    use nanorust_syntax::{N, T};

    let [file] = built.items.files.as_slice() else { return None };
    let src = file.src();
    let node = error.node();
    match (error.what(), *src.ast.kind.get(node as usize)?) {
        ("unresolved path" | "unresolved path member" | "associated item not found", N::Path) => {
            let names = segments(&src, node).into_iter().map(|seg| seg_name(&src, seg)).collect::<Vec<_>>();
            Some(names.join("::"))
        }
        ("method not found", N::ExprMethod) => {
            let receiver = src.children(node).into_iter().find(|&child| src.kind(child) != N::Attr)?;
            let dot = src.hi(receiver);
            (src.tok(dot) == T::Dot && src.tok(dot + 1) == T::Ident).then(|| format!(".{}", src.ident(dot + 1)))
        }
        _ => None,
    }
}

fn format_refusal_summary(built: &ColdProgram) -> String {
    let mut msg = format!(
        "cold-front refused (sig_err={} refused={} unresolved_extern={})",
        built.signature_errors,
        built.refused.len(),
        built.unresolved_extern_calls
    );
    let full_diagnostics = env::var("NANORUST_FULL_DIAGNOSTICS").as_deref() == Ok("1");
    let limit = if full_diagnostics { usize::MAX } else { 5 };
    for diagnostic in built.signature_diagnostics().take(limit) {
        msg.push_str(&format!(" | sig_err {diagnostic}"));
    }
    for (name, reason) in built.refused.iter().take(limit) {
        msg.push_str(&format!(" | {name}: {reason:?}"));
        if full_diagnostics && let Some(lookup) = unresolved_lookup(built, reason) {
            msg.push_str(&format!(" [lookup {lookup}]"));
        }
    }
    for (sym, count) in built.unresolved_extern_counts.iter().take(limit) {
        msg.push_str(&format!(" | unres({count}): {sym}"));
    }
    msg
}

#[allow(clippy::too_many_arguments)]
fn ensure_pkg_build_script(
    pkg_idx: usize,
    packages: &[ResolvedPackage],
    pkg_features: &[BTreeSet<String>],
    resolved_edges: &[Vec<(String, usize)>],
    resolved_build_edges: &[Vec<(String, usize)>],
    lib_node_for_pkg: &HashMap<usize, usize>,
    topo_rank: &[usize],
    nodes: &mut [DagNode],
    transitive_deps: &[Vec<usize>],
    compiled: &mut [Option<CompiledUnit>],
    pkg_build_results: &mut HashMap<usize, BuildScriptResult>,
    bs_in_progress: &mut HashSet<usize>,
    build_scripts_run: &mut usize,
    sysroot: &SysrootPaths,
    cache_dir: &Path,
    build_dir: &Path,
    config: &Config,
    release: bool,
    jobs: usize,
    verbose: bool,
) -> Result<(), String> {
    if pkg_build_results.contains_key(&pkg_idx) {
        return Ok(());
    }
    let Some(bs_path) = packages[pkg_idx].build_script.clone() else {
        return Ok(());
    };
    if !bs_in_progress.insert(pkg_idx) {
        return Ok(());
    }

    let mut dep_meta_env: BTreeMap<String, String> = BTreeMap::new();
    let direct_edges = resolved_edges[pkg_idx].clone();
    for (_, dep_pkg_idx) in &direct_edges {
        if packages[*dep_pkg_idx].is_proc_macro {
            continue;
        }
        if let Some(links) = packages[*dep_pkg_idx].links.clone() {
            if packages[*dep_pkg_idx].build_script.is_some() && !pkg_build_results.contains_key(dep_pkg_idx) {
                ensure_pkg_build_script(
                    *dep_pkg_idx,
                    packages,
                    pkg_features,
                    resolved_edges,
                    resolved_build_edges,
                    lib_node_for_pkg,
                    topo_rank,
                    nodes,
                    transitive_deps,
                    compiled,
                    pkg_build_results,
                    bs_in_progress,
                    build_scripts_run,
                    sysroot,
                    cache_dir,
                    build_dir,
                    config,
                    release,
                    jobs,
                    verbose,
                )?;
            }
            if let Some(dep_res) = pkg_build_results.get(dep_pkg_idx) {
                let links_upper = links.to_ascii_uppercase().replace('-', "_");
                for (mk, mv) in &dep_res.metadata {
                    let key_upper = mk.to_ascii_uppercase().replace('-', "_");
                    dep_meta_env.insert(format!("DEP_{links_upper}_{key_upper}"), mv.clone());
                }
            }
        }
    }

    let bdep_edges = resolved_build_edges[pkg_idx].clone();
    let mut bdep_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut bdep_all_nids: Vec<usize> = Vec::new();
    for (dep_key, bpkg) in &bdep_edges {
        let Some(&bnid) = lib_node_for_pkg.get(bpkg) else {
            continue;
        };
        let alias = dep_key.replace('-', "_");
        if alias != nodes[bnid].crate_name {
            bdep_aliases.insert(alias, nodes[bnid].crate_name.clone());
        }
        for &nid in &transitive_deps[bnid] {
            bdep_all_nids.push(nid);
        }
        bdep_all_nids.push(bnid);
    }
    bdep_all_nids.sort_unstable_by_key(|&nid| (topo_rank.get(nid).copied().unwrap_or(nid), nid));
    bdep_all_nids.dedup();
    for &nid in &bdep_all_nids {
        let dep_pkg_idx = nodes[nid].pkg_idx;
        if packages[dep_pkg_idx].build_script.is_some() && !pkg_build_results.contains_key(&dep_pkg_idx) {
            ensure_pkg_build_script(
                dep_pkg_idx,
                packages,
                pkg_features,
                resolved_edges,
                resolved_build_edges,
                lib_node_for_pkg,
                topo_rank,
                nodes,
                transitive_deps,
                compiled,
                pkg_build_results,
                bs_in_progress,
                build_scripts_run,
                sysroot,
                cache_dir,
                build_dir,
                config,
                release,
                jobs,
                verbose,
            )?;
        }
        if compiled[nid].is_none() {
            let bs_store = Store::open(&config.store).ok();
            let unit = compile_unit(
                &nodes[nid],
                nodes,
                &transitive_deps[nid],
                compiled,
                sysroot,
                cache_dir,
                bs_store.as_ref(),
                jobs,
                None,
                None,
            )
            .map_err(|e| format!("{}: {}", e.crate_name, e.message))?;
            compiled[nid] = Some(unit);
        }
    }

    let mut bdep_rlibs: Vec<PathBuf> = Vec::new();
    let mut bdep_recs: Vec<Arc<SharedDepRecord>> = Vec::new();
    let mut bdep_nrx: Vec<&'static [u8]> = Vec::new();
    let mut bdep_hashes: Vec<String> = Vec::new();
    let mut bdep_link_libs: Vec<String> = Vec::new();
    let mut bdep_link_search: Vec<PathBuf> = Vec::new();
    for &nid in &bdep_all_nids {
        if let Some(u) = compiled[nid].as_ref() {
            bdep_rlibs.push(u.rlib_path.clone());
            bdep_nrx.push(u.nrx);
            bdep_hashes.push(u.nrx_hash.clone());
            if let Some(rec) = &u.dep_rec {
                bdep_recs.push(Arc::clone(rec));
            }
        }
        bdep_link_libs.extend(nodes[nid].link_libs.iter().cloned());
        bdep_link_search.extend(nodes[nid].link_search.iter().cloned());
    }

    let mut bdep_macros = Vec::new();
    for (dep_key, bpkg) in &bdep_edges {
        let Some(&nid) = lib_node_for_pkg.get(bpkg) else { continue };
        let unit = compiled[nid]
            .as_ref()
            .ok_or_else(|| format!("missing compiled build dependency {dep_key}"))?;
        if !unit.macro_exports.is_empty() {
            bdep_macros.push((dep_key.replace('-', "_"), nodes[nid].edition, unit.macro_exports.as_ref()));
        }
    }
    let bs_res = run_native_build_script(
        &packages[pkg_idx],
        &bs_path,
        &pkg_features[pkg_idx],
        &dep_meta_env,
        &bdep_recs,
        &bdep_nrx,
        &bdep_hashes,
        &bdep_rlibs,
        &bdep_link_libs,
        &bdep_link_search,
        &bdep_aliases,
        &bdep_macros,
        sysroot,
        build_dir,
        config,
        release,
        jobs,
    )?;
    if bs_res.ran {
        *build_scripts_run += 1;
        if verbose {
            eprintln!(
                "  [build-script] {} (cfgs={} envs={} libs={})",
                packages[pkg_idx].name,
                bs_res.cfgs.len(),
                bs_res.envs.len(),
                bs_res.link_libs.len()
            );
        }
    }
    for node in nodes.iter_mut() {
        if node.pkg_idx == pkg_idx {
            node.extra_cfgs.extend(bs_res.cfgs.iter().cloned());
            for (k, v) in &bs_res.envs {
                node.extra_env.insert(k.clone(), v.clone());
            }
            node.link_libs.extend(bs_res.link_libs.iter().cloned());
            node.link_search.extend(bs_res.link_search.iter().cloned());
        }
    }
    pkg_build_results.insert(pkg_idx, bs_res);
    bs_in_progress.remove(&pkg_idx);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn run_native_build_script(
    pkg: &ResolvedPackage,
    bs_path: &Path,
    active_features: &BTreeSet<String>,
    dep_meta_env: &BTreeMap<String, String>,
    bdep_recs: &[Arc<SharedDepRecord>],
    bdep_nrx: &[&'static [u8]],
    bdep_hashes: &[String],
    bdep_rlibs: &[PathBuf],
    bdep_link_libs: &[String],
    bdep_link_search: &[PathBuf],
    bdep_aliases: &BTreeMap<String, String>,
    bdep_macros: &[(String, Edition, &str)],
    sysroot: &SysrootPaths,
    build_dir: &Path,
    config: &Config,
    release: bool,
    jobs: usize,
) -> Result<BuildScriptResult, String> {
    let source = fs::read_to_string(bs_path).map_err(|e| format!("read {}: {e}", bs_path.display()))?;
    let cc_tool = resolve_c_tool("CC", &["cc", "gcc", "clang"]);
    let ar_tool = resolve_c_tool("AR", &["ar", "llvm-ar"]);
    let mut kh = Hasher::new();
    kh.field("v", b"nanorust-native-bs-v18");
    kh.field("compiler_exe", compiler_exe_fingerprint().as_bytes());
    if let Some(cc) = &cc_tool {
        kh.field("cc", cc.as_bytes());
    }
    if let Some(ar) = &ar_tool {
        kh.field("ar", ar.as_bytes());
    }
    sysroot.hash_pointer_formatter(&mut kh);
    kh.field("standalone", &[u8::from(sysroot.standalone)]);
    if let Some(key) = sysroot.crt.as_ref().and_then(|crt| crt.digest.as_ref()) {
        kh.field("crt", key.as_bytes());
    }
    kh.field("pkg", pkg.name.as_bytes());
    kh.field("ver", pkg.version.as_bytes());
    kh.field("edition", format!("{:?}", pkg.edition).as_bytes());
    kh.field("release", &[u8::from(release)]);
    if let Some(links) = &pkg.links {
        kh.field("links", links.as_bytes());
    }
    kh.field("src", source.as_bytes());
    for f in active_features {
        kh.field("feat", f.as_bytes());
    }
    for (mk, mv) in dep_meta_env {
        kh.field("dep_meta_k", mk.as_bytes());
        kh.field("dep_meta_v", mv.as_bytes());
    }
    for (ak, av) in bdep_aliases {
        kh.field("balias_k", ak.as_bytes());
        kh.field("balias_v", av.as_bytes());
    }
    for bh in bdep_hashes {
        kh.field("bdep", bh.as_bytes());
    }
    for (name, edition, source) in bdep_macros {
        kh.field("macro_crate", name.as_bytes());
        kh.field("macro_edition", format!("{edition:?}").as_bytes());
        kh.field("macro_exports", source.as_bytes());
    }
    kh.field("host", host_triple().as_bytes());
    for (k, v) in default_host_cfg() {
        kh.field("cfg_k", k.as_bytes());
        kh.field("cfg_v", v.as_deref().unwrap_or("").as_bytes());
    }
    for (rel, digest) in nanorust::build_cache::collect_sibling_rs_digests(bs_path) {
        kh.field("bs_mod_path", rel.as_bytes());
        kh.field("bs_mod_digest", digest.as_bytes());
    }
    let full_key = kh.finish().hex();
    let key = &full_key[..20];
    let pkg_build_dir = build_dir.join(format!("{}-{key}", pkg.name));
    let out_dir = pkg_build_dir.join("out");
    let stamp_path = pkg_build_dir.join("stdout.txt");
    let watch_path = pkg_build_dir.join("rerun.bin");
    fs::create_dir_all(&out_dir).map_err(|e| format!("create {}: {e}", out_dir.display()))?;
    let bs_started = Instant::now();
    let bs_trace_file = nanorust::trace::trace_file_from_env();
    let bs_start_ms = bs_trace_file.as_ref().map_or(0, |_| nanorust::trace::unix_now_ms());

    if stamp_path.is_file()
        && watch_path.is_file()
        && out_dir.is_dir()
        && verify_build_script_watch(&watch_path, &pkg.dir)
        && let Ok(stdout) = fs::read_to_string(&stamp_path)
    {
        let mut parsed = parse_build_script_stdout(&stdout, &out_dir, &pkg.dir);
        parsed.ran = false;
        if let Some(tf) = &bs_trace_file {
            let ms = bs_started.elapsed().as_millis() as u64;
            let _ = nanorust::trace::append_trace_event(
                tf,
                &nanorust::trace::TraceEvent {
                    crate_name: pkg.name.clone(),
                    kind: "build_script".to_string(),
                    start_ms: bs_start_ms,
                    wall_ms: ms,
                    cache_hit: true,
                    build_script_ms: ms,
                    parse_ms: 0,
                    front_ms: 0,
                    codegen_ms: 0,
                    link_ms: 0,
                    bytes_out: 0,
                    priority_ms: 0,
                    pid: std::process::id(),
                },
            );
        }
        return Ok(parsed);
    }

    let bs_cache_req = nanorust::build_cache::BuildScriptCacheRequest {
        store_root: &config.store,
        base_key: &full_key,
        manifest_dir: &pkg.dir,
        out_dir: &out_dir,
    };
    if let Some(hit) = nanorust::build_cache::lookup_build_script(&bs_cache_req) {
        let _ = write_atomic(&stamp_path, hit.stdout.as_bytes(), 0o644);
        let mut parsed = parse_build_script_stdout(&hit.stdout, &out_dir, &pkg.dir);
        write_build_script_watch(&watch_path, &pkg.dir, &parsed.rerun_if_changed, &parsed.rerun_if_env_changed);
        parsed.ran = false;
        if let Some(tf) = &bs_trace_file {
            let ms = bs_started.elapsed().as_millis() as u64;
            let _ = nanorust::trace::append_trace_event(
                tf,
                &nanorust::trace::TraceEvent {
                    crate_name: pkg.name.clone(),
                    kind: "build_script".to_string(),
                    start_ms: bs_start_ms,
                    wall_ms: ms,
                    cache_hit: true,
                    build_script_ms: ms,
                    parse_ms: 0,
                    front_ms: 0,
                    codegen_ms: 0,
                    link_ms: 0,
                    bytes_out: hit.bundle_bytes,
                    priority_ms: 0,
                    pid: std::process::id(),
                },
            );
        }
        return Ok(parsed);
    }

    let bs_bin = pkg_build_dir.join("build-script-build");
    if !bs_bin.is_file() {
        let mut cfg = default_host_cfg();
        if sysroot.standalone {
            cfg.push(("nanorust_standalone".to_string(), None));
        }
        for feat in active_features {
            cfg.push(("feature".to_string(), Some(feat.clone())));
        }
        cfg.sort();
        cfg.dedup();
        let mut env_vars = BTreeMap::new();
        env_vars.insert("CARGO_MANIFEST_DIR".to_string(), pkg.dir.to_string_lossy().into_owned());
        env_vars.insert("CARGO_PKG_NAME".to_string(), pkg.name.clone());
        env_vars.insert("CARGO_PKG_VERSION".to_string(), pkg.version.clone());
        let mut vparts = pkg.version.split('.');
        env_vars.insert("CARGO_PKG_VERSION_MAJOR".to_string(), vparts.next().unwrap_or("0").to_string());
        env_vars.insert("CARGO_PKG_VERSION_MINOR".to_string(), vparts.next().unwrap_or("0").to_string());
        env_vars.insert(
            "CARGO_PKG_VERSION_PATCH".to_string(),
            vparts.next().unwrap_or("0").split('-').next().unwrap_or("0").to_string(),
        );
        env_vars.insert("CARGO_PKG_VERSION_PRE".to_string(), String::new());
        let disk_read = |p: &str| fs::read(p).ok();
        let menv = MacroEnv {
            env: Some(&env_vars),
            read_file: Some(&disk_read),
        };
        let mut macro_lib = nanorust_syntax::expand::Library::default();
        for (name, edition, source) in bdep_macros {
            macro_lib.add_source_edition(name, "", source, *edition);
        }
        if source.contains("macro_rules!") {
            let pairs = cfg.iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect::<Vec<_>>();
            macro_lib.add_local_source("", &source, pkg.edition, &pairs);
        }
        let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
        let bs_str = bs_path.to_string_lossy().into_owned();
        let root_sf = expand_file_with_library(&bs_str, &source, pkg.edition, true, Some(&cfg), &menv, lib_ref);
        let cfg_clone = cfg.clone();
        let env_clone = env_vars.clone();
        let edition = pkg.edition;
        let mut load = |parent: &str, name: &str, _: &str| -> Option<SourceFile> {
            let parent_path = Path::new(parent);
            let dir = parent_path.parent()?;
            let stem = parent_path.file_stem()?.to_str()?;
            let candidates = if matches!(stem, "build" | "lib" | "main" | "mod") {
                [dir.join(format!("{name}.rs")), dir.join(name).join("mod.rs")]
            } else {
                [dir.join(stem).join(format!("{name}.rs")), dir.join(stem).join(name).join("mod.rs")]
            };
            for candidate in candidates {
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
        let cold_cfg = ColdConfig {
            crate_name: "build_script_build".to_string(),
            cfg: Some(cfg),
            overflow_checks: true,
            panic_symbols: build_panic_symbols(sysroot),
            workspace_deps: Vec::new(),
        };
        let bs_lazy = LazyConfig {
            enabled: true,
            whole_workspace: false,
            include_pub_roots: false,
            roots: Vec::new(),
        };
        let base_deps = sysroot.base_deps(jobs)?;
        let shadows_sysroot = bdep_recs.iter().any(|dep| base_deps.krates.contains(&dep.krate));
        let (mut built, _) = if bdep_aliases.is_empty() && bdep_recs.len() == bdep_nrx.len() && !shadows_sysroot {
            build_crate_with_shared_deps_timed_lazy(root_sf, &mut load, base_deps, bdep_recs, cold_cfg, None, None, Some(&bs_lazy))
                .map_err(|e| format!("build.rs {} front error: {e:?}", bs_path.display()))?
        } else {
            let sys_nrx = sysroot.nrx_records()?;
            let mut deps = Vec::with_capacity(sys_nrx.len() + bdep_nrx.len());
            deps.extend_from_slice(bdep_nrx);
            deps.extend_from_slice(sys_nrx);
            build_crate_with_deps_timed_aliases(root_sf, &mut load, deps, cold_cfg, bdep_aliases, true)
                .map_err(|e| format!("build.rs {} front error: {e:?}", bs_path.display()))?
        };
        if built.signature_errors > 0 || !built.refused.is_empty() || built.unresolved_extern_calls > 0 {
            return Err(format!("build.rs {}: {}", bs_path.display(), format_refusal_summary(&built)));
        }
        wrap_void_main_for_bin(&mut built.module);
        sysroot.remap_module_imports(&mut built.module);
        apply_host_target_features(&mut built.module);
        guard_fast_tier_brif_pending(&mut built.module);
        let obj = nanorust_front::patch::compile_host_object_with_helpers(&built.module, false, &built.precompiled)
            .map_err(|e| format!("build.rs {} codegen: {e}", bs_path.display()))?;
        let obj_path = pkg_build_dir.join("build_script_build.o");
        write_atomic(&obj_path, &obj, 0o644)?;
        link_native_executable(
            &obj_path,
            &[],
            bdep_rlibs,
            bdep_link_libs,
            bdep_link_search,
            sysroot,
            config,
            &bs_bin,
            &pkg_build_dir,
        )?;
    }

    let host = host_triple();
    let self_exe = env::current_exe().unwrap_or_else(|_| PathBuf::from("nanorust"));
    let mut vparts = pkg.version.split('.');
    let ver_major = vparts.next().unwrap_or("0").to_string();
    let ver_minor = vparts.next().unwrap_or("0").to_string();
    let ver_patch = vparts.next().unwrap_or("0").split('-').next().unwrap_or("0").to_string();
    let mut cmd = Command::new(&bs_bin);
    cmd.current_dir(&pkg.dir)
        .env("RUSTC", &self_exe)
        .env("RUSTC_WRAPPER", "")
        .env("RUSTC_WORKSPACE_WRAPPER", "")
        .env("NANORUST_PROBE_RUSTC", "1")
        .env("CARGO_MANIFEST_DIR", &pkg.dir)
        .env("CARGO_MANIFEST_PATH", &pkg.manifest_path)
        .env("OUT_DIR", &out_dir)
        .env("CARGO_PKG_NAME", &pkg.name)
        .env("CARGO_PKG_VERSION", &pkg.version)
        .env("CARGO_PKG_VERSION_MAJOR", ver_major)
        .env("CARGO_PKG_VERSION_MINOR", ver_minor)
        .env("CARGO_PKG_VERSION_PATCH", ver_patch)
        .env("CARGO_PKG_VERSION_PRE", "")
        .env("TARGET", host)
        .env("HOST", host)
        .env("OPT_LEVEL", "3")
        .env("PROFILE", "release")
        .env("DEBUG", "false")
        .env("NUM_JOBS", jobs.to_string())
        .stdin(Stdio::null());
    let mut cfg_env: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (k, v) in default_host_cfg() {
        let env_key = format!("CARGO_CFG_{}", k.to_ascii_uppercase().replace('-', "_"));
        let entry = cfg_env.entry(env_key).or_default();
        if let Some(val) = v {
            entry.push(val);
        }
    }
    cfg_env.entry("CARGO_CFG_TARGET_ABI".to_string()).or_default();
    cfg_env.entry("CARGO_CFG_PANIC".to_string()).or_default().push("unwind".to_string());
    let feat_entry = cfg_env.entry("CARGO_CFG_TARGET_FEATURE".to_string()).or_default();
    if cfg!(target_arch = "x86_64") {
        feat_entry.push("fxsr".to_string());
        feat_entry.push("sse".to_string());
        feat_entry.push("sse2".to_string());
    } else if cfg!(target_arch = "aarch64") {
        feat_entry.push("neon".to_string());
    }
    for (k, vals) in cfg_env {
        cmd.env(k, vals.join(","));
    }
    if env::var_os("ZERO_AR_DATE").is_none() {
        cmd.env("ZERO_AR_DATE", "1");
    }
    if let Some(cc) = &cc_tool {
        if nanorust::build_cache::cc_wrap_auto_enabled()
            && let Some(shim) = nanorust::build_cache::ensure_cc_wrap_shim(&config.home, false)
        {
            cmd.env("NANORUST_REAL_CC", cc);
            cmd.env("CC", &shim);
            if env::var_os("HOST_CC").is_none() {
                cmd.env("HOST_CC", &shim);
            }
        } else {
            cmd.env("CC", cc);
            if env::var_os("HOST_CC").is_none() {
                cmd.env("HOST_CC", cc);
            }
        }
    }
    if let Some(ar) = &ar_tool {
        cmd.env("AR", ar);
        if env::var_os("HOST_AR").is_none() {
            cmd.env("HOST_AR", ar);
        }
    }
    if let Some(links) = &pkg.links {
        cmd.env("CARGO_MANIFEST_LINKS", links);
    }
    for (mk, mv) in dep_meta_env {
        cmd.env(mk, mv);
    }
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
    let mut parsed = parse_build_script_stdout(&stdout, &out_dir, &pkg.dir);
    write_build_script_watch(&watch_path, &pkg.dir, &parsed.rerun_if_changed, &parsed.rerun_if_env_changed);
    let _ = nanorust::build_cache::store_build_script(&bs_cache_req, &stdout, &parsed.rerun_if_changed, &parsed.rerun_if_env_changed);
    if let Some(tf) = &bs_trace_file {
        let ms = bs_started.elapsed().as_millis() as u64;
        let _ = nanorust::trace::append_trace_event(
            tf,
            &nanorust::trace::TraceEvent {
                crate_name: pkg.name.clone(),
                kind: "build_script".to_string(),
                start_ms: bs_start_ms,
                wall_ms: ms,
                cache_hit: false,
                build_script_ms: ms,
                parse_ms: 0,
                front_ms: 0,
                codegen_ms: 0,
                link_ms: 0,
                bytes_out: stdout.len() as u64,
                priority_ms: 0,
                pid: std::process::id(),
            },
        );
    }
    parsed.ran = true;
    Ok(parsed)
}

fn parse_build_script_stdout(stdout: &str, out_dir: &Path, manifest_dir: &Path) -> BuildScriptResult {
    let mut res = BuildScriptResult::default();
    res.envs.insert("OUT_DIR".to_string(), out_dir.to_string_lossy().into_owned());
    for line in stdout.lines() {
        let (is_modern, rest) = if let Some(r) = line.strip_prefix("cargo::") {
            (true, r)
        } else if let Some(r) = line.strip_prefix("cargo:") {
            (false, r)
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
            let (kind_spec, raw_name) = lib_raw.rsplit_once('=').map_or(("", lib_raw), |(k, n)| (k.trim(), n));
            let name = raw_name.trim();
            if !name.is_empty() {
                let is_framework = kind_spec.starts_with("framework");
                if !(cfg!(target_os = "linux") && is_framework) {
                    if kind_spec.contains("+verbatim") {
                        res.link_libs.push(format!(":{name}"));
                    } else {
                        res.link_libs.push(name.to_string());
                    }
                }
            }
        } else if let Some(search_raw) = rest.strip_prefix("rustc-link-search=") {
            let (kind_spec, raw_path) = search_raw.split_once('=').map_or(("", search_raw), |(k, p)| {
                if matches!(k.trim(), "dependency" | "crate" | "native" | "framework" | "all") {
                    (k.trim(), p)
                } else {
                    ("", search_raw)
                }
            });
            let path = raw_path.trim();
            if !path.is_empty() && !(cfg!(target_os = "linux") && kind_spec == "framework") {
                res.link_search.push(PathBuf::from(path));
            }
        } else if let Some(path_raw) = rest.strip_prefix("rerun-if-changed=") {
            if !path_raw.is_empty() {
                let p = PathBuf::from(path_raw);
                let resolved = if p.is_absolute() { p } else { manifest_dir.join(p) };
                res.rerun_if_changed.push(resolved);
            }
        } else if let Some(var_raw) = rest.strip_prefix("rerun-if-env-changed=") {
            let var = var_raw.trim();
            if !var.is_empty() {
                res.rerun_if_env_changed.push(var.to_string());
            }
        } else if is_modern {
            if let Some(meta_raw) = rest.strip_prefix("metadata=")
                && let Some((k, v)) = meta_raw.split_once('=')
            {
                let key = k.trim();
                if !key.is_empty() {
                    res.metadata.insert(key.to_string(), v.to_string());
                }
            }
        } else if !rest.starts_with("rustc-")
            && !rest.starts_with("rerun-")
            && !rest.starts_with("warning=")
            && !rest.starts_with("error=")
            && let Some((k, v)) = rest.split_once('=')
        {
            let key = k.trim();
            if !key.is_empty() {
                res.metadata.insert(key.to_string(), v.to_string());
            }
        }
    }
    res
}

fn sync_stable_link_input(src: &Path, dst: &Path) -> Result<(), String> {
    if let (Ok(sm), Ok(dm)) = (fs::metadata(src), fs::metadata(dst))
        && sm.dev() == dm.dev()
        && sm.ino() == dm.ino()
        && sm.len() == dm.len()
    {
        return Ok(());
    }
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
    }
    let tmp = dst.with_extension(format!("tmp.{}", std::process::id()));
    let _ = fs::remove_file(&tmp);
    if fs::hard_link(src, &tmp).is_err() {
        fs::copy(src, &tmp).map_err(|e| format!("copy {} -> {}: {e}", src.display(), dst.display()))?;
    }
    fs::rename(&tmp, dst).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        format!("rename {} -> {}: {e}", tmp.display(), dst.display())
    })
}

#[allow(clippy::too_many_arguments)]
fn link_native_executable(
    bin_obj: &Path,
    dep_objs: &[(String, PathBuf)],
    dep_rlibs: &[PathBuf],
    extra_libs: &[String],
    extra_search: &[PathBuf],
    sysroot: &SysrootPaths,
    config: &Config,
    bin_out: &Path,
    cache_dir: &Path,
) -> Result<bool, String> {
    let mut lh = Hasher::new();
    lh.field("v", b"nanorust-native-link-v4");
    lh.field("compiler_exe", compiler_exe_fingerprint().as_bytes());
    lh.field("standalone", &[u8::from(sysroot.standalone)]);
    if let Some(key) = sysroot.crt.as_ref().and_then(|crt| crt.digest.as_ref()) {
        lh.field("crt", key.as_bytes());
    }
    lh.field("bin_obj", bin_obj.to_string_lossy().as_bytes());
    if let Ok(m) = fs::metadata(bin_obj) {
        lh.field("bin_len", &m.len().to_le_bytes());
    }
    if !dep_objs.is_empty() {
        for (name, p) in dep_objs {
            lh.field("dep_name", name.as_bytes());
            lh.field("dep_obj", p.to_string_lossy().as_bytes());
        }
    } else {
        for r in dep_rlibs {
            lh.field("dep_rlib", r.to_string_lossy().as_bytes());
        }
    }
    for l in extra_libs {
        lh.field("lib", l.as_bytes());
    }
    for s in extra_search {
        lh.field("search", s.to_string_lossy().as_bytes());
    }
    let link_key = lh.finish().hex();
    let bin_stem = bin_out.file_name().and_then(|n| n.to_str()).unwrap_or("bin");
    let key_file = cache_dir.join(format!("{bin_stem}.linkkey"));
    if bin_out.is_file() && fs::read_to_string(&key_file).ok().as_deref() == Some(link_key.as_str()) {
        return Ok(false);
    }

    if let Some(parent) = bin_out.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
    }

    let ld_bin = find_nanorust_ld().ok_or_else(|| "cannot locate sibling nanorust-ld binary".to_string())?;
    let inputs_dir = cache_dir.join("link-inputs").join(bin_stem);
    let stable_bin_obj = inputs_dir.join(format!("{bin_stem}.bin.o"));
    sync_stable_link_input(bin_obj, &stable_bin_obj)?;
    let mut stable_dep_objs: Vec<PathBuf> = Vec::with_capacity(dep_objs.len());
    for (idx, (crate_name, obj_path)) in dep_objs.iter().enumerate() {
        let stable_path = inputs_dir.join(format!("dep_{idx:04}_{crate_name}.o"));
        sync_stable_link_input(obj_path, &stable_path)?;
        stable_dep_objs.push(stable_path);
    }

    let direct_ld = sysroot.standalone || sysroot.crt.is_some();
    let tmp_out = bin_out.with_extension("native-tmp");
    let linked = if sysroot.standalone {
        let crt_path = ensure_standalone_crt_file(cache_dir)?;
        let rt_path = ensure_standalone_rt_file(cache_dir)?;
        let mut cmd = Command::new(&ld_bin);
        cmd.args(["-m", "elf_x86_64", "-pie", "-nostdlib", "--gc-sections", "-e", "_start"])
            .arg(&crt_path)
            .arg(&rt_path)
            .arg(&stable_bin_obj);
        if !stable_dep_objs.is_empty() {
            for obj in &stable_dep_objs {
                cmd.arg(obj);
            }
        } else {
            cmd.arg("--start-group");
            for rlib in dep_rlibs {
                cmd.arg(rlib);
            }
            cmd.arg("--end-group");
        }
        cmd.arg("-o").arg(bin_out).stdin(Stdio::null());
        cmd.output().map_err(|e| format!("spawn nanorust-ld: {e}"))?
    } else if let Some(crt) = &sysroot.crt {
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
        .arg(&stable_bin_obj)
        .arg(&shim_path);
        if !stable_dep_objs.is_empty() {
            for obj in &stable_dep_objs {
                cmd.arg(obj);
            }
            cmd.arg("--start-group");
            for rlib in &sysroot.rlibs {
                cmd.arg(rlib);
            }
            cmd.arg("--end-group");
        } else {
            cmd.arg("--start-group");
            for rlib in dep_rlibs {
                cmd.arg(rlib);
            }
            for rlib in &sysroot.rlibs {
                cmd.arg(rlib);
            }
            cmd.arg("--end-group");
        }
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
            .arg(bin_out)
            .stdin(Stdio::null());
        cmd.output().map_err(|e| format!("spawn nanorust-ld: {e}"))?
    } else if cfg!(target_os = "macos") {
        let shim_path = ensure_alloc_shim_file(sysroot, cache_dir)?;
        let mut cmd = Command::new("cc");
        cmd.arg(&stable_bin_obj).arg(&shim_path);
        if stable_dep_objs.is_empty() {
            for rlib in dep_rlibs {
                cmd.arg(rlib);
            }
        } else {
            for obj in &stable_dep_objs {
                cmd.arg(obj);
            }
        }
        for rlib in &sysroot.rlibs {
            cmd.arg(rlib);
        }
        for sdir in extra_search {
            cmd.arg("-L").arg(sdir);
        }
        for lib in extra_libs {
            cmd.arg(format!("-l{lib}"));
        }
        cmd.args(["-lSystem", "-lc", "-lm", "-o"]).arg(&tmp_out).stdin(Stdio::null());
        cmd.output().map_err(|e| format!("spawn cc: {e}"))?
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
        if !direct_ld {
            let _ = fs::remove_file(&tmp_out);
        }
        let stderr = String::from_utf8_lossy(&linked.stderr);
        let first = stderr.lines().take(8).collect::<Vec<_>>().join(" | ");
        return Err(format!("nanorust-ld failed linking {}: {first}", bin_out.display()));
    }
    if !direct_ld {
        let _ = fs::set_permissions(&tmp_out, fs::Permissions::from_mode(0o755));
        fs::rename(&tmp_out, bin_out).map_err(|e| format!("install {}: {e}", bin_out.display()))?;
    } else {
        let _ = fs::set_permissions(bin_out, fs::Permissions::from_mode(0o755));
    }
    let _ = write_atomic(&key_file, link_key.as_bytes(), 0o644);
    Ok(true)
}

const CRT_FILES: [&str; 12] = [
    "Scrt1.o",
    "crti.o",
    "crtn.o",
    "crtbeginS.o",
    "crtendS.o",
    "libgcc_s.so",
    "libutil.so",
    "librt.so",
    "libpthread.so",
    "libm.so",
    "libdl.so",
    "libc.so",
];

struct LinuxCrt {
    digest: Option<String>,
    dynamic_linker: &'static str,
    scrt1: PathBuf,
    crti: PathBuf,
    crtn: PathBuf,
    crtbegin: PathBuf,
    crtend: PathBuf,
    search_dirs: Vec<PathBuf>,
}

fn configured_linux_crt() -> Result<Option<LinuxCrt>, String> {
    let Some(value) = env::var_os("NANORUST_CRT") else {
        return Ok(find_linux_x86_64_crt());
    };
    let dir = PathBuf::from(value);
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) || !dir.is_absolute() {
        return Err("NANORUST_CRT requires an absolute directory on x86-64 Linux".to_string());
    }
    let mut hash = Hasher::new();
    for file in CRT_FILES {
        let path = dir.join(file);
        if !path.is_file() {
            return Err(format!("NANORUST_CRT missing {}", path.display()));
        }
        let bytes = fs::read(&path).map_err(|e| format!("NANORUST_CRT read {}: {e}", path.display()))?;
        let kind = if file.ends_with(".o") { 1 } else { 3 };
        if bytes.len() < 64 || !bytes.starts_with(b"\x7fELF\x02\x01") || bytes[16..20] != [kind, 0, 62, 0] {
            return Err(format!("NANORUST_CRT invalid x86-64 ELF input {}", path.display()));
        }
        hash.field(file, &bytes);
    }
    Ok(Some(LinuxCrt {
        digest: Some(hash.finish().hex()),
        dynamic_linker: "/lib64/ld-linux-x86-64.so.2",
        scrt1: dir.join("Scrt1.o"),
        crti: dir.join("crti.o"),
        crtn: dir.join("crtn.o"),
        crtbegin: dir.join("crtbeginS.o"),
        crtend: dir.join("crtendS.o"),
        search_dirs: vec![dir],
    }))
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
        digest: None,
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
        crt: None,
        standalone: true,
        lib_dir: PathBuf::new(),
        rlibs: Vec::new(),
        nrx_dir: None,
        nrx_cache: OnceLock::new(),
        shared_base: OnceLock::new(),
        alloc_prefix: None,
        catch_unwind_cleanup: None,
        pointer_fmt_inner: None,
        needs_remap: false,
        home: PathBuf::new(),
        sym_map: OnceLock::new(),
    }
}

fn extract_std_disambiguator(bytes: &[u8]) -> Option<String> {
    for prefix in [
        b"_RNvNtNtCs".as_slice(),
        b"_RNvNvNtCs".as_slice(),
        b"_RNvNtCs".as_slice(),
        b"_RNvCs".as_slice(),
    ] {
        let mut from = 0usize;
        while let Some(rel) = bytes[from..].windows(prefix.len()).position(|w| w == prefix) {
            let tag_start = from + rel + prefix.len();
            let mut tag_end = tag_start;
            while tag_end < bytes.len() && bytes[tag_end].is_ascii_alphanumeric() && tag_end - tag_start <= 20 {
                tag_end += 1;
            }
            if tag_end > tag_start
                && bytes[tag_end..].starts_with(b"_3std")
                && let Ok(tag) = std::str::from_utf8(&bytes[tag_start..tag_end])
            {
                return Some(tag.to_string());
            }
            from = tag_start;
        }
    }
    None
}

fn nrx_dir_std_disambiguator(dir: &Path) -> Option<String> {
    let entries = fs::read_dir(dir).ok()?;
    let std_nrx = entries.flatten().map(|e| e.path()).find(|p| {
        p.file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| (n.starts_with("std-") || n == "std.nrx") && n.ends_with(".nrx"))
    })?;
    let bytes = fs::read(std_nrx).ok()?;
    extract_std_disambiguator(&bytes)
}

fn discover_sysroot(opts: &NativeOpts, config: &Config) -> Result<SysrootPaths, String> {
    if opts.standalone {
        return Ok(standalone_sysroot());
    }
    let host = host_triple();
    let lib_dirs = find_sysroot_lib_dirs(opts.sysroot.as_deref(), host);
    if lib_dirs.is_empty() {
        if opts.sysroot.is_some() {
            return Err("cannot locate Rust sysroot lib directory at specified --sysroot path".to_string());
        }
        return Ok(standalone_sysroot());
    }
    let nrx_dirs = find_sysroot_nrx_dirs(opts.sysroot_nrx.as_deref(), config);
    if nrx_dirs.is_empty() && opts.sysroot_nrx.is_some() {
        return Err("cannot locate sysroot .nrx export directory at specified --sysroot-nrx path".to_string());
    }
    let nrx_tags: Vec<(PathBuf, Option<String>)> = nrx_dirs
        .into_iter()
        .map(|d| {
            let tag = nrx_dir_std_disambiguator(&d);
            (d, tag)
        })
        .collect();
    struct SysrootCandidate {
        lib_dir: PathBuf,
        nrx_dir: PathBuf,
        rlibs: Vec<PathBuf>,
        alloc_prefix: Option<String>,
        catch_unwind_cleanup: Option<String>,
    }
    struct SysrootLibCandidate {
        lib_dir: PathBuf,
        rlibs: Vec<PathBuf>,
        alloc_prefix: Option<String>,
        catch_unwind_cleanup: Option<String>,
        lib_tag: Option<String>,
    }
    let mut first_valid: Option<SysrootCandidate> = None;
    let mut first_lib: Option<SysrootLibCandidate> = None;
    let mut chosen: Option<SysrootCandidate> = None;
    for lib_dir in &lib_dirs {
        let rlibs = ordered_sysroot_rlibs(lib_dir);
        if rlibs.is_empty() {
            continue;
        }
        let (alloc_prefix, catch_unwind_cleanup) = load_or_discover_std_symbols(lib_dir, &config.home);
        let lib_tag = catch_unwind_cleanup
            .as_deref()
            .and_then(|s| extract_std_disambiguator(s.as_bytes()));
        if first_lib.is_none() {
            first_lib = Some(SysrootLibCandidate {
                lib_dir: lib_dir.clone(),
                rlibs: rlibs.clone(),
                alloc_prefix: alloc_prefix.clone(),
                catch_unwind_cleanup: catch_unwind_cleanup.clone(),
                lib_tag: lib_tag.clone(),
            });
        }
        if first_valid.is_none() && !nrx_tags.is_empty() {
            first_valid = Some(SysrootCandidate {
                lib_dir: lib_dir.clone(),
                nrx_dir: nrx_tags[0].0.clone(),
                rlibs: rlibs.clone(),
                alloc_prefix: alloc_prefix.clone(),
                catch_unwind_cleanup: catch_unwind_cleanup.clone(),
            });
        }
        if let Some(ref ltag) = lib_tag
            && let Some((ndir, _)) = nrx_tags.iter().find(|(_, ntag)| ntag.as_deref() == Some(ltag.as_str()))
        {
            chosen = Some(SysrootCandidate {
                lib_dir: lib_dir.clone(),
                nrx_dir: ndir.clone(),
                rlibs,
                alloc_prefix,
                catch_unwind_cleanup,
            });
            break;
        }
    }
    if chosen.is_none()
        && opts.sysroot_nrx.is_none()
        && let Some(SysrootLibCandidate {
            lib_dir,
            rlibs,
            alloc_prefix,
            catch_unwind_cleanup,
            lib_tag,
        }) = first_lib
        && find_rust_src_library_dir(&lib_dir).is_some()
    {
        let tag_label = lib_tag.as_deref().unwrap_or("native");
        let target_dir = config
            .home
            .join("sysroot-export")
            .join(format!("native-{tag_label}-v{}", nanorust_export::VERSION));
        let already = target_dir.is_dir() && nrx_dir_has_core_std(&target_dir);
        let ready = already || export_sysroot_native(&lib_dir, &target_dir).is_ok();
        if ready && nrx_dir_has_core_std(&target_dir) {
            chosen = Some(SysrootCandidate {
                lib_dir,
                nrx_dir: target_dir,
                rlibs,
                alloc_prefix,
                catch_unwind_cleanup,
            });
        }
    }
    let exact_match = chosen.is_some();
    let Some(SysrootCandidate {
        lib_dir,
        nrx_dir,
        rlibs,
        alloc_prefix,
        catch_unwind_cleanup,
    }) = chosen.or(first_valid)
    else {
        return Ok(standalone_sysroot());
    };
    Ok(SysrootPaths {
        crt: configured_linux_crt()?,
        standalone: false,
        lib_dir,
        pointer_fmt_inner: core_pointer_fmt_symbol(&rlibs),
        rlibs,
        nrx_dir: Some(nrx_dir),
        nrx_cache: OnceLock::new(),
        shared_base: OnceLock::new(),
        alloc_prefix,
        catch_unwind_cleanup,
        needs_remap: !exact_match,
        home: config.home.clone(),
        sym_map: OnceLock::new(),
    })
}

fn core_pointer_fmt_symbol(rlibs: &[PathBuf]) -> Option<String> {
    let mut symbols = BTreeSet::new();
    for path in rlibs {
        if path.file_name()?.to_str()?.starts_with("libcore-") {
            collect_rlib_defined_v0_syms(&fs::read(path).ok()?, &mut symbols);
        }
    }
    let mut matches = symbols.into_iter().filter(|name| {
        name.ends_with("4core3fmt17pointer_fmt_inner") && canonicalize_v0_sym(name) == "_RNvNtCs_4core3fmt17pointer_fmt_inner"
    });
    let symbol = matches.next()?;
    matches.next().is_none().then_some(symbol)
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
    kh.field("sysroot_meta_v2", stamp.as_bytes());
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
    let strip_macho_prefix = |s: Option<String>| -> Option<String> {
        if cfg!(target_os = "macos") {
            s.map(|mut v| {
                if v.starts_with('_') {
                    v.remove(0);
                }
                v
            })
        } else {
            s
        }
    };
    let alloc = strip_macho_prefix(find_prefix(b"11___rdl_alloc\0"));
    let cleanup = strip_macho_prefix(find_full(b"9panicking12catch_unwind7cleanup\0"));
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

fn active_toolchain_names(host: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut push = |name: &str| {
        let name = name.trim();
        if name.is_empty() {
            return;
        }
        if !out.iter().any(|existing| existing == name) {
            out.push(name.to_string());
        }
        if !name.contains('-') || name.rsplit('-').next().is_some_and(|last| last.parse::<u32>().is_ok()) {
            let host_name = format!("{name}-{host}");
            if !out.iter().any(|existing| existing == &host_name) {
                out.push(host_name);
            }
        }
    };
    if let Ok(value) = env::var("RUSTUP_TOOLCHAIN")
        && !value.is_empty()
    {
        push(&value);
    }
    let mut dir = env::current_dir().ok();
    while let Some(d) = dir {
        let toml = d.join("rust-toolchain.toml");
        if let Ok(text) = fs::read_to_string(&toml) {
            for line in text.lines() {
                let line = line.trim();
                if let Some(rest) = line.strip_prefix("channel")
                    && let Some((_, value)) = rest.split_once('=')
                {
                    let value = value.trim().trim_matches('"').trim_matches('\'');
                    push(value);
                }
            }
            break;
        }
        let plain = d.join("rust-toolchain");
        if let Ok(text) = fs::read_to_string(&plain)
            && let Some(line) = text.lines().map(str::trim).find(|l| !l.is_empty() && !l.starts_with('['))
        {
            push(line);
            break;
        }
        dir = d.parent().map(Path::to_path_buf);
    }
    let mut settings = Vec::new();
    if let Ok(rh) = env::var("RUSTUP_HOME")
        && !rh.is_empty()
    {
        settings.push(PathBuf::from(rh).join("settings.toml"));
    }
    if let Ok(home) = env::var("HOME") {
        let p = PathBuf::from(home).join(".rustup").join("settings.toml");
        if !settings.contains(&p) {
            settings.push(p);
        }
    }
    for path in settings {
        if let Ok(text) = fs::read_to_string(path) {
            for line in text.lines() {
                let line = line.trim();
                if let Some(rest) = line.strip_prefix("default_toolchain")
                    && let Some((_, value)) = rest.split_once('=')
                {
                    push(value.trim().trim_matches('"').trim_matches('\''));
                }
            }
        }
    }
    out
}

fn find_sysroot_lib_dirs(explicit: Option<&Path>, host: &str) -> Vec<PathBuf> {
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
    let mut out: Vec<PathBuf> = Vec::new();
    let mut seen: HashSet<PathBuf> = HashSet::new();
    let mut push_unique = |p: PathBuf| {
        if seen.insert(p.clone()) {
            out.push(p);
        }
    };
    if let Some(p) = explicit {
        if let Some(found) = resolve_candidate(p) {
            push_unique(found);
        }
        return out;
    }
    let mut tc_dirs: Vec<PathBuf> = Vec::new();
    for var in ["NANORUST_SYSROOT", "NANORUST_CACHED_SYSROOT"] {
        if let Ok(val) = env::var(var)
            && !val.is_empty()
        {
            let raw = Path::new(&val);
            if let Some(found) = resolve_candidate(raw) {
                push_unique(found);
            }
            for anc in raw.ancestors() {
                if anc.file_name().and_then(|n| n.to_str()) == Some("toolchains") {
                    tc_dirs.push(anc.to_path_buf());
                    break;
                }
            }
        }
    }
    if let Ok(rh) = env::var("RUSTUP_HOME")
        && !rh.is_empty()
    {
        tc_dirs.push(PathBuf::from(rh).join("toolchains"));
    }
    if let Ok(home) = env::var("HOME") {
        tc_dirs.push(PathBuf::from(home).join(".rustup").join("toolchains"));
    }
    let path_has_existing_dir = env::var_os("PATH")
        .map(|p| env::split_paths(&p).any(|d| !d.as_os_str().is_empty() && d.is_dir()))
        .unwrap_or(false);
    let has_explicit_home = env::var("NANORUST_HOME").is_ok_and(|v| !v.is_empty()) || env::var("RUSTUP_HOME").is_ok_and(|v| !v.is_empty());
    if path_has_existing_dir || has_explicit_home {
        tc_dirs.push(PathBuf::from("/opt/hand-tools/.rustup/toolchains"));
    }
    let mut visited_tc: HashSet<PathBuf> = HashSet::new();
    let preferred = active_toolchain_names(host);
    for tc_dir in &tc_dirs {
        for name in &preferred {
            if let Some(found) = resolve_candidate(&tc_dir.join(name)) {
                push_unique(found);
            }
        }
    }
    for tc_dir in tc_dirs {
        if !visited_tc.insert(tc_dir.clone()) {
            continue;
        }
        if let Ok(entries) = fs::read_dir(&tc_dir) {
            let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            dirs.sort();
            for d in dirs.into_iter().rev() {
                if let Some(found) = resolve_candidate(&d) {
                    push_unique(found);
                }
            }
        }
    }
    out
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

fn find_sysroot_nrx_dirs(explicit: Option<&Path>, config: &Config) -> Vec<PathBuf> {
    let has_core_std = nrx_dir_has_core_std;
    let mut out: Vec<PathBuf> = Vec::new();
    let mut seen: HashSet<PathBuf> = HashSet::new();
    let mut push_unique = |p: PathBuf| {
        if seen.insert(p.clone()) {
            out.push(p);
        }
    };
    if let Some(p) = explicit {
        if has_core_std(p) {
            push_unique(p.to_path_buf());
        }
        return out;
    }
    if let Ok(val) = env::var("NANORUST_SYSROOT_NRX")
        && !val.is_empty()
    {
        let p = PathBuf::from(val);
        if has_core_std(&p) {
            push_unique(p);
        }
    }
    let mut push_base = |base: &Path| {
        if let Ok(entries) = fs::read_dir(base) {
            let mut dirs: Vec<PathBuf> = entries
                .flatten()
                .map(|e| e.path())
                .filter(|p| !p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with('.')) && has_core_std(p))
                .collect();
            dirs.sort();
            for d in dirs.into_iter().rev() {
                push_unique(d);
            }
        }
    };
    let base = config.home.join("sysroot-export");
    push_base(&base);
    let custom_home = env::var("NANORUST_HOME").is_ok_and(|v| !v.is_empty());
    if !custom_home && let Ok(home) = env::var("HOME") {
        let fallback = PathBuf::from(home).join(".nanorust").join("sysroot-export");
        if fallback != base {
            push_base(&fallback);
        }
    }
    out
}

fn find_sysroot_nrx_dir(explicit: Option<&Path>, config: &Config) -> Option<PathBuf> {
    find_sysroot_nrx_dirs(explicit, config).into_iter().next()
}

fn compiler_exe_fingerprint() -> &'static str {
    static FINGERPRINT: OnceLock<String> = OnceLock::new();
    FINGERPRINT
        .get_or_init(|| {
            let cache_path = crate::config::nanorust_home().join("exe-fingerprint-v1.cache");
            if let Ok(exe) = env::current_exe() {
                let resolved = fs::canonicalize(&exe).unwrap_or(exe);
                if let Ok(m) = fs::metadata(&resolved) {
                    let key_line = format!(
                        "{}|{}|{}|{}|{}|{}",
                        resolved.to_string_lossy(),
                        m.ino(),
                        m.len(),
                        m.mtime(),
                        m.mtime_nsec(),
                        host_triple()
                    );
                    if let Ok(cached) = fs::read_to_string(&cache_path)
                        && let Some((k, hex)) = cached.trim().rsplit_once('|')
                        && k == key_line
                        && hex.len() == 64
                    {
                        return hex.to_string();
                    }
                    let mut h = Hasher::new();
                    h.field("compiler_exe_v1", host_triple().as_bytes());
                    if let Ok(bytes) = fs::read(&resolved) {
                        h.field("exe_bytes", &bytes);
                    } else {
                        h.field("exe_len", &m.len().to_le_bytes());
                        h.field("exe_mt", &m.mtime().to_le_bytes());
                        h.field("exe_mtn", &m.mtime_nsec().to_le_bytes());
                    }
                    let hex = h.finish().hex();
                    if let Some(parent) = cache_path.parent() {
                        let _ = fs::create_dir_all(parent);
                    }
                    let entry = format!("{key_line}|{hex}");
                    let _ = write_atomic(&cache_path, entry.as_bytes(), 0o644);
                    return hex;
                }
            }
            let mut h = Hasher::new();
            h.field("compiler_exe_v1", host_triple().as_bytes());
            h.finish().hex()
        })
        .as_str()
}

fn resolve_c_tool(env_var: &str, candidates: &[&str]) -> Option<String> {
    if let Ok(val) = env::var(env_var)
        && !val.is_empty()
    {
        return Some(val);
    }
    let path_var = env::var_os("PATH")?;
    let mut dirs: Vec<PathBuf> = env::split_paths(&path_var)
        .filter(|d| !d.as_os_str().is_empty() && d.is_dir())
        .collect();
    if dirs.is_empty() {
        return None;
    }
    for extra in ["/usr/bin", "/bin"] {
        let p = PathBuf::from(extra);
        if p.is_dir() && !dirs.contains(&p) {
            dirs.push(p);
        }
    }
    for name in candidates {
        for dir in &dirs {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand.to_string_lossy().into_owned());
            }
        }
    }
    None
}

fn nrx_path_has_current_schema(path: &Path) -> bool {
    let Ok(mut file) = fs::File::open(path) else {
        return false;
    };
    let mut header = [0u8; 12];
    file.read_exact(&mut header).is_ok() && nanorust_export::schema_header_ok(&header)
}

fn nrx_dir_has_core_std(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };
    let mut has_core = false;
    let mut has_std = false;
    for e in entries.flatten() {
        if let Some(n) = e.file_name().to_str()
            && n.ends_with(".nrx")
        {
            if !nrx_path_has_current_schema(&e.path()) {
                return false;
            }
            if n.starts_with("core-") || n == "core.nrx" {
                has_core = true;
            }
            if n.starts_with("std-") || n == "std.nrx" {
                has_std = true;
            }
        }
    }
    has_core && has_std
}

fn find_rust_src_library_dir(lib_dir: &Path) -> Option<PathBuf> {
    if let Ok(val) = env::var("NANORUST_RUST_SRC")
        && !val.is_empty()
    {
        let p = PathBuf::from(val);
        if p.join("core/src/lib.rs").is_file() {
            return Some(p);
        }
        let lib = p.join("library");
        if lib.join("core/src/lib.rs").is_file() {
            return Some(lib);
        }
    }
    for anc in lib_dir.ancestors().take(5) {
        let cand = anc.join("src").join("rust").join("library");
        if cand.join("core/src/lib.rs").is_file() {
            return Some(cand);
        }
    }
    let mut tc_dirs = Vec::new();
    if let Ok(rh) = env::var("RUSTUP_HOME")
        && !rh.is_empty()
    {
        tc_dirs.push(PathBuf::from(rh).join("toolchains"));
    }
    if let Ok(home) = env::var("HOME") {
        tc_dirs.push(PathBuf::from(home).join(".rustup").join("toolchains"));
    }
    let path_has_existing_dir = env::var_os("PATH")
        .map(|p| env::split_paths(&p).any(|d| !d.as_os_str().is_empty() && d.is_dir()))
        .unwrap_or(false);
    let has_explicit_home = env::var("NANORUST_HOME").is_ok_and(|v| !v.is_empty()) || env::var("RUSTUP_HOME").is_ok_and(|v| !v.is_empty());
    if path_has_existing_dir || has_explicit_home {
        tc_dirs.push(PathBuf::from("/opt/hand-tools/.rustup/toolchains"));
    }
    for tc_dir in tc_dirs {
        if let Ok(entries) = fs::read_dir(&tc_dir) {
            let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            dirs.sort();
            for d in dirs.into_iter().rev() {
                let cand = d.join("lib").join("rustlib").join("src").join("rust").join("library");
                if cand.join("core/src/lib.rs").is_file() {
                    return Some(cand);
                }
            }
        }
    }
    None
}

fn find_sysroot_rlib_named(lib_dir: &Path, krate: &str) -> Option<(PathBuf, String)> {
    let prefix = format!("lib{krate}-");
    let mut matches: Vec<PathBuf> = fs::read_dir(lib_dir)
        .ok()?
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with(&prefix) && n.ends_with(".rlib"))
        })
        .collect();
    matches.sort();
    let path = matches.into_iter().next()?;
    let fname = path.file_name()?.to_str()?;
    let hash = fname.strip_prefix(&prefix)?.strip_suffix(".rlib")?.to_string();
    Some((path, hash))
}

fn find_rust_src_vendor_root(lib_root: &Path, prefix: &str) -> Option<PathBuf> {
    let direct = lib_root.join(prefix).join("src").join("lib.rs");
    if direct.is_file() {
        return Some(direct);
    }
    let vendor = lib_root.join("vendor");
    let mut dirs: Vec<PathBuf> = fs::read_dir(vendor)
        .ok()?
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.is_dir() && p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with(prefix)))
        .collect();
    dirs.sort();
    for d in dirs.into_iter().rev() {
        let cand = d.join("src").join("lib.rs");
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn export_one_sysroot_crate_native(
    crate_name: &str,
    root_path: &Path,
    edition: Edition,
    cfg: &[(String, Option<String>)],
    deps: Vec<&'static [u8]>,
    extern_aliases: &BTreeMap<String, String>,
    rlib_bytes: &[u8],
    extra_rlib_bytes: &[&[u8]],
    inherited_macros: &[(String, String, String)],
    exported_macros_out: &mut Vec<(String, String, String)>,
) -> Result<Vec<u8>, String> {
    let raw_root = fs::read_to_string(root_path).map_err(|e| format!("read {}: {e}", root_path.display()))?;
    let source = nanorust_front::program::normalize_sysroot_source(&raw_root);
    let mut env_vars = BTreeMap::new();
    env_vars.insert("CARGO_PKG_NAME".to_string(), crate_name.to_string());
    env_vars.insert("CARGO_PKG_VERSION".to_string(), "0.0.0".to_string());
    if let Some(dir) = root_path.parent().and_then(|p| p.parent()).and_then(|p| p.to_str()) {
        env_vars.insert("CARGO_MANIFEST_DIR".to_string(), dir.to_string());
    }
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    for (ecrate, emod, etext) in inherited_macros {
        macro_lib.add_crate_source_edition(ecrate, emod, etext, edition);
    }
    let mut raw_sources: Vec<(PathBuf, String)> = Vec::new();
    if let Some(root_dir) = root_path.parent() {
        let mut stack = vec![root_dir.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = fs::read_dir(&dir) else {
                continue;
            };
            let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            paths.sort();
            for p in paths {
                if p.is_dir() {
                    let skip = p
                        .file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| n == "tests" || n == "benches");
                    if !skip {
                        stack.push(p);
                    }
                } else if p.extension().and_then(|e| e.to_str()) == Some("rs")
                    && !p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.contains("tests"))
                    && let Ok(raw_text) = fs::read_to_string(&p)
                {
                    let text = nanorust_front::program::normalize_sysroot_source(&raw_text);
                    if text.contains("macro_rules!") {
                        let rel = p.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                        let module = nanorust_syntax::expand::module_of(rel);
                        macro_lib.add_crate_source_edition("crate", &module, &text, edition);
                        macro_lib.add_crate_source_edition("crate", "", &text, edition);
                        macro_lib.add_crate_source_edition(crate_name, &module, &text, edition);
                        exported_macros_out.push((crate_name.to_string(), module, text.clone()));
                    }
                    if p != root_path {
                        raw_sources.push((p, text));
                    }
                }
            }
        }
    }
    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let disk_read = |p: &str| -> Option<Vec<u8>> {
        let bytes = fs::read(p).ok()?;
        if p.ends_with(".rs")
            && let Ok(s) = std::str::from_utf8(&bytes)
        {
            return Some(nanorust_front::program::normalize_sysroot_source(s).into_bytes());
        }
        Some(bytes)
    };
    let menv = MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };
    let root_str = root_path.to_string_lossy().into_owned();
    let root_sf = expand_file_with_library(&root_str, &source, edition, true, Some(cfg), &menv, lib_ref);

    let mut preloaded: HashMap<PathBuf, SourceFile> = HashMap::with_capacity(raw_sources.len());
    if !raw_sources.is_empty() {
        let max_workers = nanorust_front::program::max_threads();
        let workers = if raw_sources.len() < 2 || max_workers < 2 {
            1
        } else {
            max_workers.min(raw_sources.len())
        };
        if workers <= 1 {
            for (p, text) in raw_sources {
                let path_str = p.to_string_lossy().into_owned();
                let sf = expand_file_with_library(&path_str, &text, edition, true, Some(cfg), &menv, lib_ref);
                preloaded.insert(p, sf);
            }
        } else {
            let pool_workers =
                nanorust_front::pool::workers_for_cap(raw_sources.len(), nanorust_front::pool::MIN_ITEMS_PER_WORKER_PARSE, workers);
            let mut order: Vec<(usize, usize)> = raw_sources.iter().enumerate().map(|(i, (_, t))| (i, t.len())).collect();
            order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            let next = std::sync::atomic::AtomicUsize::new(0);
            let mut slots: Vec<Option<(PathBuf, SourceFile)>> = (0..raw_sources.len()).map(|_| None).collect();
            let mut results: Vec<Vec<(usize, PathBuf, SourceFile)>> = (0..pool_workers).map(|_| Vec::new()).collect();
            nanorust_front::pool::run_workers_mut(&mut results, |_, out| {
                let mod_read = |p: &str| -> Option<Vec<u8>> {
                    let bytes = fs::read(p).ok()?;
                    if p.ends_with(".rs")
                        && let Ok(s) = std::str::from_utf8(&bytes)
                    {
                        return Some(nanorust_front::program::normalize_sysroot_source(s).into_bytes());
                    }
                    Some(bytes)
                };
                let mod_env = MacroEnv {
                    env: Some(&env_vars),
                    read_file: Some(&mod_read),
                };
                loop {
                    let pos = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if pos >= order.len() {
                        break;
                    }
                    let slot_idx = order[pos].0;
                    let (p, text) = &raw_sources[slot_idx];
                    let path_str = p.to_string_lossy().into_owned();
                    let sf = expand_file_with_library(&path_str, text, edition, true, Some(cfg), &mod_env, lib_ref);
                    out.push((slot_idx, p.clone(), sf));
                }
            });
            for batch in results {
                for (slot_idx, p, sf) in batch {
                    slots[slot_idx] = Some((p, sf));
                }
            }
            for (p, sf) in slots.into_iter().flatten() {
                preloaded.insert(p, sf);
            }
        }
    }

    let cfg_vec = cfg.to_vec();
    let env_clone = env_vars.clone();
    let mut load = |parent: &str, name: &str, _: &str| -> Option<SourceFile> {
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
            if let Ok(canon) = fs::canonicalize(&candidate)
                && let Some(sf) = preloaded.remove(&canon)
            {
                return Some(sf);
            }
            if let Ok(raw_text) = fs::read_to_string(&candidate) {
                let text = nanorust_front::program::normalize_sysroot_source(&raw_text);
                let path_str = candidate.to_string_lossy().into_owned();
                let mod_read = |p: &str| -> Option<Vec<u8>> {
                    let bytes = fs::read(p).ok()?;
                    if p.ends_with(".rs")
                        && let Ok(s) = std::str::from_utf8(&bytes)
                    {
                        return Some(nanorust_front::program::normalize_sysroot_source(s).into_bytes());
                    }
                    Some(bytes)
                };
                let mod_env = MacroEnv {
                    env: Some(&env_clone),
                    read_file: Some(&mod_read),
                };
                return Some(expand_file_with_library(
                    &path_str,
                    &text,
                    edition,
                    true,
                    Some(&cfg_vec),
                    &mod_env,
                    lib_ref,
                ));
            }
        }
        None
    };

    let config = ColdConfig {
        crate_name: crate_name.to_string(),
        cfg: Some(cfg.to_vec()),
        overflow_checks: true,
        panic_symbols: BTreeMap::new(),
        workspace_deps: Vec::new(),
    };
    let mut built = nanorust_front::program::build_crate_signatures_only(root_sf, &mut load, deps, config, extern_aliases)
        .map_err(|e| format!("{crate_name}: {e:?}"))?;
    Ok(nanorust_front::program::emit_sysroot_nrx(
        &mut built,
        crate_name,
        rlib_bytes,
        extra_rlib_bytes,
    ))
}

fn export_sysroot_native(lib_dir: &Path, out_dir: &Path) -> Result<(), String> {
    let lib_dir = lib_dir.to_path_buf();
    let out_dir = out_dir.to_path_buf();
    std::thread::Builder::new()
        .name("export-sysroot-native".to_string())
        .stack_size(nanorust_front::pool::WORKER_STACK_BYTES_MAX)
        .spawn(move || export_sysroot_native_inner(&lib_dir, &out_dir))
        .map_err(|e| format!("spawn export-sysroot-native: {e}"))?
        .join()
        .unwrap_or_else(|_| Err("export-sysroot-native thread panicked".to_string()))
}

fn export_sysroot_native_inner(lib_dir: &Path, out_dir: &Path) -> Result<(), String> {
    let rust_src =
        find_rust_src_library_dir(lib_dir).ok_or_else(|| format!("cannot locate rust-src library dir for {}", lib_dir.display()))?;
    let cfg = nanorust_front::program::default_sysroot_cfg(env::consts::OS, env::consts::FAMILY, env::consts::ARCH);

    let (core_rlib_path, core_hash) =
        find_sysroot_rlib_named(lib_dir, "core").ok_or_else(|| format!("libcore-*.rlib not found in {}", lib_dir.display()))?;
    let (alloc_rlib_path, alloc_hash) =
        find_sysroot_rlib_named(lib_dir, "alloc").ok_or_else(|| format!("liballoc-*.rlib not found in {}", lib_dir.display()))?;
    let (std_rlib_path, std_hash) =
        find_sysroot_rlib_named(lib_dir, "std").ok_or_else(|| format!("libstd-*.rlib not found in {}", lib_dir.display()))?;

    let core_rlib = fs::read(&core_rlib_path).map_err(|e| format!("read {}: {e}", core_rlib_path.display()))?;
    let alloc_rlib = fs::read(&alloc_rlib_path).map_err(|e| format!("read {}: {e}", alloc_rlib_path.display()))?;
    let std_rlib = fs::read(&std_rlib_path).map_err(|e| format!("read {}: {e}", std_rlib_path.display()))?;
    let addr2line_rlib = find_sysroot_rlib_named(lib_dir, "addr2line")
        .and_then(|(p, _)| fs::read(&p).ok())
        .unwrap_or_default();
    let mut core_extra_rlibs: Vec<&[u8]> = vec![&alloc_rlib, &std_rlib];
    if !addr2line_rlib.is_empty() {
        core_extra_rlibs.push(&addr2line_rlib);
    }

    let mut inherited_macros: Vec<(String, String, String)> = Vec::new();
    let mut core_macros = Vec::new();
    let empty_aliases = BTreeMap::new();

    let core_nrx = export_one_sysroot_crate_native(
        "core",
        &rust_src.join("core/src/lib.rs"),
        Edition::E2024,
        &cfg,
        Vec::new(),
        &empty_aliases,
        &core_rlib,
        &core_extra_rlibs,
        &inherited_macros,
        &mut core_macros,
    )?;
    inherited_macros.extend(core_macros);
    let core_static: &'static [u8] = Box::leak(core_nrx.clone().into_boxed_slice());

    let mut alloc_macros = Vec::new();
    let alloc_nrx = export_one_sysroot_crate_native(
        "alloc",
        &rust_src.join("alloc/src/lib.rs"),
        Edition::E2024,
        &cfg,
        vec![core_static],
        &empty_aliases,
        &alloc_rlib,
        &[],
        &inherited_macros,
        &mut alloc_macros,
    )?;
    inherited_macros.extend(alloc_macros);
    let alloc_static: &'static [u8] = Box::leak(alloc_nrx.clone().into_boxed_slice());

    let mut std_deps: Vec<&'static [u8]> = vec![core_static, alloc_static];
    let mut extra_nrx_files: Vec<(String, Vec<u8>)> = Vec::new();

    if let Ok(libc_nrx) = nanorust_front::program::export_sysroot_libc_shim(core_static, &cfg) {
        let libc_hash = find_sysroot_rlib_named(lib_dir, "libc")
            .map(|(_, h)| h)
            .unwrap_or_else(|| "0000000000000000".to_string());
        let libc_static: &'static [u8] = Box::leak(libc_nrx.clone().into_boxed_slice());
        std_deps.push(libc_static);
        extra_nrx_files.push((format!("libc-{libc_hash}.nrx"), libc_nrx));
    }

    if let Some(hb_root) = find_rust_src_vendor_root(&rust_src, "hashbrown") {
        let mut hb_cfg = cfg.clone();
        hb_cfg.push(("feature".to_string(), Some("rustc-dep-of-std".to_string())));
        hb_cfg.push(("feature".to_string(), Some("rustc-internal-api".to_string())));
        hb_cfg.push(("feature".to_string(), Some("nightly".to_string())));
        hb_cfg.push(("feature".to_string(), Some("core".to_string())));
        hb_cfg.push(("feature".to_string(), Some("alloc".to_string())));
        let mut hb_macros = Vec::new();
        let (hb_rlib, hb_hash) = match find_sysroot_rlib_named(lib_dir, "hashbrown") {
            Some((p, h)) => (fs::read(&p).unwrap_or_default(), h),
            None => (Vec::new(), "0000000000000000".to_string()),
        };
        if let Ok(hb_nrx) = export_one_sysroot_crate_native(
            "hashbrown",
            &hb_root,
            Edition::E2024,
            &hb_cfg,
            vec![core_static, alloc_static],
            &empty_aliases,
            &hb_rlib,
            &[],
            &inherited_macros,
            &mut hb_macros,
        ) {
            let hb_static: &'static [u8] = Box::leak(hb_nrx.clone().into_boxed_slice());
            std_deps.push(hb_static);
            extra_nrx_files.push((format!("hashbrown-{hb_hash}.nrx"), hb_nrx));
        }
    }

    let mut std_aliases = BTreeMap::new();
    std_aliases.insert("alloc_crate".to_string(), "alloc".to_string());
    let mut std_macros = Vec::new();
    let std_nrx = export_one_sysroot_crate_native(
        "std",
        &rust_src.join("std/src/lib.rs"),
        Edition::E2024,
        &cfg,
        std_deps,
        &std_aliases,
        &std_rlib,
        &[&alloc_rlib],
        &inherited_macros,
        &mut std_macros,
    )?;

    let parent = out_dir.parent().unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    let tmp_dir = parent.join(format!(
        ".{}.tmp.{}",
        out_dir.file_name().and_then(|n| n.to_str()).unwrap_or("sysroot"),
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).map_err(|e| format!("mkdir {}: {e}", tmp_dir.display()))?;
    fs::write(tmp_dir.join(format!("core-{core_hash}.nrx")), &core_nrx).map_err(|e| format!("write core.nrx: {e}"))?;
    fs::write(tmp_dir.join(format!("alloc-{alloc_hash}.nrx")), &alloc_nrx).map_err(|e| format!("write alloc.nrx: {e}"))?;
    fs::write(tmp_dir.join(format!("std-{std_hash}.nrx")), &std_nrx).map_err(|e| format!("write std.nrx: {e}"))?;
    for (fname, bytes) in extra_nrx_files {
        fs::write(tmp_dir.join(fname), &bytes).map_err(|e| format!("write extra nrx: {e}"))?;
    }
    if !nrx_dir_has_core_std(out_dir) && fs::rename(&tmp_dir, out_dir).is_err() && !nrx_dir_has_core_std(out_dir) {
        if out_dir.exists() {
            let _ = fs::remove_dir_all(out_dir);
        }
        if fs::rename(&tmp_dir, out_dir).is_err() && !nrx_dir_has_core_std(out_dir) {
            let _ = fs::remove_dir_all(&tmp_dir);
            return Err(format!("rename {} -> {} failed", tmp_dir.display(), out_dir.display()));
        }
    }
    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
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
    if let Some(symbol) = &sysroot.pointer_fmt_inner {
        map.insert(
            "core::fmt::pointer_fmt_inner".to_string(),
            (
                symbol.clone(),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::I64, nanorust_ir::Type::Ptr], &[nanorust_ir::Type::I8]),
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
    h.field("alloc_shim_v2", prefix.as_bytes());
    h.field("target_features", &host_target_features().to_le_bytes());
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
            target_features: host_target_features(),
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
            target_features: host_target_features(),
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
            target_features: host_target_features(),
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
        target_features: host_target_features(),
        inline: nanorust_ir::InlineHint::None,
        cold: false,
        body: Some(builder.finish()),
    });
    let obj = nanorust_front::patch::compile_host_object_with_opt(&module, false)?;
    write_atomic(&path, &obj, 0o644)?;
    Ok(path)
}

const MAIN_SRET_SLOT_BYTES: u32 = 4096;

fn wrap_void_main_for_bin(module: &mut nanorust_ir::Module) {
    let Some(main_idx) = module
        .funcs
        .iter()
        .position(|f| f.name == "main" && f.linkage == nanorust_ir::Linkage::Export && f.body.is_some())
    else {
        return;
    };
    let sret_main = match module.funcs[FuncId::new(main_idx)].sig.params.as_slice() {
        [] => false,
        [param] if param.kind == nanorust_ir::ParamKind::Sret => true,
        _ => return,
    };
    let ret_tys: Vec<nanorust_ir::Type> = module.funcs[FuncId::new(main_idx)].sig.returns.iter().map(|p| p.ty).collect();
    if ret_tys.len() == 1 && ret_tys[0] == nanorust_ir::Type::I32 {
        return;
    }
    let tag_pair = ret_tys.len() == 2
        && matches!(
            ret_tys[0],
            nanorust_ir::Type::I8 | nanorust_ir::Type::I16 | nanorust_ir::Type::I32 | nanorust_ir::Type::I64 | nanorust_ir::Type::Ptr
        );
    let tag_ptr = ret_tys.len() == 1 && ret_tys[0] == nanorust_ir::Type::Ptr;
    let supported = if sret_main {
        ret_tys.is_empty()
    } else {
        ret_tys.is_empty() || (ret_tys.len() == 1 && ret_tys[0] == nanorust_ir::Type::I8) || tag_pair || tag_ptr
    };
    if !supported {
        return;
    }
    module.funcs[FuncId::new(main_idx)].name = "__nanorust_user_main".to_string();
    module.funcs[FuncId::new(main_idx)].linkage = nanorust_ir::Linkage::Local;
    let user_main_id = nanorust_ir::FuncId::new(main_idx);
    let wrapper_sig = nanorust_ir::Signature::new(&[], &[nanorust_ir::Type::I32]);
    let mut builder = nanorust_ir::FunctionBuilder::new(&wrapper_sig);
    if sret_main {
        let slot = builder.create_slot(MAIN_SRET_SLOT_BYTES, 16);
        let out = builder.stack_addr(slot, 0);
        builder.call(user_main_id, &[out], &[]);
        let tag = builder.load(nanorust_ir::Type::I8, nanorust_ir::MemFlags::aligned(1), out, 0);
        let zero8 = builder.iconst(nanorust_ir::Type::I8, 0);
        let failed = builder.icmp(nanorust_ir::IntCC::Ne, tag, zero8);
        let code32 = builder.cast(nanorust_ir::CastOp::Zext, nanorust_ir::Type::I32, failed);
        builder.ret(&[code32]);
    } else if tag_pair {
        let tag_ty = ret_tys[0];
        let rets = builder.call(user_main_id, &[], &[tag_ty, ret_tys[1]]);
        let zero = builder.iconst(tag_ty, 0);
        let failed = builder.icmp(nanorust_ir::IntCC::Ne, rets[0], zero);
        let code32 = builder.cast(nanorust_ir::CastOp::Zext, nanorust_ir::Type::I32, failed);
        builder.ret(&[code32]);
    } else if tag_ptr {
        let ptr = builder.call(user_main_id, &[], &[nanorust_ir::Type::Ptr])[0];
        let zero = builder.iconst(nanorust_ir::Type::Ptr, 0);
        let failed = builder.icmp(nanorust_ir::IntCC::Ne, ptr, zero);
        let code32 = builder.cast(nanorust_ir::CastOp::Zext, nanorust_ir::Type::I32, failed);
        builder.ret(&[code32]);
    } else if ret_tys.is_empty() {
        builder.call(user_main_id, &[], &[]);
        let zero = builder.iconst(nanorust_ir::Type::I32, 0);
        builder.ret(&[zero]);
    } else {
        let code8 = builder.call(user_main_id, &[], &[nanorust_ir::Type::I8])[0];
        let code32 = builder.cast(nanorust_ir::CastOp::Zext, nanorust_ir::Type::I32, code8);
        builder.ret(&[code32]);
    }
    module.funcs.push(nanorust_ir::Function {
        name: "main".to_string(),
        sig: wrapper_sig,
        linkage: nanorust_ir::Linkage::Export,
        visibility: nanorust_ir::Visibility::Default,
        target_features: host_target_features(),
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

pub(crate) fn default_host_cfg() -> Vec<(String, Option<String>)> {
    let mut cfg = Vec::new();
    if cfg!(target_os = "linux") {
        cfg.push(("unix".to_string(), None));
        cfg.push(("target_os".to_string(), Some("linux".to_string())));
        cfg.push(("target_family".to_string(), Some("unix".to_string())));
        cfg.push(("target_env".to_string(), Some("gnu".to_string())));
        cfg.push(("target_vendor".to_string(), Some("unknown".to_string())));
    } else if cfg!(target_os = "macos") {
        cfg.push(("unix".to_string(), None));
        cfg.push(("target_os".to_string(), Some("macos".to_string())));
        cfg.push(("target_family".to_string(), Some("unix".to_string())));
        cfg.push(("target_env".to_string(), Some(String::new())));
        cfg.push(("target_vendor".to_string(), Some("apple".to_string())));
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

fn collect_rs_files_for_target(dir: &Path, root: &Path, kind: TargetKind, root_src: &str, out: &mut Vec<(PathBuf, String)>) {
    let root_name = root.file_name().and_then(|n| n.to_str()).unwrap_or("");
    let parent_name = dir.file_name().and_then(|n| n.to_str()).unwrap_or("");
    if kind == TargetKind::Bin && parent_name == "bin" && root_name != "main.rs" {
        if let Some(stem) = root.file_stem().and_then(|s| s.to_str()) {
            let sub = dir.join(stem);
            if sub.is_dir() {
                collect_rs_files(&sub, root, out);
            }
        }
        return;
    }
    let skip_main = kind == TargetKind::Lib && root_name == "lib.rs" && !root_src.contains("mod main");
    let skip_lib = kind == TargetKind::Bin && root_name == "main.rs" && !root_src.contains("mod lib");
    let skip_bin_dir = (kind == TargetKind::Lib && root_name == "lib.rs" && !root_src.contains("mod bin"))
        || (kind == TargetKind::Bin && root_name == "main.rs" && !root_src.contains("mod bin"));
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(entries) = fs::read_dir(&d) else {
            continue;
        };
        let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        paths.sort();
        for p in paths {
            if p.is_dir() {
                if d == dir && skip_bin_dir && p.file_name().and_then(|n| n.to_str()) == Some("bin") {
                    continue;
                }
                stack.push(p);
            } else if p != root && p.extension().and_then(|e| e.to_str()) == Some("rs") {
                if d == dir {
                    let fname = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
                    if (skip_main && fname == "main.rs") || (skip_lib && fname == "lib.rs") {
                        continue;
                    }
                }
                if let Ok(text) = fs::read_to_string(&p) {
                    out.push((p, text));
                }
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
    ws_dir = fs::canonicalize(&ws_dir).unwrap_or(ws_dir);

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
                if !excluded.iter().any(|ex| canon == *ex || canon.starts_with(ex)) && canon.join("Cargo.toml").is_file() {
                    members.push(canon);
                }
            }
        }
        for wspec in ws_manifest.deps.values() {
            if let Some(rel) = &wspec.path {
                let dir = ws_dir.join(rel);
                if dir.join("Cargo.toml").is_file() {
                    let canon = fs::canonicalize(&dir).unwrap_or(dir);
                    if canon.starts_with(&ws_dir)
                        && !excluded.iter().any(|ex| canon == *ex || canon.starts_with(ex))
                        && !members.contains(&canon)
                    {
                        members.push(canon);
                    }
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

fn find_owning_workspace(
    dir: &Path,
    root_ws_root: &Path,
    root_ws_manifest: &WorkspaceManifest,
    ws_cache: &mut HashMap<PathBuf, Option<(PathBuf, WorkspaceManifest)>>,
) -> Option<(PathBuf, WorkspaceManifest)> {
    let mut cur = dir.to_path_buf();
    let stop_at_root = dir.starts_with(root_ws_root);
    loop {
        if cur == root_ws_root {
            return Some((root_ws_root.to_path_buf(), root_ws_manifest.clone()));
        }
        if let Some(cached) = ws_cache.get(&cur) {
            if cached.is_some() {
                return cached.clone();
            }
        } else {
            let cand = cur.join("Cargo.toml");
            let found = if cand.is_file()
                && let Ok(text) = fs::read_to_string(&cand)
            {
                let parsed = parse_workspace_manifest(&text);
                if parsed.has_workspace { Some((cur.clone(), parsed)) } else { None }
            } else {
                None
            };
            ws_cache.insert(cur.clone(), found.clone());
            if found.is_some() {
                return found;
            }
        }
        if let Some(fname) = cur.file_name().and_then(|s| s.to_str())
            && matches!(fname, "src" | "checkouts")
            && cur
                .parent()
                .and_then(|p| p.file_name())
                .and_then(|s| s.to_str())
                .is_some_and(|p| matches!(p, "registry" | "git"))
        {
            return None;
        }
        if !cur.pop() {
            return None;
        }
        if stop_at_root && !cur.starts_with(root_ws_root) {
            return Some((root_ws_root.to_path_buf(), root_ws_manifest.clone()));
        }
    }
}

fn inherit_dep_from_workspace(
    dep: &mut DepSpec,
    pkg_dir: &Path,
    ws_root: &Path,
    ws: &WorkspaceManifest,
    fallback_ws: Option<(&Path, &WorkspaceManifest)>,
) {
    if dep.workspace {
        let target_name = dep.package.as_deref().unwrap_or(&dep.dep_key);
        let found = ws
            .deps
            .get(&dep.dep_key)
            .or_else(|| ws.deps.get(target_name))
            .map(|w| (ws_root, w))
            .or_else(|| fallback_ws.and_then(|(fr, fw)| fw.deps.get(&dep.dep_key).or_else(|| fw.deps.get(target_name)).map(|w| (fr, w))));
        if let Some((wr, wspec)) = found {
            if dep.package.is_none() {
                dep.package = wspec.package.clone();
            }
            if dep.path.is_none()
                && dep.resolved_path.is_none()
                && let Some(wp) = &wspec.path
            {
                dep.resolved_path = Some(wr.join(wp));
            }
            if dep.version.is_none() {
                dep.version = wspec.version.clone();
            }
            if dep.git.is_none() {
                dep.git = wspec.git.clone();
                if dep.rev.is_none() {
                    dep.rev = wspec.rev.clone();
                }
                if dep.branch.is_none() {
                    dep.branch = wspec.branch.clone();
                }
                if dep.tag.is_none() {
                    dep.tag = wspec.tag.clone();
                }
            }
            dep.default_features = match (wspec.default_features, dep.default_features) {
                (Some(false), Some(true)) => Some(true),
                (Some(false), _) => Some(false),
                (_, Some(false)) => Some(false),
                _ => Some(true),
            };
            for wf in &wspec.features {
                if !dep.features.contains(wf) {
                    dep.features.push(wf.clone());
                }
            }
        }
    }
    if dep.resolved_path.is_none()
        && let Some(rel) = &dep.path
    {
        dep.resolved_path = Some(pkg_dir.join(rel));
    }
}

fn resolve_package(
    dir: &Path,
    manifest_path: &Path,
    mut pm: PackageManifest,
    ws_root: &Path,
    ws: &WorkspaceManifest,
    fallback_ws: Option<(&Path, &WorkspaceManifest)>,
    is_workspace_member: bool,
) -> ResolvedPackage {
    let edition = if pm.edition_workspace {
        ws.edition
            .or_else(|| fallback_ws.and_then(|(_, fw)| fw.edition))
            .unwrap_or(Edition::E2021)
    } else {
        pm.edition.unwrap_or(Edition::E2015)
    };
    let version = if pm.version_workspace || pm.version.is_empty() {
        ws.version
            .clone()
            .or_else(|| fallback_ws.and_then(|(_, fw)| fw.version.clone()))
            .unwrap_or_else(|| "0.1.0".to_string())
    } else {
        pm.version
    };

    for dep in &mut pm.deps {
        inherit_dep_from_workspace(dep, dir, ws_root, ws, fallback_ws);
    }
    for bdep in &mut pm.build_deps {
        inherit_dep_from_workspace(bdep, dir, ws_root, ws, fallback_ws);
    }

    let lib_target = if let Some(lp) = &pm.lib_path {
        let p = dir.join(lp);
        if p.is_file() {
            let name = pm.lib_name.clone().unwrap_or_else(|| pm.name.replace('-', "_"));
            Some((name.replace('-', "_"), p))
        } else {
            None
        }
    } else if pm.has_lib_table || pm.autolib {
        let p = dir.join("src/lib.rs");
        if p.is_file() {
            let name = pm.lib_name.clone().unwrap_or_else(|| pm.name.replace('-', "_"));
            Some((name.replace('-', "_"), p))
        } else {
            None
        }
    } else {
        None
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
    if pm.autobins {
        let main_rs = dir.join("src/main.rs");
        if main_rs.is_file() && !bin_targets.iter().any(|bin| bin.name == pm.name || bin.path == main_rs) {
            bin_targets.push(BinTarget {
                name: pm.name.clone(),
                path: main_rs,
            });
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

    let mut explicit_dep_features = BTreeSet::new();
    for items in pm.features.values() {
        for item in items {
            if let Some(dk) = item.strip_prefix("dep:") {
                explicit_dep_features.insert(dk.to_string());
            }
        }
    }

    ResolvedPackage {
        name: pm.name,
        version,
        edition,
        dir: dir.to_path_buf(),
        manifest_path: manifest_path.to_path_buf(),
        lib_target,
        is_proc_macro: pm.lib_proc_macro,
        bin_targets,
        build_script,
        links: pm.links,
        deps: pm.deps,
        build_deps: pm.build_deps,
        features_table: pm.features,
        explicit_dep_features,
        is_workspace_member,
    }
}

fn resolve_workspace_graph(opts: &NativeOpts, manifest_file: &Path, cwd: &Path, include_build_deps: bool) -> Result<ResolvedGraph, String> {
    let (ws_root, ws_manifest, member_dirs) = load_workspace(manifest_file)?;
    let mut lock_pkgs: Option<Vec<LockPackage>> = None;
    let mut registry_roots: Option<Vec<PathBuf>> = None;
    let mut git_index: Option<GitCheckoutIndex> = None;
    let mut ws_cache: HashMap<PathBuf, Option<(PathBuf, WorkspaceManifest)>> = HashMap::new();
    ws_cache.insert(ws_root.clone(), Some((ws_root.clone(), ws_manifest.clone())));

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
        let resolved = resolve_package(&canon, &mpath, pm, &ws_root, &ws_manifest, None, true);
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
            let idx = if let Some(&m) = member_by_name.get(name) {
                m
            } else if let Some(rel) = ws_manifest
                .deps
                .get(name)
                .or_else(|| ws_manifest.deps.values().find(|d| d.package.as_deref() == Some(name.as_str())))
                .and_then(|d| d.path.as_deref())
                .or_else(|| find_workspace_patch(&ws_manifest, name, None).and_then(|p| p.path.as_deref()))
            {
                let abs = ws_root.join(rel);
                load_or_get_package(&abs, &ws_root, &ws_manifest, &mut ws_cache, &mut packages, &mut pkg_by_dir)?
            } else {
                return Err(format!("package '{name}' not found in workspace {}", ws_root.display()));
            };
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
    } else if !ws_manifest.default_members.is_empty() {
        let mut out = Vec::new();
        for pat in &ws_manifest.default_members {
            for d in expand_member_pattern(&ws_root, pat) {
                let canon = fs::canonicalize(&d).unwrap_or(d);
                if let Some(&idx) = pkg_by_dir.get(&canon)
                    && !out.contains(&idx)
                {
                    out.push(idx);
                }
            }
        }
        if out.is_empty() {
            (0..packages.len()).filter(|&i| packages[i].is_workspace_member).collect()
        } else {
            out
        }
    } else {
        (0..packages.len()).filter(|&i| packages[i].is_workspace_member).collect()
    };

    let mut pkg_features: Vec<BTreeSet<String>> = vec![BTreeSet::new(); packages.len()];
    let mut pkg_opt_deps: Vec<BTreeSet<String>> = vec![BTreeSet::new(); packages.len()];
    let mut pkg_dep_feats: Vec<BTreeMap<String, BTreeSet<String>>> = vec![BTreeMap::new(); packages.len()];
    let mut resolved_edges: Vec<Vec<(String, usize)>> = vec![Vec::new(); packages.len()];
    let mut resolved_build_edges: Vec<Vec<(String, usize)>> = vec![Vec::new(); packages.len()];
    let mut active_pkgs: BTreeSet<usize> = BTreeSet::new();

    for &root_idx in &selected_roots {
        active_pkgs.insert(root_idx);
        if opts.all_features {
            for k in packages[root_idx].features_table.keys() {
                pkg_features[root_idx].insert(k.clone());
            }
            for dep in packages[root_idx].deps.iter().chain(packages[root_idx].build_deps.iter()) {
                if dep.optional {
                    pkg_opt_deps[root_idx].insert(dep.dep_key.clone());
                    if !packages[root_idx].explicit_dep_features.contains(&dep.dep_key) {
                        pkg_features[root_idx].insert(dep.dep_key.clone());
                    }
                }
            }
        } else {
            if !opts.no_default_features && packages[root_idx].features_table.contains_key("default") {
                pkg_features[root_idx].insert("default".to_string());
            }
            for feat in &opts.features {
                if let Some((pkg_prefix, sub_feat)) = feat.split_once('/') {
                    if pkg_prefix == packages[root_idx].name {
                        pkg_features[root_idx].insert(sub_feat.to_string());
                    } else {
                        pkg_dep_feats[root_idx]
                            .entry(pkg_prefix.to_string())
                            .or_default()
                            .insert(sub_feat.to_string());
                        if packages[root_idx].deps.iter().any(|d| d.optional && d.dep_key == pkg_prefix) {
                            pkg_opt_deps[root_idx].insert(pkg_prefix.to_string());
                            if !packages[root_idx].explicit_dep_features.contains(pkg_prefix) {
                                pkg_features[root_idx].insert(pkg_prefix.to_string());
                            }
                        }
                    }
                } else {
                    pkg_features[root_idx].insert(feat.clone());
                }
            }
        }
    }

    for _ in 0..MAX_FEATURE_ROUNDS {
        let mut changed = false;
        let active_snap: Vec<usize> = active_pkgs.iter().copied().collect();
        for pkg_idx in active_snap {
            if packages[pkg_idx].is_proc_macro {
                continue;
            }
            if expand_local_features_full(
                &packages[pkg_idx],
                &mut pkg_features[pkg_idx],
                &mut pkg_opt_deps[pkg_idx],
                &mut pkg_dep_feats[pkg_idx],
            ) {
                changed = true;
            }
            let parent_name = packages[pkg_idx].name.clone();
            let parent_ver = packages[pkg_idx].version.clone();
            let deps = packages[pkg_idx].deps.clone();
            let bdeps = if include_build_deps && packages[pkg_idx].build_script.is_some() {
                packages[pkg_idx].build_deps.clone()
            } else {
                Vec::new()
            };
            let enabled_opts = pkg_opt_deps[pkg_idx].clone();
            let forwarded = pkg_dep_feats[pkg_idx].clone();

            for dep in &deps {
                if dep.optional && !enabled_opts.contains(&dep.dep_key) {
                    continue;
                }
                let dep_idx = if let Some(&(_, existing)) = resolved_edges[pkg_idx].iter().find(|(k, _)| k == &dep.dep_key) {
                    existing
                } else {
                    let lp = lock_pkgs.get_or_insert_with(|| load_cargo_lock(&ws_root));
                    let rr = registry_roots.get_or_insert_with(discover_registry_roots);
                    let gi = git_index.get_or_insert_with(GitCheckoutIndex::new);
                    let idx = resolve_dep_package(
                        dep,
                        &parent_name,
                        &parent_ver,
                        &ws_root,
                        &ws_manifest,
                        lp,
                        rr,
                        gi,
                        &mut ws_cache,
                        &mut packages,
                        &mut pkg_by_dir,
                        &member_by_name,
                    )?;
                    while pkg_features.len() < packages.len() {
                        pkg_features.push(BTreeSet::new());
                        pkg_opt_deps.push(BTreeSet::new());
                        pkg_dep_feats.push(BTreeMap::new());
                        resolved_edges.push(Vec::new());
                        resolved_build_edges.push(Vec::new());
                    }
                    resolved_edges[pkg_idx].push((dep.dep_key.clone(), idx));
                    active_pkgs.insert(idx);
                    changed = true;
                    idx
                };
                if !packages[dep_idx].is_proc_macro {
                    let extra_from_parent = forwarded.get(&dep.dep_key);
                    if apply_dep_features_full(dep, extra_from_parent, &packages[dep_idx], &mut pkg_features[dep_idx]) {
                        changed = true;
                    }
                }
            }

            for bdep in &bdeps {
                if bdep.optional && !enabled_opts.contains(&bdep.dep_key) {
                    continue;
                }
                let dep_idx = if let Some(&(_, existing)) = resolved_build_edges[pkg_idx].iter().find(|(k, _)| k == &bdep.dep_key) {
                    existing
                } else {
                    let lp = lock_pkgs.get_or_insert_with(|| load_cargo_lock(&ws_root));
                    let rr = registry_roots.get_or_insert_with(discover_registry_roots);
                    let gi = git_index.get_or_insert_with(GitCheckoutIndex::new);
                    let idx = resolve_dep_package(
                        bdep,
                        &parent_name,
                        &parent_ver,
                        &ws_root,
                        &ws_manifest,
                        lp,
                        rr,
                        gi,
                        &mut ws_cache,
                        &mut packages,
                        &mut pkg_by_dir,
                        &member_by_name,
                    )?;
                    while pkg_features.len() < packages.len() {
                        pkg_features.push(BTreeSet::new());
                        pkg_opt_deps.push(BTreeSet::new());
                        pkg_dep_feats.push(BTreeMap::new());
                        resolved_edges.push(Vec::new());
                        resolved_build_edges.push(Vec::new());
                    }
                    resolved_build_edges[pkg_idx].push((bdep.dep_key.clone(), idx));
                    active_pkgs.insert(idx);
                    changed = true;
                    idx
                };
                if !packages[dep_idx].is_proc_macro {
                    let extra_from_parent = forwarded.get(&bdep.dep_key);
                    if apply_dep_features_full(bdep, extra_from_parent, &packages[dep_idx], &mut pkg_features[dep_idx]) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let visited_list: Vec<usize> = active_pkgs.into_iter().collect();
    Ok(ResolvedGraph {
        ws_root,
        packages,
        selected_roots,
        visited_list,
        pkg_features,
        resolved_edges,
        resolved_build_edges,
    })
}

fn normalize_patch_source(src: &str) -> String {
    let trimmed = src.trim().trim_end_matches('/');
    trimmed.strip_suffix(".git").unwrap_or(trimmed).to_string()
}

fn find_workspace_patch<'a>(ws_manifest: &'a WorkspaceManifest, target_name: &str, dep_git: Option<&str>) -> Option<&'a DepSpec> {
    if ws_manifest.patches.is_empty() {
        return None;
    }
    let primary_key = if let Some(git_url) = dep_git {
        normalize_patch_source(git_url)
    } else {
        "crates-io".to_string()
    };
    if let Some(table) = ws_manifest.patches.get(&primary_key) {
        if let Some(spec) = table.get(target_name) {
            return Some(spec);
        }
        if let Some(spec) = table.values().find(|s| s.package.as_deref() == Some(target_name)) {
            return Some(spec);
        }
    }
    for (src_key, table) in &ws_manifest.patches {
        if *src_key == primary_key {
            continue;
        }
        if let Some(git_url) = dep_git
            && normalize_patch_source(src_key) == normalize_patch_source(git_url)
        {
            if let Some(spec) = table.get(target_name) {
                return Some(spec);
            }
            if let Some(spec) = table.values().find(|s| s.package.as_deref() == Some(target_name)) {
                return Some(spec);
            }
        }
    }
    None
}

fn find_lock_package<'a>(
    lock_pkgs: &'a [LockPackage],
    parent_name: &str,
    parent_ver: &str,
    target_name: &str,
    version_req: Option<&str>,
    prefer_git: Option<&str>,
) -> Option<&'a LockPackage> {
    if lock_pkgs.is_empty() {
        return None;
    }
    let parent = lock_pkgs
        .iter()
        .find(|lp| lp.name == parent_name && lp.version == parent_ver)
        .or_else(|| lock_pkgs.iter().find(|lp| lp.name == parent_name));
    if let Some(p) = parent {
        let mut candidates: Vec<(Option<&str>, Option<&str>)> = Vec::new();
        for dep_entry in &p.deps {
            let mut parts = dep_entry.splitn(3, ' ');
            let Some(dname) = parts.next() else {
                continue;
            };
            if dname != target_name {
                continue;
            }
            let dver = parts.next();
            let dsrc = parts.next().map(|s| s.trim_matches(|c| c == '(' || c == ')'));
            candidates.push((dver, dsrc));
        }
        for (dver, dsrc) in candidates {
            if let Some(lp) = lock_pkgs.iter().find(|lp| {
                lp.name == target_name && dver.is_none_or(|v| lp.version == v) && dsrc.is_none_or(|s| lp.source.as_deref() == Some(s))
            }) {
                return Some(lp);
            }
        }
    }
    let mut matching: Vec<&LockPackage> = lock_pkgs.iter().filter(|lp| lp.name == target_name).collect();
    if matching.is_empty() {
        return None;
    }
    if matching.len() == 1 {
        return Some(matching[0]);
    }
    if let Some(git_url) = prefer_git {
        let norm = normalize_patch_source(git_url);
        if let Some(lp) = matching.iter().copied().find(|lp| {
            lp.source.as_deref().is_some_and(|s| {
                s.starts_with("git+") && normalize_patch_source(s.trim_start_matches("git+").split(['?', '#']).next().unwrap_or("")) == norm
            })
        }) {
            return Some(lp);
        }
    }
    if let Some(req) = version_req
        && let Some(lp) = matching.iter().copied().find(|lp| version_matches_req(&lp.version, req))
    {
        return Some(lp);
    }
    matching.sort_by_key(|a| parse_semver_tuple(&a.version));
    matching.pop()
}

#[allow(clippy::too_many_arguments)]
fn resolve_dep_package(
    dep: &DepSpec,
    parent_name: &str,
    parent_ver: &str,
    root_ws_root: &Path,
    root_ws_manifest: &WorkspaceManifest,
    lock_pkgs: &[LockPackage],
    registry_roots: &[PathBuf],
    git_index: &mut GitCheckoutIndex,
    ws_cache: &mut HashMap<PathBuf, Option<(PathBuf, WorkspaceManifest)>>,
    packages: &mut Vec<ResolvedPackage>,
    pkg_by_dir: &mut HashMap<PathBuf, usize>,
    member_by_name: &BTreeMap<String, usize>,
) -> Result<usize, String> {
    let target_name = dep.package.as_deref().unwrap_or(&dep.dep_key);
    if let Some(abs) = &dep.resolved_path {
        let canon = fs::canonicalize(abs).unwrap_or_else(|_| abs.clone());
        return load_or_get_package(&canon, root_ws_root, root_ws_manifest, ws_cache, packages, pkg_by_dir);
    }
    if let Some(patch) = find_workspace_patch(root_ws_manifest, target_name, dep.git.as_deref()) {
        if let Some(rel) = &patch.path {
            let abs = root_ws_root.join(rel);
            let canon = fs::canonicalize(&abs).unwrap_or(abs);
            return load_or_get_package(&canon, root_ws_root, root_ws_manifest, ws_cache, packages, pkg_by_dir);
        }
        if let Some(git_url) = &patch.git
            && let Some(git_dir) = git_index.find_by_git_spec(target_name, git_url, patch.rev.as_deref())
        {
            return load_or_get_package(&git_dir, root_ws_root, root_ws_manifest, ws_cache, packages, pkg_by_dir);
        }
    }
    let locked = find_lock_package(
        lock_pkgs,
        parent_name,
        parent_ver,
        target_name,
        dep.version.as_deref(),
        dep.git.as_deref(),
    );
    if let Some(lp) = locked {
        match lp.source.as_deref() {
            None => {
                if let Some(&idx) = member_by_name.get(target_name) {
                    return Ok(idx);
                }
            }
            Some(src) if src.starts_with("registry+") => {
                if let Some(reg_dir) = find_registry_package_dir(registry_roots, target_name, Some(&lp.version), dep.version.as_deref()) {
                    return load_or_get_package(&reg_dir, root_ws_root, root_ws_manifest, ws_cache, packages, pkg_by_dir);
                }
            }
            Some(src) if src.starts_with("git+") => {
                if let Some(git_dir) = git_index.find_by_lock_source(target_name, src) {
                    return load_or_get_package(&git_dir, root_ws_root, root_ws_manifest, ws_cache, packages, pkg_by_dir);
                }
            }
            _ => {}
        }
    }
    if dep.git.is_none()
        && let Some(&idx) = member_by_name.get(target_name)
    {
        return Ok(idx);
    }
    if let Some(git_url) = &dep.git
        && let Some(git_dir) = git_index.find_by_git_spec(target_name, git_url, dep.rev.as_deref())
    {
        return load_or_get_package(&git_dir, root_ws_root, root_ws_manifest, ws_cache, packages, pkg_by_dir);
    }
    let locked_ver = locked
        .filter(|lp| lp.source.as_deref().is_some_and(|s| s.starts_with("registry+")))
        .map(|lp| lp.version.as_str());
    if let Some(reg_dir) = find_registry_package_dir(registry_roots, target_name, locked_ver, dep.version.as_deref()) {
        return load_or_get_package(&reg_dir, root_ws_root, root_ws_manifest, ws_cache, packages, pkg_by_dir);
    }
    Err(format!(
        "cannot resolve dependency '{target_name}' (version {:?}) from workspace, patches, git checkouts, or local cargo registry",
        locked_ver.or(dep.version.as_deref())
    ))
}

fn load_or_get_package(
    dir: &Path,
    root_ws_root: &Path,
    root_ws_manifest: &WorkspaceManifest,
    ws_cache: &mut HashMap<PathBuf, Option<(PathBuf, WorkspaceManifest)>>,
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
    let owned_ws = if pm.needs_workspace() {
        find_owning_workspace(&canon, root_ws_root, root_ws_manifest, ws_cache)
    } else {
        None
    };
    let resolved = if let Some((own_root, own_ws)) = &owned_ws {
        let fallback = if own_root != root_ws_root {
            Some((root_ws_root, root_ws_manifest))
        } else {
            None
        };
        resolve_package(&canon, &mpath, pm, own_root, own_ws, fallback, false)
    } else {
        resolve_package(&canon, &mpath, pm, root_ws_root, root_ws_manifest, None, false)
    };
    let idx = packages.len();
    pkg_by_dir.insert(canon, idx);
    packages.push(resolved);
    Ok(idx)
}

fn cargo_home_dir() -> Option<PathBuf> {
    env::var_os("CARGO_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".cargo")))
}

fn discover_registry_roots() -> Vec<PathBuf> {
    let mut roots = Vec::new();
    if let Some(ch) = cargo_home_dir() {
        let src_dir = ch.join("registry").join("src");
        if let Ok(entries) = fs::read_dir(&src_dir) {
            let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
            dirs.sort();
            roots.extend(dirs);
        }
    }
    roots
}

struct GitCheckoutIndex {
    checkouts_dir: Option<PathBuf>,
    scanned_revs: HashMap<PathBuf, HashMap<String, PathBuf>>,
}

impl GitCheckoutIndex {
    fn new() -> Self {
        let checkouts_dir = cargo_home_dir().map(|ch| ch.join("git").join("checkouts")).filter(|p| p.is_dir());
        Self {
            checkouts_dir,
            scanned_revs: HashMap::new(),
        }
    }

    fn scan_rev_dir(&mut self, rev_dir: &Path) -> &HashMap<String, PathBuf> {
        if !self.scanned_revs.contains_key(rev_dir) {
            let mut map = HashMap::new();
            let mut stack = vec![rev_dir.to_path_buf()];
            while let Some(dir) = stack.pop() {
                let toml = dir.join("Cargo.toml");
                if toml.is_file()
                    && let Ok(text) = fs::read_to_string(&toml)
                {
                    let pm = parse_package_manifest(&text);
                    if !pm.name.is_empty() {
                        map.entry(pm.name).or_insert_with(|| dir.clone());
                    }
                }
                if let Ok(entries) = fs::read_dir(&dir) {
                    let mut kids: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
                    kids.sort();
                    for kid in kids {
                        if kid.is_dir()
                            && let Some(name) = kid.file_name().and_then(|s| s.to_str())
                            && !matches!(name, ".git" | "target" | "node_modules")
                        {
                            stack.push(kid);
                        }
                    }
                }
            }
            self.scanned_revs.insert(rev_dir.to_path_buf(), map);
        }
        &self.scanned_revs[rev_dir]
    }

    fn find_by_lock_source(&mut self, pkg_name: &str, lock_source: &str) -> Option<PathBuf> {
        let body = lock_source.strip_prefix("git+").unwrap_or(lock_source);
        let (url_part, rev_hash) = match body.split_once('#') {
            Some((u, h)) => (u, Some(h)),
            None => (body, None),
        };
        let clean_url = url_part.split('?').next().unwrap_or(url_part);
        self.find_by_git_spec(pkg_name, clean_url, rev_hash)
    }

    fn find_by_git_spec(&mut self, pkg_name: &str, git_url: &str, rev: Option<&str>) -> Option<PathBuf> {
        let checkouts = self.checkouts_dir.clone()?;
        let norm = normalize_patch_source(git_url);
        let repo_stem = norm.rsplit('/').next().unwrap_or("");
        let repo_prefix = format!("{repo_stem}-");
        let Ok(entries) = fs::read_dir(&checkouts) else {
            return None;
        };
        let mut repo_dirs: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.is_dir()
                    && p.file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| repo_stem.is_empty() || n.starts_with(&repo_prefix))
            })
            .collect();
        repo_dirs.sort();
        for repo_dir in repo_dirs {
            let Ok(revs) = fs::read_dir(&repo_dir) else {
                continue;
            };
            let mut rev_dirs: Vec<PathBuf> = revs.flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
            rev_dirs.sort();
            if let Some(target_rev) = rev {
                let short = &target_rev[..target_rev.len().min(7)];
                for rdir in &rev_dirs {
                    if rdir
                        .file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| target_rev.starts_with(n) || n.starts_with(short))
                        && let Some(found) = self.scan_rev_dir(rdir).get(pkg_name)
                    {
                        return Some(found.clone());
                    }
                }
            }
            for rdir in &rev_dirs {
                if let Some(found) = self.scan_rev_dir(rdir).get(pkg_name) {
                    return Some(found.clone());
                }
            }
        }
        None
    }
}

fn parse_semver_tuple(ver: &str) -> (u64, u64, u64) {
    let core = ver.split(['-', '+']).next().unwrap_or(ver);
    let mut parts = core.split('.');
    let major = parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
    let minor = parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
    let patch = parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
    (major, minor, patch)
}

fn parse_req_parts(raw: &str) -> (u64, Option<u64>, Option<u64>) {
    let core = raw.trim().split(['-', '+']).next().unwrap_or("");
    let mut parts = core.split('.');
    let major = parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
    let minor = parts.next().and_then(|s| s.parse::<u64>().ok());
    let patch = parts.next().and_then(|s| s.parse::<u64>().ok());
    (major, minor, patch)
}

fn version_matches_clause(ver: (u64, u64, u64), clause: &str) -> bool {
    let c = clause.trim();
    if c.is_empty() || c == "*" {
        return true;
    }
    if let Some(rest) = c.strip_prefix(">=") {
        let (maj, min, pat) = parse_req_parts(rest);
        return ver >= (maj, min.unwrap_or(0), pat.unwrap_or(0));
    }
    if let Some(rest) = c.strip_prefix("<=") {
        let (maj, min, pat) = parse_req_parts(rest);
        return match (min, pat) {
            (None, _) => ver.0 <= maj,
            (Some(mi), None) => (ver.0, ver.1) <= (maj, mi),
            (Some(mi), Some(pa)) => ver <= (maj, mi, pa),
        };
    }
    if let Some(rest) = c.strip_prefix('>') {
        let (maj, min, pat) = parse_req_parts(rest);
        return ver > (maj, min.unwrap_or(0), pat.unwrap_or(0));
    }
    if let Some(rest) = c.strip_prefix('<') {
        let (maj, min, pat) = parse_req_parts(rest);
        return ver < (maj, min.unwrap_or(0), pat.unwrap_or(0));
    }
    if let Some(rest) = c.strip_prefix('=') {
        let (maj, min, pat) = parse_req_parts(rest);
        return ver.0 == maj && min.is_none_or(|m| ver.1 == m) && pat.is_none_or(|p| ver.2 == p);
    }
    if let Some(rest) = c.strip_prefix('~') {
        let (maj, min, pat) = parse_req_parts(rest);
        let lo = (maj, min.unwrap_or(0), pat.unwrap_or(0));
        let hi = match min {
            None => (maj + 1, 0, 0),
            Some(mi) => (maj, mi + 1, 0),
        };
        return ver >= lo && ver < hi;
    }
    let rest = c.strip_prefix('^').unwrap_or(c);
    let (maj, min, pat) = parse_req_parts(rest);
    let lo = (maj, min.unwrap_or(0), pat.unwrap_or(0));
    let hi = if maj > 0 {
        (maj + 1, 0, 0)
    } else if let Some(mi) = min {
        if mi > 0 {
            (0, mi + 1, 0)
        } else if let Some(pa) = pat {
            (0, 0, pa + 1)
        } else {
            (0, 1, 0)
        }
    } else {
        (1, 0, 0)
    };
    ver >= lo && ver < hi
}

fn version_matches_req(ver: &str, req: &str) -> bool {
    let v = parse_semver_tuple(ver);
    req.split(',').all(|clause| version_matches_clause(v, clause))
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
    let mut matches: Vec<((u64, u64, u64), PathBuf)> = Vec::new();
    for root in roots {
        if let Ok(entries) = fs::read_dir(root) {
            for e in entries.flatten() {
                let p = e.path();
                if let Some(fname) = p.file_name().and_then(|s| s.to_str())
                    && let Some(ver) = fname.strip_prefix(&prefix)
                    && ver.as_bytes().first().is_some_and(u8::is_ascii_digit)
                    && p.join("Cargo.toml").is_file()
                    && version_req.is_none_or(|req| version_matches_req(ver, req))
                {
                    matches.push((parse_semver_tuple(ver), p));
                }
            }
        }
    }
    matches.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    matches.pop().map(|(_, p)| p)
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
        if line.starts_with('[') {
            if let Some(pkg) = cur.take() {
                out.push(pkg);
            }
            cur = (line == "[[package]]").then(|| LockPackage {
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

fn expand_local_features_full(
    pkg: &ResolvedPackage,
    active_features: &mut BTreeSet<String>,
    enabled_opt_deps: &mut BTreeSet<String>,
    dep_forwarded: &mut BTreeMap<String, BTreeSet<String>>,
) -> bool {
    let mut any_changed = false;
    for _ in 0..MAX_FEATURE_ROUNDS {
        let mut round_changed = false;
        let snapshot: Vec<String> = active_features.iter().cloned().collect();
        for f in snapshot {
            if pkg.deps.iter().chain(pkg.build_deps.iter()).any(|d| d.optional && d.dep_key == f)
                && !pkg.explicit_dep_features.contains(&f)
                && enabled_opt_deps.insert(f.clone())
            {
                round_changed = true;
            }
            if let Some(items) = pkg.features_table.get(&f) {
                for item in items {
                    if let Some(dk) = item.strip_prefix("dep:") {
                        if enabled_opt_deps.insert(dk.to_string()) {
                            round_changed = true;
                        }
                    } else if let Some((dk, sub)) = item.split_once("?/") {
                        if dep_forwarded.entry(dk.to_string()).or_default().insert(sub.to_string()) {
                            round_changed = true;
                        }
                    } else if let Some((dk, sub)) = item.split_once('/') {
                        let is_opt = pkg.deps.iter().chain(pkg.build_deps.iter()).any(|d| d.optional && d.dep_key == dk);
                        if is_opt {
                            if enabled_opt_deps.insert(dk.to_string()) {
                                round_changed = true;
                            }
                            if !pkg.explicit_dep_features.contains(dk) && active_features.insert(dk.to_string()) {
                                round_changed = true;
                            }
                        }
                        if dep_forwarded.entry(dk.to_string()).or_default().insert(sub.to_string()) {
                            round_changed = true;
                        }
                    } else {
                        if active_features.insert(item.clone()) {
                            round_changed = true;
                        }
                        if pkg
                            .deps
                            .iter()
                            .chain(pkg.build_deps.iter())
                            .any(|d| d.optional && d.dep_key == *item)
                            && !pkg.explicit_dep_features.contains(item)
                            && enabled_opt_deps.insert(item.clone())
                        {
                            round_changed = true;
                        }
                    }
                }
            }
        }
        if round_changed {
            any_changed = true;
        } else {
            break;
        }
    }
    any_changed
}

fn apply_dep_features_full(
    dep: &DepSpec,
    forwarded_from_parent: Option<&BTreeSet<String>>,
    dep_pkg: &ResolvedPackage,
    dep_active: &mut BTreeSet<String>,
) -> bool {
    let before = dep_active.len();
    if dep.effective_default_features() && dep_pkg.features_table.contains_key("default") {
        dep_active.insert("default".to_string());
    }
    for f in &dep.features {
        dep_active.insert(f.clone());
    }
    if let Some(subs) = forwarded_from_parent {
        for sub in subs {
            dep_active.insert(sub.clone());
        }
    }
    dep_active.len() > before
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

fn split_toml_statements(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut in_ml_dq = false;
    let mut in_ml_sq = false;
    let mut esc = false;
    let mut depth = 0usize;

    while i < bytes.len() {
        let b = bytes[i];
        if in_ml_dq {
            if esc {
                esc = false;
                cur.push(b as char);
                i += 1;
                continue;
            }
            if b == b'\\' {
                esc = true;
                cur.push(b as char);
                i += 1;
                continue;
            }
            if b == b'"' && bytes.get(i + 1) == Some(&b'"') && bytes.get(i + 2) == Some(&b'"') {
                in_ml_dq = false;
                cur.push_str("\"\"\"");
                i += 3;
                continue;
            }
            cur.push(b as char);
            i += 1;
            continue;
        }
        if in_ml_sq {
            if b == b'\'' && bytes.get(i + 1) == Some(&b'\'') && bytes.get(i + 2) == Some(&b'\'') {
                in_ml_sq = false;
                cur.push_str("'''");
                i += 3;
                continue;
            }
            cur.push(b as char);
            i += 1;
            continue;
        }
        if in_dq {
            if esc {
                esc = false;
                cur.push(b as char);
                i += 1;
                continue;
            }
            if b == b'\\' {
                esc = true;
                cur.push(b as char);
                i += 1;
                continue;
            }
            if b == b'"' {
                in_dq = false;
            }
            cur.push(b as char);
            i += 1;
            continue;
        }
        if in_sq {
            if b == b'\'' {
                in_sq = false;
            }
            cur.push(b as char);
            i += 1;
            continue;
        }
        if b == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'"' && bytes.get(i + 1) == Some(&b'"') && bytes.get(i + 2) == Some(&b'"') {
            in_ml_dq = true;
            cur.push_str("\"\"\"");
            i += 3;
            continue;
        }
        if b == b'\'' && bytes.get(i + 1) == Some(&b'\'') && bytes.get(i + 2) == Some(&b'\'') {
            in_ml_sq = true;
            cur.push_str("'''");
            i += 3;
            continue;
        }
        if b == b'"' {
            in_dq = true;
            cur.push('"');
            i += 1;
            continue;
        }
        if b == b'\'' {
            in_sq = true;
            cur.push('\'');
            i += 1;
            continue;
        }
        if b == b'[' || b == b'{' {
            depth += 1;
            cur.push(b as char);
            i += 1;
            continue;
        }
        if b == b']' || b == b'}' {
            depth = depth.saturating_sub(1);
            cur.push(b as char);
            i += 1;
            continue;
        }
        if b == b'\n' || b == b'\r' {
            if depth == 0 {
                let trimmed = cur.trim();
                if !trimmed.is_empty() {
                    out.push(trimmed.to_string());
                }
                cur.clear();
            } else {
                cur.push(' ');
            }
            i += 1;
            continue;
        }
        cur.push(b as char);
        i += 1;
    }
    let trimmed = cur.trim();
    if !trimmed.is_empty() {
        out.push(trimmed.to_string());
    }
    out
}

fn unquote_toml_str(raw: &str) -> Option<String> {
    let t = raw.trim();
    if t.len() >= 2 && t.starts_with('\'') && t.ends_with('\'') {
        return Some(t[1..t.len() - 1].to_string());
    }
    if t.len() >= 2 && t.starts_with('"') && t.ends_with('"') {
        let inner = &t[1..t.len() - 1];
        if !inner.contains('\\') {
            return Some(inner.to_string());
        }
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(c) = chars.next() {
            if c == '\\' {
                match chars.next() {
                    Some('n') => out.push('\n'),
                    Some('r') => out.push('\r'),
                    Some('t') => out.push('\t'),
                    Some('"') => out.push('"'),
                    Some('\\') => out.push('\\'),
                    Some(other) => {
                        out.push('\\');
                        out.push(other);
                    }
                    None => {}
                }
            } else {
                out.push(c);
            }
        }
        return Some(out);
    }
    None
}

fn parse_toml_dotted_segments(raw: &str) -> Vec<String> {
    let mut segs = Vec::new();
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    let mut start = 0usize;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    while i < bytes.len() {
        let b = bytes[i];
        if esc {
            esc = false;
            i += 1;
            continue;
        }
        if in_dq {
            if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_dq = false;
            }
            i += 1;
            continue;
        }
        if in_sq {
            if b == b'\'' {
                in_sq = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_dq = true;
        } else if b == b'\'' {
            in_sq = true;
        } else if b == b'.' {
            let part = raw[start..i].trim();
            if !part.is_empty() {
                segs.push(unquote_toml_str(part).unwrap_or_else(|| part.to_string()));
            }
            start = i + 1;
        }
        i += 1;
    }
    let tail = raw[start..].trim();
    if !tail.is_empty() {
        segs.push(unquote_toml_str(tail).unwrap_or_else(|| tail.to_string()));
    }
    segs
}

fn split_toml_kv(stmt: &str) -> Option<(&str, &str)> {
    let bytes = stmt.as_bytes();
    let mut i = 0usize;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    while i < bytes.len() {
        let b = bytes[i];
        if esc {
            esc = false;
            i += 1;
            continue;
        }
        if in_dq {
            if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_dq = false;
            }
            i += 1;
            continue;
        }
        if in_sq {
            if b == b'\'' {
                in_sq = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_dq = true;
        } else if b == b'\'' {
            in_sq = true;
        } else if b == b'=' {
            return Some((stmt[..i].trim(), stmt[i + 1..].trim()));
        }
        i += 1;
    }
    None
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

fn apply_dep_field(spec: &mut DepSpec, k: &str, v: &str) {
    match k {
        "path" => {
            if let Some(s) = unquote_toml_str(v) {
                spec.path = Some(s);
            }
        }
        "version" => {
            if let Some(s) = unquote_toml_str(v) {
                spec.version = Some(s);
            }
        }
        "package" => {
            if let Some(s) = unquote_toml_str(v) {
                spec.package = Some(s);
            }
        }
        "git" => {
            if let Some(s) = unquote_toml_str(v) {
                spec.git = Some(s);
            }
        }
        "rev" => {
            if let Some(s) = unquote_toml_str(v) {
                spec.rev = Some(s);
            }
        }
        "branch" => {
            if let Some(s) = unquote_toml_str(v) {
                spec.branch = Some(s);
            }
        }
        "tag" => {
            if let Some(s) = unquote_toml_str(v) {
                spec.tag = Some(s);
            }
        }
        "workspace" => spec.workspace = v.trim() == "true",
        "optional" => spec.optional = v.trim() == "true",
        "default-features" | "default_features" => {
            let tv = v.trim();
            if tv == "false" {
                spec.default_features = Some(false);
            } else if tv == "true" {
                spec.default_features = Some(true);
            }
        }
        "features" => {
            let mut feats = Vec::new();
            extract_quoted_strings(v, &mut feats);
            for f in feats {
                if !spec.features.contains(&f) {
                    spec.features.push(f);
                }
            }
        }
        _ => {}
    }
}

fn apply_inline_dep_into(spec: &mut DepSpec, val: &str) {
    let trimmed = val.trim();
    if let Some(ver) = unquote_toml_str(trimmed) {
        spec.version = Some(ver);
        return;
    }
    let inner = trimmed.strip_prefix('{').and_then(|s| s.strip_suffix('}')).unwrap_or(trimmed);
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut depth = 0usize;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    for (i, b) in inner.bytes().enumerate() {
        if esc {
            esc = false;
            continue;
        }
        if in_dq {
            if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_dq = false;
            }
            continue;
        }
        if in_sq {
            if b == b'\'' {
                in_sq = false;
            }
            continue;
        }
        match b {
            b'"' => in_dq = true,
            b'\'' => in_sq = true,
            b'[' | b'{' => depth += 1,
            b']' | b'}' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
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
        let Some((k, v)) = split_toml_kv(part) else {
            continue;
        };
        let key = unquote_toml_str(k).unwrap_or_else(|| k.to_string());
        apply_dep_field(spec, &key, v);
    }
}

fn merge_dep_spec_into(dst: &mut DepSpec, src: DepSpec) {
    if dst.package.is_none() {
        dst.package = src.package;
    }
    if dst.path.is_none() {
        dst.path = src.path;
    }
    if dst.version.is_none() {
        dst.version = src.version;
    }
    if dst.git.is_none() {
        dst.git = src.git;
        if dst.rev.is_none() {
            dst.rev = src.rev;
        }
        if dst.branch.is_none() {
            dst.branch = src.branch;
        }
        if dst.tag.is_none() {
            dst.tag = src.tag;
        }
    }
    dst.workspace = dst.workspace || src.workspace;
    dst.optional = dst.optional && src.optional;
    let dst_df = if dst.workspace {
        dst.default_features
    } else {
        Some(dst.effective_default_features())
    };
    let src_df = if src.workspace {
        src.default_features
    } else {
        Some(src.default_features.unwrap_or(true))
    };
    dst.default_features = match (dst_df, src_df) {
        (Some(true), _) | (_, Some(true)) => Some(true),
        (Some(false), _) | (_, Some(false)) => Some(false),
        (None, None) => None,
    };
    for f in src.features {
        if !dst.features.contains(&f) {
            dst.features.push(f);
        }
    }
}

fn apply_dep_list_entry(list: &mut Vec<DepSpec>, lhs: &str, v: &str) {
    let segs = parse_toml_dotted_segments(lhs);
    let Some(dep_key) = segs.first() else {
        return;
    };
    if segs.len() >= 2 {
        update_subtable_dep(list, dep_key, &segs[1], v);
        return;
    }
    let mut parsed = DepSpec {
        dep_key: dep_key.clone(),
        ..DepSpec::default()
    };
    apply_inline_dep_into(&mut parsed, v);
    if let Some(existing) = list.iter_mut().find(|d| d.dep_key == *dep_key) {
        merge_dep_spec_into(existing, parsed);
    } else {
        list.push(parsed);
    }
}

fn apply_dep_map_entry(map: &mut BTreeMap<String, DepSpec>, lhs: &str, v: &str) {
    let segs = parse_toml_dotted_segments(lhs);
    let Some(dep_key) = segs.first() else {
        return;
    };
    let spec = map.entry(dep_key.clone()).or_insert_with(|| DepSpec {
        dep_key: dep_key.clone(),
        ..DepSpec::default()
    });
    if segs.len() >= 2 {
        apply_dep_field(spec, &segs[1], v);
    } else {
        apply_inline_dep_into(spec, v);
    }
}

fn parse_workspace_manifest(text: &str) -> WorkspaceManifest {
    let mut ws = WorkspaceManifest::default();
    let mut sec_segs: Vec<String> = Vec::new();
    for stmt in split_toml_statements(text) {
        if stmt.starts_with("[[") && stmt.ends_with("]]") {
            let hdr = stmt[2..stmt.len() - 2].trim();
            sec_segs = parse_toml_dotted_segments(hdr);
            continue;
        }
        if stmt.starts_with('[') && stmt.ends_with(']') {
            let hdr = stmt[1..stmt.len() - 1].trim();
            sec_segs = parse_toml_dotted_segments(hdr);
            if sec_segs.first().map(String::as_str) == Some("workspace") {
                ws.has_workspace = true;
            }
            continue;
        }
        let Some((lhs, v)) = split_toml_kv(&stmt) else {
            continue;
        };
        let s0 = sec_segs.first().map(String::as_str);
        let s1 = sec_segs.get(1).map(String::as_str);
        let s2 = sec_segs.get(2).map(String::as_str);
        match (s0, s1, s2) {
            (Some("workspace"), None, None) => {
                let ksegs = parse_toml_dotted_segments(lhs);
                match ksegs.first().map(String::as_str) {
                    Some("members") => extract_quoted_strings(v, &mut ws.members),
                    Some("default-members") => extract_quoted_strings(v, &mut ws.default_members),
                    Some("exclude") => extract_quoted_strings(v, &mut ws.exclude),
                    _ => {}
                }
            }
            (Some("workspace"), Some("package"), None) => {
                let ksegs = parse_toml_dotted_segments(lhs);
                match ksegs.first().map(String::as_str) {
                    Some("edition") => {
                        if let Some(s) = unquote_toml_str(v) {
                            ws.edition = parse_edition_str(&s);
                        }
                    }
                    Some("version") => {
                        ws.version = unquote_toml_str(v);
                    }
                    _ => {}
                }
            }
            (Some("workspace"), Some("dependencies"), None) => {
                apply_dep_map_entry(&mut ws.deps, lhs, v);
            }
            (Some("workspace"), Some("dependencies"), Some(dep_key)) => {
                let spec = ws.deps.entry(dep_key.to_string()).or_insert_with(|| DepSpec {
                    dep_key: dep_key.to_string(),
                    ..DepSpec::default()
                });
                let key = unquote_toml_str(lhs).unwrap_or_else(|| lhs.to_string());
                apply_dep_field(spec, &key, v);
            }
            (Some("patch"), Some(src), None) => {
                let norm = normalize_patch_source(src);
                let table = ws.patches.entry(norm).or_default();
                apply_dep_map_entry(table, lhs, v);
            }
            (Some("patch"), Some(src), Some(dep_key)) => {
                let norm = normalize_patch_source(src);
                let table = ws.patches.entry(norm).or_default();
                let spec = table.entry(dep_key.to_string()).or_insert_with(|| DepSpec {
                    dep_key: dep_key.to_string(),
                    ..DepSpec::default()
                });
                let key = unquote_toml_str(lhs).unwrap_or_else(|| lhs.to_string());
                apply_dep_field(spec, &key, v);
            }
            _ => {}
        }
    }
    ws
}

enum CfgTok {
    Ident(String),
    Str(String),
    LParen,
    RParen,
    Comma,
    Eq,
}

fn tokenize_cfg(input: &str) -> Vec<CfgTok> {
    let mut out = Vec::new();
    let bytes = input.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'(' => {
                out.push(CfgTok::LParen);
                i += 1;
            }
            b')' => {
                out.push(CfgTok::RParen);
                i += 1;
            }
            b',' => {
                out.push(CfgTok::Comma);
                i += 1;
            }
            b'=' => {
                out.push(CfgTok::Eq);
                i += 1;
            }
            b'"' | b'\'' => {
                let q = b;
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
                    out.push(CfgTok::Str(s.to_string()));
                }
                if i < bytes.len() {
                    i += 1;
                }
            }
            _ if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' => {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'-') {
                    i += 1;
                }
                if let Ok(s) = std::str::from_utf8(&bytes[start..i]) {
                    out.push(CfgTok::Ident(s.to_string()));
                }
            }
            _ => {
                i += 1;
            }
        }
    }
    out
}

fn eval_cfg_expr(toks: &[CfgTok], pos: &mut usize, host_cfg: &[(String, Option<String>)]) -> bool {
    let Some(CfgTok::Ident(name)) = toks.get(*pos) else {
        return false;
    };
    let name = name.as_str();
    *pos += 1;
    if matches!(toks.get(*pos), Some(CfgTok::LParen)) {
        *pos += 1;
        let mut args = Vec::new();
        while *pos < toks.len() && !matches!(toks.get(*pos), Some(CfgTok::RParen)) {
            args.push(eval_cfg_expr(toks, pos, host_cfg));
            if matches!(toks.get(*pos), Some(CfgTok::Comma)) {
                *pos += 1;
            } else {
                break;
            }
        }
        if matches!(toks.get(*pos), Some(CfgTok::RParen)) {
            *pos += 1;
        }
        return match name {
            "all" => args.into_iter().all(|v| v),
            "any" => args.into_iter().any(|v| v),
            "not" => !args.first().copied().unwrap_or(false),
            _ => false,
        };
    }
    if matches!(toks.get(*pos), Some(CfgTok::Eq)) {
        *pos += 1;
        let val = match toks.get(*pos) {
            Some(CfgTok::Str(s)) => {
                *pos += 1;
                s.as_str()
            }
            Some(CfgTok::Ident(s)) => {
                *pos += 1;
                s.as_str()
            }
            _ => return false,
        };
        return host_cfg.iter().any(|(k, v)| k == name && v.as_deref() == Some(val));
    }
    if name == "true" {
        return true;
    }
    if name == "false" {
        return false;
    }
    host_cfg.iter().any(|(k, v)| k == name && v.is_none())
}

fn target_spec_matches_host(spec: &str) -> bool {
    let trimmed = spec.trim();
    if let Some(inner) = trimmed.strip_prefix("cfg(").and_then(|s| s.strip_suffix(')')) {
        let toks = tokenize_cfg(inner);
        let host_cfg = default_host_cfg();
        let mut pos = 0usize;
        return eval_cfg_expr(&toks, &mut pos, &host_cfg);
    }
    trimmed == host_triple()
}

fn parse_package_manifest(text: &str) -> PackageManifest {
    let mut pm = PackageManifest::default();
    let mut sec_segs: Vec<String> = Vec::new();
    let mut is_array_table = false;
    let mut cur_bin_name = String::new();
    let mut cur_bin_path = String::new();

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

    for stmt in split_toml_statements(text) {
        if stmt.starts_with("[[") && stmt.ends_with("]]") {
            if is_array_table && sec_segs.first().map(String::as_str) == Some("bin") && sec_segs.len() == 1 {
                flush_bin(&mut pm, &mut cur_bin_name, &mut cur_bin_path);
            }
            let hdr = stmt[2..stmt.len() - 2].trim();
            sec_segs = parse_toml_dotted_segments(hdr);
            is_array_table = true;
            continue;
        }
        if stmt.starts_with('[') && stmt.ends_with(']') {
            if is_array_table && sec_segs.first().map(String::as_str) == Some("bin") && sec_segs.len() == 1 {
                flush_bin(&mut pm, &mut cur_bin_name, &mut cur_bin_path);
            }
            let hdr = stmt[1..stmt.len() - 1].trim();
            sec_segs = parse_toml_dotted_segments(hdr);
            is_array_table = false;
            if sec_segs.len() == 1 && sec_segs[0] == "lib" {
                pm.has_lib_table = true;
            }
            continue;
        }
        let Some((lhs, v)) = split_toml_kv(&stmt) else {
            continue;
        };
        if is_array_table && sec_segs.len() == 1 && sec_segs[0] == "bin" {
            let k = unquote_toml_str(lhs).unwrap_or_else(|| lhs.to_string());
            match k.as_str() {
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
        let s0 = sec_segs.first().map(String::as_str);
        let s1 = sec_segs.get(1).map(String::as_str);
        let s2 = sec_segs.get(2).map(String::as_str);
        let s3 = sec_segs.get(3).map(String::as_str);
        match (s0, s1, s2, s3) {
            (Some("package"), None, None, None) => {
                let ksegs = parse_toml_dotted_segments(lhs);
                match (ksegs.first().map(String::as_str), ksegs.get(1).map(String::as_str)) {
                    (Some("name"), None) => {
                        if let Some(s) = unquote_toml_str(v) {
                            pm.name = s;
                        }
                    }
                    (Some("version"), None) => {
                        if let Some(s) = unquote_toml_str(v) {
                            pm.version = s;
                        } else if v.contains("workspace") && v.contains("true") {
                            pm.version_workspace = true;
                        }
                    }
                    (Some("version"), Some("workspace")) => {
                        if v.trim() == "true" {
                            pm.version_workspace = true;
                        }
                    }
                    (Some("edition"), None) => {
                        if let Some(s) = unquote_toml_str(v) {
                            pm.edition = parse_edition_str(&s);
                        } else if v.contains("workspace") && v.contains("true") {
                            pm.edition_workspace = true;
                        }
                    }
                    (Some("edition"), Some("workspace")) => {
                        if v.trim() == "true" {
                            pm.edition_workspace = true;
                        }
                    }
                    (Some("build"), None) => {
                        if v.trim() == "false" {
                            pm.build_disabled = true;
                        } else if let Some(s) = unquote_toml_str(v) {
                            pm.build_script = Some(s);
                        }
                    }
                    (Some("autolib"), None) => {
                        if v.trim() == "false" {
                            pm.autolib = false;
                        }
                    }
                    (Some("autobins"), None) if v.trim() == "false" => {
                        pm.autobins = false;
                    }
                    (Some("links"), None) => {
                        if let Some(s) = unquote_toml_str(v) {
                            pm.links = Some(s);
                        }
                    }
                    _ => {}
                }
            }
            (Some("lib"), None, None, None) => {
                let k = unquote_toml_str(lhs).unwrap_or_else(|| lhs.to_string());
                match k.as_str() {
                    "name" => pm.lib_name = unquote_toml_str(v),
                    "path" => pm.lib_path = unquote_toml_str(v),
                    "proc-macro" | "proc_macro" => pm.lib_proc_macro = v.split('#').next().unwrap_or(v).trim() == "true",
                    "crate-type" | "crate_type" if v.contains("proc-macro") => pm.lib_proc_macro = true,
                    _ => {}
                }
            }
            (None, None, None, None) if matches!(lhs.trim(), "lib.proc-macro" | "lib.proc_macro") => {
                pm.lib_proc_macro = v.split('#').next().unwrap_or(v).trim() == "true";
            }
            (Some("features"), None, None, None) => {
                let fkey = unquote_toml_str(lhs).unwrap_or_else(|| lhs.to_string());
                let entry = pm.features.entry(fkey).or_default();
                extract_quoted_strings(v, entry);
            }
            (Some("dependencies"), None, None, None) => {
                apply_dep_list_entry(&mut pm.deps, lhs, v);
            }
            (Some("build-dependencies"), None, None, None) => {
                apply_dep_list_entry(&mut pm.build_deps, lhs, v);
            }
            (Some("dependencies"), Some(dep_key), None, None) => {
                let key = unquote_toml_str(lhs).unwrap_or_else(|| lhs.to_string());
                update_subtable_dep(&mut pm.deps, dep_key, &key, v);
            }
            (Some("build-dependencies"), Some(dep_key), None, None) => {
                let key = unquote_toml_str(lhs).unwrap_or_else(|| lhs.to_string());
                update_subtable_dep(&mut pm.build_deps, dep_key, &key, v);
            }
            (Some("target"), Some(spec), Some("dependencies"), None) if target_spec_matches_host(spec) => {
                apply_dep_list_entry(&mut pm.deps, lhs, v);
            }
            (Some("target"), Some(spec), Some("dependencies"), Some(dep_key)) if target_spec_matches_host(spec) => {
                let key = unquote_toml_str(lhs).unwrap_or_else(|| lhs.to_string());
                update_subtable_dep(&mut pm.deps, dep_key, &key, v);
            }
            (Some("target"), Some(spec), Some("build-dependencies"), None) if target_spec_matches_host(spec) => {
                apply_dep_list_entry(&mut pm.build_deps, lhs, v);
            }
            (Some("target"), Some(spec), Some("build-dependencies"), Some(dep_key)) if target_spec_matches_host(spec) => {
                let key = unquote_toml_str(lhs).unwrap_or_else(|| lhs.to_string());
                update_subtable_dep(&mut pm.build_deps, dep_key, &key, v);
            }
            _ => {}
        }
    }
    if is_array_table && sec_segs.len() == 1 && sec_segs[0] == "bin" {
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
            ..DepSpec::default()
        });
        list.last_mut().expect("pushed dep")
    };
    apply_dep_field(spec, k, v);
}

fn hash_bytes(bytes: &[u8]) -> String {
    let mut h = Hasher::new();
    h.field("b", bytes);
    h.finish().hex()
}

fn write_atomic(path: &Path, bytes: &[u8], mode: u32) -> Result<(), String> {
    static ATOMIC_TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
    }
    let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = path.with_extension(format!("tmp-{}-{seq}", std::process::id()));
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

#[allow(clippy::too_many_arguments)]
fn emit_native_nrx_parts(
    crate_name: &str,
    root_path: &Path,
    world: &mut FrontWorld,
    items: &nanorust_front::collect::Items,
    module: &nanorust_ir::Module,
    precompiled_exports: &[String],
    macro_imports: &[(&str, Edition, &str)],
    out: &mut Vec<u8>,
) {
    world.sync_nrx_meta();
    let mut b = NrxBuilder::new();
    let mut defaults = BTreeMap::new();
    for def in 0..world.def_kind.len() as u32 {
        if world.ext.def_src.contains_key(&def)
            || world.def_node[def as usize] == FRONT_NONE
            || !matches!(
                world.kind(def),
                FrontDefKind::Struct | FrontDefKind::Enum | FrontDefKind::Union | FrontDefKind::TyAlias | FrontDefKind::Trait
            )
        {
            continue;
        }
        for index in 0..world.def_params[def as usize] {
            if world
                .def_param_kinds
                .get(&def)
                .is_some_and(|kinds| kinds[index as usize] == nrx_schema::PARAM_LIFETIME)
            {
                continue;
            }
            if let Some(ty) = nanorust_front::collect::local_param_default(world, items, def, index as usize) {
                defaults.insert((def, index), ty);
            }
        }
    }
    let total_defs = world.def_kind.len();
    let mut def_map = vec![FRONT_NONE; total_defs];
    let stable_crate_id = fnv1a_64_native(crate_name.as_bytes());
    let local_krate_str = b.str(crate_name);

    let emitted_symbols_pre: FastSet<&str> = module
        .funcs
        .iter()
        .filter(|f| f.body.is_some() && f.linkage == IrLinkage::Export)
        .map(|f| f.name.as_str())
        .chain(precompiled_exports.iter().map(String::as_str))
        .collect();
    let mut export_layout_tys: Vec<FrontTy> = Vec::new();
    let mut seen_layout_tys: FastSet<FrontTy> = FastSet::default();
    let mut emitted_concrete_fns: Vec<(usize, String, u32)> = Vec::new();
    let mut push_lay_ty = |w: &FrontWorld, ty: FrontTy| {
        if !ty.is_none() && !w.tys.has_param(ty) && !w.tys.has_infer(ty) && seen_layout_tys.insert(ty) {
            export_layout_tys.push(ty);
        }
    };
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let kind = world.kind(def_u32);
        if matches!(kind, FrontDefKind::Struct | FrontDefKind::Enum | FrontDefKind::Union) && world.def_params[def] == 0 {
            let adt_ty = world.tys.adt(def_u32, &[]);
            push_lay_ty(world, adt_ty);
        }
        let dty = world.def_ty[def];
        if !dty.is_none() && !matches!(kind, FrontDefKind::Fn | FrontDefKind::AssocFn) {
            push_lay_ty(world, dty);
        }
        for field in &world.def_fields[def] {
            push_lay_ty(world, field.ty);
        }
        if matches!(kind, FrontDefKind::Fn | FrontDefKind::AssocFn) && !dty.is_none() {
            let n_params = world.def_params[def];
            let all_lifetimes = n_params == 0
                || (!world.tys.has_param(dty)
                    && world
                        .def_param_kinds
                        .get(&def_u32)
                        .is_some_and(|ks| ks.len() == n_params as usize && ks.iter().all(|&k| k == nrx_schema::PARAM_LIFETIME)));
            if all_lifetimes {
                for &pty in world.tys.args_of(dty) {
                    push_lay_ty(world, pty);
                }
                if world.foreign_defs.contains(&def_u32) {
                    if let Some(symbol) = world.extern_symbols.get(&def_u32) {
                        emitted_concrete_fns.push((def, symbol.clone(), n_params));
                    }
                    continue;
                }
                let reg_args = vec![nanorust_front::ty::Tys::REGION; n_params as usize];
                let symbol = if n_params == 0 && world.name(def_u32) == "main" && world.def_parent[def] == 0 {
                    "main".to_string()
                } else {
                    cold_fn_symbol(crate_name, world, def_u32, &reg_args)
                };
                if emitted_symbols_pre.contains(symbol.as_str()) {
                    emitted_concrete_fns.push((def, symbol, n_params));
                }
            }
        }
    }
    let mut impl_defs_pre: Vec<u32> = world.impl_self.keys().copied().collect();
    impl_defs_pre.sort_unstable();
    for idef in &impl_defs_pre {
        if (*idef as usize) < total_defs && !world.ext.def_src.contains_key(idef) {
            push_lay_ty(world, world.impl_self[idef]);
        }
    }
    for (idx, &lid) in world.layout_of.raw.iter().enumerate() {
        if lid != FRONT_NONE {
            push_lay_ty(world, FrontTy(idx as u32));
        }
    }

    let mut foreign_needed: FastSet<u32> = FastSet::default();
    let mut seen_walk_tys: FastSet<FrontTy> = FastSet::default();
    fn collect_foreign_in_ty(world: &FrontWorld, ty: FrontTy, total_defs: usize, seen_tys: &mut FastSet<FrontTy>, out: &mut FastSet<u32>) {
        if ty.is_none() || !seen_tys.insert(ty) {
            return;
        }
        match world.tys.kind(ty) {
            FrontK::Ref | FrontK::RefMut | FrontK::Ptr | FrontK::PtrMut | FrontK::Array | FrontK::Slice => {
                collect_foreign_in_ty(world, world.tys.inner(ty), total_defs, seen_tys, out);
            }
            FrontK::ArrayConst => {
                collect_foreign_in_ty(world, world.tys.inner(ty), total_defs, seen_tys, out);
                collect_foreign_in_ty(world, FrontTy(world.tys.b(ty)), total_defs, seen_tys, out);
            }
            FrontK::Adt | FrontK::Alias | FrontK::FnDef | FrontK::Foreign => {
                let d = world.tys.a(ty);
                if (d as usize) < total_defs && world.ext.def_src.contains_key(&d) {
                    out.insert(d);
                }
            }
            FrontK::Dyn => {
                if let Some(preds) = world.dyn_preds_of(world.tys.a(ty)) {
                    for (_, hash, pargs, pty) in preds {
                        if let Some(&def) = world.ext.def_of_hash.get(hash) {
                            out.insert(def);
                        }
                        for &a in pargs {
                            collect_foreign_in_ty(world, a, total_defs, seen_tys, out);
                        }
                        if let Some(t) = pty {
                            collect_foreign_in_ty(world, *t, total_defs, seen_tys, out);
                        }
                    }
                }
            }
            _ => {}
        }
        for &a in world.tys.args_of(ty) {
            collect_foreign_in_ty(world, a, total_defs, seen_tys, out);
        }
    }
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        collect_foreign_in_ty(world, world.def_ty[def], total_defs, &mut seen_walk_tys, &mut foreign_needed);
        for field in &world.def_fields[def] {
            if field.def != FRONT_NONE && (field.def as usize) < total_defs && world.ext.def_src.contains_key(&field.def) {
                foreign_needed.insert(field.def);
            }
            collect_foreign_in_ty(world, field.ty, total_defs, &mut seen_walk_tys, &mut foreign_needed);
        }
        let parent = world.def_parent[def];
        if parent != FRONT_NONE && (parent as usize) < total_defs && world.ext.def_src.contains_key(&parent) {
            foreign_needed.insert(parent);
        }
    }
    for &ty in defaults.values() {
        collect_foreign_in_ty(world, ty, total_defs, &mut seen_walk_tys, &mut foreign_needed);
    }
    for &ty in &export_layout_tys {
        collect_foreign_in_ty(world, ty, total_defs, &mut seen_walk_tys, &mut foreign_needed);
    }
    for idef in &impl_defs_pre {
        if (*idef as usize) < total_defs && !world.ext.def_src.contains_key(idef) {
            collect_foreign_in_ty(world, world.impl_self[idef], total_defs, &mut seen_walk_tys, &mut foreign_needed);
            if let Some(bounds) = world.bounds.get(idef) {
                for &(subject, trait_def, ref args) in bounds {
                    if world.ext.def_src.contains_key(&trait_def) {
                        foreign_needed.insert(trait_def);
                    }
                    collect_foreign_in_ty(world, subject, total_defs, &mut seen_walk_tys, &mut foreign_needed);
                    for &arg in args {
                        collect_foreign_in_ty(world, arg, total_defs, &mut seen_walk_tys, &mut foreign_needed);
                    }
                }
            }
            if let Some((tdef, targs)) = world.impl_trait.get(idef) {
                if (*tdef as usize) < total_defs && world.ext.def_src.contains_key(tdef) {
                    foreign_needed.insert(*tdef);
                }
                for &ta in targs {
                    collect_foreign_in_ty(world, ta, total_defs, &mut seen_walk_tys, &mut foreign_needed);
                }
            }
        }
    }
    for (&(mod_def, _), &target_def) in world.types_ns.iter() {
        if (mod_def as usize) < total_defs
            && (target_def as usize) < total_defs
            && !world.ext.def_src.contains_key(&mod_def)
            && world.ext.def_src.contains_key(&target_def)
        {
            foreign_needed.insert(target_def);
        }
    }
    for (&(mod_def, _), &target_def) in world.values_ns.iter() {
        if (mod_def as usize) < total_defs
            && (target_def as usize) < total_defs
            && !world.ext.def_src.contains_key(&mod_def)
            && world.ext.def_src.contains_key(&target_def)
        {
            foreign_needed.insert(target_def);
        }
    }
    for &ty in &export_layout_tys {
        collect_foreign_in_ty(world, ty, total_defs, &mut seen_walk_tys, &mut foreign_needed);
    }
    for (&(def, args), &idx) in &world.monos {
        if world.mono[idx as usize].local && world.ext.def_src.contains_key(&def) {
            foreign_needed.insert(def);
            collect_foreign_in_ty(world, args, total_defs, &mut seen_walk_tys, &mut foreign_needed);
        }
    }
    let mut parent_stack: Vec<u32> = foreign_needed.iter().copied().collect();
    while let Some(d) = parent_stack.pop() {
        let p = world.def_parent[d as usize];
        if p != FRONT_NONE && (p as usize) < total_defs && world.ext.def_src.contains_key(&p) && foreign_needed.insert(p) {
            parent_stack.push(p);
        }
    }

    let mut path_buf = String::with_capacity(64);
    let mut seg_buf: Vec<&str> = Vec::with_capacity(8);
    for (def, slot) in def_map.iter_mut().enumerate().take(total_defs) {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let kind = nrx_map_def_kind(world.kind(def_u32));
        nrx_write_local_def_path(world, def_u32, crate_name, &mut seg_buf, &mut path_buf);
        let name = world.name(def_u32);
        let hash = nrx_stable_def_hash(stable_crate_id, &path_buf, kind as u8, def_u32);
        *slot = b.def_with_krate(hash, &path_buf, name, kind, local_krate_str, nrx_schema::DEF_PUBLIC);
        if world.kind(def_u32) == FrontDefKind::Static {
            nanorust_front::program::export_static_symbol(&mut b, module, world, crate_name, def_u32, *slot);
        }
    }
    let mut foreign_sorted: Vec<(u128, String, u32)> = foreign_needed
        .into_iter()
        .filter_map(|def_u32| {
            let &(rec_id, rec_def) = world.ext.def_src.get(&def_u32)?;
            let rec = world.ext.recs[rec_id as usize];
            let hash = rec.def_hash(rec_def);
            let mut path = String::new();
            rec.def_path(rec_def, &mut path);
            Some((hash, path, def_u32))
        })
        .collect();
    foreign_sorted.sort_by(|a, c| a.0.cmp(&c.0).then_with(|| a.1.cmp(&c.1)));
    for (hash, path, def_u32) in foreign_sorted {
        let &(rec_id, rec_def) = world.ext.def_src.get(&def_u32).expect("foreign src");
        let rec = world.ext.recs[rec_id as usize];
        let name = rec.def_name(rec_def);
        let kind = nrx_schema::DefKind::from_u8(rec.def_kind(rec_def)).unwrap_or(nrx_schema::DefKind::Mod);
        let krate = rec.str(rec.u32(NrxS::DefKrate, rec_def as usize));
        let flags = rec.def_flags(rec_def) | nrx_schema::DEF_FOREIGN;
        def_map[def_u32 as usize] = b.def(hash, &path, name, kind, krate, flags);
    }

    for def in 0..total_defs {
        let row = def_map[def];
        if row == FRONT_NONE {
            continue;
        }
        if let Some(kernel) = world.kernel_defs.get(&(def as u32)) {
            b.set(NrxS::DefKernel, row, kernel.export_code() as u128);
        }
        let parent = world.def_parent[def];
        let parent_row = if parent != FRONT_NONE && (parent as usize) < def_map.len() && parent as usize != def {
            def_map[parent as usize]
        } else {
            FRONT_NONE
        };
        b.set(NrxS::DefParent, row, parent_row as u128);
    }
    if let Some(&root_row) = def_map.first()
        && root_row != FRONT_NONE
    {
        let root_file_str = root_path.to_string_lossy();
        let root_file_id = b.str(&root_file_str);
        b.set(NrxS::DefSpanFile, root_row, root_file_id as u128);
    }

    let erased_region = b.region(nrx_schema::Region::Erased, 0, 0);
    let mut ty_memo: FastMap<FrontTy, u32> = FastMap::default();

    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let row = def_map[def];
        if row == FRONT_NONE {
            continue;
        }
        let n_params = world.def_params[def];
        if n_params > 0 {
            let gen_row = b.rows(NrxS::GenParent);
            let parent_gen = {
                let p = world.def_parent[def];
                if p != FRONT_NONE && (p as usize) < def_map.len() {
                    let pr = def_map[p as usize];
                    if pr != FRONT_NONE {
                        b.get_u32(NrxS::DefGenerics, pr)
                    } else {
                        FRONT_NONE
                    }
                } else {
                    FRONT_NONE
                }
            };
            b.push_u32(NrxS::GenParent, parent_gen);
            b.push_u8(NrxS::GenFlags, 0);
            b.open(NrxS::GenParamStart);
            let pnames = items.params.get(&def_u32);
            let pkinds = world.def_param_kinds.get(&def_u32);
            for i in 0..n_params {
                let pkind = pkinds.and_then(|ks| ks.get(i as usize).copied()).unwrap_or(nrx_schema::PARAM_TYPE);
                let raw_name = pnames
                    .and_then(|v| v.get(i as usize))
                    .map(|&s| world.syms.str(s))
                    .filter(|s| !s.is_empty());
                let pname = match raw_name {
                    Some(s) if pkind == nrx_schema::PARAM_LIFETIME && !s.starts_with("'") => b.str(&format!("'{s}")),
                    Some(s) => b.str(s),
                    None if pkind == nrx_schema::PARAM_LIFETIME => b.str(&format!("'a{i}")),
                    None => b.str(&format!("T{i}")),
                };
                b.push_u32(NrxS::ParamName, pname);
                b.push_u8(NrxS::ParamKind, pkind);
                b.push_u32(NrxS::ParamIndex, i);
                b.push_u32(NrxS::ParamDef, row);
                let default = defaults.get(&(def_u32, i)).map_or(FRONT_NONE, |&ty| {
                    nrx_export_generic_arg(world, &mut b, &def_map, erased_region, ty, &mut ty_memo)
                });
                b.push_u32(NrxS::ParamDefault, default);
            }
            let mut predicates = Vec::new();
            if world.impl_self.contains_key(&def_u32)
                && let Some(bounds) = world.bounds.get(&def_u32)
            {
                for &(subject, trait_def, ref args) in bounds {
                    let trait_row = def_map[trait_def as usize];
                    assert_ne!(trait_row, FRONT_NONE);
                    let mut params = Vec::with_capacity(args.len() + 1);
                    for ty in std::iter::once(subject).chain(args.iter().copied()) {
                        params.push(nrx_export_generic_arg(world, &mut b, &def_map, erased_region, ty, &mut ty_memo));
                    }
                    let list = b.list(&params);
                    let pred = b.pred(nrx_schema::Pred::Trait, trait_row, list, nrx_schema::POLARITY_POSITIVE, 0);
                    predicates.push(nrx_schema::tagged(nrx_schema::TAG_PRED, pred));
                }
            }
            let preds = b.list(&predicates);
            b.push_u32(NrxS::GenPreds, preds);
            b.set(NrxS::DefGenerics, row, gen_row as u128);
        }
        let ty = world.def_ty[def];
        if !ty.is_none() {
            let ety = nrx_export_ty(world, &mut b, &def_map, erased_region, ty, &mut ty_memo);
            b.set(NrxS::DefType, row, ety as u128);
        }
    }

    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let kind = world.kind(def_u32);
        let adt_kind = match kind {
            FrontDefKind::Struct => nrx_schema::ADT_STRUCT,
            FrontDefKind::Enum => nrx_schema::ADT_ENUM,
            FrontDefKind::Union => nrx_schema::ADT_UNION,
            _ => continue,
        };
        let adt_row = b.rows(NrxS::AdtDef);
        b.push_u32(NrxS::AdtDef, def_map[def]);
        b.push_u8(NrxS::AdtKind, adt_kind);
        b.push_u32(NrxS::AdtRepr, 0);
        b.open(NrxS::AdtVariantStart);
        let single_variant = [def_u32];
        let variants: &[u32] = if kind == FrontDefKind::Enum {
            &world.def_variants[def]
        } else {
            &single_variant
        };
        for &vdef in variants {
            let vidx = vdef as usize;
            let vrow = def_map[vidx];
            let vname = b.str(world.name(vdef));
            let discr = if vidx < world.def_discr.len() { world.def_discr[vidx] } else { 0 };
            let ctor = if vidx < world.def_ctor_fn.domain_size() && world.def_ctor_fn.contains(vdef) {
                nrx_schema::CTOR_FN
            } else {
                nrx_schema::CTOR_NONE
            };
            b.push_u32(NrxS::VarDef, vrow);
            b.push_u32(NrxS::VarName, vname);
            b.push_u128(NrxS::VarDiscr, discr);
            b.push_u8(NrxS::VarCtor, ctor);
            b.open(NrxS::VarFieldStart);
            for field in &world.def_fields[vidx] {
                let fname = b.str(world.syms.str(field.name));
                let fdef_row = if field.def != FRONT_NONE && (field.def as usize) < def_map.len() {
                    def_map[field.def as usize]
                } else {
                    FRONT_NONE
                };
                let fty = nrx_export_ty(world, &mut b, &def_map, erased_region, field.ty, &mut ty_memo);
                b.push_u32(NrxS::FieldDef, fdef_row);
                b.push_u32(NrxS::FieldName, fname);
                b.push_u32(NrxS::FieldTy, fty);
                b.push_u8(NrxS::FieldVis, 1);
            }
        }
        b.set(NrxS::DefExtra, def_map[def], adt_row as u128);
    }

    let mut children_by_parent: FastMap<u32, Vec<u32>> = FastMap::default();
    for (def, &p) in world.def_parent.iter().enumerate().take(total_defs) {
        if p != FRONT_NONE && (p as usize) < total_defs && p as usize != def {
            children_by_parent.entry(p).or_default().push(def as u32);
        }
    }

    let mut assoc_rows: FastMap<u32, u32> = FastMap::default();
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let akind = match world.kind(def_u32) {
            FrontDefKind::AssocFn => nrx_schema::ASSOC_FN,
            FrontDefKind::AssocConst => nrx_schema::ASSOC_CONST,
            FrontDefKind::AssocTy => nrx_schema::ASSOC_TYPE,
            _ => continue,
        };
        let parent = world.def_parent[def];
        let container = if parent != FRONT_NONE && (parent as usize) < def_map.len() {
            def_map[parent as usize]
        } else {
            FRONT_NONE
        };
        let arow = b.rows(NrxS::AssocDef);
        let aname = b.str(world.name(def_u32));
        let mut aflags = 0u8;
        if def < world.def_has_self.domain_size() && world.def_has_self.contains(def_u32) {
            aflags |= nrx_schema::ASSOC_HAS_SELF;
        }
        b.push_u32(NrxS::AssocDef, def_map[def]);
        b.push_u8(NrxS::AssocKind, akind);
        b.push_u32(NrxS::AssocName, aname);
        b.push_u32(NrxS::AssocContainer, container);
        b.push_u32(NrxS::AssocTraitItem, FRONT_NONE);
        b.push_u8(NrxS::AssocFlags, aflags);
        assoc_rows.insert(def_u32, arow);
    }

    let mut items_buf: Vec<u32> = Vec::new();
    for (def, &def_row) in def_map.iter().enumerate() {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != FrontDefKind::Trait {
            continue;
        }
        items_buf.clear();
        if let Some(kids) = children_by_parent.get(&def_u32) {
            for &kid in kids {
                if let Some(&arow) = assoc_rows.get(&kid) {
                    items_buf.push(arow);
                }
            }
        }
        let assoc_list = b.list(&items_buf);
        let trow = b.rows(NrxS::TraitDef);
        b.push_u32(NrxS::TraitDef, def_row);
        b.push_u32(NrxS::TraitFlags, 0);
        b.push_u32(NrxS::TraitAssoc, assoc_list);
        b.set(NrxS::DefExtra, def_row, trow as u128);
    }

    let mut arg_ids_buf: Vec<u32> = Vec::new();
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != FrontDefKind::Impl {
            continue;
        }
        let Some(&self_ty) = world.impl_self.get(&def_u32) else {
            continue;
        };
        let self_ety = nrx_export_ty(world, &mut b, &def_map, erased_region, self_ty, &mut ty_memo);
        let (trait_row, trait_list) = if let Some((tdef, targs)) = world.impl_trait.get(&def_u32) {
            let trow = if (*tdef as usize) < def_map.len() {
                def_map[*tdef as usize]
            } else {
                FRONT_NONE
            };
            arg_ids_buf.clear();
            arg_ids_buf.push(nrx_schema::tagged(nrx_schema::TAG_TY, self_ety));
            if targs.is_empty() && (*tdef as usize) < world.def_params.len() && world.def_params[*tdef as usize] == 2 {
                let tname = world.name(*tdef);
                if matches!(
                    tname,
                    "PartialEq" | "PartialOrd" | "Add" | "Sub" | "Mul" | "Div" | "Rem" | "BitAnd" | "BitOr" | "BitXor" | "Shl" | "Shr"
                ) {
                    arg_ids_buf.push(nrx_schema::tagged(nrx_schema::TAG_TY, self_ety));
                }
            }
            for &targ in targs {
                arg_ids_buf.push(nrx_export_generic_arg(world, &mut b, &def_map, erased_region, targ, &mut ty_memo));
            }
            (trow, b.list(&arg_ids_buf))
        } else {
            (FRONT_NONE, b.list(&[]))
        };
        let simple_hash = nrx_simple_self_hash(world, &b, &def_map, self_ty);
        items_buf.clear();
        if let Some(kids) = children_by_parent.get(&def_u32) {
            for &kid in kids {
                if let Some(&arow) = assoc_rows.get(&kid) {
                    items_buf.push(arow);
                }
            }
        }
        let assoc_list = b.list(&items_buf);
        let irow = b.rows(NrxS::ImplDef);
        b.push_u32(NrxS::ImplDef, def_map[def]);
        b.push_u32(NrxS::ImplTrait, trait_row);
        b.push_u32(NrxS::ImplList, trait_list);
        b.push_u32(NrxS::ImplSelf, self_ety);
        b.push_u32(NrxS::ImplFlags, 0);
        b.push_u128(NrxS::ImplSimple, simple_hash);
        b.push_u32(NrxS::ImplAssoc, assoc_list);
        b.set(NrxS::DefExtra, def_map[def], irow as u128);
    }

    {
        let mut combined_children: BTreeMap<(u32, &str, u32), u8> = BTreeMap::new();
        for (&(mod_def, name_sym), &target_def) in world.types_ns.iter() {
            if (mod_def as usize) < total_defs
                && (target_def as usize) < total_defs
                && !world.ext.def_src.contains_key(&mod_def)
                && def_map[mod_def as usize] != FRONT_NONE
                && def_map[target_def as usize] != FRONT_NONE
            {
                let key = (def_map[mod_def as usize], world.syms.str(name_sym), def_map[target_def as usize]);
                *combined_children.entry(key).or_insert(nrx_schema::CHILD_PUBLIC) |= nrx_schema::CHILD_NS_TYPE;
            }
        }
        for (&(mod_def, name_sym), &target_def) in world.values_ns.iter() {
            if (mod_def as usize) < total_defs
                && (target_def as usize) < total_defs
                && !world.ext.def_src.contains_key(&mod_def)
                && def_map[mod_def as usize] != FRONT_NONE
                && def_map[target_def as usize] != FRONT_NONE
            {
                let key = (def_map[mod_def as usize], world.syms.str(name_sym), def_map[target_def as usize]);
                *combined_children.entry(key).or_insert(nrx_schema::CHILD_PUBLIC) |= nrx_schema::CHILD_NS_VALUE;
            }
        }
        for ((mod_row, name, res_row), flags) in combined_children {
            let name_id = b.str(name);
            b.push_u32(NrxS::ChildModule, mod_row);
            b.push_u32(NrxS::ChildName, name_id);
            b.push_u32(NrxS::ChildRes, res_row);
            b.push_u8(NrxS::ChildPrim, 0);
            b.push_u8(NrxS::ChildFlags, flags);
        }
    }

    let empty_list = b.list(&[]);
    let mut exported_mono_symbols: FastSet<String> = FastSet::with_capacity_and_hasher(emitted_concrete_fns.len(), Default::default());
    let mut sig_buf = String::with_capacity(64);

    let mut layout_memo: FastMap<u32, u32> = FastMap::default();
    for ty in export_layout_tys {
        let Ok(lid) = nanorust_front::layout::layout(world, ty) else {
            continue;
        };
        if lid == FRONT_NONE || (lid as usize) >= world.layouts.len() {
            continue;
        }
        let lay_flags = match world.layouts[lid as usize].flags {
            Some(f) => f,
            None => match world.needs_drop(ty) {
                Some(true) => nrx_schema::LAYOUT_NEEDS_DROP,
                _ => 0,
            },
        };
        let ety = nrx_export_ty(world, &mut b, &def_map, erased_region, ty, &mut ty_memo);
        let _ = nrx_export_layout(world, &mut b, lid, ety, Some(lay_flags), &mut layout_memo);
    }

    for &(def, ref symbol, n_params) in &emitted_concrete_fns {
        let foreign = world.foreign_defs.contains(&(def as u32));
        if !foreign && !exported_mono_symbols.insert(symbol.clone()) {
            continue;
        }
        let sig_ty = world.def_ty[def];
        let Ok((sig, arg_passes, ret_pass)) = fn_abi(world, sig_ty) else {
            continue;
        };
        let mono_list = if n_params == 0 {
            empty_list
        } else {
            let regs = vec![nrx_schema::tagged(nrx_schema::TAG_REGION, erased_region); n_params as usize];
            b.list(&regs)
        };
        let abi_row = b.rows(NrxS::AbiConv);
        b.push_u8(NrxS::AbiConv, 0);
        b.push_u8(NrxS::AbiFlags, if foreign { 0 } else { nrx_schema::ABI_CAN_UNWIND });
        b.open(NrxS::AbiArgStart);
        b.push_u8(NrxS::ArgMode, nrx_export_pass_mode(ret_pass));
        b.push_u32(NrxS::ArgLayout, FRONT_NONE);
        b.push_u32(NrxS::ArgAttrs, 0);
        b.open(NrxS::ArgCastStart);
        for pass in arg_passes {
            b.push_u8(NrxS::ArgMode, nrx_export_pass_mode(pass));
            b.push_u32(NrxS::ArgLayout, FRONT_NONE);
            b.push_u32(NrxS::ArgAttrs, 0);
            b.open(NrxS::ArgCastStart);
        }
        let sym_id = b.str(symbol);
        nrx_format_sig_into(&sig, &mut sig_buf);
        let sig_id = b.str(&sig_buf);
        b.push_u32(NrxS::MonoDef, def_map[def]);
        b.push_u32(NrxS::MonoList, mono_list);
        b.push_u8(NrxS::MonoKind, nrx_schema::MONO_ITEM);
        b.push_u32(NrxS::MonoSymbol, sym_id);
        b.push_u32(NrxS::MonoAbi, abi_row);
        b.push_u32(NrxS::MonoSig, sig_id);
        b.push_u8(NrxS::MonoShim, 0);
    }

    let mut world_monos: Vec<(u32, FrontTy, u32)> = Vec::new();
    for (&(def, args_ty), &mono_idx) in &world.monos {
        let Some(mono) = world.mono.get(mono_idx as usize) else {
            continue;
        };
        if !mono.local || !exported_mono_symbols.insert(mono.symbol.clone()) {
            continue;
        }
        if (def as usize) >= def_map.len() || def_map[def as usize] == FRONT_NONE {
            continue;
        }
        world_monos.push((def_map[def as usize], args_ty, mono_idx));
    }
    world_monos.sort_by(|a, c| world.mono[a.2 as usize].symbol.cmp(&world.mono[c.2 as usize].symbol));
    for (def_row, args_ty, mono_idx) in world_monos {
        let m = &world.mono[mono_idx as usize];
        let mono_list = if m.symbol.starts_with("__nrx_") || args_ty.is_none() || world.tys.args_of(args_ty).is_empty() {
            empty_list
        } else {
            let mut tagged = Vec::new();
            for &arg in world.tys.args_of(args_ty) {
                match world.tys.kind(arg) {
                    FrontK::Region => tagged.push(nrx_schema::tagged(nrx_schema::TAG_REGION, erased_region)),
                    FrontK::ConstInt => {
                        let usize_ty = b.ty(nrx_schema::Ty::Uint, 0, 0, 0, 0);
                        let c = b.konst(nrx_schema::Const::Leaf, usize_ty, 0, 0, world.tys.const_int_val(arg));
                        tagged.push(nrx_schema::tagged(nrx_schema::TAG_CONST, c));
                    }
                    _ => {
                        let ety = nrx_export_ty(world, &mut b, &def_map, erased_region, arg, &mut ty_memo);
                        tagged.push(nrx_schema::tagged(nrx_schema::TAG_TY, ety));
                    }
                }
            }
            b.list(&tagged)
        };
        let abi_row = b.rows(NrxS::AbiConv);
        b.push_u8(NrxS::AbiConv, 0);
        b.push_u8(NrxS::AbiFlags, if m.can_unwind { nrx_schema::ABI_CAN_UNWIND } else { 0 });
        b.open(NrxS::AbiArgStart);
        nrx_push_arg_pass(&mut b, m.ret, &m.ret_cast);
        for (idx, &pass) in m.args.iter().enumerate() {
            let cast = m.arg_casts.get(idx).map(|v| v.as_slice()).unwrap_or(&[]);
            nrx_push_arg_pass(&mut b, pass, cast);
        }
        let sym_id = b.str(&m.symbol);
        nrx_format_sig_into(&m.sig, &mut sig_buf);
        let sig_id = b.str(&sig_buf);
        b.push_u32(NrxS::MonoDef, def_row);
        b.push_u32(NrxS::MonoList, mono_list);
        b.push_u8(NrxS::MonoKind, nrx_schema::MONO_ITEM);
        b.push_u32(NrxS::MonoSymbol, sym_id);
        b.push_u32(NrxS::MonoAbi, abi_row);
        b.push_u32(NrxS::MonoSig, sig_id);
        b.push_u8(NrxS::MonoShim, 0);
    }

    if let Some(cfg) = &items.cfg {
        b.crate_cfg(cfg);
    }
    if !macro_imports.is_empty() {
        let mut entries = Vec::with_capacity(macro_imports.len() * 3);
        for &(name, edition, source) in macro_imports {
            entries.push(b.str(name));
            entries.push(match edition {
                Edition::E2015 => 2015,
                Edition::E2018 => 2018,
                Edition::E2021 => 2021,
                Edition::E2024 => 2024,
            });
            entries.push(b.str(source));
        }
        let list = b.list(&entries);
        assert_eq!(b.rows(NrxS::Meta), nrx_schema::META_MACRO_IMPORTS);
        b.push_u128(NrxS::Meta, u128::from(list));
    }
    nanorust_front::program::export_const_ir(&mut b, module, world, items, &def_map, &emitted_concrete_fns);
    if let Some(edition) = items.files.first().and_then(|file| file.file.edition) {
        while b.rows(NrxS::Meta) < nrx_schema::META_EDITION {
            let empty = b.list(&[]);
            b.push_u128(NrxS::Meta, u128::from(empty));
        }
        b.push_u128(
            NrxS::Meta,
            match edition {
                Edition::E2015 => 2015,
                Edition::E2018 => 2018,
                Edition::E2021 => 2021,
                Edition::E2024 => 2024,
            },
        );
    }
    b.finish_reusable(crate_name, stable_crate_id, out);
}

fn nrx_push_arg_pass(b: &mut NrxBuilder, pass: FrontPass, cast: &[(u64, IrType)]) {
    b.push_u8(NrxS::ArgMode, nrx_export_pass_mode(pass));
    b.push_u32(NrxS::ArgLayout, FRONT_NONE);
    b.push_u32(NrxS::ArgAttrs, 0);
    b.open(NrxS::ArgCastStart);
    for &(off, ty) in cast {
        b.push(NrxS::CastOffset, off as u128);
        b.push_u8(NrxS::CastType, IrType::ALL.iter().position(|t| *t == ty).unwrap_or(0) as u8);
    }
}

fn nrx_stable_def_hash(stable_crate_id: u64, path: &str, kind: u8, def: u32) -> u128 {
    let mut lo = 0xcbf2_9ce4_8422_2325u64;
    for &byte in path.as_bytes() {
        lo = (lo ^ byte as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    lo = (lo ^ kind as u64).wrapping_mul(0x0000_0100_0000_01b3);
    lo = (lo ^ def as u64).wrapping_mul(0x0000_0100_0000_01b3);
    ((stable_crate_id as u128) << 64) | (lo as u128)
}

fn nrx_write_local_def_path<'a>(world: &'a FrontWorld, def: u32, crate_name: &str, segs: &mut Vec<&'a str>, out: &mut String) {
    segs.clear();
    let mut cur = def;
    let mut depth = 0usize;
    while cur != FRONT_NONE && (cur as usize) < world.def_parent.len() && depth < 64 {
        depth += 1;
        let parent = world.def_parent[cur as usize];
        if parent == FRONT_NONE || parent == cur {
            break;
        }
        let name = world.name(cur);
        if !name.is_empty() {
            segs.push(name);
        }
        cur = parent;
    }
    out.clear();
    out.push_str(crate_name);
    for &seg in segs.iter().rev() {
        out.push_str("::");
        out.push_str(seg);
    }
}

fn nrx_map_def_kind(kind: FrontDefKind) -> nrx_schema::DefKind {
    match kind {
        FrontDefKind::Crate | FrontDefKind::Mod => nrx_schema::DefKind::Mod,
        FrontDefKind::Fn => nrx_schema::DefKind::Fn,
        FrontDefKind::AssocFn => nrx_schema::DefKind::AssocFn,
        FrontDefKind::Struct => nrx_schema::DefKind::Struct,
        FrontDefKind::Enum => nrx_schema::DefKind::Enum,
        FrontDefKind::Union => nrx_schema::DefKind::Union,
        FrontDefKind::Variant => nrx_schema::DefKind::Variant,
        FrontDefKind::Const => nrx_schema::DefKind::Const,
        FrontDefKind::AssocConst => nrx_schema::DefKind::AssocConst,
        FrontDefKind::Static => nrx_schema::DefKind::Static,
        FrontDefKind::Trait => nrx_schema::DefKind::Trait,
        FrontDefKind::Impl => nrx_schema::DefKind::Impl,
        FrontDefKind::TyAlias => nrx_schema::DefKind::TyAlias,
        FrontDefKind::AssocTy => nrx_schema::DefKind::AssocTy,
        FrontDefKind::Use => nrx_schema::DefKind::Use,
        FrontDefKind::Macro => nrx_schema::DefKind::Macro,
        FrontDefKind::Foreign => nrx_schema::DefKind::ForeignTy,
        FrontDefKind::Opaque => nrx_schema::DefKind::OpaqueTy,
    }
}

fn nrx_export_pass_mode(pass: FrontPass) -> u8 {
    match pass {
        FrontPass::Ignore => nrx_schema::PASS_IGNORE,
        FrontPass::Direct => nrx_schema::PASS_DIRECT,
        FrontPass::Pair => nrx_schema::PASS_PAIR,
        FrontPass::Cast => nrx_schema::PASS_CAST,
        FrontPass::Indirect => nrx_schema::PASS_INDIRECT,
        FrontPass::IndirectOnStack => nrx_schema::PASS_INDIRECT_ON_STACK,
        FrontPass::Unsupported => nrx_schema::PASS_INDIRECT_UNSIZED,
    }
}

fn nrx_export_generic_arg(
    world: &FrontWorld,
    b: &mut NrxBuilder,
    def_map: &[u32],
    erased_region: u32,
    item: FrontTy,
    memo: &mut FastMap<FrontTy, u32>,
) -> u32 {
    match world.tys.kind(item) {
        FrontK::Region => nrx_schema::tagged(nrx_schema::TAG_REGION, erased_region),
        FrontK::ConstInt => {
            let usize_ty = b.ty(nrx_schema::Ty::Uint, 0, 0, 0, 0);
            let c = b.konst(nrx_schema::Const::Leaf, usize_ty, 0, 0, world.tys.const_int_val(item));
            nrx_schema::tagged(nrx_schema::TAG_CONST, c)
        }
        _ => nrx_schema::tagged(nrx_schema::TAG_TY, nrx_export_ty(world, b, def_map, erased_region, item, memo)),
    }
}

fn nrx_export_ty_list(
    world: &FrontWorld,
    b: &mut NrxBuilder,
    def_map: &[u32],
    erased_region: u32,
    args: &[FrontTy],
    memo: &mut FastMap<FrontTy, u32>,
) -> u32 {
    if args.is_empty() {
        return 0;
    }
    let mut encode = |item| nrx_export_generic_arg(world, b, def_map, erased_region, item, memo);
    if args.len() <= 16 {
        let mut items = [0u32; 16];
        for (i, &item) in args.iter().enumerate() {
            items[i] = encode(item);
        }
        b.list(&items[..args.len()])
    } else {
        let items: Vec<u32> = args.iter().map(|&item| encode(item)).collect();
        b.list(&items)
    }
}

fn nrx_export_ty(
    world: &FrontWorld,
    b: &mut NrxBuilder,
    def_map: &[u32],
    erased_region: u32,
    ty: FrontTy,
    memo: &mut FastMap<FrontTy, u32>,
) -> u32 {
    if let Some(&id) = memo.get(&ty) {
        return id;
    }
    let empty = 0u32;
    if ty.is_none() {
        return b.ty(nrx_schema::Ty::Error, 0, 0, 0, empty);
    }
    let k = world.tys.kind(ty);
    let a = world.tys.a(ty);
    let b_op = world.tys.b(ty);
    let ety = match k {
        FrontK::Bool => b.ty(nrx_schema::Ty::Bool, 0, 0, 0, empty),
        FrontK::Char => b.ty(nrx_schema::Ty::Char, 0, 0, 0, empty),
        FrontK::I8 => b.ty(nrx_schema::Ty::Int, 1, 0, 0, empty),
        FrontK::I16 => b.ty(nrx_schema::Ty::Int, 2, 0, 0, empty),
        FrontK::I32 => b.ty(nrx_schema::Ty::Int, 3, 0, 0, empty),
        FrontK::I64 => b.ty(nrx_schema::Ty::Int, 4, 0, 0, empty),
        FrontK::I128 => b.ty(nrx_schema::Ty::Int, 5, 0, 0, empty),
        FrontK::Isize => b.ty(nrx_schema::Ty::Int, 0, 0, 0, empty),
        FrontK::U8 => b.ty(nrx_schema::Ty::Uint, 1, 0, 0, empty),
        FrontK::U16 => b.ty(nrx_schema::Ty::Uint, 2, 0, 0, empty),
        FrontK::U32 => b.ty(nrx_schema::Ty::Uint, 3, 0, 0, empty),
        FrontK::U64 => b.ty(nrx_schema::Ty::Uint, 4, 0, 0, empty),
        FrontK::U128 => b.ty(nrx_schema::Ty::Uint, 5, 0, 0, empty),
        FrontK::Usize => b.ty(nrx_schema::Ty::Uint, 0, 0, 0, empty),
        FrontK::F32 => b.ty(nrx_schema::Ty::Float, 1, 0, 0, empty),
        FrontK::F64 => b.ty(nrx_schema::Ty::Float, 2, 0, 0, empty),
        FrontK::Str => b.ty(nrx_schema::Ty::Str, 0, 0, 0, empty),
        FrontK::Dyn | FrontK::ArrayConst => nanorust_front::program::export_ty(world, b, def_map, erased_region, ty, memo),
        FrontK::Never => b.ty(nrx_schema::Ty::Never, 0, 0, 0, empty),
        FrontK::Tuple => {
            let args = world.tys.args_small(ty);
            let list = nrx_export_ty_list(world, b, def_map, erased_region, &args, memo);
            b.ty(nrx_schema::Ty::Tuple, 0, 0, 0, list)
        }
        FrontK::Ref | FrontK::RefMut => {
            let inner = nrx_export_ty(world, b, def_map, erased_region, FrontTy(a), memo);
            let mutbl = if k == FrontK::RefMut { 1 } else { 0 };
            b.ty(nrx_schema::Ty::Ref, inner, mutbl, erased_region, empty)
        }
        FrontK::Ptr | FrontK::PtrMut => {
            let inner = nrx_export_ty(world, b, def_map, erased_region, FrontTy(a), memo);
            let mutbl = if k == FrontK::PtrMut { 1 } else { 0 };
            b.ty(nrx_schema::Ty::RawPtr, inner, mutbl, 0, empty)
        }
        FrontK::Slice => {
            let inner = nrx_export_ty(world, b, def_map, erased_region, FrontTy(a), memo);
            b.ty(nrx_schema::Ty::Slice, inner, 0, 0, empty)
        }
        FrontK::Array => {
            let inner = nrx_export_ty(world, b, def_map, erased_region, FrontTy(a), memo);
            let usize_ty = b.ty(nrx_schema::Ty::Uint, 0, 0, 0, empty);
            let len_const = b.konst(nrx_schema::Const::Leaf, usize_ty, 0, empty, b_op as u128);
            b.ty(nrx_schema::Ty::Array, inner, len_const, 0, empty)
        }
        FrontK::Adt => {
            let def_row = if (a as usize) < def_map.len() {
                def_map[a as usize]
            } else {
                FRONT_NONE
            };
            if def_row == FRONT_NONE {
                b.ty(nrx_schema::Ty::Error, 0, 0, 0, empty)
            } else {
                let args = world.tys.args_small(ty);
                let list = nrx_export_ty_list(world, b, def_map, erased_region, &args, memo);
                b.ty(nrx_schema::Ty::Adt, def_row, 0, 0, list)
            }
        }
        FrontK::FnDef => {
            let def_row = if (a as usize) < def_map.len() {
                def_map[a as usize]
            } else {
                FRONT_NONE
            };
            if def_row == FRONT_NONE {
                b.ty(nrx_schema::Ty::Error, 0, 0, 0, empty)
            } else {
                let args = world.tys.args_small(ty);
                let list = nrx_export_ty_list(world, b, def_map, erased_region, &args, memo);
                b.ty(nrx_schema::Ty::FnDef, def_row, 0, 0, list)
            }
        }
        FrontK::FnPtr => {
            let args = world.tys.args_small(ty);
            let list = nrx_export_ty_list(world, b, def_map, erased_region, &args, memo);
            let abi = b.str("Rust");
            let flags = if world.tys.b(ty) & nanorust_front::ty::FN_PTR_VARIADIC != 0 {
                nrx_schema::FN_PTR_VARIADIC
            } else {
                0
            };
            b.ty(nrx_schema::Ty::FnPtr, flags, 0, abi, list)
        }
        FrontK::Param => {
            let name = b.str(&format!("T{a}"));
            b.ty(nrx_schema::Ty::Param, a, name, 0, empty)
        }
        FrontK::Alias => {
            let def_row = if (a as usize) < def_map.len() {
                def_map[a as usize]
            } else {
                FRONT_NONE
            };
            if def_row == FRONT_NONE {
                b.ty(nrx_schema::Ty::Error, 0, 0, 0, empty)
            } else {
                let args = world.tys.args_small(ty);
                let list = nrx_export_ty_list(world, b, def_map, erased_region, &args, memo);
                b.ty(nrx_schema::Ty::Alias, nrx_schema::ALIAS_PROJECTION, def_row, 0, list)
            }
        }
        _ => b.ty(nrx_schema::Ty::Error, 0, 0, 0, empty),
    };
    memo.insert(ty, ety);
    ety
}

fn nrx_simple_self_hash(world: &mut FrontWorld, b: &NrxBuilder, def_map: &[u32], ty: FrontTy) -> u128 {
    match world.tys.kind(ty) {
        FrontK::Dyn => {
            let Some((principal, _)) = world.dyn_principal_trait(world.tys.a(ty)) else {
                return world.simple_key(ty).unwrap_or(0);
            };
            let Some(&row) = def_map.get(principal as usize).filter(|&&row| row != FRONT_NONE) else {
                return 0;
            };
            nrx_schema::SIMPLE_TAG | (14 << 64) | u128::from(b.def_hash(row) as u64)
        }
        FrontK::Adt => {
            let def = world.tys.a(ty) as usize;
            if def < def_map.len() && def_map[def] != FRONT_NONE {
                b.def_hash(def_map[def])
            } else {
                0
            }
        }
        _ => world.simple_key(ty).unwrap_or(0),
    }
}

fn nrx_export_scalar(b: &mut NrxBuilder, sc: FrontScalar) -> u32 {
    let prim = match sc.prim {
        FrontPrim::I8 => {
            if sc.signed {
                nrx_schema::PRIM_SIGNED
            } else {
                0
            }
        }
        FrontPrim::I16 => 1 | if sc.signed { nrx_schema::PRIM_SIGNED } else { 0 },
        FrontPrim::I32 => 2 | if sc.signed { nrx_schema::PRIM_SIGNED } else { 0 },
        FrontPrim::I64 => 3 | if sc.signed { nrx_schema::PRIM_SIGNED } else { 0 },
        FrontPrim::I128 => 4 | if sc.signed { nrx_schema::PRIM_SIGNED } else { 0 },
        FrontPrim::F32 => nrx_schema::PRIM_FLOAT | 1,
        FrontPrim::F64 => nrx_schema::PRIM_FLOAT | 2,
        FrontPrim::Ptr => nrx_schema::PRIM_POINTER,
    };
    b.scalar(prim, 0, sc.valid_lo, sc.valid_hi)
}

fn nrx_export_layout(
    world: &FrontWorld,
    b: &mut NrxBuilder,
    lid: u32,
    ety: u32,
    flags_override: Option<u8>,
    memo: &mut FastMap<u32, u32>,
) -> u32 {
    if ety == FRONT_NONE
        && let Some(&row) = memo.get(&lid)
    {
        return row;
    }
    let lay = &world.layouts[lid as usize];
    let mut var_rows = Vec::with_capacity(lay.variants.len());
    for &vlid in &lay.variants {
        if vlid != FRONT_NONE && (vlid as usize) < world.layouts.len() {
            var_rows.push(nrx_export_layout(world, b, vlid, FRONT_NONE, None, memo));
        }
    }
    let (repr_code, sc_a, sc_b) = match lay.repr {
        FrontRepr::Uninhabited => (nrx_schema::REPR_UNINHABITED | 0x80, FRONT_NONE, FRONT_NONE),
        FrontRepr::Scalar(s) => (nrx_schema::REPR_SCALAR, nrx_export_scalar(b, s), FRONT_NONE),
        FrontRepr::Pair(a, c) => (nrx_schema::REPR_SCALAR_PAIR, nrx_export_scalar(b, a), nrx_export_scalar(b, c)),
        FrontRepr::Memory => (nrx_schema::REPR_MEMORY_SIZED, FRONT_NONE, FRONT_NONE),
        FrontRepr::Unsized => (nrx_schema::REPR_MEMORY, FRONT_NONE, FRONT_NONE),
    };
    let align_pow = lay.align.max(1).trailing_zeros() as u8;
    let mut extra_tag_off: Option<u64> = None;
    let (lay_variants, tag_sc, tag_field, niche_lo, niche_hi, niche_start, untagged, niche_off, niche_sc) = match lay.tag {
        None => {
            let vk = if lay.repr == FrontRepr::Uninhabited {
                nrx_schema::VARIANTS_EMPTY
            } else {
                nrx_schema::VARIANTS_SINGLE
            };
            (vk, FRONT_NONE, 0u32, 0u32, 0u32, 0u128, 0u32, 0u64, FRONT_NONE)
        }
        Some((sc, off, FrontEncoding::Direct)) => {
            let s_id = nrx_export_scalar(b, sc);
            let tf = lay.offsets.iter().position(|&o| o == off).unwrap_or_else(|| {
                extra_tag_off = Some(off);
                lay.offsets.len()
            }) as u32;
            (nrx_schema::VARIANTS_DIRECT, s_id, tf, 0, 0, 0, 0, off, s_id)
        }
        Some((sc, off, FrontEncoding::Niche { untagged, lo, hi, start })) => {
            let s_id = nrx_export_scalar(b, sc);
            let tf = lay.offsets.iter().position(|&o| o == off).unwrap_or_else(|| {
                extra_tag_off = Some(off);
                lay.offsets.len()
            }) as u32;
            (nrx_schema::VARIANTS_NICHE, s_id, tf, lo, hi, start, untagged, off, s_id)
        }
    };
    let total_fields = lay.offsets.len() + usize::from(extra_tag_off.is_some());
    let row = b.rows(NrxS::LayTy);
    b.push_u32(NrxS::LayTy, ety);
    b.push(NrxS::LaySize, lay.size as u128);
    b.push_u8(NrxS::LayAlign, align_pow);
    b.push_u8(NrxS::LayRepr, repr_code);
    b.push_u32(NrxS::LayScA, sc_a);
    b.push_u32(NrxS::LayScB, sc_b);
    b.push_u8(
        NrxS::LayFields,
        if total_fields == 0 {
            nrx_schema::FIELDS_PRIMITIVE
        } else {
            nrx_schema::FIELDS_ARBITRARY
        },
    );
    b.open(NrxS::LayFieldStart);
    for (i, &off) in lay.offsets.iter().enumerate() {
        b.push(NrxS::FieldOffset, off as u128);
        b.push_u32(NrxS::FieldMemIndex, i as u32);
    }
    if let Some(off) = extra_tag_off {
        b.push(NrxS::FieldOffset, off as u128);
        b.push_u32(NrxS::FieldMemIndex, lay.offsets.len() as u32);
    }
    b.push_u8(NrxS::LayVariants, lay_variants);
    b.push_u32(NrxS::LayVariantIndex, lay.variant);
    b.push_u32(NrxS::LayTag, tag_sc);
    b.push_u32(NrxS::LayTagField, tag_field);
    b.push_u32(NrxS::LayNicheLo, niche_lo);
    b.push_u32(NrxS::LayNicheHi, niche_hi);
    b.push_u128(NrxS::LayNicheStart, niche_start);
    b.push_u32(NrxS::LayUntagged, untagged);
    b.open(NrxS::LayVariantStart);
    for vr in var_rows {
        b.push_u32(NrxS::VariantLayout, vr);
    }
    b.push(NrxS::LayNicheOffset, niche_off as u128);
    b.push_u32(NrxS::LayNicheScalar, niche_sc);
    b.push_u8(NrxS::LayFlags, flags_override.unwrap_or_else(|| lay.flags.unwrap_or(0)));
    if ety == FRONT_NONE {
        memo.insert(lid, row);
    }
    row
}

fn nrx_format_sig_into(sig: &IrSignature, out: &mut String) {
    out.clear();
    out.push_str(sig.call_conv.name());
    out.push_str(" (");
    for (idx, param) in sig.params.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        if sig.variadic == Some(idx as u32) {
            out.push_str("..., ");
        }
        nrx_format_param(out, param);
    }
    if sig.variadic == Some(sig.params.len() as u32) {
        if !sig.params.is_empty() {
            out.push_str(", ");
        }
        out.push_str("...");
    }
    out.push_str(") -> (");
    for (idx, ret) in sig.returns.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        nrx_format_param(out, ret);
    }
    out.push(')');
}

fn nrx_format_param(out: &mut String, param: &nanorust_ir::AbiParam) {
    out.push_str(param.ty.name());
    match param.kind {
        IrParamKind::Plain => {}
        IrParamKind::Zext => out.push_str(" zext"),
        IrParamKind::Sext => out.push_str(" sext"),
        IrParamKind::Sret => out.push_str(" sret"),
        IrParamKind::Vector => out.push_str(" vector"),
        IrParamKind::NoAlias { bytes: 0 } => out.push_str(" noalias"),
        IrParamKind::NoAlias { bytes } => out.push_str(&format!(" noalias({bytes})")),
        IrParamKind::ByVal { size, align } => out.push_str(&format!(" byval({size}, {align})")),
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

fn ensure_standalone_crt_file(cache_dir: &Path) -> Result<PathBuf, String> {
    let path = cache_dir.join("nanorust_standalone_crt_v5.o");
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
        target_features: host_target_features(),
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
        target_features: host_target_features(),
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
        let vbyte = MemFlags {
            align_log2: 0,
            volatile: true,
        };
        let byte = b.load(Type::I8, MemFlags::aligned(1), s_addr, 0);
        b.store(vbyte, byte, d_addr, 0);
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
            target_features: host_target_features(),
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
        let vbyte = MemFlags {
            align_log2: 0,
            volatile: true,
        };
        let byte = b.load(Type::I8, MemFlags::aligned(1), s_addr, 0);
        b.store(vbyte, byte, d_addr, 0);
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
        b.store(vbyte, byte2, d_addr2, 0);
        b.def_var(i_var, idx);
        b.jump(bwd_loop, &[]);

        b.switch_to_block(done_bb);
        b.ret(&[dst]);
        module.funcs.push(Function {
            name: "memmove".to_string(),
            sig: memcpy_sig,
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: host_target_features(),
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
        b.store(
            MemFlags {
                align_log2: 0,
                volatile: true,
            },
            byte,
            d_addr,
            0,
        );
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
            target_features: host_target_features(),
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
            target_features: host_target_features(),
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
            target_features: host_target_features(),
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
            target_features: host_target_features(),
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
            target_features: host_target_features(),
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
            target_features: host_target_features(),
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
            target_features: host_target_features(),
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    nanorust_front::patch::compile_host_object_with_opt(&module, false)
}

fn build_standalone_crt_x86_64_elf() -> Vec<u8> {
    let mut text = Vec::with_capacity(200);
    text.extend_from_slice(&[0x48, 0x89, 0x25]);
    let save_stack_reloc = text.len() as u64;
    text.extend_from_slice(&[0; 4]);
    let main_reloc = text.len() as u64 + 5;
    text.extend_from_slice(&[
        0x48, 0x83, 0xe4, 0xf0, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x89, 0xc7, 0xb8, 0xe7, 0x00, 0x00, 0x00, 0x0f, 0x05, 0x0f, 0x0b,
    ]);
    let start_size = text.len() as u64;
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
    let arg_off = text.len() as u64;
    text.extend_from_slice(&[0x48, 0x8b, 0x05]);
    let load_stack_reloc = text.len() as u64;
    text.extend_from_slice(&[0; 4]);
    text.extend_from_slice(&[0x48, 0x3b, 0x38, 0x73, 0x06, 0x48, 0x8b, 0x44, 0xf8, 0x08, 0xc3, 0x31, 0xc0, 0xc3]);
    let arg_size = text.len() as u64 - arg_off;
    let envp_off = text.len() as u64;
    text.extend_from_slice(&[0x48, 0x8b, 0x05]);
    let envp_stack_reloc = text.len() as u64;
    text.extend_from_slice(&[0; 4]);
    text.extend_from_slice(&[0x48, 0x8b, 0x08, 0x48, 0x8d, 0x44, 0xc8, 0x10, 0xc3]);
    let envp_size = text.len() as u64 - envp_off;

    let shstrtab: &[u8] = b"\0.text\0.rela.text\0.symtab\0.strtab\0.shstrtab\0.bss\0";
    let sh_text_name = 1u32;
    let sh_rela_name = 7u32;
    let sh_symtab_name = 18u32;
    let sh_strtab_name = 26u32;
    let sh_shstrtab_name = 34u32;
    let sh_bss_name = 44u32;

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
    let sym_arg_name = add_str("__nanorust_arg");
    let sym_envp_name = add_str("__nanorust_envp");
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
    let stack_sym_idx = 1u64;
    push_sym(&mut symtab, 0, 3, 6, 0, 0);
    let main_sym_idx = 2u64;
    push_sym(&mut symtab, sym_main_name, 0x10, 0, 0, 0);
    push_sym(&mut symtab, sym_start_name, 0x12, 1, 0, start_size);
    push_sym(&mut symtab, sym_arg_name, 0x12, 1, arg_off, arg_size);
    push_sym(&mut symtab, sym_envp_name, 0x12, 1, envp_off, envp_size);
    push_sym(&mut symtab, sym_write_name, 0x12, 1, write_off, 19);
    push_sym(&mut symtab, sym_stderr_name, 0x12, 1, stderr_off, 19);
    push_sym(&mut symtab, sym_mmap_name, 0x12, 1, mmap_off, mmap_size);
    push_sym(&mut symtab, sym_munmap_name, 0x12, 1, munmap_off, munmap_size);
    for off in panic_name_offs {
        push_sym(&mut symtab, off, 0x12, 1, panic_off, panic_size);
    }

    let mut rela = Vec::<u8>::new();
    for (offset, symbol, kind) in [
        (save_stack_reloc, stack_sym_idx, 2),
        (main_reloc, main_sym_idx, 4),
        (load_stack_reloc, stack_sym_idx, 2),
        (envp_stack_reloc, stack_sym_idx, 2),
    ] {
        rela.extend_from_slice(&offset.to_le_bytes());
        rela.extend_from_slice(&((symbol << 32) | kind).to_le_bytes());
        rela.extend_from_slice(&(-4i64).to_le_bytes());
    }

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
    out.extend_from_slice(shstrtab);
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
    push_shdr(&mut out, sh_symtab_name, 2, 0, symtab_off, symtab.len() as u64, 4, 2, 8, 24);
    push_shdr(&mut out, sh_strtab_name, 3, 0, strtab_off, strtab.len() as u64, 0, 0, 1, 0);
    push_shdr(&mut out, sh_shstrtab_name, 3, 0, shstrtab_off, shstrtab.len() as u64, 0, 0, 1, 0);
    push_shdr(&mut out, sh_bss_name, 8, 3, shoff, 8, 0, 0, 8, 0);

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
    out[60..62].copy_from_slice(&7u16.to_le_bytes());
    out[62..64].copy_from_slice(&5u16.to_le_bytes());
    out
}

struct DiscoveredTest {
    full_name: String,
    call_path: String,
    ignored: bool,
}

fn scan_tests_in_source(
    src: &nanorust_front::syn::Src<'_>,
    root: u32,
    cfg: &[(String, Option<String>)],
    prefix: &str,
    out: &mut Vec<DiscoveredTest>,
) {
    use nanorust_front::collect::cfg_off;
    use nanorust_syntax::{N, T};

    if cfg_off(src, Some(cfg), root) {
        return;
    }
    for item in src.children(root) {
        match src.kind(item) {
            N::ItemMod => {
                if let Some(name) = src.keyword_ident(item, T::KwMod) {
                    let path = format!("{prefix}{}::", src.text(name));
                    scan_tests_in_source(src, item, cfg, &path, out);
                }
            }
            N::ItemFn => {
                let mut test = false;
                let mut ignored = false;
                for attr in src.children_of_kind(item, N::Attr) {
                    let key = src.lo(attr) + 2;
                    if src.tok(key) != T::Ident {
                        continue;
                    }
                    match (src.text(key), src.tok(key + 1)) {
                        ("test", T::CloseBracket) => test = true,
                        ("ignore", T::CloseBracket | T::Eq) => ignored = true,
                        _ => {}
                    }
                }
                if test
                    && !cfg_off(src, Some(cfg), item)
                    && let Some(name) = src.keyword_ident(item, T::KwFn)
                {
                    let call_path = format!("{prefix}{}", src.text(name));
                    out.push(DiscoveredTest {
                        full_name: call_path.replace("r#", ""),
                        call_path,
                        ignored,
                    });
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_native_tests(
    opts: &NativeOpts,
    manifest_file: &Path,
    ws_root: &Path,
    target_dir: &Path,
    selected_roots: &[usize],
    packages: &[ResolvedPackage],
    pkg_features: &[BTreeSet<String>],
    pkg_build_results: &HashMap<usize, BuildScriptResult>,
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
    let mut jit_suites_objs: Vec<Vec<PathBuf>> = Vec::new();
    type SuiteEntry = (String, PathBuf, Vec<PathBuf>, Vec<PathBuf>, Option<Vec<u8>>, usize);
    let mut suite_entries: Vec<SuiteEntry> = Vec::new();
    for &pkg_idx in selected_roots {
        let pkg = &packages[pkg_idx];
        let mut test_sources: Vec<(String, PathBuf, Option<usize>)> = Vec::new();
        let package = pkg.name.replace('-', "_");
        if let Some((_, lib_path)) = &pkg.lib_target
            && (opts.bins.is_empty() || opts.lib_only)
        {
            test_sources.push((format!("{package}_unit"), lib_path.clone(), None));
        }
        if !opts.lib_only || !opts.bins.is_empty() {
            let own_lib = lib_node_for_pkg.get(&pkg_idx).copied();
            for (index, bin) in pkg.bin_targets.iter().enumerate() {
                if opts.bins.is_empty() || opts.bins.contains(&bin.name) {
                    test_sources.push((format!("{package}_bin_{index}_unit"), bin.path.clone(), own_lib));
                }
            }
        }
        let tests_dir = pkg.dir.join("tests");
        if !opts.lib_only
            && opts.bins.is_empty()
            && tests_dir.is_dir()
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

        let mut cfg = default_host_cfg();
        if sysroot.standalone {
            cfg.push(("nanorust_standalone".to_string(), None));
        }
        cfg.push(("test".to_string(), None));
        for feature in &pkg_features[pkg_idx] {
            cfg.push(("feature".to_string(), Some(feature.clone())));
        }
        if let Some(result) = pkg_build_results.get(&pkg_idx) {
            cfg.extend(result.cfgs.iter().cloned());
        }
        cfg.sort();
        cfg.dedup();

        for (suite_name, root_file, extra_lib_dep) in test_sources {
            let src_text = fs::read_to_string(&root_file).map_err(|e| format!("read {}: {e}", root_file.display()))?;
            let mut tests = Vec::new();
            {
                let mut parsed = nanorust_front::program::parse_edition(&root_file.to_string_lossy(), src_text.clone(), pkg.edition)?;
                if src_text.contains("cfg_attr") {
                    (parsed.source, parsed.file) =
                        nanorust_front::macros::expand_parsed(parsed.source, parsed.file, &parsed.path, pkg.edition, true, Some(&cfg));
                }
                scan_tests_in_source(&parsed.src(), parsed.file.ast.root(), &cfg, "", &mut tests);
            }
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
            let test_entry = format!("__nanorust_test_{}", hash_bytes(src_text.as_bytes()));
            let mut harness = src_text;
            harness.push('\n');
            if sysroot.standalone {
                harness.push_str("unsafe extern \"C\" { fn __nanorust_write_stdout(ptr: *const u8, len: usize) -> isize; }\n");
                harness.push_str(&format!("#[unsafe(no_mangle)]\nfn {test_entry}() -> i32 {{\n"));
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
                harness.push_str(&format!("#[unsafe(no_mangle)]\nfn {test_entry}() {{\n"));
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
            let mut dep_aliases: BTreeMap<String, String> = BTreeMap::new();
            if let Some(&own_lib) = lib_node_for_pkg.get(&pkg_idx) {
                dep_ids.extend_from_slice(&transitive_deps[own_lib]);
                dep_aliases = nodes[own_lib].dep_aliases.clone();
                if extra_lib_dep.is_some() {
                    dep_ids.push(own_lib);
                }
            }
            dep_ids.sort_unstable();
            dep_ids.dedup();
            let env_vars: BTreeMap<String, String> = BTreeMap::new();
            let disk_read = |p: &str| fs::read(p).ok();
            let menv = MacroEnv {
                env: Some(&env_vars),
                read_file: Some(&disk_read),
            };
            let mut dep_rlibs: Vec<PathBuf> = Vec::new();
            let mut dep_objs: Vec<PathBuf> = Vec::new();
            let mut kh = Hasher::new();
            kh.field("v", b"nanorust-native-test-obj-v18");
            kh.field("compiler_exe", compiler_exe_fingerprint().as_bytes());
            sysroot.hash_pointer_formatter(&mut kh);
            kh.field("suite", suite_name.as_bytes());
            kh.field("standalone", &[u8::from(sysroot.standalone)]);
            kh.field("release", &[u8::from(opts.release)]);
            kh.field("edition", &[pkg.edition as u8]);
            kh.field("harness", harness.as_bytes());
            for (key, value) in &cfg {
                kh.field("cfg_k", key.as_bytes());
                kh.field("cfg_v", value.as_deref().unwrap_or("").as_bytes());
            }
            for (ak, av) in &dep_aliases {
                kh.field("alias_k", ak.as_bytes());
                kh.field("alias_v", av.as_bytes());
            }
            for &did in &dep_ids {
                if let Some(du) = compiled[did].as_ref() {
                    kh.field("dep", du.nrx_hash.as_bytes());
                    dep_rlibs.push(du.rlib_path.clone());
                    dep_objs.push(du.obj_path.clone());
                }
            }
            let suite_hex = kh.finish().hex();
            let obj_path = cache_dir.join(format!("test_{suite_name}_{}.o", &suite_hex[..16]));
            let mut in_mem_obj: Option<Vec<u8>> = None;
            if !obj_path.is_file() {
                let hs = root_file.to_string_lossy().into_owned();
                let root_sf = expand_file_with_library(&hs, &harness, pkg.edition, true, Some(&cfg), &menv, None);
                let cfg_mod = cfg.clone();
                let mod_edition = pkg.edition;
                let mut load =
                    |parent: &str, name: &str, _: &str| -> Option<SourceFile> { load_submodule_file(parent, name, mod_edition, &cfg_mod) };
                let sys_nrx = sysroot.nrx_records()?;
                let mut deps: Vec<&'static [u8]> = Vec::with_capacity(sys_nrx.len() + dep_ids.len());
                deps.extend_from_slice(sys_nrx);
                for &did in &dep_ids {
                    if let Some(du) = compiled[did].as_ref() {
                        deps.push(du.nrx);
                    }
                }
                let cold_cfg = ColdConfig {
                    crate_name: suite_name.clone(),
                    cfg: Some(cfg.clone()),
                    overflow_checks: false,
                    panic_symbols: build_panic_symbols(sysroot),
                    workspace_deps: Vec::new(),
                };
                let test_lazy = LazyConfig {
                    enabled: true,
                    whole_workspace: false,
                    include_pub_roots: false,
                    roots: Vec::new(),
                };
                let (mut built, _) = if dep_aliases.is_empty() {
                    build_crate_with_deps_timed_cached_lazy(root_sf, &mut load, deps, cold_cfg, true, None, Some(&test_lazy))
                        .map_err(|e| format!("test suite '{suite_name}' front error: {e:?}"))?
                } else {
                    build_crate_with_deps_timed_aliases(root_sf, &mut load, deps, cold_cfg, &dep_aliases, true)
                        .map_err(|e| format!("test suite '{suite_name}' front error: {e:?}"))?
                };
                if built.signature_errors > 0 || !built.refused.is_empty() || built.unresolved_extern_calls > 0 {
                    return Err(format!("test suite '{suite_name}': {}", format_refusal_summary(&built)));
                }
                let funcs = &mut built.module.funcs;
                let entry = funcs
                    .iter()
                    .position(|f| f.name == test_entry && f.linkage == IrLinkage::Export && f.body.is_some())
                    .ok_or_else(|| format!("test suite '{suite_name}' missing generated entry"))?;
                if let Some(subject) = funcs.iter_mut().find(|f| f.name == "main" && f.body.is_some()) {
                    subject.name = test_entry;
                    subject.linkage = IrLinkage::Local;
                }
                funcs[FuncId::new(entry)].name = "main".to_string();
                wrap_void_main_for_bin(&mut built.module);
                sysroot.remap_module_imports(&mut built.module);
                apply_host_target_features(&mut built.module);
                guard_fast_tier_brif_pending(&mut built.module);
                let obj = nanorust_front::patch::compile_host_object_with_helpers(&built.module, true, &built.precompiled)
                    .map_err(|e| format!("test suite '{suite_name}' codegen: {e}"))?;
                write_atomic(&obj_path, &obj, 0o644)?;
                in_mem_obj = Some(obj);
            }
            let mut suite_objs = dep_objs;
            suite_objs.push(obj_path.clone());
            jit_suites_objs.push(suite_objs.clone());
            suite_entries.push((suite_name, obj_path, dep_rlibs, suite_objs, in_mem_obj, selected.len()));
            total_suites += 1;
            total_tests += selected.len();
        }
    }
    if opts.jit
        && sysroot.standalone
        && !opts.test_list
        && !jit_suites_objs.is_empty()
        && let Some(watched) = collect_fast_inputs(manifest_file, ws_root, packages, selected_roots, nodes, pkg_build_results, true)
    {
        write_fast_test_stamp(
            opts,
            manifest_file,
            target_dir,
            total_suites as u32,
            total_tests as u32,
            &watched,
            &jit_suites_objs,
        );
    }
    for (suite_name, obj_path, dep_rlibs, suite_objs, in_mem_obj, _) in &suite_entries {
        let exit_code = if opts.jit && sysroot.standalone {
            let inproc_res = if let Some(root_bytes) = in_mem_obj {
                let mut dep_bufs: Vec<Vec<u8>> = Vec::with_capacity(suite_objs.len().saturating_sub(1));
                let mut read_ok = true;
                for p in &suite_objs[..suite_objs.len().saturating_sub(1)] {
                    match fs::read(p) {
                        Ok(b) => dep_bufs.push(b),
                        Err(_) => {
                            read_ok = false;
                            break;
                        }
                    }
                }
                if read_ok {
                    let mut slices: Vec<&[u8]> = dep_bufs.iter().map(Vec::as_slice).collect();
                    slices.push(root_bytes.as_slice());
                    run_standalone_elf_inproc_slices(&slices)
                } else {
                    run_standalone_elf_inproc_paths(suite_objs)
                }
            } else {
                run_standalone_elf_inproc_paths(suite_objs)
            };
            if let Ok(rc) = inproc_res {
                rc
            } else if let Some(jit_bin) = find_sibling_tool("nanorust-jit") {
                let crt_path = ensure_standalone_crt_file(cache_dir)?;
                let rt_path = ensure_standalone_rt_file(cache_dir)?;
                let mut cmd = Command::new(&jit_bin);
                cmd.arg("run-elf").arg(&crt_path).arg(&rt_path);
                for o in suite_objs {
                    cmd.arg(o);
                }
                let st = cmd
                    .args(["--fn", "main"])
                    .current_dir(cwd)
                    .status()
                    .map_err(|e| format!("execute nanorust-jit {}: {e}", jit_bin.display()))?;
                st.code().unwrap_or(1)
            } else {
                let test_bin = profile_dir.join(format!("test_{suite_name}"));
                link_native_executable(obj_path, &[], dep_rlibs, &[], &[], sysroot, config, &test_bin, cache_dir)?;
                let st = Command::new(&test_bin)
                    .current_dir(cwd)
                    .status()
                    .map_err(|e| format!("execute test binary {}: {e}", test_bin.display()))?;
                st.code().unwrap_or(1)
            }
        } else {
            let test_bin = profile_dir.join(format!("test_{suite_name}"));
            link_native_executable(obj_path, &[], dep_rlibs, &[], &[], sysroot, config, &test_bin, cache_dir)?;
            let st = Command::new(&test_bin)
                .current_dir(cwd)
                .status()
                .map_err(|e| format!("execute test binary {}: {e}", test_bin.display()))?;
            st.code().unwrap_or(1)
        };
        if exit_code != 0 {
            return Ok(exit_code);
        }
    }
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

    let sysroot_nrx = find_sysroot_nrx_dir(None, &config).or_else(|| {
        let probe = NativeOpts {
            action: NativeAction::Build,
            manifest_path: None,
            target_dir: None,
            sysroot: None,
            sysroot_nrx: None,
            packages: Vec::new(),
            bins: Vec::new(),
            lib_only: true,
            release: false,
            no_default_features: false,
            all_features: false,
            features: Vec::new(),
            jobs: 1,
            verbose: false,
            quiet: true,
            standalone: false,
            jit: false,
            test_list: false,
            test_ignored: false,
            test_filters: Vec::new(),
            run_args: Vec::new(),
        };
        discover_sysroot(&probe, &config).ok().and_then(|s| s.nrx_dir)
    });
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

const FAST_STAMP_MAGIC: &[u8; 8] = b"NRFAST07";

fn fast_target_dir(opts: &NativeOpts, manifest_file: &Path) -> PathBuf {
    if let Some(td) = &opts.target_dir {
        return td.clone();
    }
    if let Some(td) = env::var_os("CARGO_TARGET_DIR").filter(|v| !v.is_empty()) {
        return PathBuf::from(td);
    }
    let start = manifest_file.parent().unwrap_or_else(|| Path::new("."));
    let mut cur = start;
    for _ in 0..4 {
        let cand = cur.join("Cargo.toml");
        if cand != manifest_file
            && let Ok(text) = fs::read_to_string(&cand)
            && text.contains("[workspace]")
        {
            return cur.join("target");
        }
        let Some(p) = cur.parent() else {
            break;
        };
        cur = p;
    }
    start.join("target")
}

fn fast_stamp_path(opts: &NativeOpts, manifest_file: &Path, target_dir: &Path) -> PathBuf {
    let mut h = Hasher::new();
    h.field("magic", FAST_STAMP_MAGIC);
    if let Some(crt) = env::var_os("NANORUST_CRT") {
        h.field("crt", crt.as_encoded_bytes());
    }
    h.field("manifest", manifest_file.to_string_lossy().as_bytes());
    let action_key: u8 = if !opts.jit && matches!(opts.action, NativeAction::Build | NativeAction::Run) {
        NativeAction::Build as u8
    } else {
        opts.action as u8
    };
    h.field("action", &[action_key]);
    h.field("release", &[u8::from(opts.release)]);
    h.field("standalone", &[u8::from(opts.standalone)]);
    h.field("jit", &[u8::from(opts.jit)]);
    h.field("lib_only", &[u8::from(opts.lib_only)]);
    h.field("no_default", &[u8::from(opts.no_default_features)]);
    h.field("all_feat", &[u8::from(opts.all_features)]);
    if opts.action == NativeAction::Test {
        h.field("test_targets", b"all-binaries-v1");
    }
    h.field("test_list", &[u8::from(opts.test_list)]);
    h.field("test_ignored", &[u8::from(opts.test_ignored)]);
    for p in &opts.packages {
        h.field("pkg", p.as_bytes());
    }
    for b in &opts.bins {
        h.field("bin", b.as_bytes());
    }
    for f in &opts.features {
        h.field("feat", f.as_bytes());
    }
    for tf in &opts.test_filters {
        h.field("tfilt", tf.as_bytes());
    }
    if let Some(s) = &opts.sysroot {
        h.field("sysroot", s.to_string_lossy().as_bytes());
    }
    if let Some(s) = &opts.sysroot_nrx {
        h.field("sysroot_nrx", s.to_string_lossy().as_bytes());
    }
    if let Ok(canary) = env::var("NANORUST_CANARY") {
        h.field("canary", canary.as_bytes());
    }
    if let Ok(exe) = env::current_exe()
        && let Ok(m) = fs::metadata(&exe)
    {
        h.field("exe_len", &m.len().to_le_bytes());
        h.field("exe_mt", &m.mtime().to_le_bytes());
        h.field("exe_mtn", &m.mtime_nsec().to_le_bytes());
    }
    let hex = h.finish().hex();
    let profile_name = if opts.release { "release" } else { "debug" };
    target_dir
        .join("native")
        .join(profile_name)
        .join("fast")
        .join(format!("{}.bin", &hex[..24]))
}

fn push_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_i64(out: &mut Vec<u8>, v: i64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_bytes(out: &mut Vec<u8>, b: &[u8]) {
    push_u32(out, b.len() as u32);
    out.extend_from_slice(b);
}

fn read_u32(data: &[u8], pos: &mut usize) -> Option<u32> {
    let slice = data.get(*pos..*pos + 4)?;
    *pos += 4;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_i64(data: &[u8], pos: &mut usize) -> Option<i64> {
    let slice = data.get(*pos..*pos + 8)?;
    *pos += 8;
    Some(i64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_u64(data: &[u8], pos: &mut usize) -> Option<u64> {
    let slice = data.get(*pos..*pos + 8)?;
    *pos += 8;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_path<'a>(data: &'a [u8], pos: &mut usize) -> Option<&'a Path> {
    let len = read_u32(data, pos)? as usize;
    let slice = data.get(*pos..*pos + len)?;
    *pos += len;
    Some(Path::new(std::str::from_utf8(slice).ok()?))
}

fn stat_tuple(path: &Path) -> Option<(u64, i64, i64)> {
    let m = fs::metadata(path).ok()?;
    Some((m.len(), m.mtime(), m.mtime_nsec()))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WatchKind {
    Artifact,
    Directory,
    Source,
}

fn collect_fast_inputs(
    manifest_file: &Path,
    ws_root: &Path,
    packages: &[ResolvedPackage],
    pkg_indices: &[usize],
    nodes: &[DagNode],
    pkg_build_results: &HashMap<usize, BuildScriptResult>,
    include_tests_dir: bool,
) -> Option<Vec<(PathBuf, WatchKind)>> {
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    let mut out: Vec<(PathBuf, WatchKind)> = Vec::new();
    let mut add = |p: PathBuf, kind: WatchKind| {
        if seen.insert(p.clone()) {
            out.push((p, kind));
        }
    };
    add(manifest_file.to_path_buf(), WatchKind::Source);
    if let Some(dir) = env::var_os("NANORUST_CRT").map(PathBuf::from) {
        for file in CRT_FILES {
            add(dir.join(file), WatchKind::Artifact);
        }
    }
    let root_toml = ws_root.join("Cargo.toml");
    if root_toml.is_file() {
        add(root_toml, WatchKind::Source);
    }
    let lock = ws_root.join("Cargo.lock");
    if lock.is_file() {
        add(lock, WatchKind::Source);
    }
    for &idx in pkg_indices {
        let pkg = &packages[idx];
        let pm = pkg.dir.join("Cargo.toml");
        if pm.is_file() {
            add(pm, WatchKind::Source);
        }
        let src_dir = pkg.dir.join("src");
        if src_dir.is_dir() {
            add(src_dir.clone(), WatchKind::Directory);
        }
        if include_tests_dir {
            let bin_dir = src_dir.join("bin");
            if bin_dir.is_dir() {
                add(bin_dir, WatchKind::Directory);
            }
            let tdir = pkg.dir.join("tests");
            if tdir.is_dir() {
                add(tdir.clone(), WatchKind::Directory);
                if let Ok(entries) = fs::read_dir(&tdir) {
                    let mut tfiles: Vec<PathBuf> = entries
                        .flatten()
                        .map(|e| e.path())
                        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("rs"))
                        .collect();
                    tfiles.sort();
                    for tf in tfiles {
                        add(tf, WatchKind::Source);
                    }
                }
            }
        }
        if let Some((_, lib_p)) = &pkg.lib_target {
            add(lib_p.clone(), WatchKind::Source);
        }
        if let Some(bs) = &pkg.build_script {
            add(bs.clone(), WatchKind::Source);
        }
        for bin in &pkg.bin_targets {
            add(bin.path.clone(), WatchKind::Source);
        }
    }
    for node in nodes {
        let mut stack: Vec<PathBuf> = Vec::new();
        if let Some(parent) = node.root.parent() {
            stack.push(parent.to_path_buf());
        }
        add(node.root.clone(), WatchKind::Source);
        while let Some(dir) = stack.pop() {
            add(dir.clone(), WatchKind::Directory);
            if let Ok(entries) = fs::read_dir(&dir) {
                let mut kids: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
                kids.sort();
                for kp in kids {
                    if kp.is_dir() {
                        stack.push(kp);
                    } else if kp.extension().and_then(|e| e.to_str()) == Some("rs") {
                        add(kp, WatchKind::Source);
                    }
                }
            }
        }
    }
    let mut bs_indices: Vec<usize> = pkg_build_results.keys().copied().collect();
    bs_indices.sort_unstable();
    for pkg_idx in bs_indices {
        let bs = &pkg_build_results[&pkg_idx];
        if !bs.rerun_if_env_changed.is_empty() {
            return None;
        }
        let pkg_dir = &packages[pkg_idx].dir;
        for watched_path in &bs.rerun_if_changed {
            let Ok(meta) = fs::metadata(watched_path) else {
                return None;
            };
            if meta.is_dir() {
                for (entry_path, is_dir) in collect_dir_tree_sorted(watched_path, pkg_dir) {
                    add(entry_path, if is_dir { WatchKind::Directory } else { WatchKind::Source });
                }
            } else if meta.is_file() {
                add(watched_path.clone(), WatchKind::Source);
            } else {
                return None;
            }
        }
    }
    Some(out)
}

const BS_WATCH_MAGIC: &[u8; 8] = b"NRBSW001";

fn collect_dir_tree_sorted(root: &Path, pkg_dir: &Path) -> Vec<(PathBuf, bool)> {
    let skip_target = pkg_dir.join("target");
    let mut entries: Vec<(PathBuf, bool)> = Vec::new();
    let mut stack: Vec<PathBuf> = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        entries.push((dir.clone(), true));
        let Ok(rd) = fs::read_dir(&dir) else {
            continue;
        };
        let mut kids: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        kids.sort();
        for kid in kids {
            if kid == skip_target || kid.file_name().and_then(|n| n.to_str()) == Some(".git") {
                continue;
            }
            let Ok(meta) = fs::metadata(&kid) else {
                continue;
            };
            if meta.is_dir() {
                stack.push(kid);
            } else if meta.is_file() {
                entries.push((kid, false));
            }
        }
    }
    entries.sort();
    entries
}

fn hash_dir_contents_into(hasher: &mut Hasher, dir: &Path, label: &str) {
    if !dir.is_dir() {
        return;
    }
    let mut files: Vec<PathBuf> = Vec::new();
    let mut stack: Vec<PathBuf> = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(rd) = fs::read_dir(&cur) else {
            continue;
        };
        let mut kids: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        kids.sort();
        for kid in kids {
            let Ok(meta) = fs::metadata(&kid) else {
                continue;
            };
            if meta.is_dir() {
                stack.push(kid);
            } else if meta.is_file() {
                files.push(kid);
            }
        }
    }
    files.sort();
    for file in files {
        let rel = file.strip_prefix(dir).unwrap_or(&file);
        hasher.field(label, rel.to_string_lossy().as_bytes());
        if let Ok(bytes) = fs::read(&file) {
            hasher.field(label, &bytes);
        }
    }
}

fn write_build_script_watch(watch_path: &Path, pkg_dir: &Path, rerun_paths: &[PathBuf], rerun_envs: &[String]) {
    let mut buf = Vec::with_capacity(1024);
    buf.extend_from_slice(BS_WATCH_MAGIC);
    let uniq_envs: BTreeSet<&str> = rerun_envs.iter().map(String::as_str).collect();
    push_u32(&mut buf, uniq_envs.len() as u32);
    for var in uniq_envs {
        push_bytes(&mut buf, var.as_bytes());
        match env::var_os(var) {
            Some(val) => {
                buf.push(1);
                push_bytes(&mut buf, val.as_encoded_bytes());
            }
            None => {
                buf.push(0);
            }
        }
    }
    let uniq_paths: BTreeSet<&Path> = rerun_paths.iter().map(PathBuf::as_path).collect();
    push_u32(&mut buf, uniq_paths.len() as u32);
    for path in uniq_paths {
        let Some(path_str) = path.to_str() else {
            return;
        };
        push_bytes(&mut buf, path_str.as_bytes());
        match fs::metadata(path) {
            Err(_) => {
                buf.push(0);
            }
            Ok(meta) if meta.is_file() => {
                let Ok(bytes) = fs::read(path) else {
                    return;
                };
                buf.push(1);
                push_u64(&mut buf, meta.len());
                push_i64(&mut buf, meta.mtime());
                push_i64(&mut buf, meta.mtime_nsec());
                buf.extend_from_slice(&nanorust::sha256::digest(&bytes).0);
            }
            Ok(meta) if meta.is_dir() => {
                let tree = collect_dir_tree_sorted(path, pkg_dir);
                buf.push(2);
                push_u32(&mut buf, tree.len() as u32);
                for (entry_path, is_dir) in tree {
                    let Some(ep_str) = entry_path.to_str() else {
                        return;
                    };
                    let Some((len, mt, mtn)) = stat_tuple(&entry_path) else {
                        return;
                    };
                    buf.push(u8::from(is_dir));
                    push_bytes(&mut buf, ep_str.as_bytes());
                    push_u64(&mut buf, len);
                    push_i64(&mut buf, mt);
                    push_i64(&mut buf, mtn);
                    if !is_dir {
                        let Ok(bytes) = fs::read(&entry_path) else {
                            return;
                        };
                        buf.extend_from_slice(&nanorust::sha256::digest(&bytes).0);
                    }
                }
            }
            Ok(_) => {
                buf.push(0);
            }
        }
    }
    let _ = write_atomic(watch_path, &buf, 0o644);
}

fn verify_build_script_watch(watch_path: &Path, pkg_dir: &Path) -> bool {
    let Ok(data) = fs::read(watch_path) else {
        return false;
    };
    if !data.starts_with(BS_WATCH_MAGIC) {
        return false;
    }
    let mut pos = BS_WATCH_MAGIC.len();
    let Some(env_count) = read_u32(&data, &mut pos) else {
        return false;
    };
    for _ in 0..env_count {
        let Some(name_len) = read_u32(&data, &mut pos) else {
            return false;
        };
        let Some(name_bytes) = data.get(pos..pos + name_len as usize) else {
            return false;
        };
        pos += name_len as usize;
        let Ok(var_name) = std::str::from_utf8(name_bytes) else {
            return false;
        };
        let Some(&present) = data.get(pos) else {
            return false;
        };
        pos += 1;
        match (present, env::var_os(var_name)) {
            (0, None) => {}
            (1, Some(cur_val)) => {
                let Some(val_len) = read_u32(&data, &mut pos) else {
                    return false;
                };
                let Some(val_bytes) = data.get(pos..pos + val_len as usize) else {
                    return false;
                };
                pos += val_len as usize;
                if cur_val.as_encoded_bytes() != val_bytes {
                    return false;
                }
            }
            _ => return false,
        }
    }
    let Some(path_count) = read_u32(&data, &mut pos) else {
        return false;
    };
    for _ in 0..path_count {
        let Some(path) = read_path(&data, &mut pos) else {
            return false;
        };
        let Some(&tag) = data.get(pos) else {
            return false;
        };
        pos += 1;
        match tag {
            0 => {
                if fs::metadata(path).is_ok() {
                    return false;
                }
            }
            1 => {
                let Some(len) = read_u64(&data, &mut pos) else {
                    return false;
                };
                let Some(mt) = read_i64(&data, &mut pos) else {
                    return false;
                };
                let Some(mtn) = read_i64(&data, &mut pos) else {
                    return false;
                };
                let end = pos + nanorust::sha256::DIGEST_BYTES;
                let Some(digest) = data.get(pos..end) else {
                    return false;
                };
                pos = end;
                let Some((clen, cmt, cmtn)) = stat_tuple(path) else {
                    return false;
                };
                if clen != len || cmt != mt || cmtn != mtn {
                    return false;
                }
                let Ok(bytes) = fs::read(path) else {
                    return false;
                };
                if nanorust::sha256::digest(&bytes).0 != digest {
                    return false;
                }
            }
            2 => {
                let Ok(meta) = fs::metadata(path) else {
                    return false;
                };
                if !meta.is_dir() {
                    return false;
                }
                let Some(entry_count) = read_u32(&data, &mut pos) else {
                    return false;
                };
                let cur_tree = collect_dir_tree_sorted(path, pkg_dir);
                if cur_tree.len() != entry_count as usize {
                    return false;
                }
                for (cur_path, cur_is_dir) in cur_tree {
                    let Some(&is_dir_byte) = data.get(pos) else {
                        return false;
                    };
                    pos += 1;
                    let is_dir = is_dir_byte != 0;
                    let Some(rec_path) = read_path(&data, &mut pos) else {
                        return false;
                    };
                    let Some(len) = read_u64(&data, &mut pos) else {
                        return false;
                    };
                    let Some(mt) = read_i64(&data, &mut pos) else {
                        return false;
                    };
                    let Some(mtn) = read_i64(&data, &mut pos) else {
                        return false;
                    };
                    if is_dir != cur_is_dir || rec_path != cur_path {
                        return false;
                    }
                    let Some((clen, cmt, cmtn)) = stat_tuple(&cur_path) else {
                        return false;
                    };
                    if cmt != mt || cmtn != mtn || (!is_dir && clen != len) {
                        return false;
                    }
                    if !is_dir {
                        let end = pos + nanorust::sha256::DIGEST_BYTES;
                        let Some(digest) = data.get(pos..end) else {
                            return false;
                        };
                        pos = end;
                        let Ok(bytes) = fs::read(&cur_path) else {
                            return false;
                        };
                        if nanorust::sha256::digest(&bytes).0 != digest {
                            return false;
                        }
                    }
                }
            }
            _ => return false,
        }
    }
    pos == data.len()
}

fn encode_watched(buf: &mut Vec<u8>, watched: &[(PathBuf, WatchKind)]) -> bool {
    push_u32(buf, watched.len() as u32);
    for (p, kind) in watched {
        let Some((len, mt, mtn)) = stat_tuple(p) else {
            return false;
        };
        let Some(s) = p.to_str() else {
            return false;
        };
        buf.push(*kind as u8);
        push_bytes(buf, s.as_bytes());
        push_u64(buf, len);
        push_i64(buf, mt);
        push_i64(buf, mtn);
        if *kind == WatchKind::Source {
            let Ok(bytes) = fs::read(p) else {
                return false;
            };
            buf.extend_from_slice(&nanorust::sha256::digest(&bytes).0);
        }
    }
    true
}

fn read_watched_path<'a>(data: &'a [u8], pos: &mut usize) -> Option<(&'a Path, WatchKind)> {
    let kind = match *data.get(*pos)? {
        k if k == WatchKind::Source as u8 => WatchKind::Source,
        k if k == WatchKind::Directory as u8 => WatchKind::Directory,
        k if k == WatchKind::Artifact as u8 => WatchKind::Artifact,
        _ => return None,
    };
    *pos += 1;
    let path = read_path(data, pos)?;
    let len = read_u64(data, pos)?;
    let mt = read_i64(data, pos)?;
    let mtn = read_i64(data, pos)?;
    let (clen, cmt, cmtn) = stat_tuple(path)?;
    if cmt != mt || cmtn != mtn || (kind != WatchKind::Directory && clen != len) {
        return None;
    }
    Some((path, kind))
}

fn verify_watched(data: &[u8], pos: &mut usize) -> bool {
    let Some(count) = read_u32(data, pos) else {
        return false;
    };
    let mut sources = Vec::new();
    for _ in 0..count {
        let Some((path, kind)) = read_watched_path(data, pos) else {
            return false;
        };
        if kind == WatchKind::Source {
            let end = *pos + nanorust::sha256::DIGEST_BYTES;
            let Some(digest) = data.get(*pos..end) else {
                return false;
            };
            sources.push((path, digest));
            *pos = end;
        }
    }
    if sources.len() >= 12 {
        let failed = std::sync::atomic::AtomicBool::new(false);
        let next = AtomicUsize::new(0);
        let workers = max_threads().min(4).min(sources.len());
        let src_ref = &sources;
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    loop {
                        if failed.load(Ordering::Relaxed) {
                            break;
                        }
                        let idx = next.fetch_add(1, Ordering::Relaxed);
                        if idx >= src_ref.len() {
                            break;
                        }
                        let (path, digest) = src_ref[idx];
                        if !fs::read(path).is_ok_and(|bytes| nanorust::sha256::digest(&bytes).0 == digest) {
                            failed.store(true, Ordering::Relaxed);
                            break;
                        }
                    }
                });
            }
        });
        !failed.load(Ordering::Relaxed)
    } else {
        sources
            .into_iter()
            .all(|(path, digest)| fs::read(path).is_ok_and(|bytes| nanorust::sha256::digest(&bytes).0 == digest))
    }
}

enum WatchedCheck {
    Clean,
    OnlyRsChanged(Vec<PathBuf>),
    Dirty,
}

fn inspect_watched_build(data: &[u8], pos: &mut usize) -> WatchedCheck {
    let Some(count) = read_u32(data, pos) else {
        return WatchedCheck::Dirty;
    };
    let mut rs_sources: Vec<(&Path, &[u8], bool)> = Vec::new();
    let mut other_sources: Vec<(&Path, &[u8])> = Vec::new();
    let mut dir_checks: Vec<(&Path, BTreeSet<PathBuf>)> = Vec::new();
    for _ in 0..count {
        let Some(&tag) = data.get(*pos) else {
            return WatchedCheck::Dirty;
        };
        let kind = match tag {
            k if k == WatchKind::Source as u8 => WatchKind::Source,
            k if k == WatchKind::Directory as u8 => WatchKind::Directory,
            k if k == WatchKind::Artifact as u8 => WatchKind::Artifact,
            _ => return WatchedCheck::Dirty,
        };
        *pos += 1;
        let Some(path) = read_path(data, pos) else {
            return WatchedCheck::Dirty;
        };
        let Some(len) = read_u64(data, pos) else {
            return WatchedCheck::Dirty;
        };
        let Some(mt) = read_i64(data, pos) else {
            return WatchedCheck::Dirty;
        };
        let Some(mtn) = read_i64(data, pos) else {
            return WatchedCheck::Dirty;
        };
        let stat_ok =
            stat_tuple(path).is_some_and(|(clen, cmt, cmtn)| cmt == mt && cmtn == mtn && (kind == WatchKind::Directory || clen == len));
        if kind == WatchKind::Source {
            let end = *pos + nanorust::sha256::DIGEST_BYTES;
            let Some(digest) = data.get(*pos..end) else {
                return WatchedCheck::Dirty;
            };
            *pos = end;
            if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                rs_sources.push((path, digest, stat_ok));
            } else {
                if !stat_ok {
                    return WatchedCheck::Dirty;
                }
                other_sources.push((path, digest));
            }
        } else if kind == WatchKind::Directory {
            if !stat_ok {
                let Ok(rd) = fs::read_dir(path) else {
                    return WatchedCheck::Dirty;
                };
                let mut cur_rs: BTreeSet<PathBuf> = BTreeSet::new();
                for entry in rd.flatten() {
                    let p = entry.path();
                    if p.extension().and_then(|e| e.to_str()) == Some("rs") {
                        cur_rs.insert(p);
                    }
                }
                dir_checks.push((path, cur_rs));
            }
        } else if !stat_ok {
            return WatchedCheck::Dirty;
        }
    }
    for (dir, cur_rs) in dir_checks {
        let expected: BTreeSet<PathBuf> = rs_sources
            .iter()
            .filter(|(p, _, _)| p.parent() == Some(dir))
            .map(|(p, _, _)| p.to_path_buf())
            .collect();
        if cur_rs != expected {
            return WatchedCheck::Dirty;
        }
    }
    for (path, digest) in other_sources {
        if !fs::read(path).is_ok_and(|bytes| nanorust::sha256::digest(&bytes).0 == digest) {
            return WatchedCheck::Dirty;
        }
    }
    let changed: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());
    let missing = std::sync::atomic::AtomicBool::new(false);
    if rs_sources.len() >= 12 {
        let next = AtomicUsize::new(0);
        let workers = max_threads().min(4).min(rs_sources.len());
        let rs_ref = &rs_sources;
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    loop {
                        if missing.load(Ordering::Relaxed) {
                            break;
                        }
                        let idx = next.fetch_add(1, Ordering::Relaxed);
                        if idx >= rs_ref.len() {
                            break;
                        }
                        let (path, digest, _) = rs_ref[idx];
                        match fs::read(path) {
                            Ok(bytes) => {
                                if nanorust::sha256::digest(&bytes).0 != digest {
                                    changed.lock().unwrap().push(path.to_path_buf());
                                }
                            }
                            Err(_) => {
                                missing.store(true, Ordering::Relaxed);
                                break;
                            }
                        }
                    }
                });
            }
        });
    } else {
        for (path, digest, _) in rs_sources {
            match fs::read(path) {
                Ok(bytes) => {
                    if nanorust::sha256::digest(&bytes).0 != digest {
                        changed.lock().unwrap().push(path.to_path_buf());
                    }
                }
                Err(_) => {
                    missing.store(true, Ordering::Relaxed);
                    break;
                }
            }
        }
    }
    if missing.load(Ordering::Relaxed) {
        return WatchedCheck::Dirty;
    }
    let mut changed = changed.into_inner().unwrap();
    if changed.is_empty() {
        WatchedCheck::Clean
    } else {
        changed.sort();
        WatchedCheck::OnlyRsChanged(changed)
    }
}

fn read_watched_artifacts(data: &[u8], pos: &mut usize) -> Option<Vec<PathBuf>> {
    let count = read_u32(data, pos)?;
    let mut out = Vec::with_capacity(count as usize);
    for _ in 0..count {
        let (path, kind) = read_watched_path(data, pos)?;
        if kind != WatchKind::Artifact {
            return None;
        }
        out.push(path.to_path_buf());
    }
    Some(out)
}

fn write_fast_build_stamp(
    opts: &NativeOpts,
    manifest_file: &Path,
    target_dir: &Path,
    crates_count: u32,
    watched: &[(PathBuf, WatchKind)],
    outputs: &[PathBuf],
) {
    let mut buf = Vec::with_capacity(4096);
    buf.extend_from_slice(FAST_STAMP_MAGIC);
    buf.push(1);
    push_u32(&mut buf, crates_count);
    if !encode_watched(&mut buf, watched) {
        return;
    }
    let out_pairs: Vec<(PathBuf, WatchKind)> = outputs.iter().map(|p| (p.clone(), WatchKind::Artifact)).collect();
    if !encode_watched(&mut buf, &out_pairs) {
        return;
    }
    let path = fast_stamp_path(opts, manifest_file, target_dir);
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let _ = write_atomic(&path, &buf, 0o644);
}

fn write_fast_test_stamp(
    opts: &NativeOpts,
    manifest_file: &Path,
    target_dir: &Path,
    suites_count: u32,
    tests_count: u32,
    watched: &[(PathBuf, WatchKind)],
    suites_objs: &[Vec<PathBuf>],
) {
    let mut buf = Vec::with_capacity(4096);
    buf.extend_from_slice(FAST_STAMP_MAGIC);
    buf.push(2);
    push_u32(&mut buf, suites_count);
    push_u32(&mut buf, tests_count);
    if !encode_watched(&mut buf, watched) {
        return;
    }
    push_u32(&mut buf, suites_objs.len() as u32);
    for objs in suites_objs {
        let pairs: Vec<(PathBuf, WatchKind)> = objs.iter().map(|p| (p.clone(), WatchKind::Artifact)).collect();
        if !encode_watched(&mut buf, &pairs) {
            return;
        }
    }
    let path = fast_stamp_path(opts, manifest_file, target_dir);
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let _ = write_atomic(&path, &buf, 0o644);
}

fn write_fast_run_stamp(
    opts: &NativeOpts,
    manifest_file: &Path,
    target_dir: &Path,
    watched: &[(PathBuf, WatchKind)],
    objs: &[PathBuf],
    bin_name: &str,
) {
    let mut buf = Vec::with_capacity(2048);
    buf.extend_from_slice(FAST_STAMP_MAGIC);
    buf.push(3);
    push_bytes(&mut buf, bin_name.as_bytes());
    if !encode_watched(&mut buf, watched) {
        return;
    }
    let pairs: Vec<(PathBuf, WatchKind)> = objs.iter().map(|p| (p.clone(), WatchKind::Artifact)).collect();
    if !encode_watched(&mut buf, &pairs) {
        return;
    }
    let path = fast_stamp_path(opts, manifest_file, target_dir);
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let _ = write_atomic(&path, &buf, 0o644);
}

const PATCH_META_MAGIC: &[u8; 8] = b"NRPTCH01";

fn patch_meta_path(stamp_path: &Path) -> PathBuf {
    stamp_path.with_extension("patch")
}

fn edition_to_u8(edition: Edition) -> u8 {
    match edition {
        Edition::E2015 => 0,
        Edition::E2018 => 1,
        Edition::E2021 => 2,
        Edition::E2024 => 3,
    }
}

fn edition_from_u8(tag: u8) -> Option<Edition> {
    match tag {
        0 => Some(Edition::E2015),
        1 => Some(Edition::E2018),
        2 => Some(Edition::E2021),
        3 => Some(Edition::E2024),
        _ => None,
    }
}

struct PatchCrateMeta {
    crate_name: String,
    is_bin: bool,
    edition: Edition,
    root_path: PathBuf,
    nrx_path: PathBuf,
    dep_nrx_paths: Vec<PathBuf>,
    cfg: Vec<(String, Option<String>)>,
    linked_bins: Vec<PathBuf>,
    table_bytes: Vec<u8>,
}

struct PatchMeta {
    cache_dir: PathBuf,
    sysroot_nrx_dir: PathBuf,
    sysroot_rlibs: Vec<PathBuf>,
    sysroot_home: PathBuf,
    needs_remap: bool,
    alloc_prefix: Option<String>,
    catch_unwind_cleanup: Option<String>,
    pointer_fmt_inner: Option<String>,
    crates: Vec<PatchCrateMeta>,
}

fn push_opt_str(buf: &mut Vec<u8>, value: Option<&str>) {
    match value {
        Some(s) => {
            buf.push(1);
            push_bytes(buf, s.as_bytes());
        }
        None => buf.push(0),
    }
}

fn read_opt_string(data: &[u8], pos: &mut usize) -> Option<Option<String>> {
    let tag = *data.get(*pos)?;
    *pos += 1;
    match tag {
        0 => Some(None),
        1 => {
            let len = read_u32(data, pos)? as usize;
            let bytes = data.get(*pos..*pos + len)?;
            *pos += len;
            Some(Some(std::str::from_utf8(bytes).ok()?.to_string()))
        }
        _ => None,
    }
}

fn read_string(data: &[u8], pos: &mut usize) -> Option<String> {
    let len = read_u32(data, pos)? as usize;
    let bytes = data.get(*pos..*pos + len)?;
    *pos += len;
    Some(std::str::from_utf8(bytes).ok()?.to_string())
}

fn read_bytes_vec(data: &[u8], pos: &mut usize) -> Option<Vec<u8>> {
    let len = read_u32(data, pos)? as usize;
    let bytes = data.get(*pos..*pos + len)?;
    *pos += len;
    Some(bytes.to_vec())
}

fn encode_patch_meta(meta: &PatchMeta) -> Option<Vec<u8>> {
    let mut buf = Vec::with_capacity(8192);
    buf.extend_from_slice(PATCH_META_MAGIC);
    push_bytes(&mut buf, meta.cache_dir.to_str()?.as_bytes());
    push_bytes(&mut buf, meta.sysroot_nrx_dir.to_str()?.as_bytes());
    push_u32(&mut buf, meta.sysroot_rlibs.len() as u32);
    for p in &meta.sysroot_rlibs {
        push_bytes(&mut buf, p.to_str()?.as_bytes());
    }
    push_bytes(&mut buf, meta.sysroot_home.to_str()?.as_bytes());
    buf.push(u8::from(meta.needs_remap));
    push_opt_str(&mut buf, meta.alloc_prefix.as_deref());
    push_opt_str(&mut buf, meta.catch_unwind_cleanup.as_deref());
    push_opt_str(&mut buf, meta.pointer_fmt_inner.as_deref());
    push_u32(&mut buf, meta.crates.len() as u32);
    for c in &meta.crates {
        push_bytes(&mut buf, c.crate_name.as_bytes());
        buf.push(u8::from(c.is_bin));
        buf.push(edition_to_u8(c.edition));
        push_bytes(&mut buf, c.root_path.to_str()?.as_bytes());
        push_bytes(&mut buf, c.nrx_path.to_str()?.as_bytes());
        push_u32(&mut buf, c.dep_nrx_paths.len() as u32);
        for d in &c.dep_nrx_paths {
            push_bytes(&mut buf, d.to_str()?.as_bytes());
        }
        push_u32(&mut buf, c.cfg.len() as u32);
        for (k, v) in &c.cfg {
            push_bytes(&mut buf, k.as_bytes());
            push_opt_str(&mut buf, v.as_deref());
        }
        push_u32(&mut buf, c.linked_bins.len() as u32);
        for b in &c.linked_bins {
            push_bytes(&mut buf, b.to_str()?.as_bytes());
        }
        push_bytes(&mut buf, &c.table_bytes);
    }
    Some(buf)
}

fn decode_patch_meta(data: &[u8]) -> Option<PatchMeta> {
    if data.len() < PATCH_META_MAGIC.len() || &data[..PATCH_META_MAGIC.len()] != PATCH_META_MAGIC {
        return None;
    }
    let mut pos = PATCH_META_MAGIC.len();
    let cache_dir = read_path(data, &mut pos)?.to_path_buf();
    let sysroot_nrx_dir = read_path(data, &mut pos)?.to_path_buf();
    let n_rlibs = read_u32(data, &mut pos)? as usize;
    let mut sysroot_rlibs = Vec::with_capacity(n_rlibs);
    for _ in 0..n_rlibs {
        sysroot_rlibs.push(read_path(data, &mut pos)?.to_path_buf());
    }
    let sysroot_home = read_path(data, &mut pos)?.to_path_buf();
    let needs_remap = *data.get(pos)? != 0;
    pos += 1;
    let alloc_prefix = read_opt_string(data, &mut pos)?;
    let catch_unwind_cleanup = read_opt_string(data, &mut pos)?;
    let pointer_fmt_inner = read_opt_string(data, &mut pos)?;
    let n_crates = read_u32(data, &mut pos)? as usize;
    let mut crates = Vec::with_capacity(n_crates);
    for _ in 0..n_crates {
        let crate_name = read_string(data, &mut pos)?;
        let is_bin = *data.get(pos)? != 0;
        pos += 1;
        let edition = edition_from_u8(*data.get(pos)?)?;
        pos += 1;
        let root_path = read_path(data, &mut pos)?.to_path_buf();
        let nrx_path = read_path(data, &mut pos)?.to_path_buf();
        let n_deps = read_u32(data, &mut pos)? as usize;
        let mut dep_nrx_paths = Vec::with_capacity(n_deps);
        for _ in 0..n_deps {
            dep_nrx_paths.push(read_path(data, &mut pos)?.to_path_buf());
        }
        let n_cfg = read_u32(data, &mut pos)? as usize;
        let mut cfg = Vec::with_capacity(n_cfg);
        for _ in 0..n_cfg {
            let k = read_string(data, &mut pos)?;
            let v = read_opt_string(data, &mut pos)?;
            cfg.push((k, v));
        }
        let n_bins = read_u32(data, &mut pos)? as usize;
        let mut linked_bins = Vec::with_capacity(n_bins);
        for _ in 0..n_bins {
            linked_bins.push(read_path(data, &mut pos)?.to_path_buf());
        }
        let table_bytes = read_bytes_vec(data, &mut pos)?;
        crates.push(PatchCrateMeta {
            crate_name,
            is_bin,
            edition,
            root_path,
            nrx_path,
            dep_nrx_paths,
            cfg,
            linked_bins,
            table_bytes,
        });
    }
    if pos != data.len() {
        return None;
    }
    Some(PatchMeta {
        cache_dir,
        sysroot_nrx_dir,
        sysroot_rlibs,
        sysroot_home,
        needs_remap,
        alloc_prefix,
        catch_unwind_cleanup,
        pointer_fmt_inner,
        crates,
    })
}

#[allow(clippy::too_many_arguments)]
fn write_patch_meta(
    opts: &NativeOpts,
    manifest_file: &Path,
    target_dir: &Path,
    cache_dir: &Path,
    sysroot: &SysrootPaths,
    nodes: &[DagNode],
    transitive_deps: &[Vec<usize>],
    compiled: &[Option<CompiledUnit>],
    bin_node_ids: &[(String, usize)],
    linked_bins: &[(String, PathBuf)],
) {
    let Some(sysroot_nrx_dir) = sysroot.nrx_dir.clone() else {
        return;
    };
    let mut bin_by_name: HashMap<&str, &Path> = HashMap::new();
    for (name, path) in linked_bins {
        bin_by_name.insert(name.as_str(), path.as_path());
    }
    let mut node_bins: Vec<Vec<PathBuf>> = vec![Vec::new(); nodes.len()];
    for (bin_name, nid) in bin_node_ids {
        let Some(&bin_path) = bin_by_name.get(bin_name.as_str()) else {
            continue;
        };
        node_bins[*nid].push(bin_path.to_path_buf());
        for &dep_id in &transitive_deps[*nid] {
            node_bins[dep_id].push(bin_path.to_path_buf());
        }
    }
    let mut job_indices: Vec<usize> = Vec::new();
    for (nid, unit_opt) in compiled.iter().enumerate() {
        if unit_opt.is_some() && !node_bins[nid].is_empty() && nodes[nid].dep_aliases.is_empty() {
            job_indices.push(nid);
        }
    }
    let table_slots: Mutex<Vec<Option<Vec<u8>>>> = Mutex::new(vec![None; job_indices.len()]);
    let next = AtomicUsize::new(0);
    let workers = opts.jobs.min(4).min(job_indices.len()).max(1);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let mut disk = nanorust_front::splice::DiskSources;
                loop {
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    if pos >= job_indices.len() {
                        break;
                    }
                    let nid = job_indices[pos];
                    let node = &nodes[nid];
                    if let Some(root_str) = node.root.to_str()
                        && let Ok(table) = nanorust_syntax::crate_table::build(root_str, node.edition, "", &mut disk)
                    {
                        let mut encoded = Vec::new();
                        nanorust_syntax::crate_table::encode(&table, &mut encoded);
                        table_slots.lock().unwrap()[pos] = Some(encoded);
                    }
                }
            });
        }
    });
    let table_slots = table_slots.into_inner().unwrap();
    let mut crates = Vec::with_capacity(job_indices.len());
    for (pos, nid) in job_indices.into_iter().enumerate() {
        let Some(table_bytes) = table_slots[pos].clone() else {
            continue;
        };
        let node = &nodes[nid];
        let Some(unit) = compiled[nid].as_ref() else {
            continue;
        };
        if !unit.nrx_path.is_file() {
            continue;
        }
        let mut cfg = default_host_cfg();
        for feat in &node.active_features {
            cfg.push(("feature".to_string(), Some(feat.clone())));
        }
        for (k, v) in &node.extra_cfgs {
            cfg.push((k.clone(), v.clone()));
        }
        cfg.sort();
        cfg.dedup();
        let mut dep_nrx_paths: Vec<PathBuf> = Vec::new();
        for &dep_id in &transitive_deps[nid] {
            if let Some(du) = compiled[dep_id].as_ref()
                && du.nrx_path.is_file()
            {
                dep_nrx_paths.push(du.nrx_path.clone());
            }
        }
        let compile_crate_name =
            if node.kind == TargetKind::Bin && transitive_deps[nid].iter().any(|&d| nodes[d].crate_name == node.crate_name) {
                format!("{}__bin", node.crate_name)
            } else {
                node.crate_name.clone()
            };
        crates.push(PatchCrateMeta {
            crate_name: compile_crate_name,
            is_bin: node.kind == TargetKind::Bin,
            edition: node.edition,
            root_path: node.root.clone(),
            nrx_path: unit.nrx_path.clone(),
            dep_nrx_paths,
            cfg,
            linked_bins: node_bins[nid].clone(),
            table_bytes,
        });
    }
    let meta = PatchMeta {
        cache_dir: cache_dir.to_path_buf(),
        sysroot_nrx_dir,
        sysroot_rlibs: sysroot.rlibs.clone(),
        sysroot_home: sysroot.home.clone(),
        needs_remap: sysroot.needs_remap,
        alloc_prefix: sysroot.alloc_prefix.clone(),
        catch_unwind_cleanup: sysroot.catch_unwind_cleanup.clone(),
        pointer_fmt_inner: sysroot.pointer_fmt_inner.clone(),
        crates,
    };
    let Some(bytes) = encode_patch_meta(&meta) else {
        return;
    };
    let stamp = fast_stamp_path(opts, manifest_file, target_dir);
    let mpath = patch_meta_path(&stamp);
    if let Some(parent) = mpath.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let _ = write_atomic(&mpath, &bytes, 0o644);
}

fn mmap_readonly_static(path: &Path) -> Option<&'static [u8]> {
    use std::os::unix::io::AsRawFd;
    let file = fs::File::open(path).ok()?;
    let len = file.metadata().ok()?.len() as usize;
    if len == 0 {
        return Some(&[]);
    }
    let addr = unsafe {
        nanorust_sys::mmap(
            std::ptr::null_mut(),
            len,
            nanorust_sys::PROT_READ,
            nanorust_sys::MAP_PRIVATE,
            file.as_raw_fd(),
            0,
        )
    };
    if addr as usize == usize::MAX {
        return None;
    }
    Some(unsafe { std::slice::from_raw_parts(addr as *const u8, len) })
}

fn load_nrx_dir_mmap(dir: &Path) -> Result<Vec<&'static [u8]>, String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("read {}: {e}", dir.display()))?;
    let mut paths: Vec<PathBuf> = entries
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|x| x.to_str()) == Some("nrx"))
        .collect();
    paths.sort();
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        if let Some(bytes) = mmap_readonly_static(&p) {
            out.push(bytes);
        }
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn try_whole_workspace_lazy_bin(
    opts: &NativeOpts,
    manifest_file: &Path,
    ws_root: &Path,
    target_dir: &Path,
    profile_dir: &Path,
    cache_dir: &Path,
    packages: &[ResolvedPackage],
    visited_list: &[usize],
    nodes: &[DagNode],
    transitive_deps: &[Vec<usize>],
    pkg_build_results: &HashMap<usize, BuildScriptResult>,
    bin_entry: &(String, usize),
    sysroot: &SysrootPaths,
    config: &Config,
    store: Option<&Store>,
    cwd: &Path,
    started: Instant,
) -> Result<Option<i32>, String> {
    let (bin_name, bin_nid) = bin_entry;
    let bin_node = &nodes[*bin_nid];
    let dep_ids = &transitive_deps[*bin_nid];
    if dep_ids.is_empty() || !bin_node.dep_aliases.is_empty() || !bin_node.extra_cfgs.is_empty() || !bin_node.extra_env.is_empty() {
        return Ok(None);
    }
    let base_deps = sysroot.base_deps(opts.jobs)?;
    let mut seen_names: HashSet<&str> = HashSet::with_capacity(dep_ids.len());
    let mut sorted_deps: Vec<(&str, usize)> = Vec::with_capacity(dep_ids.len());
    for &did in dep_ids {
        let dep = &nodes[did];
        if !dep.dep_aliases.is_empty()
            || !dep.extra_cfgs.is_empty()
            || !dep.extra_env.is_empty()
            || !dep.link_libs.is_empty()
            || !dep.link_search.is_empty()
            || base_deps.krates.contains(&dep.crate_name)
            || !seen_names.insert(dep.crate_name.as_str())
        {
            return Ok(None);
        }
        sorted_deps.push((dep.crate_name.as_str(), did));
    }
    sorted_deps.sort();

    let all_nids: Vec<usize> = sorted_deps.iter().map(|&(_, id)| id).chain(std::iter::once(*bin_nid)).collect();
    let mut per_crate_files: Vec<Vec<(PathBuf, String)>> = Vec::with_capacity(all_nids.len());
    let mut per_crate_cfg: Vec<Vec<(String, Option<String>)>> = Vec::with_capacity(all_nids.len());
    let mut per_crate_env: Vec<BTreeMap<String, String>> = Vec::with_capacity(all_nids.len());
    for &nid in &all_nids {
        let node = &nodes[nid];
        let Ok(root_src) = fs::read_to_string(&node.root) else {
            return Ok(None);
        };
        let mut files = Vec::new();
        files.push((node.root.clone(), root_src.clone()));
        if let Some(root_dir) = node.root.parent() {
            collect_rs_files_for_target(root_dir, &node.root, node.kind, &root_src, &mut files);
        }
        files.sort_by(|a, b| a.0.cmp(&b.0));
        let mut cfg = default_host_cfg();
        for feat in &node.active_features {
            cfg.push(("feature".to_string(), Some(feat.clone())));
        }
        cfg.sort();
        cfg.dedup();
        per_crate_files.push(files);
        per_crate_cfg.push(cfg);
        per_crate_env.push(build_cargo_env(node));
    }

    let mut kh = Hasher::new();
    kh.field("v", b"nanorust-wwlazy-v1");
    kh.field("compiler_exe", compiler_exe_fingerprint().as_bytes());
    kh.field("host", host_triple().as_bytes());
    kh.field("target_features", &host_target_features().to_le_bytes());
    kh.field("auto_tier", &[u8::from(auto_tier_enabled())]);
    kh.field("bin_name", bin_name.as_bytes());
    if let Some(prefix) = &sysroot.alloc_prefix {
        kh.field("alloc_prefix", prefix.as_bytes());
    }
    if let Some(cleanup) = &sysroot.catch_unwind_cleanup {
        kh.field("std_cleanup", cleanup.as_bytes());
    }
    sysroot.hash_pointer_formatter(&mut kh);
    for (ci, &nid) in all_nids.iter().enumerate() {
        let node = &nodes[nid];
        kh.field("crate", node.crate_name.as_bytes());
        kh.field("edition", format!("{:?}", node.edition).as_bytes());
        for (k, v) in &per_crate_cfg[ci] {
            kh.field("cfg_k", k.as_bytes());
            kh.field("cfg_v", v.as_deref().unwrap_or("").as_bytes());
        }
        for (k, v) in &per_crate_env[ci] {
            kh.field("env_k", k.as_bytes());
            kh.field("env_v", v.as_bytes());
        }
        for (path, text) in &per_crate_files[ci] {
            let rel = path.strip_prefix(&node.manifest_dir).unwrap_or(path);
            kh.field("src_path", rel.to_string_lossy().as_bytes());
            kh.field("src_bytes", text.as_bytes());
        }
    }
    let key = kh.finish().hex();
    let short_key = &key[..24];
    let obj_path = cache_dir.join(format!("{}-ww-{short_key}.o", bin_node.crate_name));
    let nrx_path = cache_dir.join(format!("{}-ww-{short_key}.nrx", bin_node.crate_name));

    let cached = (obj_path.is_file() && nrx_path.is_file())
        || store.is_some_and(|st| st.restore_native_entry(&key, &obj_path, None, Some(&nrx_path)));
    if !cached {
        let bin_cidx = sorted_deps.len();
        let mut per_crate_exports: Vec<Arc<str>> = Vec::with_capacity(all_nids.len());
        let mut crate_libs: Vec<nanorust_syntax::expand::Library> = Vec::with_capacity(all_nids.len());
        for (ci, &nid) in all_nids.iter().enumerate() {
            let node = &nodes[nid];
            let mut dep_macro_crates = BTreeSet::new();
            for &dep_id in &node.deps {
                dep_macro_crates.insert(nodes[dep_id].crate_name.clone());
            }
            let exports = macro_exports(node, &per_crate_files[ci], &per_crate_cfg[ci], &dep_macro_crates);
            per_crate_exports.push(exports);
            let mut mlib = nanorust_syntax::expand::Library::default();
            if per_crate_files[ci].iter().any(|(_, text)| text.contains("macro_rules")) {
                let root_dir = node.root.parent().unwrap_or(&node.manifest_dir);
                let pairs: Vec<(&str, Option<&str>)> = per_crate_cfg[ci].iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect();
                for (p, text) in &per_crate_files[ci] {
                    let module = if *p == node.root {
                        String::new()
                    } else {
                        let rel = p.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                        nanorust_syntax::expand::module_of(rel)
                    };
                    mlib.add_local_file(&p.to_string_lossy(), &module, text, node.edition, &pairs);
                }
            }
            crate_libs.push(mlib);
        }
        if per_crate_exports.iter().take(bin_cidx).any(|e| !e.is_empty()) {
            for (ci, &nid) in all_nids.iter().enumerate() {
                for &dep_id in &transitive_deps[nid] {
                    if let Some(dpos) = sorted_deps.iter().position(|&(_, id)| id == dep_id) {
                        let exp = &per_crate_exports[dpos];
                        if !exp.is_empty() {
                            let dnode = &nodes[dep_id];
                            crate_libs[ci].add_source_edition(&dnode.crate_name, "", exp, dnode.edition);
                        }
                    }
                }
            }
        }

        let mut flat_jobs: Vec<(usize, bool, PathBuf, String)> = Vec::new();
        for (ci, files) in per_crate_files.into_iter().enumerate() {
            let root_p = &nodes[all_nids[ci]].root;
            for (p, text) in files {
                let is_root = p == *root_p;
                flat_jobs.push((ci, is_root, p, text));
            }
        }
        let mut order: Vec<(usize, usize)> = flat_jobs.iter().enumerate().map(|(i, (_, _, _, t))| (i, t.len())).collect();
        order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

        let workers = opts.jobs.min(flat_jobs.len()).max(1);
        let parsed_slots: Mutex<Vec<Option<SourceFile>>> = Mutex::new((0..flat_jobs.len()).map(|_| None).collect());
        let next_pos = AtomicUsize::new(0);
        let flat_ref = &flat_jobs;
        let order_ref = &order;
        let cfg_ref = &per_crate_cfg;
        let env_ref = &per_crate_env;
        let libs_ref = &crate_libs;
        let all_nids_ref = &all_nids;
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    let disk_read = |p: &str| fs::read(p).ok();
                    loop {
                        let pos = next_pos.fetch_add(1, Ordering::Relaxed);
                        if pos >= order_ref.len() {
                            break;
                        }
                        let slot = order_ref[pos].0;
                        let (ci, is_root, ref path, ref text) = flat_ref[slot];
                        let ed = nodes[all_nids_ref[ci]].edition;
                        let lib_opt = (!libs_ref[ci].is_empty()).then_some(&libs_ref[ci]);
                        let menv = MacroEnv {
                            env: Some(&env_ref[ci]),
                            read_file: Some(&disk_read),
                        };
                        let ps = path.to_string_lossy().into_owned();
                        let sf = if !is_root
                            && lib_opt.is_none()
                            && !has_macro_invocation(text)
                            && !text.contains("cfg_attr")
                            && let Ok(parsed) = parse_file(&ps, text.clone())
                        {
                            parsed
                        } else {
                            expand_file_with_library(&ps, text, ed, true, Some(&cfg_ref[ci]), &menv, lib_opt)
                        };
                        parsed_slots.lock().unwrap()[slot] = Some(sf);
                    }
                });
            }
        });
        let parsed_slots = parsed_slots.into_inner().unwrap();
        let mut dep_roots: Vec<Option<SourceFile>> = (0..sorted_deps.len()).map(|_| None).collect();
        let mut dep_maps: Vec<BTreeMap<PathBuf, SourceFile>> = (0..sorted_deps.len()).map(|_| BTreeMap::new()).collect();
        let mut bin_root_sf: Option<SourceFile> = None;
        let mut bin_preloaded: HashMap<PathBuf, SourceFile> = HashMap::new();
        for ((ci, is_root, path, _), sf_opt) in flat_jobs.into_iter().zip(parsed_slots) {
            let Some(sf) = sf_opt else {
                continue;
            };
            if ci == bin_cidx {
                if is_root {
                    bin_root_sf = Some(sf);
                } else {
                    bin_preloaded.insert(path, sf);
                }
            } else if is_root {
                dep_roots[ci] = Some(sf);
            } else {
                dep_maps[ci].insert(path, sf);
            }
        }
        let Some(root_sf) = bin_root_sf else {
            return Ok(None);
        };
        let mut workspace_deps: Vec<WorkspaceDep> = Vec::with_capacity(sorted_deps.len());
        for ((name, _), (r_opt, files)) in sorted_deps.iter().zip(dep_roots.into_iter().zip(dep_maps)) {
            let Some(root) = r_opt else {
                return Ok(None);
            };
            workspace_deps.push(WorkspaceDep {
                name: (*name).to_string(),
                root,
                files,
            });
        }

        let bin_cfg = per_crate_cfg[bin_cidx].clone();
        let bin_env = per_crate_env[bin_cidx].clone();
        let bin_lib_ref = (!crate_libs[bin_cidx].is_empty()).then_some(&crate_libs[bin_cidx]);
        let bin_ed = bin_node.edition;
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
                if let Some(sf) = bin_preloaded.remove(&candidate) {
                    return Some(sf);
                }
                if let Ok(text) = fs::read_to_string(&candidate) {
                    let ps = candidate.to_string_lossy().into_owned();
                    let mod_read = |p: &str| fs::read(p).ok();
                    let menv = MacroEnv {
                        env: Some(&bin_env),
                        read_file: Some(&mod_read),
                    };
                    return Some(expand_file_with_library(
                        &ps,
                        &text,
                        bin_ed,
                        true,
                        Some(&bin_cfg),
                        &menv,
                        bin_lib_ref,
                    ));
                }
            }
            None
        };

        let compile_crate_name = if sorted_deps.iter().any(|(name, _)| *name == bin_node.crate_name) {
            format!("{}__bin", bin_node.crate_name)
        } else {
            bin_node.crate_name.clone()
        };
        let nrx_crate_name = compile_crate_name.clone();
        let cold_cfg = ColdConfig {
            crate_name: compile_crate_name,
            cfg: Some(bin_cfg.clone()),
            overflow_checks: false,
            panic_symbols: build_panic_symbols(sysroot),
            workspace_deps,
        };
        let lazy_cfg = LazyConfig {
            enabled: true,
            whole_workspace: true,
            include_pub_roots: false,
            roots: Vec::new(),
        };
        let jobs_cap = opts.jobs.max(1);
        let cap_fn = |_: usize| -> usize { jobs_cap };
        let Ok((mut built, _)) =
            build_crate_with_shared_deps_timed_lazy(root_sf, &mut load, base_deps, &[], cold_cfg, Some(&cap_fn), None, Some(&lazy_cfg))
        else {
            return Ok(None);
        };
        if built.signature_errors > 0 || !built.refused.is_empty() || built.unresolved_extern_calls > 0 {
            if env::var_os("NANORUST_DEBUG").is_some() {
                eprintln!(
                    "nanorust-wwlazy: fallback for {bin_name}: sig_err={} refused={} unresolved={} sample={:?}",
                    built.signature_errors,
                    built.refused.len(),
                    built.unresolved_extern_calls,
                    built.refused.iter().take(5).collect::<Vec<_>>()
                );
            }
            return Ok(None);
        }
        wrap_void_main_for_bin(&mut built.module);
        sysroot.remap_module_imports(&mut built.module);
        apply_host_target_features(&mut built.module);
        guard_fast_tier_brif_pending(&mut built.module);
        let precompiled_exports: Vec<String> = built
            .precompiled
            .iter()
            .filter(|(_, asm)| asm.linkage == IrLinkage::Export)
            .map(|(name, _)| name.clone())
            .collect();
        built.world.skip_nrx_meta = false;
        let mut nrx_bytes = Vec::new();
        let obj_bytes = if opts.jobs >= 2 {
            let module_ref = &built.module;
            let precompiled_ref = &built.precompiled;
            let pre_exp_ref = &precompiled_exports;
            let items_ref = &built.items;
            let world_ref = &mut built.world;
            let root_ref = &bin_node.root;
            let nrx_name_ref = nrx_crate_name.as_str();
            let res = std::thread::scope(|scope| {
                let cg_handle = scope.spawn(|| nanorust_front::patch::compile_host_object_with_helpers(module_ref, true, precompiled_ref));
                emit_native_nrx_parts(
                    nrx_name_ref,
                    root_ref,
                    world_ref,
                    items_ref,
                    module_ref,
                    pre_exp_ref,
                    &[],
                    &mut nrx_bytes,
                );
                cg_handle.join().unwrap_or_else(|_| Err("codegen worker panicked".to_string()))
            });
            let Ok(bytes) = res else {
                return Ok(None);
            };
            bytes
        } else {
            let Ok(bytes) = nanorust_front::patch::compile_host_object_with_helpers(&built.module, true, &built.precompiled) else {
                return Ok(None);
            };
            emit_native_nrx_parts(
                &nrx_crate_name,
                &bin_node.root,
                &mut built.world,
                &built.items,
                &built.module,
                &precompiled_exports,
                &[],
                &mut nrx_bytes,
            );
            bytes
        };
        write_atomic(&obj_path, &obj_bytes, 0o644)?;
        write_atomic(&nrx_path, &nrx_bytes, 0o644)?;
        if let Some(st) = store {
            st.record_native_entry(&key, &obj_bytes, None, Some(&nrx_bytes));
        }
    }

    let out_bin = profile_dir.join(bin_name);
    let linked_count = if opts.action != NativeAction::Check {
        let did_link = link_native_executable(
            &obj_path,
            &[],
            &[],
            &bin_node.link_libs,
            &bin_node.link_search,
            sysroot,
            config,
            &out_bin,
            cache_dir,
        )?;
        usize::from(did_link)
    } else {
        0
    };
    let out_paths: Vec<PathBuf> = if opts.action != NativeAction::Check {
        vec![out_bin.clone()]
    } else {
        Vec::new()
    };
    if let Some(watched) = collect_fast_inputs(manifest_file, ws_root, packages, visited_list, nodes, pkg_build_results, false) {
        write_fast_build_stamp(opts, manifest_file, target_dir, nodes.len() as u32, &watched, &out_paths);
    }
    if opts.action != NativeAction::Check
        && cfg!(all(target_os = "linux", target_arch = "x86_64"))
        && nrx_path.is_file()
        && let Some(sysroot_nrx_dir) = sysroot.nrx_dir.clone()
        && let Some(root_str) = bin_node.root.to_str()
    {
        let mut disk = nanorust_front::splice::DiskSources;
        if let Ok(table) = nanorust_syntax::crate_table::build(root_str, bin_node.edition, "", &mut disk) {
            let mut table_bytes = Vec::new();
            nanorust_syntax::crate_table::encode(&table, &mut table_bytes);
            let mut cfg = default_host_cfg();
            for feat in &bin_node.active_features {
                cfg.push(("feature".to_string(), Some(feat.clone())));
            }
            cfg.sort();
            cfg.dedup();
            let crate_name = if sorted_deps.iter().any(|(name, _)| *name == bin_node.crate_name) {
                format!("{}__bin", bin_node.crate_name)
            } else {
                bin_node.crate_name.clone()
            };
            let meta = PatchMeta {
                cache_dir: cache_dir.to_path_buf(),
                sysroot_nrx_dir,
                sysroot_rlibs: sysroot.rlibs.clone(),
                sysroot_home: sysroot.home.clone(),
                needs_remap: sysroot.needs_remap,
                alloc_prefix: sysroot.alloc_prefix.clone(),
                catch_unwind_cleanup: sysroot.catch_unwind_cleanup.clone(),
                pointer_fmt_inner: sysroot.pointer_fmt_inner.clone(),
                crates: vec![PatchCrateMeta {
                    crate_name,
                    is_bin: true,
                    edition: bin_node.edition,
                    root_path: bin_node.root.clone(),
                    nrx_path: nrx_path.clone(),
                    dep_nrx_paths: Vec::new(),
                    cfg,
                    linked_bins: vec![out_bin.clone()],
                    table_bytes,
                }],
            };
            if let Some(bytes) = encode_patch_meta(&meta) {
                let stamp = fast_stamp_path(opts, manifest_file, target_dir);
                let mpath = patch_meta_path(&stamp);
                if let Some(parent) = mpath.parent() {
                    let _ = fs::create_dir_all(parent);
                }
                let _ = write_atomic(&mpath, &bytes, 0o644);
            }
        }
    }
    if !opts.quiet {
        let wall_ms = started.elapsed().as_secs_f64() * 1000.0;
        let cached_count = if cached { nodes.len() } else { 0 };
        let compiled_count = if cached { 0 } else { 1 };
        eprintln!(
            "nanorust-native: {} crates ({cached_count} cached, {compiled_count} compiled, {linked_count} linked, 0 build-scripts, lazy-bfs); wall {wall_ms:.1}ms",
            nodes.len()
        );
    }
    if opts.action == NativeAction::Run {
        let status = Command::new(&out_bin)
            .args(&opts.run_args)
            .current_dir(cwd)
            .status()
            .map_err(|e| format!("execute {}: {e}", out_bin.display()))?;
        return Ok(Some(status.code().unwrap_or(1)));
    }
    Ok(Some(0))
}

fn link_identity_of(path: &Path) -> Option<[u64; 3]> {
    let m = fs::metadata(path).ok()?;
    if !m.is_file() {
        return None;
    }
    let mtime = (m.mtime() as u64).wrapping_mul(1_000_000_000).wrapping_add(m.mtime_nsec() as u64);
    Some([m.len(), mtime, m.ino()])
}

fn patch_binary_in_place_delta(delta_obj: &[u8], binary: &Path) -> Result<(usize, usize), String> {
    use std::os::unix::fs::FileExt;
    use std::os::unix::io::AsRawFd;
    let bin_str = binary.to_string_lossy();
    let state_path_str = nanorust_link::state_path(&bin_str);
    let state_path = Path::new(&state_path_str);
    let image_path = PathBuf::from(format!("{bin_str}.nanorust-image"));
    if !state_path.is_file() || !image_path.is_file() {
        return Err("missing nanorust-ld incremental state".to_string());
    }
    let state_ro = fs::File::open(state_path).map_err(|e| format!("open state: {e}"))?;
    let state_len_u = state_ro.metadata().map_err(|e| format!("stat state: {e}"))?.len() as usize;
    if state_len_u == 0 {
        return Err("empty state".to_string());
    }
    let state_addr = unsafe {
        nanorust_sys::mmap(
            std::ptr::null_mut(),
            state_len_u,
            nanorust_sys::PROT_READ,
            nanorust_sys::MAP_PRIVATE,
            state_ro.as_raw_fd(),
            0,
        )
    };
    if state_addr as usize == usize::MAX {
        return Err("mmap state failed".to_string());
    }
    let state_bytes = unsafe { std::slice::from_raw_parts(state_addr, state_len_u) };
    let file = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&image_path)
        .map_err(|e| format!("open image: {e}"))?;
    let len = file.metadata().map_err(|e| format!("stat image: {e}"))?.len() as usize;
    if len == 0 {
        unsafe {
            nanorust_sys::munmap(state_addr, state_len_u);
        }
        return Err("empty image".to_string());
    }
    let addr = unsafe {
        nanorust_sys::mmap(
            std::ptr::null_mut(),
            len,
            nanorust_sys::PROT_READ | nanorust_sys::PROT_WRITE,
            nanorust_sys::MAP_SHARED,
            file.as_raw_fd(),
            0,
        )
    };
    if addr as usize == usize::MAX {
        unsafe {
            nanorust_sys::munmap(state_addr, state_len_u);
        }
        return Err("mmap image failed".to_string());
    }
    let image_slice = unsafe { std::slice::from_raw_parts_mut(addr, len) };
    let patch_res = nanorust_link::patch_delta(image_slice, state_bytes, delta_obj);
    unsafe {
        nanorust_sys::munmap(addr, len);
        nanorust_sys::munmap(state_addr, state_len_u);
    }
    drop(file);
    drop(state_ro);
    let delta = patch_res?;
    if delta.trampolines == 0 {
        return Err("delta patched zero functions".to_string());
    }
    if link_identity_of(&image_path) != link_identity_of(binary) {
        let _ = fs::remove_file(binary);
        fs::hard_link(&image_path, binary).map_err(|e| format!("hardlink image: {e}"))?;
    }
    let new_id = link_identity_of(&image_path).ok_or_else(|| "stat patched image failed".to_string())?;
    let state_file = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(state_path)
        .map_err(|e| format!("open state: {e}"))?;
    let state_len = state_file.metadata().map_err(|e| format!("stat state: {e}"))?.len();
    for (offset, bytes) in &delta.state_edits {
        state_file
            .write_all_at(bytes, *offset)
            .map_err(|e| format!("write state edit: {e}"))?;
    }
    let mut trailer = [0u8; nanorust_link::IDENTITY_BYTES];
    for (i, word) in new_id.iter().enumerate() {
        trailer[i * 8..(i + 1) * 8].copy_from_slice(&word.to_le_bytes());
    }
    let trailer_off = state_len
        .checked_sub(nanorust_link::IDENTITY_BYTES as u64)
        .ok_or_else(|| "short state file".to_string())?;
    state_file
        .write_all_at(&trailer, trailer_off)
        .map_err(|e| format!("write state trailer: {e}"))?;
    Ok((delta.trampolines, delta.written as usize))
}

fn fn_has_inline_attr(table: &nanorust_syntax::crate_table::Table, key: &str) -> bool {
    let Some(entry) = table.entries.iter().find(|e| e.key == key) else {
        return true;
    };
    let Some(file) = table.files.get(entry.file as usize) else {
        return true;
    };
    let Ok(text) = fs::read_to_string(&file.path) else {
        return true;
    };
    let anchor = (entry.anchor as usize).min(text.len());
    let start = anchor.saturating_sub(256);
    let start = text.floor_char_boundary(start);
    let prefix = &text[start..anchor];
    prefix.contains("#[inline")
}

fn rewrite_fast_stamp_after_patch(data: &[u8], stamp_path: &Path, changed_rs: &[PathBuf]) -> bool {
    if data.len() < 13 || &data[..8] != FAST_STAMP_MAGIC || data[8] != 1 {
        return false;
    }
    let changed_set: HashSet<&Path> = changed_rs.iter().map(PathBuf::as_path).collect();
    let changed_dirs: HashSet<&Path> = changed_rs.iter().filter_map(|p| p.parent()).collect();
    let mut buf = data.to_vec();
    let mut pos = 9usize;
    let Some(_) = read_u32(data, &mut pos) else {
        return false;
    };
    let Some(src_count) = read_u32(data, &mut pos) else {
        return false;
    };
    for _ in 0..src_count {
        let Some(&tag) = data.get(pos) else {
            return false;
        };
        let kind = match tag {
            k if k == WatchKind::Source as u8 => WatchKind::Source,
            k if k == WatchKind::Directory as u8 => WatchKind::Directory,
            k if k == WatchKind::Artifact as u8 => WatchKind::Artifact,
            _ => return false,
        };
        pos += 1;
        let Some(path) = read_path(data, &mut pos) else {
            return false;
        };
        let stat_off = pos;
        let Some(_) = read_u64(data, &mut pos) else {
            return false;
        };
        let Some(_) = read_i64(data, &mut pos) else {
            return false;
        };
        let Some(_) = read_i64(data, &mut pos) else {
            return false;
        };
        let digest_off = pos;
        if kind == WatchKind::Source {
            pos += nanorust::sha256::DIGEST_BYTES;
            if pos > data.len() {
                return false;
            }
            if changed_set.contains(path) {
                let Some((len, mt, mtn)) = stat_tuple(path) else {
                    return false;
                };
                let Ok(bytes) = fs::read(path) else {
                    return false;
                };
                let digest = nanorust::sha256::digest(&bytes).0;
                buf[stat_off..stat_off + 8].copy_from_slice(&len.to_le_bytes());
                buf[stat_off + 8..stat_off + 16].copy_from_slice(&mt.to_le_bytes());
                buf[stat_off + 16..stat_off + 24].copy_from_slice(&mtn.to_le_bytes());
                buf[digest_off..digest_off + nanorust::sha256::DIGEST_BYTES].copy_from_slice(&digest);
            }
        } else if kind == WatchKind::Directory && changed_dirs.contains(path) {
            let Some((len, mt, mtn)) = stat_tuple(path) else {
                return false;
            };
            buf[stat_off..stat_off + 8].copy_from_slice(&len.to_le_bytes());
            buf[stat_off + 8..stat_off + 16].copy_from_slice(&mt.to_le_bytes());
            buf[stat_off + 16..stat_off + 24].copy_from_slice(&mtn.to_le_bytes());
        }
    }
    let Some(out_count) = read_u32(data, &mut pos) else {
        return false;
    };
    for _ in 0..out_count {
        let Some(&tag) = data.get(pos) else {
            return false;
        };
        if tag != WatchKind::Artifact as u8 {
            return false;
        }
        pos += 1;
        let Some(path) = read_path(data, &mut pos) else {
            return false;
        };
        let stat_off = pos;
        let Some(_) = read_u64(data, &mut pos) else {
            return false;
        };
        let Some(_) = read_i64(data, &mut pos) else {
            return false;
        };
        let Some(_) = read_i64(data, &mut pos) else {
            return false;
        };
        let Some((len, mt, mtn)) = stat_tuple(path) else {
            return false;
        };
        buf[stat_off..stat_off + 8].copy_from_slice(&len.to_le_bytes());
        buf[stat_off + 8..stat_off + 16].copy_from_slice(&mt.to_le_bytes());
        buf[stat_off + 16..stat_off + 24].copy_from_slice(&mtn.to_le_bytes());
    }
    write_atomic(stamp_path, &buf, 0o644).is_ok()
}

#[allow(clippy::too_many_arguments)]
fn try_fast_incremental_patch(
    opts: &NativeOpts,
    stamp_path: &Path,
    stamp_data: &[u8],
    outputs: &[PathBuf],
    changed_rs: &[PathBuf],
    cwd: &Path,
    started: Instant,
) -> Result<Option<i32>, String> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64"))
        || opts.standalone
        || opts.jit
        || env::var_os("NANORUST_CANARY").is_some()
        || !matches!(opts.action, NativeAction::Build | NativeAction::Run)
        || changed_rs.is_empty()
        || changed_rs.len() > 8
        || outputs.is_empty()
    {
        return Ok(None);
    }
    if opts.action == NativeAction::Run && outputs.len() != 1 {
        return Ok(None);
    }
    let mpath = patch_meta_path(stamp_path);
    let Ok(meta_bytes) = fs::read(&mpath) else {
        return Ok(None);
    };
    let Some(mut meta) = decode_patch_meta(&meta_bytes) else {
        return Ok(None);
    };
    let debug = crate::config::env_flag("NANORUST_DEBUG");
    let changed_set: BTreeSet<String> = changed_rs
        .iter()
        .filter_map(|p| p.to_str().map(nanorust_syntax::crate_table::normalize))
        .collect();
    if changed_set.len() != changed_rs.len() {
        return Ok(None);
    }

    let mut matched_files: BTreeSet<String> = BTreeSet::new();
    let mut affected_crates: Vec<usize> = Vec::new();
    for (ci, crate_meta) in meta.crates.iter().enumerate() {
        let Ok(old_rec) = nanorust_syntax::crate_table::Record::parse(&crate_meta.table_bytes) else {
            continue;
        };
        let mut hits = false;
        for fi in 0..old_rec.file_count() {
            let (fpath, _, present) = old_rec.file(fi);
            if present && changed_set.contains(fpath) {
                matched_files.insert(fpath.to_string());
                hits = true;
            }
        }
        if hits {
            affected_crates.push(ci);
        }
    }
    if matched_files.len() != changed_set.len() || affected_crates.is_empty() || affected_crates.len() > 2 {
        if debug {
            eprintln!("nanorust-patch: file match miss changed={changed_set:?} matched={matched_files:?} crates={affected_crates:?}");
        }
        return Ok(None);
    }

    let mut planned: Vec<(usize, nanorust_syntax::crate_table::Table, Vec<u8>, BTreeSet<String>)> = Vec::new();
    let mut disk = nanorust_front::splice::DiskSources;
    for &ci in &affected_crates {
        let crate_meta = &meta.crates[ci];
        let Some(root_str) = crate_meta.root_path.to_str() else {
            return Ok(None);
        };
        let Ok(new_table) = nanorust_syntax::crate_table::build(root_str, crate_meta.edition, "", &mut disk) else {
            if debug {
                eprintln!("nanorust-patch: crate_table::build failed for {root_str}");
            }
            return Ok(None);
        };
        let mut new_encoded = Vec::new();
        nanorust_syntax::crate_table::encode(&new_table, &mut new_encoded);
        let Ok(old_rec) = nanorust_syntax::crate_table::Record::parse(&crate_meta.table_bytes) else {
            return Ok(None);
        };
        let Ok(new_rec) = nanorust_syntax::crate_table::Record::parse(&new_encoded) else {
            return Ok(None);
        };
        let same_paths = old_rec.file_count() == new_rec.file_count()
            && (0..old_rec.file_count()).all(|fi| {
                let (op, _, opres) = old_rec.file(fi);
                let (np, _, npres) = new_rec.file(fi);
                op == np && opres == npres
            });
        if !same_paths {
            if debug {
                eprintln!("nanorust-patch: files set changed in {}", crate_meta.crate_name);
            }
            return Ok(None);
        }
        let mut changes = Vec::new();
        nanorust_syntax::crate_table::diff(&old_rec, &new_rec, &mut changes);
        if !nanorust_syntax::crate_table::body_only(&changes) {
            if debug {
                eprintln!("nanorust-patch: not body_only: {changes:?}");
            }
            return Ok(None);
        }
        let mut changed_keys: BTreeSet<String> = BTreeSet::new();
        for (key, change) in &changes {
            if *change == nanorust_syntax::identity::Change::Body {
                let Some(entry) = new_table.entries.iter().find(|e| e.key == *key) else {
                    return Ok(None);
                };
                if entry.kind != nanorust_syntax::N::ItemFn {
                    if debug {
                        eprintln!("nanorust-patch: non-fn body changed: {key} {:?}", entry.kind);
                    }
                    return Ok(None);
                }
                if fn_has_inline_attr(&new_table, key) {
                    if debug {
                        eprintln!("nanorust-patch: inline attr on {key}");
                    }
                    return Ok(None);
                }
                changed_keys.insert((*key).to_string());
            }
        }
        if changed_keys.len() > 16 {
            return Ok(None);
        }
        planned.push((ci, new_table, new_encoded, changed_keys));
    }

    let any_compile = planned.iter().any(|(_, _, _, keys)| !keys.is_empty());
    let mut total_patched = 0usize;
    let mut total_bytes = 0usize;

    if any_compile {
        let Ok(sysroot_recs) = load_nrx_dir_mmap(&meta.sysroot_nrx_dir) else {
            return Ok(None);
        };
        let temp_sysroot = SysrootPaths {
            crt: None,
            standalone: false,
            lib_dir: PathBuf::new(),
            rlibs: meta.sysroot_rlibs.clone(),
            nrx_dir: Some(meta.sysroot_nrx_dir.clone()),
            nrx_cache: OnceLock::new(),
            shared_base: OnceLock::new(),
            alloc_prefix: meta.alloc_prefix.clone(),
            catch_unwind_cleanup: meta.catch_unwind_cleanup.clone(),
            pointer_fmt_inner: meta.pointer_fmt_inner.clone(),
            needs_remap: meta.needs_remap,
            home: meta.sysroot_home.clone(),
            sym_map: OnceLock::new(),
        };
        let panic_symbols = build_panic_symbols(&temp_sysroot);

        for (ci, new_table, _, changed_keys) in &planned {
            if changed_keys.is_empty() {
                continue;
            }
            let crate_meta = &meta.crates[*ci];
            let Some(local_nrx) = mmap_readonly_static(&crate_meta.nrx_path) else {
                if debug {
                    eprintln!("nanorust-patch: missing nrx {}", crate_meta.nrx_path.display());
                }
                return Ok(None);
            };
            let mut deps: Vec<&'static [u8]> = Vec::with_capacity(crate_meta.dep_nrx_paths.len() + sysroot_recs.len());
            for dep_path in &crate_meta.dep_nrx_paths {
                let Some(bytes) = mmap_readonly_static(dep_path) else {
                    return Ok(None);
                };
                deps.push(bytes);
            }
            deps.extend_from_slice(&sysroot_recs);
            let target = nanorust_front::splice::Target {
                record: local_nrx,
                deps,
                panic_symbols: panic_symbols.clone(),
                overflow_checks: false,
                cfg: Some(crate_meta.cfg.clone()),
            };
            let t_splice = Instant::now();
            let mut splice = match nanorust_front::splice::compile_bodies(new_table, &mut disk, target, Some(changed_keys)) {
                Ok(s) => s,
                Err(e) => {
                    if debug {
                        eprintln!("nanorust-patch: splice err {e:?}");
                    }
                    return Ok(None);
                }
            };
            let splice_ms = t_splice.elapsed().as_secs_f64() * 1000.0;
            if !splice.refused.is_empty() || splice.bodies.is_empty() {
                if debug {
                    eprintln!("nanorust-patch: splice refused={:?} bodies={}", splice.refused, splice.bodies.len());
                }
                return Ok(None);
            }
            if !changed_keys.iter().all(|k| splice.keys.values().any(|sk| sk == k)) {
                if debug {
                    eprintln!("nanorust-patch: keys mismatch wanted={changed_keys:?} got={:?}", splice.keys);
                }
                return Ok(None);
            }
            let t_cg = Instant::now();
            if crate_meta.is_bin {
                wrap_void_main_for_bin(&mut splice.module);
            }
            temp_sysroot.remap_module_imports(&mut splice.module);
            apply_host_target_features(&mut splice.module);
            guard_fast_tier_brif_pending(&mut splice.module);
            let delta_obj = match nanorust_front::patch::compile_host_object_with_helpers(&splice.module, true, &BTreeMap::new()) {
                Ok(o) => o,
                Err(e) => {
                    if debug {
                        eprintln!("nanorust-patch: codegen err {e}");
                    }
                    return Ok(None);
                }
            };
            let cg_ms = t_cg.elapsed().as_secs_f64() * 1000.0;
            let t_elf = Instant::now();
            for bin_path in &crate_meta.linked_bins {
                let (patched_syms, written_bytes) = match patch_binary_in_place_delta(&delta_obj, bin_path) {
                    Ok(r) => r,
                    Err(e) => {
                        if debug {
                            eprintln!("nanorust-patch: patch_delta err {e}");
                        }
                        return Ok(None);
                    }
                };
                if let Some(stem) = bin_path.file_name().and_then(|n| n.to_str()) {
                    let _ = fs::remove_file(meta.cache_dir.join(format!("{stem}.linkkey")));
                }
                total_patched += patched_syms;
                total_bytes += written_bytes;
            }
            if debug {
                let elf_ms = t_elf.elapsed().as_secs_f64() * 1000.0;
                eprintln!(
                    "nanorust-patch: phases total_so_far={:.1}ms splice={splice_ms:.1}ms cg={cg_ms:.1}ms elf={elf_ms:.1}ms deps={}",
                    started.elapsed().as_secs_f64() * 1000.0,
                    crate_meta.dep_nrx_paths.len()
                );
            }
        }
    }

    for (ci, _, new_encoded, _) in planned {
        meta.crates[ci].table_bytes = new_encoded;
    }
    if let Some(encoded_meta) = encode_patch_meta(&meta) {
        let _ = write_atomic(&mpath, &encoded_meta, 0o644);
    }
    let _ = rewrite_fast_stamp_after_patch(stamp_data, stamp_path, changed_rs);

    if !opts.quiet {
        let wall_ms = started.elapsed().as_secs_f64() * 1000.0;
        eprintln!("nanorust-native: patched {total_patched} fn(s) in-place ({total_bytes} bytes); wall {wall_ms:.1}ms");
    }
    if opts.action == NativeAction::Run {
        let bin_path = &outputs[0];
        let status = Command::new(bin_path)
            .args(&opts.run_args)
            .current_dir(cwd)
            .status()
            .map_err(|e| format!("execute {}: {e}", bin_path.display()))?;
        return Ok(Some(status.code().unwrap_or(1)));
    }
    Ok(Some(0))
}

fn try_fast_warm_path(opts: &NativeOpts, manifest_file: &Path, cwd: &Path, started: Instant) -> Result<Option<i32>, String> {
    if opts.verbose {
        return Ok(None);
    }
    let eligible = matches!(opts.action, NativeAction::Build | NativeAction::Check)
        || (opts.action == NativeAction::Run && !opts.jit)
        || (opts.action == NativeAction::Test && opts.jit && opts.standalone && !opts.test_list)
        || (opts.action == NativeAction::Run && opts.jit && opts.standalone);
    if !eligible {
        return Ok(None);
    }
    let target_dir = fast_target_dir(opts, manifest_file);
    let profile_name = if opts.release { "release" } else { "debug" };
    if !target_dir.join("native").join(profile_name).join("fast").is_dir() {
        return Ok(None);
    }
    let stamp = fast_stamp_path(opts, manifest_file, &target_dir);
    let Ok(data) = fs::read(&stamp) else {
        return Ok(None);
    };
    if data.len() < 10 || &data[..8] != FAST_STAMP_MAGIC {
        return Ok(None);
    }
    let kind = data[8];
    let mut pos = 9usize;
    if kind == 1 && matches!(opts.action, NativeAction::Build | NativeAction::Check | NativeAction::Run) {
        let Some(crates_count) = read_u32(&data, &mut pos) else {
            return Ok(None);
        };
        let src_status = inspect_watched_build(&data, &mut pos);
        let Some(outputs) = read_watched_artifacts(&data, &mut pos) else {
            return Ok(None);
        };
        match src_status {
            WatchedCheck::Clean => {
                if opts.action == NativeAction::Run {
                    if outputs.len() != 1 {
                        return Ok(None);
                    }
                    if !opts.quiet {
                        let wall_ms = started.elapsed().as_secs_f64() * 1000.0;
                        eprintln!(
                            "nanorust-native: {crates_count} crates ({crates_count} cached, 0 compiled, 0 linked, 0 build-scripts); wall {wall_ms:.1}ms"
                        );
                    }
                    let status = Command::new(&outputs[0])
                        .args(&opts.run_args)
                        .current_dir(cwd)
                        .status()
                        .map_err(|e| format!("execute {}: {e}", outputs[0].display()))?;
                    return Ok(Some(status.code().unwrap_or(1)));
                }
                if !opts.quiet {
                    let wall_ms = started.elapsed().as_secs_f64() * 1000.0;
                    eprintln!(
                        "nanorust-native: {crates_count} crates ({crates_count} cached, 0 compiled, 0 linked, 0 build-scripts); wall {wall_ms:.1}ms"
                    );
                }
                return Ok(Some(0));
            }
            WatchedCheck::OnlyRsChanged(changed_rs) if matches!(opts.action, NativeAction::Build | NativeAction::Run) => {
                if let Some(rc) = try_fast_incremental_patch(opts, &stamp, &data, &outputs, &changed_rs, cwd, started)? {
                    return Ok(Some(rc));
                }
                return Ok(None);
            }
            _ => return Ok(None),
        }
    }
    if kind == 2 && opts.action == NativeAction::Test && opts.jit && opts.standalone && !opts.test_list {
        let (Some(suites_count), Some(tests_count)) = (read_u32(&data, &mut pos), read_u32(&data, &mut pos)) else {
            return Ok(None);
        };
        if !verify_watched(&data, &mut pos) {
            return Ok(None);
        }
        let Some(n_suites) = read_u32(&data, &mut pos) else {
            return Ok(None);
        };
        let mut suites: Vec<Vec<PathBuf>> = Vec::with_capacity(n_suites as usize);
        for _ in 0..n_suites {
            let Some(n_objs) = read_u32(&data, &mut pos) else {
                return Ok(None);
            };
            let mut objs = Vec::with_capacity(n_objs as usize);
            for _ in 0..n_objs {
                let Some((p, WatchKind::Artifact)) = read_watched_path(&data, &mut pos) else {
                    return Ok(None);
                };
                objs.push(p.to_path_buf());
            }
            suites.push(objs);
        }
        for suite_objs in &suites {
            match run_standalone_elf_inproc_paths(suite_objs) {
                Ok(0) => {}
                Ok(rc) => return Ok(Some(rc)),
                Err(_) => return Ok(None),
            }
        }
        if !opts.quiet {
            let wall_ms = started.elapsed().as_secs_f64() * 1000.0;
            eprintln!("nanorust-native test: {suites_count} suites, {tests_count} tests; wall {wall_ms:.1}ms");
        }
        return Ok(Some(0));
    }
    if kind == 3 && opts.action == NativeAction::Run && opts.jit && opts.standalone {
        let Some(bin_name) = read_path(&data, &mut pos) else {
            return Ok(None);
        };
        if !verify_watched(&data, &mut pos) {
            return Ok(None);
        }
        let Some(n_objs) = read_u32(&data, &mut pos) else {
            return Ok(None);
        };
        let mut objs = Vec::with_capacity(n_objs as usize);
        for _ in 0..n_objs {
            let Some((p, WatchKind::Artifact)) = read_watched_path(&data, &mut pos) else {
                return Ok(None);
            };
            objs.push(p.to_path_buf());
        }
        let rc = run_standalone_with_args(&objs, &bin_name.to_string_lossy(), &opts.run_args)?;
        if !opts.quiet && rc == 0 {
            let wall_ms = started.elapsed().as_secs_f64() * 1000.0;
            eprintln!("nanorust-native run (jit): wall {wall_ms:.1}ms");
        }
        return Ok(Some(rc));
    }
    Ok(None)
}
fn load_submodule_file(parent: &str, name: &str, edition: Edition, cfg: &[(String, Option<String>)]) -> Option<SourceFile> {
    let parent_path = Path::new(parent);
    let dir = parent_path.parent()?;
    let stem = parent_path.file_stem()?.to_str()?;
    let candidates = if matches!(stem, "lib" | "main" | "mod") {
        [dir.join(format!("{name}.rs")), dir.join(name).join("mod.rs")]
    } else {
        [dir.join(stem).join(format!("{name}.rs")), dir.join(stem).join(name).join("mod.rs")]
    };
    let env_vars: BTreeMap<String, String> = BTreeMap::new();
    let disk_read = |p: &str| fs::read(p).ok();
    let menv = MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };
    for candidate in candidates {
        if let Ok(text) = fs::read_to_string(&candidate) {
            let ps = candidate.to_string_lossy().into_owned();
            return Some(expand_file_with_library(&ps, &text, edition, true, Some(cfg), &menv, None));
        }
    }
    None
}

pub(crate) fn host_triple() -> &'static str {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        "x86_64-unknown-linux-gnu"
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        "aarch64-unknown-linux-gnu"
    }
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        "aarch64-apple-darwin"
    }
    #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
    {
        "x86_64-apple-darwin"
    }
    #[cfg(not(any(
        all(target_os = "linux", target_arch = "x86_64"),
        all(target_os = "linux", target_arch = "aarch64"),
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "macos", target_arch = "x86_64")
    )))]
    {
        "x86_64-unknown-linux-gnu"
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
unsafe extern "C" {
    fn mmap(addr: *mut std::ffi::c_void, length: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut std::ffi::c_void;
    fn munmap(addr: *mut std::ffi::c_void, len: usize) -> i32;
    fn write(fd: i32, buf: *const std::ffi::c_void, count: usize) -> isize;
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_alloc(size: usize, align: usize) -> *mut u8 {
    let align = align.max(1).next_power_of_two();
    if size == 0 {
        return align as *mut u8;
    }
    let Ok(layout) = std::alloc::Layout::from_size_align(size, align) else {
        return std::ptr::null_mut();
    };
    unsafe { std::alloc::alloc(layout) }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_alloc_zeroed(size: usize, align: usize) -> *mut u8 {
    let align = align.max(1).next_power_of_two();
    if size == 0 {
        return align as *mut u8;
    }
    let Ok(layout) = std::alloc::Layout::from_size_align(size, align) else {
        return std::ptr::null_mut();
    };
    unsafe { std::alloc::alloc_zeroed(layout) }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_dealloc(ptr: *mut u8, size: usize, align: usize) {
    if size == 0 || (ptr as usize) < 4096 {
        return;
    }
    let align = align.max(1).next_power_of_two();
    if let Ok(layout) = std::alloc::Layout::from_size_align(size, align) {
        unsafe { std::alloc::dealloc(ptr, layout) };
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_realloc(ptr: *mut u8, old_size: usize, align: usize, new_size: usize) -> *mut u8 {
    let align = align.max(1).next_power_of_two();
    if old_size == 0 || (ptr as usize) < 4096 {
        return inproc_sa_alloc(new_size, align);
    }
    if new_size == 0 {
        inproc_sa_dealloc(ptr, old_size, align);
        return align as *mut u8;
    }
    let Ok(layout) = std::alloc::Layout::from_size_align(old_size, align) else {
        return std::ptr::null_mut();
    };
    unsafe { std::alloc::realloc(ptr, layout, new_size) }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_write_stdout(ptr: *const u8, len: usize) -> isize {
    if len == 0 || ptr.is_null() {
        return 0;
    }
    unsafe { write(1, ptr.cast::<std::ffi::c_void>(), len) }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_write_stderr(ptr: *const u8, len: usize) -> isize {
    if len == 0 || ptr.is_null() {
        return 0;
    }
    unsafe { write(2, ptr.cast::<std::ffi::c_void>(), len) }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_mmap(len: usize) -> *mut u8 {
    unsafe { mmap(std::ptr::null_mut(), len, 3, 0x22, -1, 0).cast::<u8>() }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_munmap(ptr: *mut u8, len: usize) -> isize {
    unsafe { munmap(ptr.cast::<std::ffi::c_void>(), len) as isize }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_panic_abort() -> ! {
    std::process::exit(101);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_memcpy(dst: *mut u8, src: *const u8, len: usize) -> *mut u8 {
    if len > 0 {
        unsafe { std::ptr::copy_nonoverlapping(src, dst, len) };
    }
    dst
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_memmove(dst: *mut u8, src: *const u8, len: usize) -> *mut u8 {
    if len > 0 {
        unsafe { std::ptr::copy(src, dst, len) };
    }
    dst
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_memset(dst: *mut u8, val: i32, len: usize) -> *mut u8 {
    if len > 0 {
        unsafe { std::ptr::write_bytes(dst, val as u8, len) };
    }
    dst
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_memcmp(a: *const u8, b: *const u8, len: usize) -> i32 {
    if len == 0 {
        return 0;
    }
    let sa = unsafe { std::slice::from_raw_parts(a, len) };
    let sb = unsafe { std::slice::from_raw_parts(b, len) };
    for i in 0..len {
        if sa[i] != sb[i] {
            return i32::from(sa[i]) - i32::from(sb[i]);
        }
    }
    0
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_strlen(s: *const u8) -> usize {
    let mut n = 0usize;
    unsafe {
        while *s.add(n) != 0 {
            n += 1;
        }
    }
    n
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_udivti3(a: u128, b: u128) -> u128 {
    a / b
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_divti3(a: i128, b: i128) -> i128 {
    a / b
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_umodti3(a: u128, b: u128) -> u128 {
    a % b
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_modti3(a: i128, b: i128) -> i128 {
    a % b
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
thread_local! {
    static INPROC_ARGS: std::cell::RefCell<Vec<std::ffi::CString>> = const { std::cell::RefCell::new(Vec::new()) };
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_arg(index: usize) -> *const u8 {
    INPROC_ARGS.with_borrow(|args| {
        if args.is_empty() && index == 0 {
            return c"nanorust-jit".as_ptr().cast();
        }
        args.get(index).map_or(std::ptr::null(), |arg| arg.as_ptr().cast())
    })
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn run_standalone_with_args(objects: &[PathBuf], bin_name: &str, args: &[String]) -> Result<i32, String> {
    let argv = std::iter::once(bin_name)
        .chain(args.iter().map(String::as_str))
        .map(std::ffi::CString::new)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| "NUL in program argument".to_string())?;
    let previous = INPROC_ARGS.replace(argv);
    let result = run_standalone_elf_inproc_paths(objects);
    INPROC_ARGS.set(previous);
    result
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn run_standalone_with_args(_objects: &[PathBuf], _bin_name: &str, _args: &[String]) -> Result<i32, String> {
    Err("unsupported target".to_string())
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_envp() -> *const *const u8 {
    unsafe extern "C" {
        static environ: *const *const u8;
    }
    unsafe { environ }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn inproc_sa_builtin(name: &str) -> Option<u64> {
    let addr = match name {
        "__nanorust_arg" => inproc_sa_arg as *const () as usize,
        "__nanorust_envp" => inproc_sa_envp as *const () as usize,
        "__nanorust_alloc" => inproc_sa_alloc as *const () as usize,
        "__nanorust_alloc_zeroed" => inproc_sa_alloc_zeroed as *const () as usize,
        "__nanorust_dealloc" => inproc_sa_dealloc as *const () as usize,
        "__nanorust_realloc" => inproc_sa_realloc as *const () as usize,
        "__nanorust_write_stdout" => inproc_sa_write_stdout as *const () as usize,
        "__nanorust_write_stderr" => inproc_sa_write_stderr as *const () as usize,
        "__nanorust_mmap" => inproc_sa_mmap as *const () as usize,
        "__nanorust_munmap" => inproc_sa_munmap as *const () as usize,
        "__nanorust_panic"
        | "__nanorust_panic_abort"
        | "__nanorust_abort"
        | "panic_bounds_check"
        | "panic_const_add_overflow"
        | "panic_const_sub_overflow"
        | "panic_const_mul_overflow"
        | "panic_const_div_overflow"
        | "panic_const_rem_overflow"
        | "panic_const_div_by_zero"
        | "panic_const_rem_by_zero"
        | "panic_const_shl_overflow"
        | "panic_const_shr_overflow"
        | "panic_const_neg_overflow"
        | "panic_misaligned_pointer_dereference" => inproc_sa_panic_abort as *const () as usize,
        "memcpy" => inproc_sa_memcpy as *const () as usize,
        "memmove" => inproc_sa_memmove as *const () as usize,
        "memset" => inproc_sa_memset as *const () as usize,
        "memcmp" => inproc_sa_memcmp as *const () as usize,
        "strlen" => inproc_sa_strlen as *const () as usize,
        "__udivti3" => inproc_sa_udivti3 as *const () as usize,
        "__divti3" => inproc_sa_divti3 as *const () as usize,
        "__umodti3" => inproc_sa_umodti3 as *const () as usize,
        "__modti3" => inproc_sa_modti3 as *const () as usize,
        _ => return None,
    };
    Some(addr as u64)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn elf_u16(b: &[u8], off: usize) -> Option<u16> {
    let s = b.get(off..off + 2)?;
    Some(u16::from_le_bytes([s[0], s[1]]))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn elf_u32(b: &[u8], off: usize) -> Option<u32> {
    let s = b.get(off..off + 4)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn elf_u64(b: &[u8], off: usize) -> Option<u64> {
    let s = b.get(off..off + 8)?;
    Some(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn elf_i64(b: &[u8], off: usize) -> Option<i64> {
    Some(elf_u64(b, off)? as i64)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn elf_cstr(strtab: &[u8], off: usize) -> Option<&str> {
    let tail = strtab.get(off..)?;
    let end = tail.iter().position(|&c| c == 0)?;
    std::str::from_utf8(&tail[..end]).ok()
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn write_u32_unaligned(dst: *mut u8, val: u32) {
    unsafe { std::ptr::write_unaligned(dst.cast::<u32>(), val.to_le()) };
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn write_i32_unaligned(dst: *mut u8, val: i32) {
    unsafe { std::ptr::write_unaligned(dst.cast::<i32>(), val.to_le()) };
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn write_u64_unaligned(dst: *mut u8, val: u64) {
    unsafe { std::ptr::write_unaligned(dst.cast::<u64>(), val.to_le()) };
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn write_jmp_stub(dst: *mut u8, target: u64) {
    let mut stub = [0u8; 16];
    stub[0] = 0xff;
    stub[1] = 0x25;
    stub[6..14].copy_from_slice(&target.to_le_bytes());
    unsafe {
        std::ptr::copy_nonoverlapping(stub.as_ptr(), dst, 16);
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct ParsedSec {
    sh_type: u32,
    sh_flags: u64,
    sh_offset: usize,
    sh_size: usize,
    sh_info: usize,
    sh_addralign: usize,
    sh_entsize: usize,
    mapped_off: usize,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct ParsedObjRef<'a> {
    bytes: &'a [u8],
    secs: Vec<ParsedSec>,
    symtab_idx: usize,
    strtab_idx: usize,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn parse_obj_ref<'a>(bytes: &'a [u8]) -> Result<(ParsedObjRef<'a>, usize), String> {
    if bytes.len() < 64 || bytes[0..4] != [0x7f, b'E', b'L', b'F'] || bytes[4] != 2 || bytes[5] != 1 {
        return Err("not elf64 le".to_string());
    }
    if elf_u16(bytes, 16) != Some(1) || elf_u16(bytes, 18) != Some(62) {
        return Err("not x86_64 rel".to_string());
    }
    let shoff = elf_u64(bytes, 40).ok_or("shoff")? as usize;
    let shentsize = elf_u16(bytes, 58).ok_or("shentsize")? as usize;
    let shnum = elf_u16(bytes, 60).ok_or("shnum")? as usize;
    if shentsize < 64 {
        return Err("bad shentsize".to_string());
    }
    let mut secs = Vec::with_capacity(shnum);
    let mut symtab_idx = usize::MAX;
    let mut strtab_idx = usize::MAX;
    let mut relas = 0usize;
    for si in 0..shnum {
        let base = shoff + si * shentsize;
        let sh_type = elf_u32(bytes, base + 4).ok_or("sh_type")?;
        let sh_flags = elf_u64(bytes, base + 8).ok_or("sh_flags")?;
        let sh_offset = elf_u64(bytes, base + 24).ok_or("sh_offset")? as usize;
        let sh_size = elf_u64(bytes, base + 32).ok_or("sh_size")? as usize;
        let sh_link = elf_u32(bytes, base + 40).ok_or("sh_link")? as usize;
        let sh_info = elf_u32(bytes, base + 44).ok_or("sh_info")? as usize;
        let sh_addralign = (elf_u64(bytes, base + 48).ok_or("sh_align")? as usize).max(1);
        let sh_entsize = elf_u64(bytes, base + 56).ok_or("sh_entsize")? as usize;
        if sh_type == 2 {
            symtab_idx = si;
            strtab_idx = sh_link;
        } else if sh_type == 4 && sh_entsize > 0 {
            relas += sh_size / sh_entsize;
        }
        secs.push(ParsedSec {
            sh_type,
            sh_flags,
            sh_offset,
            sh_size,
            sh_info,
            sh_addralign,
            sh_entsize,
            mapped_off: usize::MAX,
        });
    }
    if symtab_idx == usize::MAX || strtab_idx >= secs.len() {
        return Err("missing symtab".to_string());
    }
    Ok((
        ParsedObjRef {
            bytes,
            secs,
            symtab_idx,
            strtab_idx,
        },
        relas,
    ))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn run_standalone_elf_inproc_slices(obj_slices: &[&[u8]]) -> Result<i32, String> {
    let mut objs: Vec<ParsedObjRef<'_>> = Vec::with_capacity(obj_slices.len());
    let mut cursor = 0usize;
    let mut total_relas = 0usize;
    for &bytes in obj_slices {
        let (mut obj, relas) = parse_obj_ref(bytes)?;
        total_relas += relas;
        for sec in &mut obj.secs {
            if sec.sh_flags & 2 != 0 && sec.sh_type != 0x7000_0001 {
                let align = sec.sh_addralign.next_power_of_two();
                cursor = (cursor + align - 1) & !(align - 1);
                sec.mapped_off = cursor;
                cursor += sec.sh_size;
            }
        }
        objs.push(obj);
    }

    cursor = (cursor + 15) & !15;
    let got_base_off = cursor;
    cursor += total_relas * 8;
    cursor = (cursor + 15) & !15;
    let plt_base_off = cursor;
    cursor += total_relas * 16;
    let map_len = (cursor.max(4096) + 4095) & !4095;

    struct MmapGuard(*mut std::ffi::c_void, usize);
    impl Drop for MmapGuard {
        fn drop(&mut self) {
            unsafe {
                munmap(self.0, self.1);
            }
        }
    }
    let raw_mem = unsafe { mmap(std::ptr::null_mut(), map_len, 7, 0x22, -1, 0) };
    if raw_mem.is_null() || raw_mem as isize == -1 {
        return Err("mmap failed".to_string());
    }
    let _guard = MmapGuard(raw_mem, map_len);
    let mem = raw_mem.cast::<u8>();
    let base_addr = mem as u64;

    let mut globals: HashMap<&str, u64> = HashMap::with_capacity(64);
    for obj in &objs {
        for sec in &obj.secs {
            if sec.mapped_off != usize::MAX && sec.sh_type != 8 && sec.sh_size > 0 {
                let Some(src) = obj.bytes.get(sec.sh_offset..sec.sh_offset + sec.sh_size) else {
                    return Err("section out of bounds".to_string());
                };
                unsafe {
                    std::ptr::copy_nonoverlapping(src.as_ptr(), mem.add(sec.mapped_off), sec.sh_size);
                }
            }
        }
        let sym_sec = &obj.secs[obj.symtab_idx];
        let str_sec = &obj.secs[obj.strtab_idx];
        let Some(strtab) = obj.bytes.get(str_sec.sh_offset..str_sec.sh_offset + str_sec.sh_size) else {
            return Err("strtab out of bounds".to_string());
        };
        let ent = sym_sec.sh_entsize.max(24);
        let nsyms = sym_sec.sh_size / ent;
        for si in 1..nsyms {
            let off = sym_sec.sh_offset + si * ent;
            let st_name = elf_u32(obj.bytes, off).unwrap_or(0) as usize;
            let st_info = *obj.bytes.get(off + 4).unwrap_or(&0);
            let bind = st_info >> 4;
            let st_shndx = elf_u16(obj.bytes, off + 6).unwrap_or(0);
            let st_value = elf_u64(obj.bytes, off + 8).unwrap_or(0);
            if bind == 0 || st_shndx == 0 {
                continue;
            }
            let Some(name) = elf_cstr(strtab, st_name) else {
                continue;
            };
            if name.is_empty() {
                continue;
            }
            let addr = if st_shndx == 0xfff1 {
                st_value
            } else if (st_shndx as usize) < obj.secs.len() && obj.secs[st_shndx as usize].mapped_off != usize::MAX {
                base_addr + obj.secs[st_shndx as usize].mapped_off as u64 + st_value
            } else {
                continue;
            };
            if bind == 1 {
                globals.insert(name, addr);
            } else {
                globals.entry(name).or_insert(addr);
            }
        }
    }

    let mut got_cur = got_base_off;
    let mut plt_cur = plt_base_off;
    let mut got_slots: HashMap<u64, u64> = HashMap::new();
    let mut plt_slots: HashMap<u64, u64> = HashMap::new();

    for obj in &objs {
        let sym_sec = &obj.secs[obj.symtab_idx];
        let str_sec = &obj.secs[obj.strtab_idx];
        let strtab = &obj.bytes[str_sec.sh_offset..str_sec.sh_offset + str_sec.sh_size];
        let sym_ent = sym_sec.sh_entsize.max(24);
        for sec in &obj.secs {
            if sec.sh_type != 4 || sec.sh_info >= obj.secs.len() {
                continue;
            }
            let target_sec = &obj.secs[sec.sh_info];
            if target_sec.mapped_off == usize::MAX {
                continue;
            }
            let rela_ent = sec.sh_entsize.max(24);
            let nrel = sec.sh_size / rela_ent;
            for ri in 0..nrel {
                let roff = sec.sh_offset + ri * rela_ent;
                let r_offset = elf_u64(obj.bytes, roff).unwrap_or(0) as usize;
                let r_info = elf_u64(obj.bytes, roff + 8).unwrap_or(0);
                let r_addend = elf_i64(obj.bytes, roff + 16).unwrap_or(0);
                let r_type = (r_info & 0xffff_ffff) as u32;
                let sym_idx = (r_info >> 32) as usize;
                let soff = sym_sec.sh_offset + sym_idx * sym_ent;
                let st_name = elf_u32(obj.bytes, soff).unwrap_or(0) as usize;
                let st_info = *obj.bytes.get(soff + 4).unwrap_or(&0);
                let bind = st_info >> 4;
                let st_shndx = elf_u16(obj.bytes, soff + 6).unwrap_or(0);
                let st_value = elf_u64(obj.bytes, soff + 8).unwrap_or(0);

                let sym_addr = if st_shndx == 0 {
                    let Some(name) = elf_cstr(strtab, st_name) else {
                        return Err("bad sym name".to_string());
                    };
                    if let Some(&a) = globals.get(name) {
                        a
                    } else if let Some(a) = inproc_sa_builtin(name) {
                        a
                    } else if bind == 2 {
                        0
                    } else {
                        return Err(format!("unresolved symbol {name}"));
                    }
                } else if st_shndx == 0xfff1 {
                    st_value
                } else if (st_shndx as usize) < obj.secs.len() && obj.secs[st_shndx as usize].mapped_off != usize::MAX {
                    base_addr + obj.secs[st_shndx as usize].mapped_off as u64 + st_value
                } else {
                    return Err("bad sym section".to_string());
                };

                let patch_off = target_sec.mapped_off + r_offset;
                let p_addr = base_addr + patch_off as u64;
                let dst = unsafe { mem.add(patch_off) };
                match r_type {
                    0 => {}
                    1 => {
                        let val = (sym_addr as i64).wrapping_add(r_addend) as u64;
                        write_u64_unaligned(dst, val);
                    }
                    2 | 4 => {
                        let disp = (sym_addr as i128) + (r_addend as i128) - (p_addr as i128);
                        if let Ok(d32) = i32::try_from(disp) {
                            write_i32_unaligned(dst, d32);
                        } else if r_addend == -4 {
                            let veneer = *plt_slots.entry(sym_addr).or_insert_with(|| {
                                let v_off = plt_cur;
                                plt_cur += 16;
                                write_jmp_stub(unsafe { mem.add(v_off) }, sym_addr);
                                base_addr + v_off as u64
                            });
                            let vdisp = (veneer as i128) + (r_addend as i128) - (p_addr as i128);
                            let Ok(d32) = i32::try_from(vdisp) else {
                                return Err("veneer out of range".to_string());
                            };
                            write_i32_unaligned(dst, d32);
                        } else {
                            return Err("pc32 out of range".to_string());
                        }
                    }
                    9 | 41 | 42 => {
                        let gslot = *got_slots.entry(sym_addr).or_insert_with(|| {
                            let g_off = got_cur;
                            got_cur += 8;
                            write_u64_unaligned(unsafe { mem.add(g_off) }, sym_addr);
                            base_addr + g_off as u64
                        });
                        let gdisp = (gslot as i128) + (r_addend as i128) - (p_addr as i128);
                        let Ok(d32) = i32::try_from(gdisp) else {
                            return Err("gotpcrel out of range".to_string());
                        };
                        write_i32_unaligned(dst, d32);
                    }
                    10 => {
                        let val = (sym_addr as i128) + (r_addend as i128);
                        let Ok(v32) = u32::try_from(val) else {
                            return Err("r32 out of range".to_string());
                        };
                        write_u32_unaligned(dst, v32);
                    }
                    11 => {
                        let val = (sym_addr as i128) + (r_addend as i128);
                        let Ok(v32) = i32::try_from(val) else {
                            return Err("r32s out of range".to_string());
                        };
                        write_i32_unaligned(dst, v32);
                    }
                    _ => {
                        return Err(format!("unsupported rela {r_type}"));
                    }
                }
            }
        }
    }

    let Some(&main_addr) = globals.get("main") else {
        return Err("missing main symbol".to_string());
    };
    let entry: extern "C" fn() -> i32 = unsafe { std::mem::transmute::<usize, extern "C" fn() -> i32>(main_addr as usize) };
    Ok(entry())
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn run_standalone_elf_inproc_slices(_obj_slices: &[&[u8]]) -> Result<i32, String> {
    Err("unsupported target".to_string())
}

fn run_standalone_elf_inproc_paths(obj_paths: &[PathBuf]) -> Result<i32, String> {
    let mut bufs: Vec<Vec<u8>> = Vec::with_capacity(obj_paths.len());
    for path in obj_paths {
        let bytes = fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        bufs.push(bytes);
    }
    let slices: Vec<&[u8]> = bufs.iter().map(Vec::as_slice).collect();
    run_standalone_elf_inproc_slices(&slices)
}

fn canonicalize_v0_sym(sym: &str) -> String {
    let b = sym.as_bytes();
    let mut out = String::with_capacity(b.len());
    let mut i = 0usize;
    while i < b.len() {
        if i + 2 < b.len() && b[i] == b'C' && b[i + 1] == b's' {
            let mut j = i + 2;
            while j < b.len() && b[j].is_ascii_alphanumeric() {
                j += 1;
            }
            if j > i + 2 && j < b.len() && b[j] == b'_' {
                out.push_str("Cs_");
                i = j + 1;
                continue;
            }
        }
        if i > 0
            && i + 2 < b.len()
            && (b[i] == b'X' || b[i] == b'M')
            && b[i + 1] == b's'
            && (b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_')
        {
            let mut j = i + 2;
            while j < b.len() && b[j].is_ascii_alphanumeric() {
                j += 1;
            }
            if j < b.len() && b[j] == b'_' {
                out.push(b[i] as char);
                out.push('_');
                i = j + 1;
                continue;
            }
        }
        out.push(b[i] as char);
        i += 1;
    }
    out
}

fn collect_elf_defined_v0_syms(bytes: &[u8], out: &mut BTreeSet<String>) {
    if bytes.len() < 64 || bytes[0..4] != [0x7f, b'E', b'L', b'F'] || bytes[4] != 2 || bytes[5] != 1 {
        return;
    }
    let read_u16 = |off: usize| -> Option<u16> {
        let s = bytes.get(off..off + 2)?;
        Some(u16::from_le_bytes([s[0], s[1]]))
    };
    let read_u32 = |off: usize| -> Option<u32> {
        let s = bytes.get(off..off + 4)?;
        Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    };
    let read_u64 = |off: usize| -> Option<u64> {
        let s = bytes.get(off..off + 8)?;
        Some(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
    };
    let Some(shoff) = read_u64(40).map(|v| v as usize) else {
        return;
    };
    let Some(shentsize) = read_u16(58).map(|v| v as usize) else {
        return;
    };
    let Some(shnum) = read_u16(60).map(|v| v as usize) else {
        return;
    };
    if shentsize < 64 {
        return;
    }
    for si in 0..shnum {
        let base = shoff.saturating_add(si.saturating_mul(shentsize));
        let Some(sh_type) = read_u32(base + 4) else {
            continue;
        };
        if sh_type != 2 {
            continue;
        }
        let Some(sym_off) = read_u64(base + 24).map(|v| v as usize) else {
            continue;
        };
        let Some(sym_size) = read_u64(base + 32).map(|v| v as usize) else {
            continue;
        };
        let Some(str_idx) = read_u32(base + 40).map(|v| v as usize) else {
            continue;
        };
        let sym_ent = read_u64(base + 56).map_or(24, |v| (v as usize).max(24));
        if str_idx >= shnum {
            continue;
        }
        let str_base = shoff.saturating_add(str_idx.saturating_mul(shentsize));
        let (Some(str_off), Some(str_size)) = (
            read_u64(str_base + 24).map(|v| v as usize),
            read_u64(str_base + 32).map(|v| v as usize),
        ) else {
            continue;
        };
        let Some(strtab) = bytes.get(str_off..str_off.saturating_add(str_size)) else {
            continue;
        };
        let nsyms = sym_size / sym_ent;
        for idx in 1..nsyms {
            let soff = sym_off + idx * sym_ent;
            let (Some(st_name), Some(&st_info), Some(st_shndx)) =
                (read_u32(soff).map(|v| v as usize), bytes.get(soff + 4), read_u16(soff + 6))
            else {
                break;
            };
            let bind = st_info >> 4;
            if (bind == 1 || bind == 2)
                && st_shndx != 0
                && let Some(tail) = strtab.get(st_name..)
            {
                let end = tail.iter().position(|&c| c == 0).unwrap_or(tail.len());
                if end > 2
                    && tail[0] == b'_'
                    && tail[1] == b'R'
                    && let Ok(name) = std::str::from_utf8(&tail[..end])
                {
                    out.insert(name.to_string());
                }
            }
        }
    }
}

fn collect_macho_defined_v0_syms(bytes: &[u8], out: &mut BTreeSet<String>) {
    if bytes.len() < 32 || bytes[0..4] != [0xcf, 0xfa, 0xed, 0xfe] {
        return;
    }
    let read_u32 = |off: usize| -> Option<u32> {
        let s = bytes.get(off..off + 4)?;
        Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    };
    let Some(ncmds) = read_u32(16) else {
        return;
    };
    let mut off = 32usize;
    for _ in 0..ncmds {
        let (Some(cmd), Some(cmdsize)) = (read_u32(off), read_u32(off + 4)) else {
            break;
        };
        let cmdsize = cmdsize as usize;
        if cmdsize < 8 || off.saturating_add(cmdsize) > bytes.len() {
            break;
        }
        if cmd == 0x2 {
            let (Some(symoff), Some(nsyms), Some(stroff), Some(strsize)) =
                (read_u32(off + 8), read_u32(off + 12), read_u32(off + 16), read_u32(off + 20))
            else {
                return;
            };
            let Some(strtab) = bytes.get(stroff as usize..(stroff as usize).saturating_add(strsize as usize)) else {
                return;
            };
            for index in 0..nsyms as usize {
                let base = (symoff as usize).saturating_add(index.saturating_mul(16));
                let (Some(strx), Some(&n_type), Some(&n_sect)) = (read_u32(base), bytes.get(base + 4), bytes.get(base + 5)) else {
                    break;
                };
                let external = n_type & 0x01 != 0;
                let stab = n_type & 0xe0 != 0;
                let kind = n_type & 0x0e;
                if stab || !external || n_sect == 0 || !matches!(kind, 0x0e | 0x02) {
                    continue;
                }
                let Some(tail) = strtab.get(strx as usize..) else {
                    continue;
                };
                let end = tail.iter().position(|&c| c == 0).unwrap_or(tail.len());
                if let Ok(name) = std::str::from_utf8(&tail[..end]) {
                    let name = name.strip_prefix('_').unwrap_or(name);
                    if name.len() > 2 && name.starts_with("_R") {
                        out.insert(name.to_string());
                    }
                }
            }
            return;
        }
        off = off.saturating_add(cmdsize);
    }
}

fn collect_rlib_defined_v0_syms(bytes: &[u8], out: &mut BTreeSet<String>) {
    if bytes.len() < 8
        || &bytes[0..8]
            != b"!<arch>
"
    {
        return;
    }
    let mut pos = 8usize;
    while pos + 60 <= bytes.len() {
        let hdr = &bytes[pos..pos + 60];
        let size_str = std::str::from_utf8(&hdr[48..58]).unwrap_or("").trim();
        let Ok(size) = size_str.parse::<usize>() else {
            break;
        };
        let mut data_start = pos + 60;
        let data_end = data_start.saturating_add(size);
        if data_end > bytes.len() {
            break;
        }
        if let Some(rest) = hdr[0..16].strip_prefix(b"#1/")
            && let Ok(name_len) = std::str::from_utf8(rest).unwrap_or("").trim().parse::<usize>()
        {
            data_start = data_start.saturating_add(name_len);
            if data_start > data_end {
                break;
            }
        }
        let member = &bytes[data_start..data_end];
        if member.len() >= 64 && member[0..4] == [0x7f, b'E', b'L', b'F'] {
            collect_elf_defined_v0_syms(member, out);
        } else if member.len() >= 32 && member[0..4] == [0xcf, 0xfa, 0xed, 0xfe] {
            collect_macho_defined_v0_syms(member, out);
        }
        pos = data_end + (data_end & 1);
    }
}

fn load_or_build_sysroot_sym_map(rlibs: &[PathBuf], home: &Path) -> SysrootSymMap {
    let mut sh = Hasher::new();
    sh.field("v", b"sysroot-symmap-v2");
    for rlib in rlibs {
        sh.field("p", rlib.to_string_lossy().as_bytes());
        if let Ok(m) = fs::metadata(rlib) {
            let mtime = m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_nanos());
            sh.field("m", &m.len().to_le_bytes());
            sh.field("t", &mtime.to_le_bytes());
        }
    }
    let tag = sh.finish().hex();
    let cache_path = home.join(format!("native-sysroot-syms-{}.txt", &tag[..16]));
    let syms: Vec<String> = if let Ok(text) = fs::read_to_string(&cache_path) {
        text.lines().filter(|l| !l.is_empty()).map(str::to_string).collect()
    } else {
        let mut set = BTreeSet::new();
        for rlib in rlibs {
            if let Ok(bytes) = fs::read(rlib) {
                collect_rlib_defined_v0_syms(&bytes, &mut set);
            }
        }
        let list: Vec<String> = set.into_iter().collect();
        if fs::create_dir_all(home).is_ok() {
            let body = list.join(
                "
",
            );
            let _ = write_atomic(&cache_path, body.as_bytes(), 0o644);
        }
        list
    };
    let mut exact = HashSet::with_capacity(syms.len());
    let mut by_canon = HashMap::with_capacity(syms.len());
    for s in syms {
        let c = canonicalize_v0_sym(&s);
        by_canon.entry(c).or_insert_with(|| s.clone());
        exact.insert(s);
    }
    SysrootSymMap { exact, by_canon }
}
