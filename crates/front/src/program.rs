use crate::check::{CheckScratch, Cx, Typeck};
use crate::collect::{Items, SourceFile, collect, lower_signatures};
use crate::lower::{Ctx, FnAbi, Lower, LowerScratch, cold_fn_symbol, fn_abi};
use crate::syn::Src;
use crate::ty::{K, Ty, Tys};
use crate::world::{DefKind, Encoding, ImplsBySelfIndex, Layout, NONE, Pass, Prim, Repr, Scalar, WorkerWorldDelta, World, WorldSnapshot};
use crate::{Error, R};
use nanorust_export::{Builder as ExportBuilder, S as ExportSection, schema};
use nanorust_ir::{
    Body, Callee, DataId, DataInit, FastMap, FastSet, FuncId, InstData, Linkage, Module, SigId, Signature, SymbolRef, Visibility,
};
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicBool, Ordering};

static STRICT_NO_FALLBACK: AtomicBool = AtomicBool::new(false);

pub struct Outcome {
    pub def: u32,
    pub result: Result<(), Error>,
}

pub struct Program {
    pub world: World,
    pub items: Items,
    pub module: Module,
    pub outcomes: Vec<Outcome>,
    pub check_ns: u64,
    pub lower_ns: u64,
}

pub struct WorkspaceDep {
    pub name: String,
    pub root: SourceFile,
    pub files: HashMap<std::path::PathBuf, SourceFile>,
}

pub struct ColdConfig {
    pub crate_name: String,
    pub cfg: Option<Vec<(String, Option<String>)>>,
    pub overflow_checks: bool,
    pub panic_symbols: HashMap<String, (String, Signature)>,
    pub workspace_deps: Vec<WorkspaceDep>,
}

impl ColdConfig {
    pub fn strict_no_fallback() -> bool {
        if STRICT_NO_FALLBACK.load(Ordering::Relaxed) {
            return true;
        }
        std::env::var_os("NANORUST_FRONT_STRICT").is_some_and(|v| !v.is_empty() && v != "0")
    }

    pub fn set_strict_no_fallback(enabled: bool) {
        STRICT_NO_FALLBACK.store(enabled, Ordering::Relaxed);
    }
}

impl Default for ColdConfig {
    fn default() -> Self {
        ColdConfig {
            crate_name: String::new(),
            cfg: None,
            overflow_checks: true,
            panic_symbols: HashMap::new(),
            workspace_deps: Vec::new(),
        }
    }
}

#[derive(Clone, Copy, Default, Debug)]
pub struct ColdTimings {
    pub load_records_ns: u64,
    pub collect_ns: u64,
    pub signatures_ns: u64,
    pub check_ns: u64,
    pub declare_ns: u64,
    pub lower_ns: u64,
    pub mono_ns: u64,
    pub verify_ns: u64,
}

pub struct ColdProgram {
    pub world: World,
    pub items: Items,
    pub module: Module,
    pub precompiled: BTreeMap<String, nanorust_backend::Precompiled>,
    pub bodies: usize,
    pub checked: usize,
    pub lowered: usize,
    pub monomorphized: usize,
    pub unresolved_extern_calls: usize,
    pub unresolved_extern_counts: BTreeMap<String, usize>,
    pub signature_errors: usize,
    pub refused: Vec<(String, Error)>,
}

pub fn expand_file(
    path: &str,
    text: &str,
    edition: nanorust_syntax::Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
) -> SourceFile {
    expand_file_with_env(path, text, edition, overflow_checks, cfg, &crate::macros::MacroEnv::default())
}

pub fn expand_file_with_env(
    path: &str,
    text: &str,
    edition: nanorust_syntax::Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    menv: &crate::macros::MacroEnv<'_>,
) -> SourceFile {
    expand_file_with_library(path, text, edition, overflow_checks, cfg, menv, None)
}

pub fn expand_file_with_library(
    path: &str,
    text: &str,
    edition: nanorust_syntax::Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    menv: &crate::macros::MacroEnv<'_>,
    library: Option<&nanorust_syntax::expand::Library>,
) -> SourceFile {
    let needs_rules = text.contains("macro_rules!") || library.is_some_and(|lib| lib.any_invoked_in(text));
    let pre = if needs_rules {
        let cfg_pairs: Vec<(&str, Option<&str>)> = cfg.unwrap_or(&[]).iter().map(|(k, v)| (k.as_str(), v.as_deref())).collect();
        let options = nanorust_syntax::expand::Options {
            edition,
            file_name: path,
            crate_name: "",
            cfg: &cfg_pairs,
            env: None,
            library,
            read: None,
        };
        match nanorust_syntax::expand::expand_with(text, &options) {
            Ok(exp) => {
                if exp.source.contains("__nanorust_format_args__") {
                    exp.source.replace("__nanorust_format_args__", "format_args!")
                } else {
                    exp.source
                }
            }
            _ => text.to_string(),
        }
    } else {
        text.to_string()
    };
    let (mut source, mut file) = crate::macros::expand_with_env(&pre, path, edition, overflow_checks, cfg, menv);
    if source.contains("derive")
        && let Some(derived) = crate::derive::synthesize(&source, &file)
    {
        let mut reparsed = nanorust_syntax::File::default();
        if reparsed.parse(&derived, edition).is_none() {
            source = derived;
            file = reparsed;
        }
    }
    SourceFile {
        path: path.to_string(),
        source,
        file,
    }
}

pub fn parse_file(path: &str, source: String) -> Result<SourceFile, String> {
    parse_edition(path, source, nanorust_syntax::Edition::E2024)
}

pub fn parse_edition(path: &str, source: String, edition: nanorust_syntax::Edition) -> Result<SourceFile, String> {
    let mut file = nanorust_syntax::File::default();
    if let Some(error) = file.parse(&source, edition) {
        return Err(format!("{path}: parse error {error:?}"));
    }
    Ok(SourceFile {
        path: path.to_string(),
        source,
        file,
    })
}

pub fn build(root: SourceFile, load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>, clock: &mut dyn FnMut() -> u64) -> R<Program> {
    let mut world = World::new();
    let mut items = Items {
        skip_keys: true,
        ..Items::default()
    };
    let root_node = root.file.ast.root();
    items.push_file(root, String::new());
    collect(&mut world, &mut items, 0, root_node, 0, load)?;
    lower_signatures(&mut world, &mut items)?;
    let mut module = Module::new();
    let mut checked: Vec<Typeck> = Vec::new();
    let mut outcomes = Vec::new();
    let start = clock();
    for def in items.bodies.clone() {
        let mut cx = Cx::new(&mut world, &items, def);
        match cx.check_fn() {
            Ok(()) => checked.push(cx.t),
            Err(error) => outcomes.push(Outcome { def, result: Err(error) }),
        }
    }
    let check_ns = clock() - start;
    let mut ctx = Ctx::new(items.files.iter().map(|file| file.path.clone()).collect());
    ctx.allow_cold_mono = true;
    for def in items.bodies.clone() {
        if !matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn)
            || world.def_ty[def as usize].is_none()
            || world.def_params[def as usize] != 0
        {
            continue;
        }
        let sig_ty = world.def_ty[def as usize];
        let Ok((sig, args, ret)) = fn_abi(&mut world, sig_ty) else {
            continue;
        };
        let name = world.path(def);
        let has_body = checked.iter().any(|t| t.def == def);
        let linkage = if has_body { Linkage::Export } else { Linkage::Import };
        let func = module.declare_func(&name, sig.clone(), linkage, Visibility::Default);
        ctx.fns.insert(
            def,
            std::rc::Rc::new(FnAbi {
                can_unwind: false,
                func,
                args,
                ret,
                sig,
                arg_casts: Vec::new(),
                ret_cast: Vec::new(),
            }),
        );
    }
    let start = clock();
    let checked_map: BTreeMap<u32, usize> = checked.iter().enumerate().map(|(i, t)| (t.def, i)).collect();
    for t in &checked {
        if world.def_params[t.def as usize] != 0 {
            outcomes.push(Outcome {
                def: t.def,
                result: Ok(()),
            });
            continue;
        }
        let file = items.def_file[&t.def];
        let src = items.files[file as usize].src();
        let result = Lower::new(&mut world, src, t, &mut module, &mut ctx).and_then(|lower| lower.lower_fn());
        match result {
            Ok(body) => {
                let func = ctx.fns[&t.def].func;
                module.funcs[func.index()].body = Some(body);
                outcomes.push(Outcome {
                    def: t.def,
                    result: Ok(()),
                });
            }
            Err(error) => {
                if let Some(abi) = ctx.fns.get(&t.def) {
                    module.funcs[abi.func.index()].linkage = Linkage::Import;
                }
                outcomes.push(Outcome {
                    def: t.def,
                    result: Err(error),
                });
            }
        }
    }
    let mut cursor = 0usize;
    while cursor < ctx.mono_queue.len() {
        let (def, subst, abi) = ctx.mono_queue[cursor].clone();
        cursor += 1;
        let Some(&idx) = checked_map.get(&def) else {
            continue;
        };
        let t = &checked[idx];
        let file = items.def_file[&def];
        let src = items.files[file as usize].src();
        if let Ok(body) = Lower::instance(&mut world, src, t, &mut module, &mut ctx, abi.clone(), subst).and_then(|l| l.lower_fn()) {
            module.funcs[abi.func.index()].linkage = Linkage::Export;
            module.funcs[abi.func.index()].body = Some(body);
        }
    }
    let lower_ns = clock() - start;
    outcomes.sort_by_key(|outcome| outcome.def);
    Ok(Program {
        world,
        items,
        module,
        outcomes,
        check_ns,
        lower_ns,
    })
}

pub fn build_crate_with_deps(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
) -> R<ColdProgram> {
    build_crate_with_deps_timed(root, load, deps, config).map(|(p, _)| p)
}

pub fn build_crate_with_deps_timed(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
) -> R<(ColdProgram, ColdTimings)> {
    build_crate_with_deps_impl(root, load, deps, config, false)
}

pub fn build_crate_with_deps_timed_fail_fast(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
) -> R<(ColdProgram, ColdTimings)> {
    build_crate_with_deps_impl(root, load, deps, config, true)
}

fn build_crate_with_deps_impl(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
    fail_fast: bool,
) -> R<(ColdProgram, ColdTimings)> {
    let strict = ColdConfig::strict_no_fallback();
    let crate_name_for_diag = config.crate_name.clone();
    let dep_records = deps.clone();
    let mut timings = ColdTimings::default();
    let t0 = std::time::Instant::now();
    let mut world = World::new();
    world.overflow_checks = config.overflow_checks;
    world.panic_symbols = config.panic_symbols;
    if !deps.is_empty() {
        world
            .load_records(deps, None)
            .map_err(|_| Error::Unsupported("export record", u32::MAX))?;
        let mut layout_recs = Vec::new();
        for (idx, rec) in world.ext.recs.iter().enumerate() {
            if rec.rows(nanorust_export::S::LayTy) > 0 {
                layout_recs.push(idx as u16);
            }
        }
        world.ext.layout_recs = layout_recs;
    }
    timings.load_records_ns = t0.elapsed().as_nanos() as u64;
    let t1 = std::time::Instant::now();
    let mut items = Items {
        cfg: config.cfg,
        skip_keys: true,
        ..Items::default()
    };
    let recs_snap = world.ext.recs.clone();
    let has_ext = !recs_snap.is_empty();
    let mut local_bodies_end = 0usize;
    let mut local_defs_end = 0u32;
    let mut checked_map: Vec<Option<Typeck>> = Vec::new();
    let mut checked_count = 0usize;
    let mut refused = Vec::new();
    let mut bodies = 0usize;
    let mut check_scratch = CheckScratch::default();
    let mut signature_errors = 0usize;
    let mut collect_err: Option<Error> = None;
    let mut sig_err: Option<Error> = None;
    let mut impls_index: Option<ImplsBySelfIndex> = None;
    let workspace_deps = config.workspace_deps;
    std::thread::scope(|scope| {
        let h_impls = has_ext.then(|| {
            let recs_ref = &recs_snap;
            scope.spawn(move || World::build_impls_by_self_data(recs_ref))
        });
        let root_node = root.file.ast.root();
        items.push_file(root, String::new());
        if let Err(e) = collect(&mut world, &mut items, 0, root_node, 0, load) {
            collect_err = Some(e);
            return;
        }
        local_bodies_end = items.bodies.len();
        local_defs_end = world.def_kind.len() as u32;
        for mut dep in workspace_deps {
            let dep_name = world.syms.intern(&dep.name);
            let dep_root = world.add_def(DefKind::Crate, dep_name, crate::world::NONE, crate::world::NONE);
            world.workspace_crates.insert(dep_name, dep_root);
            let dep_root_sf = ensure_dep_derives(dep.root);
            let dep_root_node = dep_root_sf.file.ast.root();
            let dep_file_idx = items.files.len() as u32;
            items.push_file(dep_root_sf, String::new());
            let mut dep_load = |parent: &str, name: &str, _: &str| -> Option<SourceFile> {
                let parent_path = std::path::Path::new(parent);
                let dir = parent_path.parent()?;
                let stem = parent_path.file_stem()?.to_str()?;
                let candidates = if matches!(stem, "lib" | "main" | "mod") {
                    [dir.join(format!("{name}.rs")), dir.join(name).join("mod.rs")]
                } else {
                    [dir.join(stem).join(format!("{name}.rs")), dir.join(stem).join(name).join("mod.rs")]
                };
                for candidate in candidates {
                    if let Some(sf) = dep.files.remove(&candidate) {
                        return Some(ensure_dep_derives(sf));
                    }
                }
                None
            };
            if let Err(e) = collect(&mut world, &mut items, dep_file_idx, dep_root_node, dep_root, &mut dep_load) {
                collect_err = Some(e);
                return;
            }
        }
        timings.collect_ns = t1.elapsed().as_nanos() as u64;
        if let Some(h) = h_impls
            && let Ok((pool, ranges)) = h.join()
        {
            impls_index = Some((pool.clone(), ranges.clone()));
            world.install_impls_by_self_index(pool, ranges);
        }
        let t2 = std::time::Instant::now();
        if let Err(e) = lower_signatures(&mut world, &mut items) {
            sig_err = Some(e);
            return;
        }
        timings.signatures_ns = t2.elapsed().as_nanos() as u64;
        signature_errors = items.signature_errors.iter().filter(|(d, _)| *d < local_defs_end).count();
        if strict && let Some((def, err)) = items.signature_errors.iter().find(|(d, _)| *d < local_defs_end) {
            panic_strict(
                &crate_name_for_diag,
                "signatures",
                &world.path(*def),
                &format_error_span(&items, *def, err),
                err,
            );
        }
        if fail_fast && signature_errors > 0 {
            return;
        }
        let t3 = std::time::Instant::now();
        let local_bodies: Vec<u32> = items.bodies[..local_bodies_end].to_vec();
        bodies = local_bodies.len();
        checked_map.resize_with(world.def_kind.len(), || None);
        for def in local_bodies {
            let taken = std::mem::take(&mut check_scratch);
            let mut cx = Cx::new_with_scratch(&mut world, &items, def, taken);
            let res = cx.check_fn();
            let (t, s) = cx.into_parts();
            check_scratch = s;
            match res {
                Ok(()) => {
                    let idx = def as usize;
                    if idx >= checked_map.len() {
                        checked_map.resize_with(idx + 1, || None);
                    }
                    if checked_map[idx].is_none() {
                        checked_count += 1;
                    }
                    checked_map[idx] = Some(t);
                }
                Err(error) => {
                    if strict {
                        panic_strict(
                            &crate_name_for_diag,
                            "check",
                            &world.path(def),
                            &format_error_span(&items, def, &error),
                            &error,
                        );
                    }
                    refused.push((world.path(def), error));
                    if fail_fast {
                        break;
                    }
                }
            }
        }
        timings.check_ns = t3.elapsed().as_nanos() as u64;
    });
    if let Some(e) = collect_err {
        return Err(e);
    }
    if let Some(e) = sig_err {
        return Err(e);
    }
    if fail_fast && (signature_errors > 0 || !refused.is_empty()) {
        return Ok((
            ColdProgram {
                world,
                items,
                module: Module::new(),
                precompiled: BTreeMap::new(),
                bodies,
                checked: checked_count,
                lowered: 0,
                monomorphized: 0,
                unresolved_extern_calls: 0,
                unresolved_extern_counts: BTreeMap::new(),
                signature_errors,
                refused,
            },
            timings,
        ));
    }
    let opaque_owners: Vec<u32> = world.opaque_owner.values().copied().collect();
    for owner in opaque_owners {
        let idx = owner as usize;
        if checked_map.get(idx).and_then(|o| o.as_ref()).is_none() && items.def_file.contains_key(&owner) {
            let mut cx = Cx::new_with_scratch(&mut world, &items, owner, check_scratch);
            let res = if owner < local_defs_end {
                cx.check_fn()
            } else {
                cx.check_fn_nonstrict()
            };
            let (t, s) = cx.into_parts();
            check_scratch = s;
            if res.is_ok() {
                if idx >= checked_map.len() {
                    checked_map.resize_with(idx + 1, || None);
                }
                if checked_map[idx].is_none() {
                    checked_count += 1;
                }
                checked_map[idx] = Some(t);
            }
        }
    }
    if let Some(e) = sig_err {
        return Err(e);
    }
    let checked = checked_count;

    let t4 = std::time::Instant::now();
    let mut module = Module::new();
    let file_names: Vec<String> = items.files.iter().map(|f| f.path.clone()).collect();
    let mut ctx = Ctx::new(file_names);
    ctx.crate_name = config.crate_name.clone();
    ctx.allow_cold_mono = true;
    ctx.allow_extern_import = !fail_fast;

    for def in 0..world.def_kind.len() as u32 {
        if world.ext.def_src.contains_key(&def)
            || !matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn)
            || world.def_ty[def as usize].is_none()
            || world.def_params[def as usize] != 0
        {
            continue;
        }
        let sig_ty = world.def_ty[def as usize];
        let Ok((sig, args, ret)) = fn_abi(&mut world, sig_ty) else {
            continue;
        };
        let path = world.path(def);
        let symbol = if let Some(ext_sym) = world.extern_symbols.get(&def) {
            ext_sym.clone()
        } else if path == "crate::main" {
            "main".to_string()
        } else {
            cold_fn_symbol(&config.crate_name, &world, def, &[])
        };
        let linkage = if checked_map.get(def as usize).and_then(|o| o.as_ref()).is_some() {
            Linkage::Export
        } else {
            Linkage::Import
        };
        let func = ctx.get_or_declare_func(&mut module, &symbol, sig.clone(), linkage, Visibility::Default);
        ctx.fns.insert(
            def,
            std::rc::Rc::new(FnAbi {
                can_unwind: !world.foreign_defs.contains(&def),
                func,
                args,
                ret,
                sig,
                arg_casts: Vec::new(),
                ret_cast: Vec::new(),
            }),
        );
    }

    timings.declare_ns = t4.elapsed().as_nanos() as u64;
    let t5 = std::time::Instant::now();
    let mut lowered = 0usize;
    let mut monomorphized = 0usize;
    let mut lower_scratch = LowerScratch::default();
    let mut to_verify: Vec<(FuncId, u32, u8)> = Vec::with_capacity(checked_count);
    let max_workers = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1).min(4);

    let mut pre_lowered: FastSet<u32> = FastSet::default();
    eval_missing_consts_and_statics(
        &mut world,
        &items,
        &checked_map,
        &mut module,
        &mut ctx,
        &mut lower_scratch,
        &mut pre_lowered,
        &mut to_verify,
        &mut lowered,
        local_defs_end,
    );

    let mut concrete_jobs: Vec<u32> = Vec::with_capacity(checked_count);
    for (idx, slot) in checked_map.iter().enumerate() {
        if slot.is_none() || world.def_params[idx] != 0 {
            continue;
        }
        let def = idx as u32;
        if pre_lowered.contains(&def) {
            continue;
        }
        if !ctx.fns.contains_key(&def) {
            let err = Error::Unsupported("fn without an ABI", u32::MAX);
            if strict {
                panic_strict(
                    &crate_name_for_diag,
                    "declare",
                    &world.path(def),
                    &format_error_span(&items, def, &err),
                    &err,
                );
            }
            refused.push((world.path(def), err));
            continue;
        }
        concrete_jobs.push(def);
    }

    if fail_fast && !refused.is_empty() {
        return Ok((
            ColdProgram {
                world,
                items,
                module,
                precompiled: ctx.precompiled,
                bodies,
                checked,
                lowered: 0,
                monomorphized: 0,
                unresolved_extern_calls: ctx.unresolved_extern_calls,
                unresolved_extern_counts: ctx.unresolved_extern_counts,
                signature_errors,
                refused,
            },
            timings,
        ));
    }

    if fail_fast && concrete_jobs.len() >= 150 {
        let probe_count = concrete_jobs.len().min(4);
        let probe_jobs: Vec<u32> = concrete_jobs.drain(..probe_count).collect();
        for def in probe_jobs {
            let Some(t) = checked_map[def as usize].as_ref() else {
                continue;
            };
            let Some(abi) = ctx.fns.get(&def).cloned() else {
                continue;
            };
            let file = items.def_file[&def];
            let src = items.files[file as usize].src();
            let l = Lower::instance_with_scratch(
                &mut world,
                src,
                t,
                &mut module,
                &mut ctx,
                abi.clone(),
                Vec::new(),
                &mut lower_scratch,
            );
            match l.lower_fn_with_scratch(&mut lower_scratch) {
                Ok(body) => {
                    module.funcs[abi.func.index()].body = Some(body);
                    to_verify.push((abi.func, def, 0));
                }
                Err(error) => {
                    module.funcs[abi.func.index()].linkage = Linkage::Import;
                    refused.push((world.path(def), error));
                    return Ok((
                        ColdProgram {
                            world,
                            items,
                            module,
                            precompiled: ctx.precompiled,
                            bodies,
                            checked,
                            lowered: 0,
                            monomorphized: 0,
                            unresolved_extern_calls: ctx.unresolved_extern_calls,
                            unresolved_extern_counts: ctx.unresolved_extern_counts,
                            signature_errors,
                            refused,
                        },
                        timings,
                    ));
                }
            }
            if ctx.unresolved_extern_calls > 0 {
                return Ok((
                    ColdProgram {
                        world,
                        items,
                        module,
                        precompiled: ctx.precompiled,
                        bodies,
                        checked,
                        lowered: 0,
                        monomorphized: 0,
                        unresolved_extern_calls: ctx.unresolved_extern_calls,
                        unresolved_extern_counts: ctx.unresolved_extern_counts,
                        signature_errors,
                        refused,
                    },
                    timings,
                ));
            }
        }
    }

    let mut merge_state = ModuleMergeState::from_module(&module);
    let mut merged_closures: FastMap<String, FuncId> = FastMap::default();
    let file_paths: Vec<String> = items.files.iter().map(|file| file.path.clone()).collect();

    if max_workers >= 2 && concrete_jobs.len() >= 150 {
        let workers = max_workers.min(concrete_jobs.len() / 64).max(2);
        let decl_template = build_decl_template(&ctx, &module);
        let snapshot = WorldSnapshot::from_world(&world, dep_records.clone(), impls_index.clone());
        let items_ref = &items;
        let checked_base_ref = &checked_map;
        let decl_ref = &decl_template;
        let snap_ref = &snapshot;
        let paths_ref = &file_paths;
        let crate_name_ref = &config.crate_name;

        let mut worker_maps: Vec<WorkerIdMap> = (0..workers).map(|_| WorkerIdMap::default()).collect();
        let mut pending_closures: Vec<ClosureSeed> = Vec::new();
        let mut lazy_checked: FastMap<u32, std::sync::Arc<Typeck>> = FastMap::default();
        let mut per_def_instances: FastMap<u32, usize> = FastMap::default();

        std::thread::scope(|scope| {
            let mut cmd_txs = Vec::with_capacity(workers);
            let mut res_rxs = Vec::with_capacity(workers);
            for _ in 0..workers {
                let (cmd_tx, cmd_rx) = std::sync::mpsc::channel::<WorkerCmd>();
                let (res_tx, res_rx) = std::sync::mpsc::channel::<WorkerWaveDelta>();
                cmd_txs.push(cmd_tx);
                res_rxs.push(res_rx);
                scope.spawn(move || {
                    let mut w_world = snap_ref.materialize();
                    let mut w_module = Module::new();
                    let mut w_ctx = seed_worker_ctx(&mut w_module, decl_ref, paths_ref, crate_name_ref);
                    w_ctx.allow_extern_import = !fail_fast;
                    let mut w_scratch = LowerScratch::default();
                    let mut prev_sigs = 0usize;
                    let mut prev_funcs = 0usize;
                    let mut prev_datas = 0usize;
                    let mut prev_mono = 0usize;
                    let mut seen_closures: FastMap<String, ()> = FastMap::default();
                    let mut prev_unresolved = 0usize;
                    while let Ok(cmd) = cmd_rx.recv() {
                        match cmd {
                            WorkerCmd::Lower(defs) => {
                                let mut results = Vec::with_capacity(defs.len());
                                for def in defs {
                                    let Some(t) = checked_base_ref[def as usize].as_ref() else {
                                        continue;
                                    };
                                    let Some(abi) = w_ctx.fns.get(&def).cloned() else {
                                        continue;
                                    };
                                    let file = items_ref.def_file[&def];
                                    let src = items_ref.files[file as usize].src();
                                    let l = Lower::instance_with_scratch(
                                        &mut w_world,
                                        src,
                                        t,
                                        &mut w_module,
                                        &mut w_ctx,
                                        abi.clone(),
                                        Vec::new(),
                                        &mut w_scratch,
                                    );
                                    let outcome = l.lower_fn_with_scratch(&mut w_scratch);
                                    let symbol = w_module.funcs[abi.func.index()].name.clone();
                                    results.push(WorkerJobResult {
                                        def,
                                        symbol,
                                        func: abi.func,
                                        outcome,
                                    });
                                }
                                let wave_delta = collect_worker_wave_delta(
                                    &w_world,
                                    &mut w_module,
                                    &mut w_ctx,
                                    results,
                                    &mut prev_sigs,
                                    &mut prev_funcs,
                                    &mut prev_datas,
                                    &mut prev_mono,
                                    &mut seen_closures,
                                    &mut prev_unresolved,
                                    snap_ref.base_tys,
                                    snap_ref.base_defs,
                                    snap_ref.base_dyns,
                                );
                                let _ = res_tx.send(wave_delta);
                            }
                            WorkerCmd::Mono {
                                specs,
                                main_delta,
                                new_closures,
                            } => {
                                let mut tr_memo: FastMap<Ty, Ty> = FastMap::default();
                                for cl in new_closures.iter() {
                                    let key_ty = w_world.translate_ty_from_delta(&main_delta, cl.key_ty, &mut tr_memo);
                                    if w_ctx.closure_fns.contains_key(&(cl.closure_id, key_ty)) {
                                        continue;
                                    }
                                    let func = w_ctx.get_or_declare_func(
                                        &mut w_module,
                                        &cl.symbol,
                                        cl.sig.clone(),
                                        Linkage::Import,
                                        Visibility::Default,
                                    );
                                    seen_closures.insert(cl.symbol.clone(), ());
                                    w_ctx.closure_fns.insert(
                                        (cl.closure_id, key_ty),
                                        std::rc::Rc::new(FnAbi {
                                            can_unwind: cl.can_unwind,
                                            func,
                                            args: cl.args.clone(),
                                            ret: cl.ret,
                                            sig: cl.sig.clone(),
                                            arg_casts: cl.arg_casts.clone(),
                                            ret_cast: cl.ret_cast.clone(),
                                        }),
                                    );
                                }
                                let mut results = Vec::with_capacity(specs.len());
                                for spec in specs {
                                    let t_ref: &Typeck = if let Some(ref ov) = spec.override_tc {
                                        ov.as_ref()
                                    } else if let Some(t) = checked_base_ref.get(spec.def as usize).and_then(|o| o.as_ref()) {
                                        t
                                    } else {
                                        continue;
                                    };
                                    let mut subst = Vec::with_capacity(spec.subst.len());
                                    for &ty in &spec.subst {
                                        subst.push(w_world.translate_ty_from_delta(&main_delta, ty, &mut tr_memo));
                                    }
                                    let func = w_ctx.get_or_declare_func(
                                        &mut w_module,
                                        &spec.symbol,
                                        spec.sig.clone(),
                                        Linkage::Export,
                                        Visibility::Default,
                                    );
                                    let abi = std::rc::Rc::new(FnAbi {
                                        can_unwind: spec.can_unwind,
                                        func,
                                        args: spec.args.clone(),
                                        ret: spec.ret,
                                        sig: spec.sig.clone(),
                                        arg_casts: spec.arg_casts.clone(),
                                        ret_cast: spec.ret_cast.clone(),
                                    });
                                    let args_ty = w_world.tys.tuple(&subst);
                                    w_ctx.mono_fns.insert((spec.def, args_ty), abi.clone());
                                    let file = items_ref.def_file[&spec.def];
                                    let src = items_ref.files[file as usize].src();
                                    let l = Lower::instance_with_scratch(
                                        &mut w_world,
                                        src,
                                        t_ref,
                                        &mut w_module,
                                        &mut w_ctx,
                                        abi.clone(),
                                        subst,
                                        &mut w_scratch,
                                    );
                                    let outcome = l.lower_fn_with_scratch(&mut w_scratch);
                                    results.push(WorkerJobResult {
                                        def: spec.def,
                                        symbol: spec.symbol,
                                        func,
                                        outcome,
                                    });
                                }
                                let wave_delta = collect_worker_wave_delta(
                                    &w_world,
                                    &mut w_module,
                                    &mut w_ctx,
                                    results,
                                    &mut prev_sigs,
                                    &mut prev_funcs,
                                    &mut prev_datas,
                                    &mut prev_mono,
                                    &mut seen_closures,
                                    &mut prev_unresolved,
                                    snap_ref.base_tys,
                                    snap_ref.base_defs,
                                    snap_ref.base_dyns,
                                );
                                let _ = res_tx.send(wave_delta);
                            }
                            WorkerCmd::Stop => break,
                        }
                    }
                });
            }

            let mut buckets: Vec<Vec<u32>> = (0..workers).map(|_| Vec::new()).collect();
            for (i, &def) in concrete_jobs.iter().enumerate() {
                buckets[i % workers].push(def);
            }
            for (w, defs) in buckets.into_iter().enumerate() {
                let _ = cmd_txs[w].send(WorkerCmd::Lower(defs));
            }
            let mut wave0_deltas = Vec::with_capacity(workers);
            for rx in &res_rxs {
                wave0_deltas.push(rx.recv().expect("lowering worker failed"));
            }
            merge_wave_deltas(
                wave0_deltas,
                &mut worker_maps,
                &mut world,
                &items,
                &mut module,
                &mut ctx,
                &mut merge_state,
                &mut merged_closures,
                &mut pending_closures,
                &mut to_verify,
                &mut refused,
                0,
                strict,
                &crate_name_for_diag,
                "lower",
            );
            timings.lower_ns = t5.elapsed().as_nanos() as u64;

            let t6 = std::time::Instant::now();
            let mut cursor = 0usize;
            while cursor < ctx.mono_queue.len() {
                let wave_end = ctx.mono_queue.len();
                let mut wave: Vec<MonoWaveSpec> = Vec::with_capacity(wave_end - cursor);
                let mut main_only: Vec<(u32, Vec<Ty>, std::rc::Rc<FnAbi>, String)> = Vec::new();
                while cursor < wave_end {
                    let (def, subst, abi) = ctx.mono_queue[cursor].clone();
                    cursor += 1;
                    let count = per_def_instances.entry(def).or_insert(0);
                    if *count >= 64 {
                        continue;
                    }
                    *count += 1;
                    let idx = def as usize;
                    let symbol = module.funcs[abi.func.index()].name.clone();
                    if checked_base_ref.get(idx).and_then(|o| o.as_ref()).is_some() && def < local_defs_end {
                        wave.push(MonoWaveSpec {
                            def,
                            subst,
                            symbol,
                            sig: abi.sig.clone(),
                            args: abi.args.clone(),
                            ret: abi.ret,
                            can_unwind: abi.can_unwind,
                            arg_casts: abi.arg_casts.clone(),
                            ret_cast: abi.ret_cast.clone(),
                            override_tc: None,
                        });
                    } else if def >= local_defs_end && items.def_file.contains_key(&def) {
                        if let std::collections::hash_map::Entry::Vacant(entry) = lazy_checked.entry(def) {
                            let mut cx = Cx::new_with_scratch(&mut world, &items, def, check_scratch);
                            let res = cx.check_fn_nonstrict();
                            let (t, s) = cx.into_parts();
                            check_scratch = s;
                            if res.is_ok() {
                                entry.insert(std::sync::Arc::new(t));
                            } else {
                                continue;
                            }
                        }
                        main_only.push((def, subst, abi, symbol));
                    }
                }
                main_only.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.3.cmp(&b.3)));
                let ran_main_only = !main_only.is_empty();
                for (def, subst, abi, _) in main_only {
                    let Some(t) = lazy_checked.get(&def) else {
                        continue;
                    };
                    let file = items.def_file[&def];
                    let src = items.files[file as usize].src();
                    let l = Lower::instance_with_scratch(
                        &mut world,
                        src,
                        t.as_ref(),
                        &mut module,
                        &mut ctx,
                        abi.clone(),
                        subst,
                        &mut lower_scratch,
                    );
                    match l.lower_fn_with_scratch(&mut lower_scratch) {
                        Ok(body) => {
                            module.funcs[abi.func.index()].linkage = Linkage::Export;
                            module.funcs[abi.func.index()].body = Some(body);
                            to_verify.push((abi.func, def, 1));
                        }
                        Err(error) => {
                            module.funcs[abi.func.index()].linkage = Linkage::Import;
                            if strict {
                                panic_strict(
                                    &crate_name_for_diag,
                                    "mono",
                                    &world.path(def),
                                    &format_error_span(&items, def, &error),
                                    &error,
                                );
                            }
                            refused.push((world.path(def), error));
                        }
                    }
                }
                if ran_main_only {
                    merge_state = ModuleMergeState::from_module(&module);
                }
                if wave.is_empty() {
                    continue;
                }
                wave.sort_by(|a, b| a.def.cmp(&b.def).then_with(|| a.symbol.cmp(&b.symbol)));
                let main_delta = std::sync::Arc::new(world.extract_delta(snap_ref.base_tys, snap_ref.base_defs, snap_ref.base_dyns));
                let new_closures = std::sync::Arc::new(std::mem::take(&mut pending_closures));
                let mut w_buckets: Vec<Vec<MonoWaveSpec>> = (0..workers).map(|_| Vec::new()).collect();
                for (i, spec) in wave.into_iter().enumerate() {
                    w_buckets[i % workers].push(spec);
                }
                for (w, specs) in w_buckets.into_iter().enumerate() {
                    let _ = cmd_txs[w].send(WorkerCmd::Mono {
                        specs,
                        main_delta: std::sync::Arc::clone(&main_delta),
                        new_closures: std::sync::Arc::clone(&new_closures),
                    });
                }
                let mut wave_deltas = Vec::with_capacity(workers);
                for rx in &res_rxs {
                    wave_deltas.push(rx.recv().expect("mono worker failed"));
                }
                merge_wave_deltas(
                    wave_deltas,
                    &mut worker_maps,
                    &mut world,
                    &items,
                    &mut module,
                    &mut ctx,
                    &mut merge_state,
                    &mut merged_closures,
                    &mut pending_closures,
                    &mut to_verify,
                    &mut refused,
                    1,
                    strict,
                    &crate_name_for_diag,
                    "mono",
                );
            }
            for tx in cmd_txs {
                let _ = tx.send(WorkerCmd::Stop);
            }
            timings.mono_ns = t6.elapsed().as_nanos() as u64;
        });
    } else {
        for def in concrete_jobs {
            let Some(t) = checked_map[def as usize].as_ref() else {
                continue;
            };
            let Some(abi) = ctx.fns.get(&def).cloned() else {
                continue;
            };
            let file = items.def_file[&def];
            let src = items.files[file as usize].src();
            let l = Lower::instance_with_scratch(
                &mut world,
                src,
                t,
                &mut module,
                &mut ctx,
                abi.clone(),
                Vec::new(),
                &mut lower_scratch,
            );
            match l.lower_fn_with_scratch(&mut lower_scratch) {
                Ok(body) => {
                    module.funcs[abi.func.index()].body = Some(body);
                    to_verify.push((abi.func, def, 0));
                }
                Err(error) => {
                    module.funcs[abi.func.index()].linkage = Linkage::Import;
                    if strict {
                        panic_strict(
                            &crate_name_for_diag,
                            "lower",
                            &world.path(def),
                            &format_error_span(&items, def, &error),
                            &error,
                        );
                    }
                    refused.push((world.path(def), error));
                    if fail_fast {
                        break;
                    }
                }
            }
            if fail_fast && ctx.unresolved_extern_calls > 0 {
                break;
            }
        }
        timings.lower_ns = t5.elapsed().as_nanos() as u64;

        let t6 = std::time::Instant::now();
        let mut per_def_instances: FastMap<u32, usize> = FastMap::default();
        let mut cursor = 0usize;
        while cursor < ctx.mono_queue.len() && (!fail_fast || (refused.is_empty() && ctx.unresolved_extern_calls == 0)) {
            let (def, subst, abi) = ctx.mono_queue[cursor].clone();
            cursor += 1;
            let count = per_def_instances.entry(def).or_insert(0);
            if *count >= 64 {
                continue;
            }
            *count += 1;
            let idx = def as usize;
            if checked_map.get(idx).and_then(|o| o.as_ref()).is_none() && def >= local_defs_end && items.def_file.contains_key(&def) {
                let mut cx = Cx::new_with_scratch(&mut world, &items, def, check_scratch);
                let res = cx.check_fn_nonstrict();
                let (t, s) = cx.into_parts();
                check_scratch = s;
                if res.is_ok() {
                    if idx >= checked_map.len() {
                        checked_map.resize_with(idx + 1, || None);
                    }
                    checked_map[idx] = Some(t);
                }
            }
            let Some(t) = checked_map.get(idx).and_then(|o| o.as_ref()) else {
                continue;
            };
            let file = items.def_file[&def];
            let src = items.files[file as usize].src();
            let l = Lower::instance_with_scratch(&mut world, src, t, &mut module, &mut ctx, abi.clone(), subst, &mut lower_scratch);
            match l.lower_fn_with_scratch(&mut lower_scratch) {
                Ok(body) => {
                    module.funcs[abi.func.index()].linkage = Linkage::Export;
                    module.funcs[abi.func.index()].body = Some(body);
                    to_verify.push((abi.func, def, 1));
                }
                Err(error) => {
                    module.funcs[abi.func.index()].linkage = Linkage::Import;
                    if strict {
                        panic_strict(
                            &crate_name_for_diag,
                            "mono",
                            &world.path(def),
                            &format_error_span(&items, def, &error),
                            &error,
                        );
                    }
                    refused.push((world.path(def), error));
                }
            }
        }
        timings.mono_ns = t6.elapsed().as_nanos() as u64;
    }

    if fail_fast && (!refused.is_empty() || ctx.unresolved_extern_calls > 0) {
        return Ok((
            ColdProgram {
                world,
                items,
                module,
                precompiled: ctx.precompiled,
                bodies,
                checked,
                lowered,
                monomorphized,
                unresolved_extern_calls: ctx.unresolved_extern_calls,
                unresolved_extern_counts: ctx.unresolved_extern_counts,
                signature_errors,
                refused,
            },
            timings,
        ));
    }

    let tv_end = std::time::Instant::now();
    let mut closure_ab: Vec<(u32, std::rc::Rc<FnAbi>)> = ctx
        .closure_fns
        .iter()
        .map(|((id, _), abi)| (*id, std::rc::Rc::clone(abi)))
        .collect();
    closure_ab.sort_by_key(|(id, abi)| (*id, abi.func.index()));
    for (cid, abi) in closure_ab {
        let sym = &module.funcs[abi.func.index()].name;
        if module.funcs[abi.func.index()].body.is_some() && !merged_closures.contains_key(sym) {
            to_verify.push((abi.func, cid, 2));
        }
    }
    let verify_errors: Vec<(usize, String)> = if to_verify.len() < 64 {
        let mut scratch = nanorust_ir::VerifyScratch::default();
        let mut errs = Vec::new();
        for (idx, &(func, _, _)) in to_verify.iter().enumerate() {
            if let Err(error) = nanorust_ir::verify_function_scratch(&module, func, &mut scratch) {
                errs.push((idx, format!("ir verify: {error:?}")));
            }
        }
        errs
    } else {
        let workers = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(8)
            .min(to_verify.len());
        let chunk_size = to_verify.len().div_ceil(workers);
        let module_ref = &module;
        let to_verify_ref = &to_verify;
        let mut all_errs = Vec::new();
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            for w in 0..workers {
                let start = w * chunk_size;
                let end = (start + chunk_size).min(to_verify_ref.len());
                if start >= end {
                    continue;
                }
                handles.push(scope.spawn(move || {
                    let mut scratch = nanorust_ir::VerifyScratch::default();
                    let mut local_errs = Vec::new();
                    for (offset, item) in to_verify_ref[start..end].iter().enumerate() {
                        let idx = start + offset;
                        if let Err(error) = nanorust_ir::verify_function_scratch(module_ref, item.0, &mut scratch) {
                            local_errs.push((idx, format!("ir verify: {error:?}")));
                        }
                    }
                    local_errs
                }));
            }
            for h in handles {
                if let Ok(part) = h.join() {
                    all_errs.extend(part);
                }
            }
        });
        all_errs
    };
    let mut failed_verify = vec![false; to_verify.len()];
    for (idx, msg) in verify_errors {
        failed_verify[idx] = true;
        let (func, id, kind) = to_verify[idx];
        module.funcs[func.index()].body = None;
        module.funcs[func.index()].linkage = Linkage::Import;
        let label = if kind == 2 {
            let parent = world.closures[id as usize].parent_def;
            format!("{}::__closure_{id}", world.path(parent))
        } else {
            world.path(id)
        };
        let err = Error::Missing(msg);
        if strict {
            let span_def = if kind == 2 { world.closures[id as usize].parent_def } else { id };
            panic_strict(
                &crate_name_for_diag,
                "verify",
                &label,
                &format_error_span(&items, span_def, &err),
                &err,
            );
        }
        refused.push((label, err));
    }
    for (idx, &(_, _, kind)) in to_verify.iter().enumerate() {
        if !failed_verify[idx] {
            if kind == 0 {
                lowered += 1;
            } else if kind == 1 {
                monomorphized += 1;
            }
        }
    }
    for f in &mut module.funcs {
        if f.body.is_none() && f.linkage != Linkage::Import {
            f.linkage = Linkage::Import;
        }
    }
    timings.verify_ns = tv_end.elapsed().as_nanos() as u64;

    Ok((
        ColdProgram {
            world,
            items,
            module,
            precompiled: ctx.precompiled,
            bodies,
            checked,
            lowered,
            monomorphized,
            unresolved_extern_calls: ctx.unresolved_extern_calls,
            unresolved_extern_counts: ctx.unresolved_extern_counts,
            signature_errors,
            refused,
        },
        timings,
    ))
}

fn format_error_span(items: &Items, def: u32, error: &Error) -> String {
    let Some(&file_idx) = items.def_file.get(&def) else {
        return "<unknown>".to_string();
    };
    let sf = &items.files[file_idx as usize];
    let node = match error {
        Error::Unsupported(_, n) | Error::Type(_, n) if *n != u32::MAX => Some(*n as usize),
        _ => None,
    };
    if let Some(n) = node
        && n < sf.file.ast.lo.len()
    {
        let lo_tok = sf.file.ast.lo[n] as usize;
        if lo_tok < sf.file.tokens.start.len() {
            let byte_off = sf.file.tokens.start[lo_tok] as usize;
            let prefix = &sf.source[..byte_off.min(sf.source.len())];
            let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
            let col = prefix.rfind('\n').map_or(prefix.len(), |p| prefix.len() - p - 1) + 1;
            return format!("{}:{line}:{col}", sf.path);
        }
    }
    sf.path.clone()
}

fn panic_strict(crate_name: &str, phase: &str, item: &str, span: &str, error: &Error) -> ! {
    panic!("nanorust-front strict_no_fallback violation in crate {crate_name} during {phase} on {item} ({span}): {error:?}");
}

struct DeclTemplateEntry {
    def: u32,
    symbol: String,
    sig: Signature,
    args: Vec<Pass>,
    ret: Pass,
    can_unwind: bool,
    arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    ret_cast: Vec<(u64, nanorust_ir::Type)>,
}

struct ClosureSeed {
    closure_id: u32,
    key_ty: Ty,
    symbol: String,
    sig: Signature,
    args: Vec<Pass>,
    ret: Pass,
    can_unwind: bool,
    arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    ret_cast: Vec<(u64, nanorust_ir::Type)>,
}

struct MonoWaveSpec {
    def: u32,
    subst: Vec<Ty>,
    symbol: String,
    sig: Signature,
    args: Vec<Pass>,
    ret: Pass,
    can_unwind: bool,
    arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    ret_cast: Vec<(u64, nanorust_ir::Type)>,
    override_tc: Option<std::sync::Arc<Typeck>>,
}

enum WorkerCmd {
    Lower(Vec<u32>),
    Mono {
        specs: Vec<MonoWaveSpec>,
        main_delta: std::sync::Arc<WorkerWorldDelta>,
        new_closures: std::sync::Arc<Vec<ClosureSeed>>,
    },
    Stop,
}

struct WorkerJobResult {
    def: u32,
    symbol: String,
    func: FuncId,
    outcome: Result<Body, Error>,
}

struct WorkerClosureEmission {
    closure_id: u32,
    key_ty: Ty,
    symbol: String,
    func: FuncId,
    sig: Signature,
    args: Vec<Pass>,
    ret: Pass,
    can_unwind: bool,
    arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    ret_cast: Vec<(u64, nanorust_ir::Type)>,
    body: Body,
}

struct WorkerMonoReq {
    def: u32,
    subst: Vec<Ty>,
    symbol: String,
    sig: Signature,
    args: Vec<Pass>,
    ret: Pass,
    can_unwind: bool,
    arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    ret_cast: Vec<(u64, nanorust_ir::Type)>,
}

struct WorkerWaveDelta {
    new_sigs: Vec<Signature>,
    new_funcs: Vec<(String, Signature, Visibility)>,
    new_datas: Vec<nanorust_ir::Data>,
    precompiled: BTreeMap<String, nanorust_backend::Precompiled>,
    results: Vec<WorkerJobResult>,
    closures: Vec<WorkerClosureEmission>,
    mono_reqs: Vec<WorkerMonoReq>,
    delta: Option<WorkerWorldDelta>,
    unresolved_extern_calls: usize,
    unresolved_extern_counts: BTreeMap<String, usize>,
}

#[derive(Default)]
struct WorkerIdMap {
    func_map: Vec<FuncId>,
    data_map: Vec<DataId>,
    sig_map: Vec<SigId>,
}

struct ModuleMergeState {
    func_by_name: FastMap<String, FuncId>,
    data_by_name: FastMap<String, DataId>,
    const_data: FastMap<(u32, Vec<u8>), DataId>,
}

impl ModuleMergeState {
    fn from_module(module: &Module) -> ModuleMergeState {
        let mut func_by_name = FastMap::default();
        for (i, f) in module.funcs.iter().enumerate() {
            func_by_name.insert(f.name.clone(), FuncId::new(i));
        }
        let mut data_by_name = FastMap::default();
        let mut const_data = FastMap::default();
        for (i, d) in module.datas.iter().enumerate() {
            let id = DataId::new(i);
            data_by_name.insert(d.name.clone(), id);
            if !d.mutable
                && !d.tls
                && d.section.is_none()
                && let Some(DataInit::Bytes { bytes, relocs }) = &d.init
                && relocs.is_empty()
            {
                const_data.insert((d.align, bytes.clone()), id);
            }
        }
        ModuleMergeState {
            func_by_name,
            data_by_name,
            const_data,
        }
    }
}

fn build_decl_template(ctx: &Ctx, module: &Module) -> Vec<DeclTemplateEntry> {
    let mut entries: Vec<DeclTemplateEntry> = ctx
        .fns
        .iter()
        .map(|(&def, abi)| DeclTemplateEntry {
            def,
            symbol: module.funcs[abi.func.index()].name.clone(),
            sig: abi.sig.clone(),
            args: abi.args.clone(),
            ret: abi.ret,
            can_unwind: abi.can_unwind,
            arg_casts: abi.arg_casts.clone(),
            ret_cast: abi.ret_cast.clone(),
        })
        .collect();
    entries.sort_by_key(|e| e.def);
    entries
}

fn seed_worker_ctx(module: &mut Module, decls: &[DeclTemplateEntry], paths: &[String], crate_name: &str) -> Ctx {
    let mut ctx = Ctx::new(paths.to_vec());
    ctx.allow_cold_mono = true;
    ctx.allow_extern_import = true;
    ctx.crate_name = crate_name.to_string();
    for entry in decls {
        let func = ctx.get_or_declare_func(module, &entry.symbol, entry.sig.clone(), Linkage::Import, Visibility::Default);
        ctx.fns.insert(
            entry.def,
            std::rc::Rc::new(FnAbi {
                can_unwind: entry.can_unwind,
                func,
                args: entry.args.clone(),
                ret: entry.ret,
                sig: entry.sig.clone(),
                arg_casts: entry.arg_casts.clone(),
                ret_cast: entry.ret_cast.clone(),
            }),
        );
    }
    ctx
}

#[allow(clippy::too_many_arguments)]
fn collect_worker_wave_delta(
    world: &World,
    module: &mut Module,
    ctx: &mut Ctx,
    results: Vec<WorkerJobResult>,
    prev_sigs: &mut usize,
    prev_funcs: &mut usize,
    prev_datas: &mut usize,
    prev_mono: &mut usize,
    seen_closures: &mut FastMap<String, ()>,
    prev_unresolved: &mut usize,
    base_tys: u32,
    base_defs: u32,
    base_dyns: u32,
) -> WorkerWaveDelta {
    let new_sigs = module.sigs[*prev_sigs..].to_vec();
    *prev_sigs = module.sigs.len();
    let new_funcs: Vec<(String, Signature, Visibility)> = module.funcs[*prev_funcs..]
        .iter()
        .map(|f| (f.name.clone(), f.sig.clone(), f.visibility))
        .collect();
    *prev_funcs = module.funcs.len();
    let new_datas = module.datas[*prev_datas..].to_vec();
    *prev_datas = module.datas.len();

    let mut closures: Vec<WorkerClosureEmission> = Vec::new();
    let mut cl_entries: Vec<(u32, Ty, std::rc::Rc<FnAbi>)> = ctx
        .closure_fns
        .iter()
        .map(|(&(id, key_ty), abi)| (id, key_ty, std::rc::Rc::clone(abi)))
        .collect();
    cl_entries.sort_by_key(|(id, _, abi)| (*id, abi.func.index()));
    for (cid, key_ty, abi) in cl_entries {
        let sym = module.funcs[abi.func.index()].name.clone();
        if seen_closures.contains_key(&sym) {
            continue;
        }
        if let Some(body) = module.funcs[abi.func.index()].body.take() {
            seen_closures.insert(sym.clone(), ());
            closures.push(WorkerClosureEmission {
                closure_id: cid,
                key_ty,
                symbol: sym,
                func: abi.func,
                sig: abi.sig.clone(),
                args: abi.args.clone(),
                ret: abi.ret,
                can_unwind: abi.can_unwind,
                arg_casts: abi.arg_casts.clone(),
                ret_cast: abi.ret_cast.clone(),
                body,
            });
        }
    }

    let mut mono_reqs: Vec<WorkerMonoReq> = Vec::with_capacity(ctx.mono_queue.len() - *prev_mono);
    for (def, subst, abi) in &ctx.mono_queue[*prev_mono..] {
        let symbol = module.funcs[abi.func.index()].name.clone();
        mono_reqs.push(WorkerMonoReq {
            def: *def,
            subst: subst.clone(),
            symbol,
            sig: abi.sig.clone(),
            args: abi.args.clone(),
            ret: abi.ret,
            can_unwind: abi.can_unwind,
            arg_casts: abi.arg_casts.clone(),
            ret_cast: abi.ret_cast.clone(),
        });
    }
    *prev_mono = ctx.mono_queue.len();
    let delta = if !closures.is_empty() || !mono_reqs.is_empty() {
        Some(world.extract_delta(base_tys, base_defs, base_dyns))
    } else {
        None
    };
    let unresolved_extern_calls = ctx.unresolved_extern_calls - *prev_unresolved;
    *prev_unresolved = ctx.unresolved_extern_calls;
    let unresolved_extern_counts = std::mem::take(&mut ctx.unresolved_extern_counts);
    WorkerWaveDelta {
        new_sigs,
        new_funcs,
        new_datas,
        precompiled: ctx.precompiled.clone(),
        results,
        closures,
        mono_reqs,
        delta,
        unresolved_extern_calls,
        unresolved_extern_counts,
    }
}

fn remap_body_ids(body: &mut Body, func_map: &[FuncId], data_map: &[DataId], sig_map: &[SigId]) {
    for inst in &mut body.insts {
        match inst {
            InstData::FuncAddr { func } => *func = func_map[func.index()],
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = data_map[data.index()],
            InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                Callee::Direct(func) => *func = func_map[func.index()],
                Callee::Indirect(sig) => *sig = sig_map[sig.index()],
            },
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn merge_wave_deltas(
    mut deltas: Vec<WorkerWaveDelta>,
    worker_maps: &mut [WorkerIdMap],
    world: &mut World,
    items: &Items,
    module: &mut Module,
    ctx: &mut Ctx,
    merge_state: &mut ModuleMergeState,
    merged_closures: &mut FastMap<String, FuncId>,
    pending_closures: &mut Vec<ClosureSeed>,
    to_verify: &mut Vec<(FuncId, u32, u8)>,
    refused: &mut Vec<(String, Error)>,
    verify_kind: u8,
    strict: bool,
    crate_name: &str,
    phase: &str,
) {
    for (wi, wd) in deltas.iter().enumerate() {
        ctx.unresolved_extern_calls += wd.unresolved_extern_calls;
        for (path, count) in &wd.unresolved_extern_counts {
            *ctx.unresolved_extern_counts.entry(path.clone()).or_default() += *count;
        }
        for (sym, pc) in &wd.precompiled {
            ctx.precompiled.entry(sym.clone()).or_insert_with(|| pc.clone());
        }
        let maps = &mut worker_maps[wi];
        for sig in &wd.new_sigs {
            maps.sig_map.push(module.add_sig(sig.clone()));
        }
        for (name, sig, vis) in &wd.new_funcs {
            let id = if let Some(&existing) = merge_state.func_by_name.get(name) {
                existing
            } else {
                let fid = ctx.get_or_declare_func(module, name, sig.clone(), Linkage::Import, *vis);
                merge_state.func_by_name.insert(name.clone(), fid);
                fid
            };
            maps.func_map.push(id);
        }
        let mut new_datas: Vec<DataId> = Vec::new();
        for data in &wd.new_datas {
            let is_named_static = data.name.starts_with("nanorust.front.static.") || data.linkage != Linkage::Local;
            if is_named_static && let Some(&existing) = merge_state.data_by_name.get(&data.name) {
                maps.data_map.push(existing);
                continue;
            }
            if !is_named_static
                && !data.mutable
                && !data.tls
                && data.section.is_none()
                && let Some(DataInit::Bytes { bytes, relocs }) = &data.init
                && relocs.is_empty()
                && let Some(&existing) = merge_state.const_data.get(&(data.align, bytes.clone()))
            {
                maps.data_map.push(existing);
                continue;
            }
            let mut d = data.clone();
            if !is_named_static {
                d.name = format!("__front_d_{}", module.datas.len());
            }
            let const_key = if !is_named_static
                && !d.mutable
                && !d.tls
                && d.section.is_none()
                && let Some(DataInit::Bytes { bytes, relocs }) = &d.init
                && relocs.is_empty()
            {
                Some((d.align, bytes.clone()))
            } else {
                None
            };
            let did = module.declare_data(d);
            if is_named_static {
                merge_state.data_by_name.insert(data.name.clone(), did);
            }
            if let Some(key) = const_key {
                merge_state.const_data.insert(key, did);
            }
            maps.data_map.push(did);
            new_datas.push(did);
        }
        for did in new_datas {
            match &mut module.datas[did.index()].init {
                Some(DataInit::Bytes { relocs, .. }) => {
                    for reloc in relocs {
                        reloc.target = match reloc.target {
                            SymbolRef::Func(fid) => SymbolRef::Func(maps.func_map[fid.index()]),
                            SymbolRef::Data(d) => SymbolRef::Data(maps.data_map[d.index()]),
                        };
                    }
                }
                Some(DataInit::Alias(d)) => {
                    *d = maps.data_map[d.index()];
                }
                _ => {}
            }
        }
    }

    let mut flat_jobs: Vec<(u32, String, usize, usize)> = Vec::new();
    for (wi, wd) in deltas.iter().enumerate() {
        for (ji, job) in wd.results.iter().enumerate() {
            flat_jobs.push((job.def, job.symbol.clone(), wi, ji));
        }
    }
    flat_jobs.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    for (def, _, wi, ji) in flat_jobs {
        let maps = &worker_maps[wi];
        let job = &mut deltas[wi].results[ji];
        let main_func = maps.func_map[job.func.index()];
        match std::mem::replace(&mut job.outcome, Err(Error::Missing(String::new()))) {
            Ok(mut body) => {
                remap_body_ids(&mut body, &maps.func_map, &maps.data_map, &maps.sig_map);
                module.funcs[main_func.index()].linkage = Linkage::Export;
                module.funcs[main_func.index()].body = Some(body);
                to_verify.push((main_func, def, verify_kind));
            }
            Err(error) => {
                module.funcs[main_func.index()].linkage = Linkage::Import;
                if strict {
                    panic_strict(crate_name, phase, &world.path(def), &format_error_span(items, def, &error), &error);
                }
                refused.push((world.path(def), error));
            }
        }
    }

    let mut flat_closures: Vec<(u32, String, usize, usize)> = Vec::new();
    for (wi, wd) in deltas.iter().enumerate() {
        for (ci, cl) in wd.closures.iter().enumerate() {
            flat_closures.push((cl.closure_id, cl.symbol.clone(), wi, ci));
        }
    }
    flat_closures.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mut memos: Vec<FastMap<Ty, Ty>> = (0..deltas.len()).map(|_| FastMap::default()).collect();
    for (cid, sym, wi, ci) in flat_closures {
        if merged_closures.contains_key(&sym) {
            continue;
        }
        let maps = &worker_maps[wi];
        let raw_key_ty = deltas[wi].closures[ci].key_ty;
        let key_ty = if let Some(ref wdelta) = deltas[wi].delta {
            world.translate_ty_from_delta(wdelta, raw_key_ty, &mut memos[wi])
        } else {
            raw_key_ty
        };
        let cl = &mut deltas[wi].closures[ci];
        let main_func = maps.func_map[cl.func.index()];
        let mut body = std::mem::take(&mut cl.body);
        remap_body_ids(&mut body, &maps.func_map, &maps.data_map, &maps.sig_map);
        module.funcs[main_func.index()].linkage = Linkage::Local;
        module.funcs[main_func.index()].body = Some(body);
        merged_closures.insert(sym.clone(), main_func);
        ctx.closure_fns.insert(
            (cid, key_ty),
            std::rc::Rc::new(FnAbi {
                can_unwind: cl.can_unwind,
                func: main_func,
                args: cl.args.clone(),
                ret: cl.ret,
                sig: cl.sig.clone(),
                arg_casts: cl.arg_casts.clone(),
                ret_cast: cl.ret_cast.clone(),
            }),
        );
        pending_closures.push(ClosureSeed {
            closure_id: cid,
            key_ty,
            symbol: sym,
            sig: cl.sig.clone(),
            args: cl.args.clone(),
            ret: cl.ret,
            can_unwind: cl.can_unwind,
            arg_casts: cl.arg_casts.clone(),
            ret_cast: cl.ret_cast.clone(),
        });
        to_verify.push((main_func, cid, 2));
    }

    let mut translated_monos: Vec<(u32, String, Vec<Ty>, WorkerMonoReq)> = Vec::new();
    for (wi, wd) in deltas.into_iter().enumerate() {
        let memo = &mut memos[wi];
        for req in wd.mono_reqs {
            let mut subst = Vec::with_capacity(req.subst.len());
            for &ty in &req.subst {
                if let Some(ref wdelta) = wd.delta {
                    subst.push(world.translate_ty_from_delta(wdelta, ty, memo));
                } else {
                    subst.push(ty);
                }
            }
            let def = if let Some(ref wdelta) = wd.delta
                && req.def >= wdelta.base_defs
                && let Some(&hash) = wdelta.new_def_hashes.get(&req.def)
            {
                world.def_for_hash(hash).unwrap_or(req.def)
            } else {
                req.def
            };
            let sym = req.symbol.clone();
            translated_monos.push((def, sym, subst, req));
        }
    }
    translated_monos.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    for (def, sym, subst, req) in translated_monos {
        let args_ty = world.tys.tuple(&subst);
        if ctx.mono_fns.contains_key(&(def, args_ty)) {
            continue;
        }
        let func = if let Some(&existing) = merge_state.func_by_name.get(&sym) {
            existing
        } else {
            let fid = ctx.get_or_declare_func(module, &sym, req.sig.clone(), Linkage::Import, Visibility::Default);
            merge_state.func_by_name.insert(sym, fid);
            fid
        };
        let abi = std::rc::Rc::new(FnAbi {
            can_unwind: req.can_unwind,
            func,
            args: req.args,
            ret: req.ret,
            sig: req.sig,
            arg_casts: req.arg_casts,
            ret_cast: req.ret_cast,
        });
        ctx.mono_fns.insert((def, args_ty), abi.clone());
        ctx.mono_queue.push((def, subst, abi));
    }
}

impl ColdProgram {
    pub fn emit_nrx(&mut self, crate_name: &str) -> Vec<u8> {
        emit_nrx_record(self, crate_name)
    }
}

pub fn emit_nrx_record(program: &mut ColdProgram, crate_name: &str) -> Vec<u8> {
    let mut out = Vec::new();
    emit_nrx_record_into(program, crate_name, &mut out);
    out
}

pub fn emit_nrx_record_into(program: &mut ColdProgram, crate_name: &str, out: &mut Vec<u8>) {
    let stable_crate_id = fnv1a_64(crate_name.as_bytes());
    let mut builder = ExportBuilder::new();
    let world = &mut program.world;
    let total_defs = world.def_kind.len();
    let mut def_map: Vec<u32> = vec![NONE; total_defs];
    let mut def_hashes: Vec<u128> = vec![0; total_defs];

    for def in 0..total_defs {
        let def_u32 = def as u32;
        let is_foreign = world.ext.def_src.contains_key(&def_u32);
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
        let name = if def == 0 { crate_name } else { world.name(def_u32) };
        let hash = world
            .def_hash
            .get(&def_u32)
            .copied()
            .unwrap_or_else(|| stable_def_hash(crate_name, &path, world.kind(def_u32) as u8, def_u32));
        def_hashes[def] = hash;
        let kind = map_export_def_kind(world.kind(def_u32));
        let krate = if is_foreign {
            path.split("::").next().unwrap_or(crate_name)
        } else {
            crate_name
        };
        let flags = if is_foreign { schema::DEF_FOREIGN } else { schema::DEF_PUBLIC };
        let row = builder.def(hash, &path, name, kind, krate, flags);
        def_map[def] = row;
    }

    for def in 0..total_defs {
        let row = def_map[def];
        if row == NONE {
            continue;
        }
        let parent = world.def_parent[def];
        let parent_row = if parent != NONE && (parent as usize) < total_defs {
            def_map[parent as usize]
        } else {
            NONE
        };
        builder.set(ExportSection::DefParent, row, parent_row as u128);
    }

    let mut ty_memo: FastMap<Ty, u32> = FastMap::default();
    let erased_region = builder.region(schema::Region::Erased, 0, 0);

    for def in 0..total_defs {
        let def_u32 = def as u32;
        let row = def_map[def];
        if row == NONE || world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let dty = world.def_ty[def];
        if !dty.is_none() {
            let ety = export_ty(world, &mut builder, &def_map, erased_region, dty, &mut ty_memo);
            builder.set(ExportSection::DefType, row, ety as u128);
        }
        let param_count = world.def_params[def];
        if param_count > 0 {
            let parent = world.def_parent[def];
            let gen_parent = if parent != NONE && (parent as usize) < total_defs {
                def_map[parent as usize]
            } else {
                NONE
            };
            let gen_row = builder.rows(ExportSection::GenParent);
            builder.push_u32(ExportSection::GenParent, gen_parent);
            builder.push_u8(ExportSection::GenFlags, 0);
            builder.open(ExportSection::GenParamStart);
            for pi in 0..param_count {
                let pname = builder.str(&format!("T{pi}"));
                builder.push_u32(ExportSection::ParamName, pname);
                builder.push_u8(ExportSection::ParamKind, schema::PARAM_TYPE);
                builder.push_u32(ExportSection::ParamIndex, pi);
                builder.push_u32(ExportSection::ParamDef, NONE);
                builder.push_u32(ExportSection::ParamDefault, NONE);
            }
            let empty_preds = builder.list(&[]);
            builder.push_u32(ExportSection::GenPreds, empty_preds);
            builder.set(ExportSection::DefGenerics, row, gen_row as u128);
        }
    }

    for def in 0..total_defs {
        let def_u32 = def as u32;
        let row = def_map[def];
        if row == NONE || world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let adt_kind = match world.kind(def_u32) {
            DefKind::Struct => schema::ADT_STRUCT,
            DefKind::Enum => schema::ADT_ENUM,
            DefKind::Union => schema::ADT_UNION,
            _ => continue,
        };
        let adt_row = builder.rows(ExportSection::AdtDef);
        builder.push_u32(ExportSection::AdtDef, row);
        builder.push_u8(ExportSection::AdtKind, adt_kind);
        builder.push_u32(ExportSection::AdtRepr, 0);
        builder.open(ExportSection::AdtVariantStart);
        let variants: Vec<u32> = if adt_kind == schema::ADT_ENUM {
            world.def_variants[def].clone()
        } else {
            vec![def_u32]
        };
        for vdef in variants {
            let vrow = if (vdef as usize) < total_defs {
                def_map[vdef as usize]
            } else {
                row
            };
            let vname = builder.str(world.name(vdef));
            let discr = world.def_discr[vdef as usize];
            let ctor = if world.def_ctor_fn[vdef as usize] {
                schema::CTOR_FN
            } else if world.def_fields[vdef as usize].is_empty() {
                schema::CTOR_CONST
            } else {
                schema::CTOR_NONE
            };
            builder.push_u32(ExportSection::VarDef, vrow);
            builder.push_u32(ExportSection::VarName, vname);
            builder.push_u128(ExportSection::VarDiscr, discr);
            builder.push_u8(ExportSection::VarCtor, ctor);
            builder.open(ExportSection::VarFieldStart);
            let fields = world.def_fields[vdef as usize].clone();
            for field in fields {
                let frow = if field.def != NONE && (field.def as usize) < total_defs {
                    def_map[field.def as usize]
                } else {
                    NONE
                };
                let fname = builder.str(world.syms.str(field.name));
                let fty = export_ty(world, &mut builder, &def_map, erased_region, field.ty, &mut ty_memo);
                builder.push_u32(ExportSection::FieldDef, frow);
                builder.push_u32(ExportSection::FieldName, fname);
                builder.push_u32(ExportSection::FieldTy, fty);
                builder.push_u8(ExportSection::FieldVis, 1);
            }
        }
        builder.set(ExportSection::DefExtra, row, adt_row as u128);
    }

    let mut assoc_by_container: FastMap<u32, Vec<u32>> = FastMap::default();
    let mut trait_vtable_defs: FastMap<u32, Vec<u32>> = FastMap::default();
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let kind = match world.kind(def_u32) {
            DefKind::AssocFn => schema::ASSOC_FN,
            DefKind::AssocTy => schema::ASSOC_TYPE,
            DefKind::AssocConst => schema::ASSOC_CONST,
            _ => continue,
        };
        let parent = world.def_parent[def];
        if parent == NONE || (parent as usize) >= total_defs {
            continue;
        }
        let trait_item_row = if let Some(&(tdef, _)) = world.impl_trait.get(&parent) {
            let name_sym = world.def_name[def];
            world
                .trait_items
                .get(&(tdef, name_sym))
                .copied()
                .and_then(|ti| def_map.get(ti as usize).copied())
                .unwrap_or(NONE)
        } else {
            NONE
        };
        let arow = builder.rows(ExportSection::AssocDef);
        let name = builder.str(world.name(def_u32));
        let mut aflags = schema::ASSOC_HAS_VALUE;
        if world.def_has_self[def] {
            aflags |= schema::ASSOC_HAS_SELF;
            if world.kind(parent) == DefKind::Trait && kind == schema::ASSOC_FN {
                trait_vtable_defs.entry(parent).or_default().push(def_map[def]);
            }
        }
        builder.push_u32(ExportSection::AssocDef, def_map[def]);
        builder.push_u8(ExportSection::AssocKind, kind);
        builder.push_u32(ExportSection::AssocName, name);
        builder.push_u32(ExportSection::AssocContainer, def_map[parent as usize]);
        builder.push_u32(ExportSection::AssocTraitItem, trait_item_row);
        builder.push_u8(ExportSection::AssocFlags, aflags);
        assoc_by_container.entry(parent).or_default().push(arow);
    }

    for (def, &row) in def_map.iter().enumerate().take(total_defs) {
        let def_u32 = def as u32;
        if row == NONE || world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != DefKind::Trait {
            continue;
        }
        let items_list = assoc_by_container.get(&def_u32).map(|v| v.as_slice()).unwrap_or(&[]);
        let list_id = builder.list(items_list);
        let vtable_items = trait_vtable_defs.get(&def_u32).map(|v| v.as_slice()).unwrap_or(&[]);
        let vtable_list = builder.list(vtable_items);
        let trow = builder.rows(ExportSection::TraitDef);
        builder.push_u32(ExportSection::TraitDef, row);
        builder.push_u32(ExportSection::TraitFlags, 0);
        builder.push_u32(ExportSection::TraitAssoc, list_id);
        builder.push_u32(ExportSection::TraitVtable, vtable_list);
        builder.set(ExportSection::DefExtra, row, trow as u128);
    }

    let mut impl_defs: Vec<u32> = world.impl_self.keys().copied().collect();
    impl_defs.sort_unstable();
    for idef in impl_defs {
        if (idef as usize) >= total_defs || world.ext.def_src.contains_key(&idef) {
            continue;
        }
        let self_ty = world.impl_self[&idef];
        let self_ety = export_ty(world, &mut builder, &def_map, erased_region, self_ty, &mut ty_memo);
        let (trait_row, list_id) = if let Some((tdef, targs)) = world.impl_trait.get(&idef).cloned() {
            let tr = if (tdef as usize) < total_defs {
                def_map[tdef as usize]
            } else {
                NONE
            };
            let mut tagged_args = Vec::with_capacity(targs.len() + 1);
            tagged_args.push(schema::tagged(schema::TAG_TY, self_ety));
            for ta in targs {
                let et = export_ty(world, &mut builder, &def_map, erased_region, ta, &mut ty_memo);
                tagged_args.push(schema::tagged(schema::TAG_TY, et));
            }
            (tr, builder.list(&tagged_args))
        } else {
            (NONE, builder.list(&[]))
        };
        let simple_hash = export_simple_key(world, self_ty, &def_hashes);
        let assoc_items = assoc_by_container.get(&idef).map(|v| v.as_slice()).unwrap_or(&[]);
        let assoc_list = builder.list(assoc_items);
        let irow = builder.rows(ExportSection::ImplDef);
        builder.push_u32(ExportSection::ImplDef, def_map[idef as usize]);
        builder.push_u32(ExportSection::ImplTrait, trait_row);
        builder.push_u32(ExportSection::ImplList, list_id);
        builder.push_u32(ExportSection::ImplSelf, self_ety);
        builder.push_u32(ExportSection::ImplFlags, 0);
        builder.push_u128(ExportSection::ImplSimple, simple_hash);
        builder.push_u32(ExportSection::ImplAssoc, assoc_list);
        builder.set(ExportSection::DefExtra, def_map[idef as usize], irow as u128);
    }

    for def in 0..total_defs {
        let def_u32 = def as u32;
        if def_map[def] == NONE
            || world.ext.def_src.contains_key(&def_u32)
            || !matches!(world.kind(def_u32), DefKind::Const | DefKind::AssocConst)
        {
            continue;
        }
        let Some(cval) = world.const_values.get(&def_u32).cloned() else {
            continue;
        };
        let cty = world.def_ty[def];
        if cty.is_none() || world.tys.has_param(cty) || world.tys.has_infer(cty) {
            continue;
        }
        let ety = export_ty(world, &mut builder, &def_map, erased_region, cty, &mut ty_memo);
        if let Some(mc_row) = export_const_val(world, &mut builder, ety, cty, &cval) {
            builder.set(ExportSection::DefExtra, def_map[def], mc_row as u128);
        }
    }

    let mut child_rows: Vec<(u32, String, u32, u8)> = Vec::new();
    let mut combined_children: BTreeMap<(u32, String, u32), u8> = BTreeMap::new();
    for (&(mod_def, name_sym), &target_def) in &world.types_ns {
        if (mod_def as usize) < total_defs && (target_def as usize) < total_defs && !world.ext.def_src.contains_key(&mod_def) {
            let key = (
                def_map[mod_def as usize],
                world.syms.str(name_sym).to_string(),
                def_map[target_def as usize],
            );
            *combined_children.entry(key).or_insert(schema::CHILD_PUBLIC) |= schema::CHILD_NS_TYPE;
        }
    }
    for (&(mod_def, name_sym), &target_def) in &world.values_ns {
        if (mod_def as usize) < total_defs && (target_def as usize) < total_defs && !world.ext.def_src.contains_key(&mod_def) {
            let key = (
                def_map[mod_def as usize],
                world.syms.str(name_sym).to_string(),
                def_map[target_def as usize],
            );
            *combined_children.entry(key).or_insert(schema::CHILD_PUBLIC) |= schema::CHILD_NS_VALUE;
        }
    }
    for ((m, name, target), flags) in combined_children {
        child_rows.push((m, name, target, flags));
    }
    child_rows.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));
    for (m, name, target, flags) in child_rows {
        let name_id = builder.str(&name);
        builder.push_u32(ExportSection::ChildModule, m);
        builder.push_u32(ExportSection::ChildName, name_id);
        builder.push_u32(ExportSection::ChildRes, target);
        builder.push_u8(ExportSection::ChildPrim, 0);
        builder.push_u8(ExportSection::ChildFlags, flags);
    }

    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32)
            || !matches!(world.kind(def_u32), DefKind::Struct | DefKind::Enum | DefKind::Union)
            || world.def_params[def] != 0
        {
            continue;
        }
        let adt_ty = world.tys.adt(def_u32, &[]);
        let _ = crate::layout::layout(world, adt_ty);
    }

    let mut exported_layouts: FastMap<u32, u32> = FastMap::default();
    let mut ty_to_lay_row: FastMap<Ty, u32> = FastMap::default();
    let mut lay_pairs: Vec<(Ty, u32)> = Vec::new();
    for (ty_idx, &lay_id) in world.layout_of.iter().enumerate() {
        if lay_id != NONE && (lay_id as usize) < world.layouts.len() {
            lay_pairs.push((Ty(ty_idx as u32), lay_id));
        }
    }
    for (ty, lay_id) in lay_pairs {
        if world.tys.has_param(ty) || world.tys.has_infer(ty) {
            continue;
        }
        let ety = export_ty(world, &mut builder, &def_map, erased_region, ty, &mut ty_memo);
        let lay = (*world.layouts[lay_id as usize]).clone();
        let lrow = emit_export_layout(world, &mut builder, &mut exported_layouts, ety, lay_id, &lay);
        ty_to_lay_row.insert(ty, lrow);
    }

    let mut symbol_to_func: FastMap<&str, usize> = FastMap::default();
    for (fi, f) in program.module.funcs.iter().enumerate() {
        if f.body.is_some() && f.linkage == Linkage::Export {
            symbol_to_func.insert(f.name.as_str(), fi);
        }
    }
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32)
            || !matches!(world.kind(def_u32), DefKind::Fn | DefKind::AssocFn)
            || world.def_params[def] != 0
            || world.def_ty[def].is_none()
        {
            continue;
        }
        let symbol = if world.name(def_u32) == "main" && world.def_parent[def] == 0 {
            "main".to_string()
        } else {
            cold_fn_symbol(crate_name, world, def_u32, &[])
        };
        let Some(&fi) = symbol_to_func.get(symbol.as_str()) else {
            continue;
        };
        let sig_ty = world.def_ty[def];
        let Ok((_, arg_passes, ret_pass)) = fn_abi(world, sig_ty) else {
            continue;
        };
        let ir_sig = &program.module.funcs[fi].sig;
        let abi_row = builder.rows(ExportSection::AbiConv);
        builder.push_u8(ExportSection::AbiConv, 0);
        builder.push_u8(ExportSection::AbiFlags, schema::ABI_CAN_UNWIND);
        builder.open(ExportSection::AbiArgStart);
        let fn_parts: Vec<Ty> = world.tys.args_of(sig_ty).to_vec();
        let ret_ty = fn_parts.last().copied().unwrap_or(Tys::UNIT);
        let arg_tys = if fn_parts.len() > 1 { &fn_parts[..fn_parts.len() - 1] } else { &[] };
        let mut all_passes = Vec::with_capacity(arg_passes.len() + 1);
        all_passes.push((ret_pass, ret_ty));
        for (i, &pass) in arg_passes.iter().enumerate() {
            all_passes.push((pass, arg_tys.get(i).copied().unwrap_or(Tys::UNIT)));
        }
        for (pass, pty) in all_passes {
            let lrow = ty_to_lay_row.get(&pty).copied().unwrap_or(NONE);
            builder.push_u8(ExportSection::ArgMode, export_pass_mode(pass));
            builder.push_u32(ExportSection::ArgLayout, lrow);
            builder.push_u32(ExportSection::ArgAttrs, 0);
            builder.open(ExportSection::ArgCastStart);
        }
        let empty_list = builder.list(&[]);
        let sym_id = builder.str(&symbol);
        let sig_str = format_nrx_sig(ir_sig);
        let sig_id = builder.str(&sig_str);
        builder.push_u32(ExportSection::MonoDef, def_map[def]);
        builder.push_u32(ExportSection::MonoList, empty_list);
        builder.push_u8(ExportSection::MonoKind, schema::MONO_ITEM);
        builder.push_u32(ExportSection::MonoSymbol, sym_id);
        builder.push_u32(ExportSection::MonoAbi, abi_row);
        builder.push_u32(ExportSection::MonoSig, sig_id);
        builder.push_u8(ExportSection::MonoShim, 0);
    }

    builder.finish(crate_name, stable_crate_id, out);
}

fn ensure_dep_derives(sf: SourceFile) -> SourceFile {
    if !sf.source.contains("derive") {
        return sf;
    }
    let Some(derived) = crate::derive::synthesize(&sf.source, &sf.file) else {
        return sf;
    };
    let path = sf.path.clone();
    match parse_file(&path, derived) {
        Ok(parsed) => parsed,
        Err(_) => sf,
    }
}

fn node_slice<'a>(src: &Src<'a>, node: u32) -> &'a str {
    let lo = src.lo(node) as usize;
    let hi = src.hi(node) as usize;
    if lo >= hi || hi > src.tokens.start.len() {
        return "";
    }
    let start = src.tokens.start[lo] as usize;
    let end = src.tokens.end[hi - 1] as usize;
    src.source.get(start..end).unwrap_or("")
}

fn try_std_init_expr(src: &Src<'_>, expr: u32) -> Option<crate::world::ConstVal> {
    use crate::world::{ConstVal, StdInitKind};
    use nanorust_syntax::N;
    match src.kind(expr) {
        N::ExprParen => {
            let ch = src.children(expr);
            ch.first().and_then(|&c| try_std_init_expr(src, c))
        }
        N::ExprCall => {
            let ch = src.children(expr);
            if ch.is_empty() {
                return None;
            }
            let callee_text = node_slice(src, ch[0]).trim();
            let args = &ch[1..];
            if args.is_empty() {
                if callee_text.ends_with("String::new") || callee_text.ends_with("Vec::new") {
                    return Some(ConstVal::StdInit(StdInitKind::VecEmpty));
                }
                if callee_text.ends_with("BTreeMap::new") || callee_text.ends_with("BTreeSet::new") {
                    return Some(ConstVal::StdInit(StdInitKind::BTreeMapEmpty));
                }
                if callee_text.ends_with("Once::new") {
                    return Some(ConstVal::StdInit(StdInitKind::Once));
                }
                if callee_text.ends_with("OnceLock::new") {
                    return Some(ConstVal::StdInit(StdInitKind::OnceLock));
                }
                return None;
            }
            if args.len() == 1 {
                if callee_text.ends_with("Mutex::new") {
                    let inner = try_std_init_expr(src, args[0])?;
                    return Some(ConstVal::StdInit(StdInitKind::Mutex(Box::new(inner))));
                }
                if callee_text.ends_with("RwLock::new") {
                    let inner = try_std_init_expr(src, args[0])?;
                    return Some(ConstVal::StdInit(StdInitKind::RwLock(Box::new(inner))));
                }
            }
            None
        }
        N::ExprLit => {
            let raw = node_slice(src, expr).trim();
            if raw == "true" {
                return Some(ConstVal::Bool(true));
            }
            if raw == "false" {
                return Some(ConstVal::Bool(false));
            }
            if let Some(v) = crate::check::parse_int(raw) {
                return Some(ConstVal::Int(v));
            }
            None
        }
        N::ExprPath => {
            let raw = node_slice(src, expr).trim();
            if raw == "None" || raw.ends_with("::None") {
                return Some(ConstVal::Int(0));
            }
            None
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn ensure_lowered_for_const_eval(
    def: u32,
    world: &mut World,
    items: &crate::collect::Items,
    checked_map: &[Option<Typeck>],
    module: &mut Module,
    ctx: &mut Ctx,
    lower_scratch: &mut LowerScratch,
    pre_lowered: &mut FastSet<u32>,
    to_verify: &mut Vec<(FuncId, u32, u8)>,
    lowered: &mut usize,
    func_to_def: &FastMap<FuncId, u32>,
) -> bool {
    let Some(abi) = ctx.fns.get(&def).cloned() else {
        return false;
    };
    let fid = abi.func;
    if module.funcs[fid.index()].body.is_some() {
        return true;
    }
    let Some(t) = checked_map.get(def as usize).and_then(|o| o.as_ref()) else {
        return false;
    };
    let Some(&file_idx) = items.def_file.get(&def) else {
        return false;
    };
    let src = items.files[file_idx as usize].src();
    let built = Lower::new(world, src, t, module, ctx).and_then(|l| l.lower_fn_with_scratch(lower_scratch));
    let Ok(body) = built else {
        module.funcs[fid.index()].linkage = Linkage::Import;
        return false;
    };
    let mut callees: Vec<FuncId> = Vec::new();
    for inst in &body.insts {
        if let nanorust_ir::InstData::Call {
            callee: nanorust_ir::Callee::Direct(target),
            ..
        }
        | nanorust_ir::InstData::TailCall {
            callee: nanorust_ir::Callee::Direct(target),
            ..
        } = *inst
        {
            callees.push(target);
        }
    }
    module.funcs[fid.index()].body = Some(body);
    pre_lowered.insert(def);
    to_verify.push((fid, def, 0));
    *lowered += 1;
    for target in callees {
        if module.funcs[target.index()].body.is_none()
            && let Some(&cdef) = func_to_def.get(&target)
            && !ensure_lowered_for_const_eval(
                cdef,
                world,
                items,
                checked_map,
                module,
                ctx,
                lower_scratch,
                pre_lowered,
                to_verify,
                lowered,
                func_to_def,
            )
        {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn eval_missing_consts_and_statics(
    world: &mut World,
    items: &crate::collect::Items,
    checked_map: &[Option<Typeck>],
    module: &mut Module,
    ctx: &mut Ctx,
    lower_scratch: &mut LowerScratch,
    pre_lowered: &mut FastSet<u32>,
    to_verify: &mut Vec<(FuncId, u32, u8)>,
    lowered: &mut usize,
    local_defs_end: u32,
) {
    use nanorust_syntax::N;
    let mut pending_const_fns: Vec<(u32, u32)> = Vec::new();
    for def in 0..local_defs_end {
        if !matches!(world.kind(def), DefKind::Const | DefKind::AssocConst | DefKind::Static) {
            continue;
        }
        if world.const_values.contains_key(&def) {
            continue;
        }
        let node = world.def_node[def as usize];
        if node == crate::world::NONE {
            continue;
        }
        let Some(&file_idx) = items.def_file.get(&def) else {
            continue;
        };
        let src = items.files[file_idx as usize].src();
        let ch = src.children(node);
        let Some(&init_expr) = ch.last() else {
            continue;
        };
        if let Some(val) = try_std_init_expr(&src, init_expr) {
            world.const_values.insert(def, val);
            continue;
        }
        if src.kind(init_expr) == N::ExprCall {
            let call_ch = src.children(init_expr);
            if call_ch.len() == 1 && src.kind(call_ch[0]) == N::ExprPath {
                let callee_name = node_slice(&src, call_ch[0]).trim();
                if !callee_name.contains("::") {
                    let parent = world.def_parent[def as usize];
                    let sym = world.syms.intern(callee_name);
                    if let Some(&fn_def) = world.values_ns.get(&(parent, sym))
                        && matches!(world.kind(fn_def), DefKind::Fn | DefKind::AssocFn)
                        && checked_map.get(fn_def as usize).and_then(|o| o.as_ref()).is_some()
                        && ctx.fns.contains_key(&fn_def)
                    {
                        pending_const_fns.push((def, fn_def));
                    }
                }
            }
        }
    }
    if pending_const_fns.is_empty() {
        return;
    }
    let mut func_to_def: FastMap<FuncId, u32> = FastMap::default();
    for (&d, abi) in &ctx.fns {
        func_to_def.insert(abi.func, d);
    }
    for (def, fn_def) in pending_const_fns {
        let ty = world.def_ty[def as usize];
        if ty.is_none() {
            continue;
        }
        let Ok(lay_id) = crate::layout::layout(world, ty) else {
            continue;
        };
        let ret_size = world.layouts[lay_id as usize].size as usize;
        if ret_size == 0 || ret_size > (1 << 20) {
            continue;
        }
        if !ensure_lowered_for_const_eval(
            fn_def,
            world,
            items,
            checked_map,
            module,
            ctx,
            lower_scratch,
            pre_lowered,
            to_verify,
            lowered,
            &func_to_def,
        ) {
            continue;
        }
        let Some(abi) = ctx.fns.get(&fn_def).cloned() else {
            continue;
        };
        if let Some(raw) = eval_ir_const_fn(module, abi.func, abi.ret, ret_size) {
            world.const_values.insert(def, crate::world::ConstVal::RawBytes(raw));
        }
    }
}

const CONST_EVAL_DATA_TAG: u64 = 1u64 << 60;
const CONST_EVAL_STACK_TAG: u64 = 2u64 << 60;
const CONST_EVAL_SRET_TAG: u64 = 3u64 << 60;
const CONST_EVAL_TAG_MASK: u64 = 0xF000_0000_0000_0000;

struct ConstEvalMem<'a> {
    module: &'a Module,
    sret: Vec<u8>,
    frames: Vec<Vec<Vec<u8>>>,
    steps: usize,
    poisoned_sret: bool,
}

impl<'a> ConstEvalMem<'a> {
    fn read_bytes(&self, addr: u64, out: &mut [u8]) -> Option<()> {
        let tag = addr & CONST_EVAL_TAG_MASK;
        let payload = addr & !CONST_EVAL_TAG_MASK;
        match tag {
            CONST_EVAL_SRET_TAG => {
                let off = payload as usize;
                let end = off.checked_add(out.len())?;
                if end > self.sret.len() {
                    return None;
                }
                out.copy_from_slice(&self.sret[off..end]);
                Some(())
            }
            CONST_EVAL_STACK_TAG => {
                let frame_idx = (payload >> 36) as usize;
                let slot_idx = ((payload >> 24) & 0xFFF) as usize;
                let off = (payload & 0x00FF_FFFF) as usize;
                let slot = self.frames.get(frame_idx)?.get(slot_idx)?;
                let end = off.checked_add(out.len())?;
                if end > slot.len() {
                    return None;
                }
                out.copy_from_slice(&slot[off..end]);
                Some(())
            }
            CONST_EVAL_DATA_TAG => {
                let data_idx = self
                    .module
                    .resolve_data_alias(nanorust_ir::DataId::new((payload >> 32) as usize))
                    .index();
                let off = (payload & 0xFFFF_FFFF) as usize;
                let data = self.module.datas.get(data_idx)?;
                match data.init.as_ref()? {
                    nanorust_ir::DataInit::Alias(_) => None,
                    nanorust_ir::DataInit::Zeros(n) => {
                        let end = off.checked_add(out.len())?;
                        if end > *n as usize {
                            return None;
                        }
                        out.fill(0);
                        Some(())
                    }
                    nanorust_ir::DataInit::Bytes { bytes, relocs } => {
                        let end = off.checked_add(out.len())?;
                        if end > bytes.len() {
                            return None;
                        }
                        out.copy_from_slice(&bytes[off..end]);
                        if out.len() == 8 {
                            for r in relocs {
                                if r.offset as usize == off {
                                    if let nanorust_ir::SymbolRef::Data(target) = r.target {
                                        let base = CONST_EVAL_DATA_TAG | ((target.index() as u64) << 32);
                                        let ptr = base.wrapping_add(r.addend as u64);
                                        out.copy_from_slice(&ptr.to_le_bytes());
                                        break;
                                    }
                                    return None;
                                }
                            }
                        }
                        Some(())
                    }
                }
            }
            _ => None,
        }
    }

    fn write_bytes(&mut self, addr: u64, bytes: &[u8]) -> Option<()> {
        let tag = addr & CONST_EVAL_TAG_MASK;
        let payload = addr & !CONST_EVAL_TAG_MASK;
        match tag {
            CONST_EVAL_SRET_TAG => {
                let off = payload as usize;
                let end = off.checked_add(bytes.len())?;
                if end > self.sret.len() {
                    return None;
                }
                if bytes.len() == 8 {
                    let v = u64::from_le_bytes(bytes.try_into().ok()?);
                    if (v & CONST_EVAL_TAG_MASK) != 0 {
                        self.poisoned_sret = true;
                    }
                }
                self.sret[off..end].copy_from_slice(bytes);
                Some(())
            }
            CONST_EVAL_STACK_TAG => {
                let frame_idx = (payload >> 36) as usize;
                let slot_idx = ((payload >> 24) & 0xFFF) as usize;
                let off = (payload & 0x00FF_FFFF) as usize;
                let slot = self.frames.get_mut(frame_idx)?.get_mut(slot_idx)?;
                let end = off.checked_add(bytes.len())?;
                if end > slot.len() {
                    return None;
                }
                slot[off..end].copy_from_slice(bytes);
                Some(())
            }
            _ => None,
        }
    }
}

fn eval_type_bits(ty: nanorust_ir::Type) -> u32 {
    match ty {
        nanorust_ir::Type::I8 => 8,
        nanorust_ir::Type::I16 => 16,
        nanorust_ir::Type::I32 | nanorust_ir::Type::F32 => 32,
        nanorust_ir::Type::I64 | nanorust_ir::Type::F64 | nanorust_ir::Type::Ptr => 64,
        nanorust_ir::Type::I128 => 128,
        _ => 64,
    }
}

fn eval_sign_extend(val: u128, bits: u32) -> i128 {
    let shift = 128 - bits;
    ((val << shift) as i128) >> shift
}

fn eval_ir_call(mem: &mut ConstEvalMem<'_>, func: FuncId, call_args: &[u128], depth: usize) -> Option<Vec<u128>> {
    use nanorust_ir::{BinaryOp, Callee, CastOp, InstData, IntCC, OverflowOp, Type, UnaryOp};
    if depth > 64 {
        return None;
    }
    let body = mem.module.funcs.get(func.index())?.body.as_ref()?;
    let frame_idx = mem.frames.len();
    let mut slots: Vec<Vec<u8>> = Vec::with_capacity(body.slots.len());
    for slot in &body.slots {
        if slot.size > (1 << 20) {
            return None;
        }
        slots.push(vec![0u8; slot.size as usize]);
    }
    mem.frames.push(slots);
    let mut vals: Vec<u128> = vec![0; body.values.len()];
    let mut block = body.entry();
    {
        let entry_params = body.block_params(block);
        if entry_params.len() != call_args.len() {
            mem.frames.pop();
            return None;
        }
        for (&param_val, &v) in entry_params.iter().zip(call_args) {
            vals[param_val.index()] = v;
        }
    }
    let mut out_ret: Option<Vec<u128>> = None;
    'blocks: loop {
        let bdata = &body.blocks[block.index()];
        for &inst_id in &bdata.insts {
            mem.steps += 1;
            if mem.steps > 4_000_000 {
                break 'blocks;
            }
            let inst_data = body.insts[inst_id.index()];
            let res_list = body.inst_results(inst_id);
            match inst_data {
                InstData::Iconst { ty, imm } => {
                    vals[res_list[0].index()] = imm & ty.mask();
                }
                InstData::Fconst { bits, .. } => {
                    vals[res_list[0].index()] = bits as u128;
                }
                InstData::Unary { op, arg } => {
                    let ty = body.value_type(arg);
                    let bits = eval_type_bits(ty);
                    let mask = ty.mask();
                    let a = vals[arg.index()] & mask;
                    let r = match op {
                        UnaryOp::Ineg => a.wrapping_neg() & mask,
                        UnaryOp::Bnot => (!a) & mask,
                        UnaryOp::Clz => ((a << (128 - bits)).leading_zeros()) as u128,
                        UnaryOp::Ctz => {
                            if a == 0 {
                                bits as u128
                            } else {
                                a.trailing_zeros() as u128
                            }
                        }
                        UnaryOp::Popcnt => a.count_ones() as u128,
                        UnaryOp::Bswap => match bits {
                            16 => (a as u16).swap_bytes() as u128,
                            32 => (a as u32).swap_bytes() as u128,
                            64 => (a as u64).swap_bytes() as u128,
                            128 => a.swap_bytes(),
                            _ => a,
                        },
                        UnaryOp::Bitrev => a.reverse_bits() >> (128 - bits),
                        _ => break 'blocks,
                    };
                    vals[res_list[0].index()] = r;
                }
                InstData::Binary { op, args } => {
                    let ty = body.value_type(args[0]);
                    let bits = eval_type_bits(ty);
                    let mask = ty.mask();
                    let a = vals[args[0].index()] & mask;
                    let b = vals[args[1].index()] & mask;
                    let sh = (b as u32) & (bits - 1);
                    let r = match op {
                        BinaryOp::Iadd => a.wrapping_add(b) & mask,
                        BinaryOp::Isub => a.wrapping_sub(b) & mask,
                        BinaryOp::Imul => a.wrapping_mul(b) & mask,
                        BinaryOp::Udiv => {
                            if b == 0 {
                                break 'blocks;
                            }
                            (a / b) & mask
                        }
                        BinaryOp::Urem => {
                            if b == 0 {
                                break 'blocks;
                            }
                            (a % b) & mask
                        }
                        BinaryOp::Sdiv => {
                            let sa = eval_sign_extend(a, bits);
                            let sb = eval_sign_extend(b, bits);
                            if sb == 0 {
                                break 'blocks;
                            }
                            (sa.wrapping_div(sb) as u128) & mask
                        }
                        BinaryOp::Srem => {
                            let sa = eval_sign_extend(a, bits);
                            let sb = eval_sign_extend(b, bits);
                            if sb == 0 {
                                break 'blocks;
                            }
                            (sa.wrapping_rem(sb) as u128) & mask
                        }
                        BinaryOp::Band => (a & b) & mask,
                        BinaryOp::Bor => (a | b) & mask,
                        BinaryOp::Bxor => (a ^ b) & mask,
                        BinaryOp::Ishl => (a << sh) & mask,
                        BinaryOp::Ushr => (a >> sh) & mask,
                        BinaryOp::Sshr => ((eval_sign_extend(a, bits) >> sh) as u128) & mask,
                        BinaryOp::Rotl => ((a << sh) | (a >> ((bits - sh) & (bits - 1)))) & mask,
                        BinaryOp::Rotr => ((a >> sh) | (a << ((bits - sh) & (bits - 1)))) & mask,
                        _ => break 'blocks,
                    };
                    vals[res_list[0].index()] = r;
                }
                InstData::Overflow { op, args } => {
                    let ty = body.value_type(args[0]);
                    let bits = eval_type_bits(ty);
                    let mask = ty.mask();
                    let a = vals[args[0].index()] & mask;
                    let b = vals[args[1].index()] & mask;
                    let (r, ov) = match op {
                        OverflowOp::Uadd => {
                            let sum = a.wrapping_add(b) & mask;
                            let ov = if bits == 128 { a.overflowing_add(b).1 } else { a + b > mask };
                            (sum, ov)
                        }
                        OverflowOp::Usub => (a.wrapping_sub(b) & mask, a < b),
                        OverflowOp::Umul => {
                            if bits == 128 {
                                a.overflowing_mul(b)
                            } else {
                                let p = a.wrapping_mul(b);
                                (p & mask, p > mask)
                            }
                        }
                        OverflowOp::Sadd => {
                            let sa = eval_sign_extend(a, bits);
                            let sb = eval_sign_extend(b, bits);
                            let sum = sa.wrapping_add(sb);
                            let min = -(1i128 << (bits - 1));
                            let max = (1i128 << (bits - 1)) - 1;
                            let ov = if bits == 128 {
                                sa.overflowing_add(sb).1
                            } else {
                                sum < min || sum > max
                            };
                            ((sum as u128) & mask, ov)
                        }
                        OverflowOp::Ssub => {
                            let sa = eval_sign_extend(a, bits);
                            let sb = eval_sign_extend(b, bits);
                            let diff = sa.wrapping_sub(sb);
                            let min = -(1i128 << (bits - 1));
                            let max = (1i128 << (bits - 1)) - 1;
                            let ov = if bits == 128 {
                                sa.overflowing_sub(sb).1
                            } else {
                                diff < min || diff > max
                            };
                            ((diff as u128) & mask, ov)
                        }
                        OverflowOp::Smul => {
                            let sa = eval_sign_extend(a, bits);
                            let sb = eval_sign_extend(b, bits);
                            if bits == 128 {
                                let (p, ov) = sa.overflowing_mul(sb);
                                (p as u128, ov)
                            } else {
                                let p = sa.wrapping_mul(sb);
                                let min = -(1i128 << (bits - 1));
                                let max = (1i128 << (bits - 1)) - 1;
                                ((p as u128) & mask, p < min || p > max)
                            }
                        }
                    };
                    vals[res_list[0].index()] = r;
                    if res_list.len() > 1 {
                        vals[res_list[1].index()] = u128::from(ov);
                    }
                }
                InstData::Icmp { cond, args } => {
                    let ty = body.value_type(args[0]);
                    let bits = eval_type_bits(ty);
                    let mask = ty.mask();
                    let a = vals[args[0].index()] & mask;
                    let b = vals[args[1].index()] & mask;
                    let sa = eval_sign_extend(a, bits);
                    let sb = eval_sign_extend(b, bits);
                    let ok = match cond {
                        IntCC::Eq => a == b,
                        IntCC::Ne => a != b,
                        IntCC::Ult => a < b,
                        IntCC::Ule => a <= b,
                        IntCC::Ugt => a > b,
                        IntCC::Uge => a >= b,
                        IntCC::Slt => sa < sb,
                        IntCC::Sle => sa <= sb,
                        IntCC::Sgt => sa > sb,
                        IntCC::Sge => sa >= sb,
                    };
                    vals[res_list[0].index()] = u128::from(ok);
                }
                InstData::Select { args } => {
                    let c = vals[args[0].index()] != 0;
                    vals[res_list[0].index()] = if c { vals[args[1].index()] } else { vals[args[2].index()] };
                }
                InstData::Cast { op, to, arg } => {
                    let from_ty = body.value_type(arg);
                    let from_bits = eval_type_bits(from_ty);
                    let a = vals[arg.index()] & from_ty.mask();
                    let r = match op {
                        CastOp::Zext | CastOp::Trunc | CastOp::Bitcast => a & to.mask(),
                        CastOp::Sext => (eval_sign_extend(a, from_bits) as u128) & to.mask(),
                        _ => break 'blocks,
                    };
                    vals[res_list[0].index()] = r;
                }
                InstData::Load { ty, offset, addr, .. } => {
                    let base = vals[addr.index()] as u64;
                    let ea = base.wrapping_add(offset as i64 as u64);
                    let sz = ty.bytes() as usize;
                    let mut buf = [0u8; 16];
                    if sz == 0 || sz > 16 || mem.read_bytes(ea, &mut buf[..sz]).is_none() {
                        break 'blocks;
                    }
                    vals[res_list[0].index()] = u128::from_le_bytes(buf) & ty.mask();
                }
                InstData::Store { offset, args, .. } => {
                    let vty = body.value_type(args[0]);
                    let sz = vty.bytes() as usize;
                    let val = vals[args[0].index()];
                    let base = vals[args[1].index()] as u64;
                    let ea = base.wrapping_add(offset as i64 as u64);
                    let le = val.to_le_bytes();
                    if sz == 0 || sz > 16 || mem.write_bytes(ea, &le[..sz]).is_none() {
                        break 'blocks;
                    }
                }
                InstData::StackAddr { slot, offset } => {
                    let base = CONST_EVAL_STACK_TAG | ((frame_idx as u64) << 36) | ((slot.index() as u64) << 24);
                    vals[res_list[0].index()] = base.wrapping_add(offset as i64 as u64) as u128;
                }
                InstData::DataAddr { data, offset } => {
                    let base = CONST_EVAL_DATA_TAG | ((data.index() as u64) << 32);
                    vals[res_list[0].index()] = base.wrapping_add(offset as i64 as u64) as u128;
                }
                InstData::Memcpy { args } | InstData::Memmove { args } => {
                    let dst = vals[args[0].index()] as u64;
                    let src_addr = vals[args[1].index()] as u64;
                    let len = vals[args[2].index()] as usize;
                    if len > (1 << 20) {
                        break 'blocks;
                    }
                    let mut tmp = vec![0u8; len];
                    if mem.read_bytes(src_addr, &mut tmp).is_none() || mem.write_bytes(dst, &tmp).is_none() {
                        break 'blocks;
                    }
                }
                InstData::Memset { args } => {
                    let dst = vals[args[0].index()] as u64;
                    let byte = vals[args[1].index()] as u8;
                    let len = vals[args[2].index()] as usize;
                    if len > (1 << 20) {
                        break 'blocks;
                    }
                    let tmp = vec![byte; len];
                    if mem.write_bytes(dst, &tmp).is_none() {
                        break 'blocks;
                    }
                }
                InstData::Call { callee, args } => {
                    let Callee::Direct(target) = callee else {
                        break 'blocks;
                    };
                    let cargs: Vec<u128> = body.list(args).iter().map(|v| vals[v.index()]).collect();
                    let Some(rets) = eval_ir_call(mem, target, &cargs, depth + 1) else {
                        break 'blocks;
                    };
                    for (&rv, &r) in res_list.iter().zip(&rets) {
                        vals[rv.index()] = r;
                    }
                }
                InstData::Jump { dest } => {
                    let target = body.block_call(dest).block;
                    let next_params: Vec<u128> = body.block_call_args(dest).iter().map(|v| vals[v.index()]).collect();
                    for (&pv, v) in body.block_params(target).iter().zip(next_params) {
                        vals[pv.index()] = v;
                    }
                    block = target;
                    continue 'blocks;
                }
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    let chosen = if vals[cond.index()] != 0 { then_dest } else { else_dest };
                    let target = body.block_call(chosen).block;
                    let next_params: Vec<u128> = body.block_call_args(chosen).iter().map(|v| vals[v.index()]).collect();
                    for (&pv, v) in body.block_params(target).iter().zip(next_params) {
                        vals[pv.index()] = v;
                    }
                    block = target;
                    continue 'blocks;
                }
                InstData::Switch { arg, table } => {
                    let jt = &body.jump_tables[table.index()];
                    let key = vals[arg.index()];
                    let chosen = jt.cases.iter().find(|(k, _)| *k == key).map(|(_, bc)| *bc).unwrap_or(jt.default);
                    let target = body.block_call(chosen).block;
                    let next_params: Vec<u128> = body.block_call_args(chosen).iter().map(|v| vals[v.index()]).collect();
                    for (&pv, v) in body.block_params(target).iter().zip(next_params) {
                        vals[pv.index()] = v;
                    }
                    block = target;
                    continue 'blocks;
                }
                InstData::Return { args } => {
                    let rets: Vec<u128> = body.list(args).iter().map(|v| vals[v.index()]).collect();
                    out_ret = Some(rets);
                    break 'blocks;
                }
                _ => {
                    let _ = Type::I64;
                    break 'blocks;
                }
            }
        }
        break;
    }
    mem.frames.pop();
    out_ret
}

fn eval_ir_const_fn(module: &Module, func: FuncId, ret_pass: crate::world::Pass, ret_size: usize) -> Option<Vec<u8>> {
    let mut mem = ConstEvalMem {
        module,
        sret: vec![0u8; ret_size],
        frames: Vec::new(),
        steps: 0,
        poisoned_sret: false,
    };
    let sig = &module.funcs.get(func.index())?.sig;
    match ret_pass {
        crate::world::Pass::Indirect => {
            if sig.params.len() != 1 {
                return None;
            }
            eval_ir_call(&mut mem, func, &[CONST_EVAL_SRET_TAG as u128], 0)?;
            if mem.poisoned_sret {
                return None;
            }
            Some(mem.sret)
        }
        crate::world::Pass::Direct => {
            if !sig.params.is_empty() {
                return None;
            }
            let rets = eval_ir_call(&mut mem, func, &[], 0)?;
            let v = *rets.first()?;
            if ret_size > 16 {
                return None;
            }
            let le = v.to_le_bytes();
            Some(le[..ret_size].to_vec())
        }
        crate::world::Pass::Pair => {
            if !sig.params.is_empty() {
                return None;
            }
            let rets = eval_ir_call(&mut mem, func, &[], 0)?;
            if rets.len() < 2 || ret_size > 16 {
                return None;
            }
            let mut out = vec![0u8; ret_size];
            let a = rets[0].to_le_bytes();
            let b = rets[1].to_le_bytes();
            let half = ret_size.min(8);
            out[..half].copy_from_slice(&a[..half]);
            if ret_size > 8 {
                let rem = (ret_size - 8).min(8);
                out[8..8 + rem].copy_from_slice(&b[..rem]);
            }
            Some(out)
        }
        _ => None,
    }
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn stable_def_hash(crate_name: &str, path: &str, kind: u8, def: u32) -> u128 {
    let mut lo = 0xcbf2_9ce4_8422_2325u64;
    let mut hi = 0x9e37_79b9_7f4a_7c15u64;
    for &b in crate_name.as_bytes().iter().chain(b"::").chain(path.as_bytes()) {
        lo = (lo ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
        hi = (hi ^ (b as u64).wrapping_add(0x517c_c1b7)).wrapping_mul(0x0100_0000_01b3);
    }
    lo = (lo ^ kind as u64).wrapping_mul(0x0000_0100_0000_01b3);
    hi = (hi ^ def as u64).wrapping_mul(0x0100_0000_01b3);
    ((hi as u128) << 64) | (lo as u128)
}

fn map_export_def_kind(kind: DefKind) -> schema::DefKind {
    match kind {
        DefKind::Crate | DefKind::Mod => schema::DefKind::Mod,
        DefKind::Fn => schema::DefKind::Fn,
        DefKind::AssocFn => schema::DefKind::AssocFn,
        DefKind::Struct => schema::DefKind::Struct,
        DefKind::Enum => schema::DefKind::Enum,
        DefKind::Union => schema::DefKind::Union,
        DefKind::Variant => schema::DefKind::Variant,
        DefKind::Const => schema::DefKind::Const,
        DefKind::AssocConst => schema::DefKind::AssocConst,
        DefKind::Static => schema::DefKind::Static,
        DefKind::Trait => schema::DefKind::Trait,
        DefKind::Impl => schema::DefKind::Impl,
        DefKind::TyAlias => schema::DefKind::TyAlias,
        DefKind::AssocTy => schema::DefKind::AssocTy,
        DefKind::Use => schema::DefKind::Use,
        DefKind::Macro => schema::DefKind::Macro,
        DefKind::Foreign => schema::DefKind::ForeignTy,
        DefKind::Opaque => schema::DefKind::OpaqueTy,
    }
}

fn export_pass_mode(pass: Pass) -> u8 {
    match pass {
        Pass::Ignore => schema::PASS_IGNORE,
        Pass::Direct => schema::PASS_DIRECT,
        Pass::Pair => schema::PASS_PAIR,
        Pass::Cast => schema::PASS_CAST,
        Pass::Indirect => schema::PASS_INDIRECT,
        Pass::IndirectOnStack => schema::PASS_INDIRECT_ON_STACK,
        Pass::Unsupported => schema::PASS_INDIRECT,
    }
}

fn format_nrx_param(param: &nanorust_ir::AbiParam) -> String {
    let ty = param.ty.name();
    match param.kind {
        nanorust_ir::ParamKind::Plain => ty.to_string(),
        nanorust_ir::ParamKind::Zext => format!("{ty} zext"),
        nanorust_ir::ParamKind::Sext => format!("{ty} sext"),
        nanorust_ir::ParamKind::Sret => format!("{ty} sret"),
        nanorust_ir::ParamKind::NoAlias { bytes: 0 } => format!("{ty} noalias"),
        nanorust_ir::ParamKind::NoAlias { bytes } => format!("{ty} noalias({bytes})"),
        nanorust_ir::ParamKind::ByVal { size, align } => format!("{ty} byval({size}, {align})"),
        nanorust_ir::ParamKind::Vector => format!("{ty} vector"),
    }
}

fn format_nrx_sig(sig: &Signature) -> String {
    let mut params: Vec<String> = sig.params.iter().map(format_nrx_param).collect();
    if sig.variadic.is_some() {
        params.push("...".to_string());
    }
    let rets: Vec<String> = sig.returns.iter().map(format_nrx_param).collect();
    format!("{} ({}) -> ({})", sig.call_conv.name(), params.join(", "), rets.join(", "))
}

fn export_simple_key(world: &World, ty: Ty, def_hashes: &[u128]) -> u128 {
    let tag = |code: u128, extra: u128| schema::SIMPLE_TAG | (code << 64) | extra;
    let int_code = |k: K| -> u128 {
        match k {
            K::Isize | K::Usize => 0,
            K::I8 | K::U8 => 1,
            K::I16 | K::U16 => 2,
            K::I32 | K::U32 => 3,
            K::I64 | K::U64 => 4,
            K::I128 | K::U128 => 5,
            _ => 0,
        }
    };
    match world.tys.kind(ty) {
        K::Adt => {
            let d = world.tys.a(ty) as usize;
            def_hashes.get(d).copied().unwrap_or(0)
        }
        K::Bool => tag(1, 0),
        K::Char => tag(2, 0),
        k if k.is_signed() => tag(3, int_code(k)),
        k if k.is_int() => tag(4, int_code(k)),
        K::F32 => tag(5, 1),
        K::F64 => tag(5, 2),
        K::Str => tag(6, 0),
        K::Array | K::ArrayConst => tag(7, 0),
        K::Slice => tag(9, 0),
        K::Ptr => tag(10, 0),
        K::PtrMut => tag(10, 1),
        K::Ref => tag(11, 0),
        K::RefMut => tag(11, 1),
        K::FnPtr => tag(12, world.tys.args_of(ty).len() as u128),
        _ => 0,
    }
}

fn export_global_bytes(builder: &mut ExportBuilder, bytes: &[u8], align: u32) -> u32 {
    let alloc_row = builder.rows(ExportSection::AllocAlign);
    builder.push_u8(ExportSection::AllocAlign, align.max(1).trailing_zeros() as u8);
    builder.push_u8(ExportSection::AllocFlags, 0);
    builder.open(ExportSection::AllocByteStart);
    for &b in bytes {
        builder.push_u8(ExportSection::AllocBytes, b);
    }
    builder.open(ExportSection::AllocProvStart);
    let ga_row = builder.rows(ExportSection::GaKind);
    builder.push_u8(ExportSection::GaKind, schema::GA_MEMORY);
    builder.push_u32(ExportSection::GaA, alloc_row);
    builder.push_u32(ExportSection::GaB, 0);
    builder.push_u32(ExportSection::GaC, 0);
    ga_row
}

fn export_const_val(world: &mut World, builder: &mut ExportBuilder, ety: u32, ty: Ty, val: &crate::world::ConstVal) -> Option<u32> {
    use crate::world::ConstVal;
    let mc_row = builder.rows(ExportSection::McKind);
    match val {
        ConstVal::Int(v) => {
            builder.push_u8(ExportSection::McKind, schema::MC_INT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, 0);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, *v);
            Some(mc_row)
        }
        ConstVal::Bool(b) => {
            builder.push_u8(ExportSection::McKind, schema::MC_INT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, 0);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, u128::from(*b));
            Some(mc_row)
        }
        ConstVal::Char(c) => {
            builder.push_u8(ExportSection::McKind, schema::MC_INT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, 0);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, u128::from(*c));
            Some(mc_row)
        }
        ConstVal::Float(bits) => {
            let v = if world.tys.kind(ty) == K::F32 {
                (f64::from_bits(*bits) as f32).to_bits() as u128
            } else {
                *bits as u128
            };
            builder.push_u8(ExportSection::McKind, schema::MC_INT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, 0);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, v);
            Some(mc_row)
        }
        ConstVal::Str(s) => {
            let ga = export_global_bytes(builder, s.as_bytes(), 1);
            builder.push_u8(ExportSection::McKind, schema::MC_SLICE);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, ga);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, s.len() as u128);
            Some(mc_row)
        }
        ConstVal::Bytes(b) => {
            let ga = export_global_bytes(builder, b, 1);
            let is_slice = world.tys.kind(ty) == K::Ref && world.tys.kind(world.tys.inner(ty)) == K::Slice;
            if is_slice {
                builder.push_u8(ExportSection::McKind, schema::MC_SLICE);
                builder.push_u32(ExportSection::McTy, ety);
                builder.push_u32(ExportSection::McA, ga);
                builder.push_u32(ExportSection::McB, 0);
                builder.push_u128(ExportSection::McValue, b.len() as u128);
            } else {
                builder.push_u8(ExportSection::McKind, schema::MC_PTR);
                builder.push_u32(ExportSection::McTy, ety);
                builder.push_u32(ExportSection::McA, ga);
                builder.push_u32(ExportSection::McB, 0);
                builder.push_u128(ExportSection::McValue, 0);
            }
            Some(mc_row)
        }
        ConstVal::RawBytes(raw) => {
            let align = crate::layout::layout(world, ty)
                .ok()
                .map(|id| world.layouts[id as usize].align)
                .unwrap_or(1);
            let ga = export_global_bytes(builder, raw, align);
            builder.push_u8(ExportSection::McKind, schema::MC_INDIRECT);
            builder.push_u32(ExportSection::McTy, ety);
            builder.push_u32(ExportSection::McA, ga);
            builder.push_u32(ExportSection::McB, 0);
            builder.push_u128(ExportSection::McValue, 0);
            Some(mc_row)
        }
        _ => None,
    }
}

fn export_scalar(builder: &mut ExportBuilder, sc: Scalar) -> u32 {
    let (prim, size_bits) = match sc.prim {
        Prim::I8 => (schema::PRIM_INT, 0u8),
        Prim::I16 => (schema::PRIM_INT, 1u8),
        Prim::I32 => (schema::PRIM_INT, 2u8),
        Prim::I64 => (schema::PRIM_INT, 3u8),
        Prim::I128 => (schema::PRIM_INT, 4u8),
        Prim::F32 => (schema::PRIM_FLOAT, 1u8),
        Prim::F64 => (schema::PRIM_FLOAT, 2u8),
        Prim::Ptr => (schema::PRIM_POINTER, 3u8),
    };
    let signed_bit = if sc.signed { schema::PRIM_SIGNED } else { 0 };
    builder.scalar(prim | signed_bit | size_bits, 0, sc.valid_lo, sc.valid_hi)
}

fn emit_export_layout(
    world: &World,
    builder: &mut ExportBuilder,
    memo: &mut FastMap<u32, u32>,
    ety: u32,
    lay_id: u32,
    lay: &Layout,
) -> u32 {
    if ety == NONE
        && let Some(&existing) = memo.get(&lay_id)
    {
        return existing;
    }
    let mut variant_rows = Vec::with_capacity(lay.variants.len());
    for &vid in &lay.variants {
        if vid != NONE && (vid as usize) < world.layouts.len() {
            let vlay = &world.layouts[vid as usize];
            let vr = emit_export_layout(world, builder, memo, NONE, vid, vlay);
            variant_rows.push(vr);
        }
    }
    let (repr_code, sc_a, sc_b) = match lay.repr {
        Repr::Uninhabited => (schema::REPR_UNINHABITED | 0x80, NONE, NONE),
        Repr::Scalar(a) => (schema::REPR_SCALAR, export_scalar(builder, a), NONE),
        Repr::Pair(a, b) => (schema::REPR_SCALAR_PAIR, export_scalar(builder, a), export_scalar(builder, b)),
        Repr::Memory => (schema::REPR_MEMORY_SIZED, NONE, NONE),
        Repr::Unsized => (schema::REPR_MEMORY, NONE, NONE),
    };
    let align_pow = lay.align.max(1).trailing_zeros() as u8;
    let mut offsets = lay.offsets.clone();
    let (var_kind, tag_sc, tag_field, niche_lo, niche_hi, niche_start, untagged, niche_off, niche_sc) = match lay.tag {
        None => {
            let vk = if lay.repr == Repr::Uninhabited {
                schema::VARIANTS_EMPTY
            } else {
                schema::VARIANTS_SINGLE
            };
            (vk, NONE, 0u32, 0u32, 0u32, 0u128, 0u32, 0u64, NONE)
        }
        Some((sc, off, Encoding::Direct)) => {
            let sc_id = export_scalar(builder, sc);
            let tf = offsets.iter().position(|&o| o == off).unwrap_or_else(|| {
                let idx = offsets.len();
                offsets.push(off);
                idx
            }) as u32;
            (schema::VARIANTS_DIRECT, sc_id, tf, 0u32, 0u32, 0u128, 0u32, off, sc_id)
        }
        Some((sc, off, Encoding::Niche { untagged, lo, hi, start })) => {
            let sc_id = export_scalar(builder, sc);
            let tf = offsets.iter().position(|&o| o == off).unwrap_or_else(|| {
                let idx = offsets.len();
                offsets.push(off);
                idx
            }) as u32;
            (schema::VARIANTS_NICHE, sc_id, tf, lo, hi, start, untagged, off, sc_id)
        }
    };
    let row = builder.rows(ExportSection::LayTy);
    builder.push_u32(ExportSection::LayTy, ety);
    builder.push(ExportSection::LaySize, lay.size as u128);
    builder.push_u8(ExportSection::LayAlign, align_pow);
    builder.push_u8(ExportSection::LayRepr, repr_code);
    builder.push_u32(ExportSection::LayScA, sc_a);
    builder.push_u32(ExportSection::LayScB, sc_b);
    builder.push_u8(
        ExportSection::LayFields,
        if offsets.is_empty() {
            schema::FIELDS_PRIMITIVE
        } else {
            schema::FIELDS_ARBITRARY
        },
    );
    builder.open(ExportSection::LayFieldStart);
    for (idx, &off) in offsets.iter().enumerate() {
        builder.push(ExportSection::FieldOffset, off as u128);
        builder.push_u32(ExportSection::FieldMemIndex, idx as u32);
    }
    builder.push_u8(ExportSection::LayVariants, var_kind);
    builder.push_u32(ExportSection::LayVariantIndex, lay.variant);
    builder.push_u32(ExportSection::LayTag, tag_sc);
    builder.push_u32(ExportSection::LayTagField, tag_field);
    builder.push_u32(ExportSection::LayNicheLo, niche_lo);
    builder.push_u32(ExportSection::LayNicheHi, niche_hi);
    builder.push_u128(ExportSection::LayNicheStart, niche_start);
    builder.push_u32(ExportSection::LayUntagged, untagged);
    builder.open(ExportSection::LayVariantStart);
    for vr in variant_rows {
        builder.push_u32(ExportSection::VariantLayout, vr);
    }
    builder.push(ExportSection::LayNicheOffset, niche_off as u128);
    builder.push_u32(ExportSection::LayNicheScalar, niche_sc);
    builder.push_u8(ExportSection::LayFlags, lay.flags.unwrap_or(0));
    if ety == NONE {
        memo.insert(lay_id, row);
    }
    row
}

fn export_ty(world: &World, builder: &mut ExportBuilder, def_map: &[u32], erased_region: u32, ty: Ty, memo: &mut FastMap<Ty, u32>) -> u32 {
    if let Some(&existing) = memo.get(&ty) {
        return existing;
    }
    let empty_list = builder.list(&[]);
    let id = match world.tys.kind(ty) {
        K::Bool => builder.ty(schema::Ty::Bool, 0, 0, 0, empty_list),
        K::Char => builder.ty(schema::Ty::Char, 0, 0, 0, empty_list),
        K::Isize => builder.ty(schema::Ty::Int, schema::INT_ISIZE, 0, 0, empty_list),
        K::I8 => builder.ty(schema::Ty::Int, schema::INT_I8, 0, 0, empty_list),
        K::I16 => builder.ty(schema::Ty::Int, schema::INT_I16, 0, 0, empty_list),
        K::I32 => builder.ty(schema::Ty::Int, schema::INT_I32, 0, 0, empty_list),
        K::I64 => builder.ty(schema::Ty::Int, schema::INT_I64, 0, 0, empty_list),
        K::I128 => builder.ty(schema::Ty::Int, schema::INT_I128, 0, 0, empty_list),
        K::Usize => builder.ty(schema::Ty::Uint, schema::INT_ISIZE, 0, 0, empty_list),
        K::U8 => builder.ty(schema::Ty::Uint, schema::INT_I8, 0, 0, empty_list),
        K::U16 => builder.ty(schema::Ty::Uint, schema::INT_I16, 0, 0, empty_list),
        K::U32 => builder.ty(schema::Ty::Uint, schema::INT_I32, 0, 0, empty_list),
        K::U64 => builder.ty(schema::Ty::Uint, schema::INT_I64, 0, 0, empty_list),
        K::U128 => builder.ty(schema::Ty::Uint, schema::INT_I128, 0, 0, empty_list),
        K::F32 => builder.ty(schema::Ty::Float, schema::FLOAT_F32, 0, 0, empty_list),
        K::F64 => builder.ty(schema::Ty::Float, schema::FLOAT_F64, 0, 0, empty_list),
        K::Str => builder.ty(schema::Ty::Str, 0, 0, 0, empty_list),
        K::Never => builder.ty(schema::Ty::Never, 0, 0, 0, empty_list),
        K::Ref | K::RefMut => {
            let inner = export_ty(world, builder, def_map, erased_region, world.tys.inner(ty), memo);
            let mutbl = u32::from(world.tys.kind(ty) == K::RefMut);
            builder.ty(schema::Ty::Ref, inner, mutbl, erased_region, empty_list)
        }
        K::Ptr | K::PtrMut => {
            let inner = export_ty(world, builder, def_map, erased_region, world.tys.inner(ty), memo);
            let mutbl = u32::from(world.tys.kind(ty) == K::PtrMut);
            builder.ty(schema::Ty::RawPtr, inner, mutbl, 0, empty_list)
        }
        K::Slice => {
            let inner = export_ty(world, builder, def_map, erased_region, world.tys.inner(ty), memo);
            builder.ty(schema::Ty::Slice, inner, 0, 0, empty_list)
        }
        K::Array => {
            let elem = export_ty(world, builder, def_map, erased_region, world.tys.inner(ty), memo);
            let usize_ty = builder.ty(schema::Ty::Uint, schema::INT_ISIZE, 0, 0, empty_list);
            let len_k = builder.konst(schema::Const::Leaf, usize_ty, 0, empty_list, world.tys.b(ty) as u128);
            builder.ty(schema::Ty::Array, elem, len_k, 0, empty_list)
        }
        K::ArrayConst => {
            let elem = export_ty(world, builder, def_map, erased_region, world.tys.inner(ty), memo);
            let usize_ty = builder.ty(schema::Ty::Uint, schema::INT_ISIZE, 0, 0, empty_list);
            let len_ty = Ty(world.tys.b(ty));
            let len_k = match world.tys.kind(len_ty) {
                K::ConstInt => builder.konst(schema::Const::Leaf, usize_ty, 0, empty_list, world.tys.a(len_ty) as u128),
                K::Param => {
                    let idx = world.tys.a(len_ty);
                    let pname = builder.str(&format!("N{idx}"));
                    builder.konst(schema::Const::Param, idx, pname, empty_list, 0)
                }
                _ => builder.konst(schema::Const::Error, 0, 0, empty_list, 0),
            };
            builder.ty(schema::Ty::Array, elem, len_k, 0, empty_list)
        }
        K::Tuple => {
            let args: Vec<u32> = world
                .tys
                .args_of(ty)
                .to_vec()
                .into_iter()
                .map(|a| schema::tagged(schema::TAG_TY, export_ty(world, builder, def_map, erased_region, a, memo)))
                .collect();
            let list = builder.list(&args);
            builder.ty(schema::Ty::Tuple, 0, 0, 0, list)
        }
        K::Adt => {
            let def = world.tys.a(ty) as usize;
            let drow = def_map.get(def).copied().unwrap_or(NONE);
            let args: Vec<u32> = world
                .tys
                .args_of(ty)
                .to_vec()
                .into_iter()
                .map(|a| match world.tys.kind(a) {
                    K::Region => schema::tagged(schema::TAG_REGION, erased_region),
                    K::ConstInt => {
                        let usize_ty = builder.ty(schema::Ty::Uint, schema::INT_ISIZE, 0, 0, empty_list);
                        let k = builder.konst(schema::Const::Leaf, usize_ty, 0, empty_list, world.tys.a(a) as u128);
                        schema::tagged(schema::TAG_CONST, k)
                    }
                    _ => schema::tagged(schema::TAG_TY, export_ty(world, builder, def_map, erased_region, a, memo)),
                })
                .collect();
            let list = builder.list(&args);
            builder.ty(schema::Ty::Adt, drow, 0, 0, list)
        }
        K::FnDef => {
            let def = world.tys.a(ty) as usize;
            let drow = def_map.get(def).copied().unwrap_or(NONE);
            let args: Vec<u32> = world
                .tys
                .args_of(ty)
                .to_vec()
                .into_iter()
                .map(|a| schema::tagged(schema::TAG_TY, export_ty(world, builder, def_map, erased_region, a, memo)))
                .collect();
            let list = builder.list(&args);
            builder.ty(schema::Ty::FnDef, drow, 0, 0, list)
        }
        K::FnPtr => {
            let raw_args: Vec<Ty> = world.tys.args_of(ty).to_vec();
            let abi_str = builder.str("Rust");
            let args: Vec<u32> = raw_args
                .into_iter()
                .map(|a| schema::tagged(schema::TAG_TY, export_ty(world, builder, def_map, erased_region, a, memo)))
                .collect();
            let list = builder.list(&args);
            builder.ty(schema::Ty::FnPtr, 0, 0, abi_str, list)
        }
        K::Alias => {
            let def = world.tys.a(ty) as usize;
            let drow = def_map.get(def).copied().unwrap_or(NONE);
            let args: Vec<u32> = world
                .tys
                .args_of(ty)
                .to_vec()
                .into_iter()
                .map(|a| schema::tagged(schema::TAG_TY, export_ty(world, builder, def_map, erased_region, a, memo)))
                .collect();
            let list = builder.list(&args);
            builder.ty(schema::Ty::Alias, schema::ALIAS_PROJECTION, drow, 0, list)
        }
        K::Param => {
            let idx = world.tys.a(ty);
            let pname = builder.str(&format!("T{idx}"));
            builder.ty(schema::Ty::Param, idx, pname, 0, empty_list)
        }
        K::Dyn => builder.ty(schema::Ty::Dynamic, erased_region, 0, 0, empty_list),
        K::Foreign => {
            let def = world.tys.a(ty) as usize;
            let drow = def_map.get(def).copied().unwrap_or(NONE);
            builder.ty(schema::Ty::Foreign, drow, 0, 0, empty_list)
        }
        _ => builder.ty(schema::Ty::Error, 0, 0, 0, empty_list),
    };
    memo.insert(ty, id);
    id
}
