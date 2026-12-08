use crate::check::{CheckScratch, Cx, Typeck};
use crate::collect::{Items, SourceFile, collect, lower_signatures};
use crate::lower::{Ctx, FnAbi, Lower, LowerScratch, cold_fn_symbol, fn_abi};
use crate::world::{DefKind, World};
use crate::{Error, R};
use nanorust_ir::{Linkage, Module, Signature, Visibility};
use std::collections::{BTreeMap, HashMap};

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
    pub bodies: usize,
    pub checked: usize,
    pub lowered: usize,
    pub monomorphized: usize,
    pub unresolved_extern_calls: usize,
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
            Ok(exp) if !exp.source.contains("__nanorust_format_args") => exp.source,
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
        for mut dep in config.workspace_deps {
            let dep_name = world.syms.intern(&dep.name);
            let dep_root = world.add_def(DefKind::Crate, dep_name, crate::world::NONE, crate::world::NONE);
            world.workspace_crates.insert(dep_name, dep_root);
            let dep_root_node = dep.root.file.ast.root();
            let dep_file_idx = items.files.len() as u32;
            items.push_file(dep.root, String::new());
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
                        return Some(sf);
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
            world.install_impls_by_self_index(pool, ranges);
        }
        let t2 = std::time::Instant::now();
        if let Err(e) = lower_signatures(&mut world, &mut items) {
            sig_err = Some(e);
            return;
        }
        timings.signatures_ns = t2.elapsed().as_nanos() as u64;
        signature_errors = items.signature_errors.iter().filter(|(d, _)| *d < local_defs_end).count();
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
                Err(error) => refused.push((world.path(def), error)),
            }
        }
        timings.check_ns = t3.elapsed().as_nanos() as u64;
    });
    if let Some(e) = collect_err {
        return Err(e);
    }
    let opaque_owners: Vec<u32> = world.opaque_owner.values().copied().collect();
    for owner in opaque_owners {
        let idx = owner as usize;
        if checked_map.get(idx).and_then(|o| o.as_ref()).is_none() && items.def_file.contains_key(&owner) {
            let mut cx = Cx::new_with_scratch(&mut world, &items, owner, check_scratch);
            let res = cx.check_fn();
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
    ctx.allow_extern_import = true;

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
    let mut lower_scratch = LowerScratch::default();
    let mut to_verify: Vec<(nanorust_ir::FuncId, u32, u8)> = Vec::with_capacity(checked_count);
    for (idx, slot) in checked_map.iter().enumerate() {
        let Some(t) = slot.as_ref() else {
            continue;
        };
        let def = idx as u32;
        if world.def_params[idx] != 0 {
            continue;
        }
        let Some(abi) = ctx.fns.get(&def).cloned() else {
            refused.push((world.path(def), Error::Unsupported("fn without an ABI", u32::MAX)));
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
            }
        }
    }
    timings.lower_ns = t5.elapsed().as_nanos() as u64;

    let t6 = std::time::Instant::now();
    let mut monomorphized = 0usize;
    let mut per_def_instances: nanorust_ir::FastMap<u32, usize> = nanorust_ir::FastMap::default();
    let mut cursor = 0usize;
    while cursor < ctx.mono_queue.len() {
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
            let res = cx.check_fn();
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
                refused.push((world.path(def), error));
            }
        }
    }
    timings.mono_ns = t6.elapsed().as_nanos() as u64;

    let tv_end = std::time::Instant::now();
    let mut closure_ab: Vec<(u32, std::rc::Rc<FnAbi>)> = ctx
        .closure_fns
        .iter()
        .map(|((id, _), abi)| (*id, std::rc::Rc::clone(abi)))
        .collect();
    closure_ab.sort_by_key(|(id, abi)| (*id, abi.func.index()));
    for (cid, abi) in closure_ab {
        if module.funcs[abi.func.index()].body.is_some() {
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
        refused.push((label, Error::Missing(msg)));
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
            bodies,
            checked,
            lowered,
            monomorphized,
            unresolved_extern_calls: ctx.unresolved_extern_calls,
            signature_errors,
            refused,
        },
        timings,
    ))
}
