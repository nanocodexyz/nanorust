use crate::check::{CheckScratch, Cx, Typeck};
use crate::collect::{Items, SourceFile, collect, lower_signatures};
use crate::import::{ImportStats, import_local};
use crate::lower::{Ctx, FnAbi, Lower, LowerScratch};
use crate::ty::Ty;
use crate::world::{DefKind, World};
use crate::{Error, R};
use nanorust_ir::{Body, DataId, FuncId, InstData, Linkage, Module, Signature, Visibility};
use nanorust_syntax::crate_table::{FILE_KEY, Sources, Table};
use std::collections::{BTreeMap, BTreeSet};

pub struct Splice {
    pub module: Module,
    pub bodies: BTreeMap<String, FuncId>,
    pub keys: BTreeMap<String, String>,
    pub refused: Vec<(String, Error)>,
    pub stats: ImportStats,
    pub phases: Vec<(&'static str, std::time::Instant, f64)>,
}

fn lap(phases: &mut Vec<(&'static str, std::time::Instant, f64)>, name: &'static str) {
    let now = std::time::Instant::now();
    let ms = (now - phases[phases.len() - 1].1).as_secs_f64() * 1e3;
    phases.push((name, now, ms));
}

pub struct DiskSources;

impl Sources for DiskSources {
    fn read(&mut self, path: &str) -> Option<Vec<u8>> {
        std::fs::read(path).ok()
    }

    fn exists(&mut self, path: &str) -> bool {
        std::path::Path::new(path).is_file()
    }
}

fn read_raw(sources: &mut dyn Sources, path: &str, edition: nanorust_syntax::Edition) -> Option<SourceFile> {
    let text = String::from_utf8(sources.read(path)?).ok()?;
    crate::program::parse_edition(path, text, edition).ok()
}

fn read_source(
    sources: &mut dyn Sources,
    path: &str,
    edition: nanorust_syntax::Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
    only_fns: Option<&BTreeSet<&str>>,
    library: Option<&nanorust_syntax::expand::Library>,
) -> Option<SourceFile> {
    let text = String::from_utf8(sources.read(path)?).ok()?;
    let raw_hash = crate::program::source_kernel_hash(&text);
    let pre = if text.contains("macro_rules!") || library.is_some_and(|lib| lib.any_invoked_in(&text)) {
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
        match nanorust_syntax::expand::expand_with(&text, &options) {
            Ok(exp) => {
                if exp.source.contains("__nanorust_format_args__") {
                    exp.source.replace("__nanorust_format_args__", "format_args!")
                } else {
                    exp.source
                }
            }
            _ => text,
        }
    } else {
        text
    };
    let (source, file) = match only_fns {
        Some(fns) => crate::macros::expand_only(&pre, path, edition, overflow_checks, cfg, fns),
        None => crate::macros::expand(&pre, path, edition, overflow_checks, cfg),
    };
    Some(SourceFile {
        path: path.to_string(),
        source,
        file,
        raw_hash,
    })
}

pub struct Target {
    pub record: &'static [u8],
    pub deps: Vec<&'static [u8]>,
    pub panic_symbols: BTreeMap<String, (String, Signature)>,
    pub overflow_checks: bool,
    pub cfg: Option<Vec<(String, Option<String>)>>,
}

pub fn compile_bodies(table: &Table, sources: &mut dyn Sources, target: Target, only: Option<&BTreeSet<String>>) -> R<Splice> {
    compile_bodies_with_upstream(table, sources, target, Vec::new(), only)
}

pub fn compile_bodies_with_upstream(
    table: &Table,
    sources: &mut dyn Sources,
    target: Target,
    upstream_shard_dirs: Vec<std::path::PathBuf>,
    only: Option<&BTreeSet<String>>,
) -> R<Splice> {
    let mut files: BTreeMap<&str, &str> = BTreeMap::new();
    for entry in &table.entries {
        let Some(prefix) = entry.key.strip_suffix(FILE_KEY) else { continue };
        let Some(file) = table.files.get(entry.file as usize).filter(|file| file.present) else {
            continue;
        };
        files.entry(prefix).or_insert(&file.path);
    }
    let edition = table.edition;
    let overflow = target.overflow_checks;
    let cfg = target.cfg.clone();
    let expand_files: Option<BTreeSet<&str>> = only.map(|set| {
        let mut out = BTreeSet::new();
        for entry in &table.entries {
            if set.contains(&entry.key)
                && let Some(file) = table.files.get(entry.file as usize)
                && file.present
            {
                out.insert(file.path.as_str());
            }
        }
        out
    });
    let fallback_expand = only.is_some_and(|set| !set.is_empty()) && expand_files.as_ref().is_some_and(BTreeSet::is_empty);
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    let root_dir = std::path::Path::new(&table.root).parent();
    for file in &table.files {
        if !file.present {
            continue;
        }
        let Some(bytes) = sources.read(&file.path) else {
            continue;
        };
        let Ok(text) = std::str::from_utf8(&bytes) else {
            continue;
        };
        if !text.contains("macro_rules!") {
            continue;
        }
        let rel = root_dir
            .and_then(|dir| std::path::Path::new(&file.path).strip_prefix(dir).ok())
            .and_then(|p| p.to_str())
            .unwrap_or(&file.path);
        let module = nanorust_syntax::expand::module_of(rel);
        macro_lib.add_crate_source_edition("crate", &module, text, edition);
    }
    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let only_fn_names: Option<BTreeSet<&str>> = only.map(|set| set.iter().map(|k| crate::collect::key_item_name(k)).collect());
    let root_expand = fallback_expand || expand_files.as_ref().is_none_or(|f| f.contains(table.root.as_str()));
    let root = if root_expand {
        read_source(
            sources,
            &table.root,
            edition,
            overflow,
            cfg.as_deref(),
            only_fn_names.as_ref(),
            lib_ref,
        )
    } else {
        read_raw(sources, &table.root, edition)
    }
    .ok_or(Error::Unsupported("crate root not readable", u32::MAX))?;
    let mut load = |_: &str, _: &str, prefix: &str| {
        let path = files.get(prefix)?;
        let do_expand = fallback_expand
            || expand_files.as_ref().is_none_or(|f| f.contains(*path))
            || only.is_some_and(|set| set.iter().any(|k| !prefix.is_empty() && k.starts_with(prefix)));
        if do_expand {
            read_source(sources, path, edition, overflow, cfg.as_deref(), only_fn_names.as_ref(), lib_ref)
        } else {
            read_raw(sources, path, edition)
        }
    };
    splice_crate_with_upstream(root, &mut load, target, upstream_shard_dirs, only)
}

pub fn splice_crate(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    target: Target,
    only: Option<&BTreeSet<String>>,
) -> R<Splice> {
    splice_crate_with_upstream(root, load, target, Vec::new(), only)
}

pub fn splice_crate_with_upstream(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    target: Target,
    upstream_shard_dirs: Vec<std::path::PathBuf>,
    only: Option<&BTreeSet<String>>,
) -> R<Splice> {
    let mut phases = vec![("start", std::time::Instant::now(), 0.0)];
    let mut world = World::new();
    world.overflow_checks = target.overflow_checks;
    world.panic_symbols = std::sync::Arc::new(target.panic_symbols);
    world.ext.upstream_shard_dirs = std::sync::Arc::new(upstream_shard_dirs);
    crate::import::load(&mut world, target.record, target.deps).map_err(|_| Error::Unsupported("export record", u32::MAX))?;
    lap(&mut phases, "load records");
    let mut items = Items {
        cfg: target.cfg,
        lazy_only: only.cloned(),
        ..Items::default()
    };
    let root_node = root.file.ast.root();
    items.push_file(root, String::new());
    collect(&mut world, &mut items, 0, root_node, 0, load)?;
    lap(&mut phases, "collect");
    lower_signatures(&mut world, &mut items)?;
    lap(&mut phases, "signatures");
    let stats = import_local(&mut world).map_err(|_| Error::Unsupported("export record", u32::MAX))?;
    lap(&mut phases, "import local");
    let mut checked: Vec<Typeck> = Vec::new();
    let mut refused = Vec::new();
    let only_names: Option<BTreeSet<&str>> = only.map(|set| set.iter().map(|key| crate::collect::key_item_name(key)).collect());
    let wanted = |world: &World, items: &Items, def: u32| match only {
        Some(only) => {
            only_names.as_ref().is_none_or(|names| names.contains(world.name(def)))
                && items.def_key(world, def).is_some_and(|key| only.contains(&key))
        }
        None => true,
    };
    for (def, error) in std::mem::take(&mut items.signature_errors) {
        if !wanted(&world, &items, def) {
            continue;
        }
        let mut label = format!("signature of {}", world.path(def));
        let file = items.def_file[&def];
        let src = items.files[file as usize].src();
        let node = error.node();
        if (node as usize) < src.ast.kind.len() && src.lo(node) < src.hi(node) {
            let start = src.tokens.start[src.lo(node) as usize] as usize;
            let end = src.tokens.end[src.hi(node) as usize - 1] as usize;
            let snippet: String = src.source[start..end].chars().take(48).collect();
            label.push_str(&format!(" [{snippet}]"));
        }
        refused.push((label, error));
    }
    let mut check_scratch = CheckScratch::default();
    for def in items.bodies.clone() {
        if !wanted(&world, &items, def) {
            continue;
        }
        let mut cx = Cx::new_with_scratch(&mut world, &items, def, check_scratch);
        let res = cx.check_fn();
        let (t, s) = cx.into_parts();
        check_scratch = s;
        match res {
            Ok(()) => checked.push(t),
            Err(error) => refused.push((world.path(def), error)),
        }
    }
    lap(&mut phases, "check");
    let mut module = Module::new();
    let mut ctx = Ctx::new(items.files.iter().map(|file| file.path.clone()).collect());
    let unit = crate::ty::Tys::UNIT;
    for t in &checked {
        if world.def_params[t.def as usize] != 0 || !matches!(world.kind(t.def), DefKind::Fn | DefKind::AssocFn) {
            continue;
        }
        let Some(mono) = world.ext_mono(t.def, unit) else { continue };
        let mono = world.mono[mono as usize].clone();
        let func = match module.func_by_name(&mono.symbol) {
            Some(func) => func,
            None => module.declare_func(&mono.symbol, mono.sig.clone(), Linkage::Import, Visibility::Default),
        };
        ctx.fns.insert(
            t.def,
            std::sync::Arc::new(FnAbi {
                can_unwind: mono.can_unwind,
                func,
                args: mono.args.clone(),
                ret: mono.ret,
                sig: mono.sig.clone(),
                arg_casts: mono.arg_casts.clone(),
                ret_cast: mono.ret_cast.clone(),
            }),
        );
    }
    lap(&mut phases, "declare");
    let mut bodies = BTreeMap::new();
    let mut keys = BTreeMap::new();
    let mut lower_scratch = LowerScratch::default();
    for t in &checked {
        let file = items.def_file[&t.def];
        let src = items.files[file as usize].src();
        let path = world.path(t.def);
        let mut jobs: Vec<(std::sync::Arc<FnAbi>, Vec<Ty>)> = Vec::new();
        if world.def_params[t.def as usize] == 0 {
            match ctx.fns.get(&t.def).cloned() {
                Some(abi) => jobs.push((abi, Vec::new())),
                None => {
                    refused.push((path.clone(), Error::Unsupported("fn without a mono item in the export", u32::MAX)));
                    continue;
                }
            }
        } else {
            for (args, mono) in world.local_instances(t.def) {
                let mono = world.mono[mono as usize].clone();
                let func = match module.func_by_name(&mono.symbol) {
                    Some(func) => func,
                    None => module.declare_func(&mono.symbol, mono.sig.clone(), Linkage::Import, Visibility::Default),
                };
                let abi = std::sync::Arc::new(FnAbi {
                    can_unwind: mono.can_unwind,
                    func,
                    args: mono.args.clone(),
                    ret: mono.ret,
                    sig: mono.sig.clone(),
                    arg_casts: mono.arg_casts.clone(),
                    ret_cast: mono.ret_cast.clone(),
                });
                jobs.push((abi, world.tys.args_of(args).to_vec()));
            }
            if jobs.is_empty() {
                refused.push((
                    path.clone(),
                    Error::Unsupported("generic fn without instances in the export", u32::MAX),
                ));
                continue;
            }
        }
        for (abi, subst) in jobs {
            let l = Lower::instance_with_scratch(&mut world, src, t, &mut module, &mut ctx, abi.clone(), subst, &mut lower_scratch);
            match l.lower_fn_with_scratch(&mut lower_scratch) {
                Ok(body) => {
                    module.funcs[abi.func].body = Some(body);
                    module.funcs[abi.func].linkage = Linkage::Export;
                    let name = module.func(abi.func).name.clone();
                    if let Some(key) = items.def_key(&world, t.def) {
                        keys.insert(name.clone(), key);
                    }
                    bodies.insert(name, abi.func);
                }
                Err(error) => {
                    refused.push((path.clone(), error));
                }
            }
        }
    }
    lap(&mut phases, "lower");
    let mut verified = BTreeMap::new();
    let mut verify_scratch = nanorust_ir::VerifyScratch::default();
    for (name, func) in bodies {
        match nanorust_ir::verify_function_scratch(&module, func, &mut verify_scratch) {
            Ok(()) => {
                verified.insert(name, func);
            }
            Err(_) => {
                keys.remove(&name);
                refused.push((name, Error::Unsupported("front end produced IR that does not verify", u32::MAX)))
            }
        }
    }
    lap(&mut phases, "verify");
    if !refused.is_empty() {
        let mut by_path: BTreeMap<String, u32> = BTreeMap::new();
        for def in items.bodies.iter().rev() {
            by_path.insert(world.path(*def), *def);
        }
        for (path, error) in refused.iter_mut() {
            let node = error.node();
            let Some(&def) = by_path.get(path.as_str()) else {
                continue;
            };
            let file = items.def_file[&def];
            let src = items.files[file as usize].src();
            if (node as usize) < src.ast.kind.len() && src.lo(node) < src.hi(node) {
                let start = src.tokens.start[src.lo(node) as usize] as usize;
                let end = src.tokens.end[src.hi(node) as usize - 1] as usize;
                let snippet: String = src.source[start..end]
                    .chars()
                    .take(48)
                    .map(|c| if c == '\n' { ' ' } else { c })
                    .collect();
                path.push_str(&format!(" [{snippet}]"));
            }
        }
        refused.sort_by(|a, b| a.0.cmp(&b.0));
    }
    lap(&mut phases, "refusals");
    Ok(Splice {
        module,
        bodies: verified,
        keys,
        refused,
        phases,
        stats,
    })
}

pub trait Sink {
    fn func(&mut self, name: &str, sig: &Signature) -> FuncId;
    fn data(&mut self, data: nanorust_ir::Data) -> DataId;
    fn sig(&mut self, sig: &Signature) -> nanorust_ir::SigId;
}

impl Sink for Module {
    fn func(&mut self, name: &str, sig: &Signature) -> FuncId {
        match self.func_by_name(name) {
            Some(found) => found,
            None => self.declare_func(name, sig.clone(), Linkage::Import, Visibility::Default),
        }
    }

    fn data(&mut self, data: nanorust_ir::Data) -> DataId {
        match self.data_by_name(&data.name) {
            Some(found) => found,
            None => self.declare_data(data),
        }
    }

    fn sig(&mut self, sig: &Signature) -> nanorust_ir::SigId {
        self.add_sig(sig.clone())
    }
}

pub fn transplant(src: &Module, func: FuncId, dst: &mut dyn Sink, prefix: &str) -> Body {
    let mut body = src.func(func).body.clone().expect("a spliced function has a body");
    let mut funcs: BTreeMap<FuncId, FuncId> = BTreeMap::new();
    let mut datas: BTreeMap<DataId, DataId> = BTreeMap::new();
    for inst in body.insts.iter_mut() {
        match inst {
            InstData::FuncAddr { func } => *func = map_func(src, dst, &mut funcs, *func),
            InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                nanorust_ir::Callee::Direct(func) => *func = map_func(src, dst, &mut funcs, *func),
                nanorust_ir::Callee::Indirect(sig) => *sig = dst.sig(src.sig(*sig)),
            },
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                *data = map_data(src, dst, &mut datas, &mut funcs, *data, prefix)
            }
            _ => {}
        }
    }
    body
}

fn map_func(src: &Module, dst: &mut dyn Sink, funcs: &mut BTreeMap<FuncId, FuncId>, func: FuncId) -> FuncId {
    if let Some(found) = funcs.get(&func) {
        return *found;
    }
    let source = src.func(func);
    let mapped = dst.func(&source.name, &source.sig);
    funcs.insert(func, mapped);
    mapped
}

fn map_data(
    src: &Module,
    dst: &mut dyn Sink,
    datas: &mut BTreeMap<DataId, DataId>,
    funcs: &mut BTreeMap<FuncId, FuncId>,
    data: DataId,
    prefix: &str,
) -> DataId {
    if let Some(found) = datas.get(&data) {
        return *found;
    }
    let mut copy = src.data(data).clone();
    if copy.linkage == Linkage::Local {
        copy.name = format!("{prefix}.{}", copy.name);
    }
    if let Some(nanorust_ir::DataInit::Alias(target)) = copy.init {
        let mapped = map_data(src, dst, datas, funcs, target, prefix);
        copy.init = Some(nanorust_ir::DataInit::Alias(mapped));
    }
    if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &copy.init {
        let targets: Vec<nanorust_ir::SymbolRef> = relocs.iter().map(|reloc| reloc.target).collect();
        let mut mapped = Vec::new();
        for target in targets {
            mapped.push(match target {
                nanorust_ir::SymbolRef::Func(func) => nanorust_ir::SymbolRef::Func(map_func(src, dst, funcs, func)),
                nanorust_ir::SymbolRef::Data(inner) => nanorust_ir::SymbolRef::Data(map_data(src, dst, datas, funcs, inner, prefix)),
            });
        }
        if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &mut copy.init {
            for (reloc, target) in relocs.iter_mut().zip(mapped) {
                reloc.target = target;
            }
        }
    }
    let id = dst.data(copy);
    datas.insert(data, id);
    id
}
