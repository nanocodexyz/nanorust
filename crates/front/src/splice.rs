use crate::check::{Cx, Typeck};
use crate::collect::{Items, SourceFile, collect, lower_signatures};
use crate::import::{ImportStats, import_local};
use crate::lower::{Ctx, FnAbi, Lower};
use crate::ty::Ty;
use crate::world::{DefKind, World};
use crate::{Error, R};
use nanorust_ir::{Body, DataId, FuncId, InstData, Linkage, Module, Signature, Visibility};
use std::collections::HashMap;

pub struct Splice {
    pub module: Module,
    pub bodies: HashMap<String, FuncId>,
    pub refused: Vec<(String, Error)>,
    pub stats: ImportStats,
}

pub fn splice_crate(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str) -> Option<SourceFile>,
    record: &'static [u8],
    deps: Vec<&'static [u8]>,
    panic_symbols: HashMap<String, (String, Signature)>,
    overflow_checks: bool,
) -> R<Splice> {
    let mut world = World::new();
    world.overflow_checks = overflow_checks;
    world.panic_symbols = panic_symbols;
    crate::import::load(&mut world, record, deps).map_err(|_| Error::Unsupported("export record", u32::MAX))?;
    let mut items = Items::default();
    let root_node = root.file.ast.root();
    items.files.push(root);
    collect(&mut world, &mut items, 0, root_node, 0, load)?;
    lower_signatures(&mut world, &mut items)?;
    let stats = import_local(&mut world).map_err(|_| Error::Unsupported("export record", u32::MAX))?;
    let mut checked: Vec<Typeck> = Vec::new();
    let mut refused = Vec::new();
    for (def, error) in std::mem::take(&mut items.signature_errors) {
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
    for def in items.bodies.clone() {
        let mut cx = Cx::new(&mut world, &items, def);
        match cx.check_fn() {
            Ok(()) => checked.push(cx.t),
            Err(error) => refused.push((world.path(def), error)),
        }
    }
    let mut module = Module::new();
    let mut ctx = Ctx {
        fns: HashMap::new(),
        imports: HashMap::new(),
        datas: HashMap::new(),
        location_datas: HashMap::new(),
        file_names: items.files.iter().map(|file| file.path.clone()).collect(),
    };
    let unit = crate::ty::Tys::UNIT;
    let mut entries: Vec<(u32, u32)> = world
        .monos
        .iter()
        .filter(|((_, args), _)| *args == unit)
        .map(|((def, _), mono)| (*def, *mono))
        .collect();
    entries.sort();
    for (def, mono) in entries {
        if !matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn) {
            continue;
        }
        let mono = world.mono[mono as usize].clone();
        let func = module.declare_func(&mono.symbol, mono.sig.clone(), Linkage::Import, Visibility::Default);
        ctx.fns.insert(
            def,
            FnAbi {
                can_unwind: mono.can_unwind,
                func,
                args: mono.args.clone(),
                ret: mono.ret,
                sig: mono.sig.clone(),
                arg_casts: mono.arg_casts.clone(),
                ret_cast: mono.ret_cast.clone(),
            },
        );
    }
    let mut bodies = HashMap::new();
    let mut instances: Vec<(u32, Ty, u32)> = world
        .monos
        .iter()
        .filter(|((_, args), _)| *args != crate::ty::Tys::UNIT)
        .map(|((def, args), mono)| (*def, *args, *mono))
        .collect();
    instances.sort();
    for t in &checked {
        let file = items.def_file[&t.def];
        let src = items.files[file as usize].src();
        let path = world.path(t.def);
        let mut jobs: Vec<(FnAbi, Vec<Ty>)> = Vec::new();
        if world.def_params[t.def as usize] == 0 {
            match ctx.fns.get(&t.def).cloned() {
                Some(abi) => jobs.push((abi, Vec::new())),
                None => {
                    refused.push((path.clone(), Error::Unsupported("fn without a mono item in the export", u32::MAX)));
                    continue;
                }
            }
        } else {
            for (def, args, mono) in &instances {
                if *def != t.def || !world.mono[*mono as usize].local {
                    continue;
                }
                let mono = world.mono[*mono as usize].clone();
                let func = match module.func_by_name(&mono.symbol) {
                    Some(func) => func,
                    None => module.declare_func(&mono.symbol, mono.sig.clone(), Linkage::Import, Visibility::Default),
                };
                let abi = FnAbi {
                    can_unwind: mono.can_unwind,
                    func,
                    args: mono.args.clone(),
                    ret: mono.ret,
                    sig: mono.sig.clone(),
                    arg_casts: mono.arg_casts.clone(),
                    ret_cast: mono.ret_cast.clone(),
                };
                jobs.push((abi, world.tys.args_of(*args).to_vec()));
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
            match Lower::instance(&mut world, src, t, &mut module, &mut ctx, abi.clone(), subst).and_then(|lower| lower.lower_fn()) {
                Ok(body) => {
                    module.funcs[abi.func.index()].body = Some(body);
                    module.funcs[abi.func.index()].linkage = Linkage::Export;
                    bodies.insert(module.funcs[abi.func.index()].name.clone(), abi.func);
                }
                Err(error) => refused.push((path.clone(), error)),
            }
        }
    }
    let mut verified = HashMap::new();
    for (name, func) in bodies {
        match nanorust_ir::verify_function(&module, func) {
            Ok(()) => {
                verified.insert(name, func);
            }
            Err(_) => refused.push((name, Error::Unsupported("front end produced IR that does not verify", u32::MAX))),
        }
    }
    for (path, error) in refused.iter_mut() {
        let node = error.node();
        let Some(def) = items.bodies.iter().copied().find(|def| world.path(*def) == *path) else {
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
    Ok(Splice {
        module,
        bodies: verified,
        refused,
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
    let mut funcs: HashMap<FuncId, FuncId> = HashMap::new();
    let mut datas: HashMap<DataId, DataId> = HashMap::new();
    for inst in body.insts.iter_mut() {
        match inst {
            InstData::FuncAddr { func } => *func = map_func(src, dst, &mut funcs, *func),
            InstData::Call { callee, .. } | InstData::Invoke { callee, .. } => match callee {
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

fn map_func(src: &Module, dst: &mut dyn Sink, funcs: &mut HashMap<FuncId, FuncId>, func: FuncId) -> FuncId {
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
    datas: &mut HashMap<DataId, DataId>,
    funcs: &mut HashMap<FuncId, FuncId>,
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
