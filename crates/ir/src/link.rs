use crate::entity::{DataId, FuncId, SigId};
use crate::function::Body;
use crate::hash::FastMap;
use crate::inst::{Callee, InstData};
use crate::module::{Data, Function, Linkage, Module, SymbolRef};
use std::fmt;

pub const LINK_MODULES_MAX: usize = 1 << 16;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LinkError {
    DuplicateDefinition { name: String },
    KindMismatch { name: String },
    TooManyModules { count: usize },
}

impl fmt::Display for LinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LinkError::DuplicateDefinition { name } => write!(f, "{name} is defined twice"),
            LinkError::KindMismatch { name } => write!(f, "{name} is both a function and data"),
            LinkError::TooManyModules { count } => write!(f, "{count} modules to link"),
        }
    }
}

impl std::error::Error for LinkError {}

fn unique_local(taken: &FastMap<String, ()>, name: &str, module: usize) -> String {
    if !taken.contains_key(name) {
        return name.to_string();
    }
    let mut attempt = 0usize;
    loop {
        let candidate = format!("{name}.lto{module}.{attempt}");
        if !taken.contains_key(&candidate) {
            return candidate;
        }
        attempt += 1;
    }
}

fn prefer(existing: Linkage, incoming: Linkage) -> Option<bool> {
    match (existing, incoming) {
        (_, Linkage::Import) => Some(false),
        (Linkage::Import, _) => Some(true),
        (Linkage::Weak, Linkage::Export) => Some(true),
        (Linkage::Weak, Linkage::Weak) | (Linkage::Export, Linkage::Weak) => Some(false),
        _ => None,
    }
}

pub fn link_modules(modules: &[Module]) -> Result<Module, LinkError> {
    link_modules_owned(modules.to_vec())
}

pub fn link_modules_owned(modules: Vec<Module>) -> Result<Module, LinkError> {
    link_modules_owned_threads(modules, 1)
}

pub const REMAP_CHUNK_FUNCTIONS: usize = 256;

type Moved = (usize, usize, Body);

fn remap_body(body: &mut Body, funcs: &[FuncId], datas: &[DataId], sigs: &[SigId]) {
    for inst in body.insts.iter_mut() {
        match inst {
            InstData::FuncAddr { func } => *func = funcs[func.index()],
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = datas[data.index()],
            InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => {
                *callee = match *callee {
                    Callee::Direct(func) => Callee::Direct(funcs[func.index()]),
                    Callee::Indirect(sig) => Callee::Indirect(sigs[sig.index()]),
                };
            }
            _ => {}
        }
    }
}

pub fn link_modules_owned_threads(modules: Vec<Module>, threads: usize) -> Result<Module, LinkError> {
    link(modules, threads, true)
}

pub fn link_linked_modules_owned(modules: Vec<Module>) -> Result<Module, LinkError> {
    link(modules, 1, false)
}

fn link(mut modules: Vec<Module>, threads: usize, imports_by_name: bool) -> Result<Module, LinkError> {
    assert!(threads >= 1);
    if modules.len() > LINK_MODULES_MAX {
        return Err(LinkError::TooManyModules { count: modules.len() });
    }
    let mut out = Module::new();
    let symbol_count: usize = modules.iter().map(|module| module.funcs.len() + module.datas.len()).sum();
    let mut names: FastMap<String, SymbolRef> = FastMap::with_capacity_and_hasher(symbol_count / 2, Default::default());
    let mut taken: FastMap<String, ()> = FastMap::with_capacity_and_hasher(symbol_count, Default::default());
    for module in &modules {
        for function in &module.funcs {
            if function.linkage != Linkage::Local {
                taken.insert(function.name.clone(), ());
            }
        }
        for data in &module.datas {
            if data.linkage != Linkage::Local {
                taken.insert(data.name.clone(), ());
            }
        }
    }
    let func_total: usize = modules.iter().map(|m| m.funcs.len()).sum();
    let data_total: usize = modules.iter().map(|m| m.datas.len()).sum();
    let sig_total: usize = modules.iter().map(|m| m.sigs.len()).sum();
    let mut func_map: Vec<FuncId> = Vec::with_capacity(func_total);
    let mut func_off: Vec<usize> = Vec::with_capacity(modules.len() + 1);
    func_off.push(0);
    let mut data_map: Vec<DataId> = Vec::with_capacity(data_total);
    let mut data_off: Vec<usize> = Vec::with_capacity(modules.len() + 1);
    data_off.push(0);
    out.funcs.reserve(func_total / 2);
    out.datas.reserve(data_total / 2);
    let mut func_source: Vec<Option<(usize, usize)>> = Vec::with_capacity(func_total / 2);
    let mut data_source: Vec<Option<(usize, usize)>> = Vec::with_capacity(data_total / 2);
    let mut func_order = Vec::new();
    for (module_index, module) in modules.iter_mut().enumerate() {
        let base = func_map.len();
        func_map.resize(base + module.funcs.len(), FuncId::new(0));
        func_order.clear();
        func_order.extend(0..module.funcs.len());
        if imports_by_name {
            func_order.sort_by_key(|&index| {
                let function = &module.funcs[index];
                (function.linkage == Linkage::Import).then_some(function.name.as_str())
            });
        }
        for &index in &func_order {
            let function = &mut module.funcs[index];
            if function.linkage == Linkage::Local {
                let name = if !taken.contains_key(&function.name) {
                    std::mem::take(&mut function.name)
                } else {
                    unique_local(&taken, &function.name, module_index)
                };
                let id = FuncId::new(out.funcs.len());
                out.funcs.push(Function {
                    name: name.clone(),
                    sig: std::mem::replace(&mut function.sig, crate::module::Signature::new(&[], &[])),
                    linkage: Linkage::Local,
                    visibility: function.visibility,
                    target_features: function.target_features,
                    inline: function.inline,
                    cold: function.cold,
                    body: None,
                });
                taken.insert(name, ());
                func_source.push(Some((module_index, index)));
                func_map[base + index] = id;
                continue;
            }
            match names.get(&function.name) {
                Some(SymbolRef::Func(id)) => {
                    let id = *id;
                    let existing = out.funcs[id.index()].linkage;
                    match prefer(existing, function.linkage) {
                        Some(true) => {
                            let slot = &mut out.funcs[id.index()];
                            slot.linkage = function.linkage;
                            slot.visibility = function.visibility;
                            slot.sig = std::mem::replace(&mut function.sig, crate::module::Signature::new(&[], &[]));
                            slot.target_features = function.target_features;
                            slot.inline = function.inline;
                            slot.cold = function.cold;
                            func_source[id.index()] = Some((module_index, index));
                        }
                        Some(false) => {}
                        None => {
                            return Err(LinkError::DuplicateDefinition {
                                name: std::mem::take(&mut function.name),
                            });
                        }
                    }
                    func_map[base + index] = id;
                }
                Some(SymbolRef::Data(_)) => {
                    return Err(LinkError::KindMismatch {
                        name: std::mem::take(&mut function.name),
                    });
                }
                None => {
                    let id = FuncId::new(out.funcs.len());
                    let name = std::mem::take(&mut function.name);
                    out.funcs.push(Function {
                        name: name.clone(),
                        sig: std::mem::replace(&mut function.sig, crate::module::Signature::new(&[], &[])),
                        linkage: function.linkage,
                        visibility: function.visibility,
                        target_features: function.target_features,
                        inline: function.inline,
                        cold: function.cold,
                        body: None,
                    });
                    names.insert(name, SymbolRef::Func(id));
                    func_source.push((function.linkage != Linkage::Import).then_some((module_index, index)));
                    func_map[base + index] = id;
                }
            }
        }
        func_off.push(func_map.len());
        for (index, data) in module.datas.iter_mut().enumerate() {
            if data.linkage == Linkage::Local {
                let name = if !taken.contains_key(&data.name) {
                    std::mem::take(&mut data.name)
                } else {
                    unique_local(&taken, &data.name, module_index)
                };
                let id = DataId::new(out.datas.len());
                out.datas.push(Data {
                    name: name.clone(),
                    linkage: Linkage::Local,
                    visibility: data.visibility,
                    align: data.align,
                    mutable: data.mutable,
                    tls: data.tls,
                    section: data.section.take(),
                    init: None,
                });
                taken.insert(name, ());
                data_source.push(Some((module_index, index)));
                data_map.push(id);
                continue;
            }
            match names.get(&data.name) {
                Some(SymbolRef::Data(id)) => {
                    let id = *id;
                    let existing = out.datas[id.index()].linkage;
                    match prefer(existing, data.linkage) {
                        Some(true) => {
                            let slot = &mut out.datas[id.index()];
                            slot.linkage = data.linkage;
                            slot.visibility = data.visibility;
                            slot.align = data.align;
                            slot.mutable = data.mutable;
                            slot.tls = data.tls;
                            slot.section = data.section.take();
                            slot.init = None;
                            data_source[id.index()] = Some((module_index, index));
                        }
                        Some(false) => {}
                        None => {
                            return Err(LinkError::DuplicateDefinition {
                                name: std::mem::take(&mut data.name),
                            });
                        }
                    }
                    data_map.push(id);
                }
                Some(SymbolRef::Func(_)) => {
                    return Err(LinkError::KindMismatch {
                        name: std::mem::take(&mut data.name),
                    });
                }
                None => {
                    let id = DataId::new(out.datas.len());
                    let name = std::mem::take(&mut data.name);
                    out.datas.push(Data {
                        name: name.clone(),
                        linkage: data.linkage,
                        visibility: data.visibility,
                        align: data.align,
                        mutable: data.mutable,
                        tls: data.tls,
                        section: data.section.take(),
                        init: None,
                    });
                    names.insert(name, SymbolRef::Data(id));
                    data_source.push((data.linkage != Linkage::Import).then_some((module_index, index)));
                    data_map.push(id);
                }
            }
        }
        data_off.push(data_map.len());
    }
    let mut sig_map: Vec<SigId> = Vec::with_capacity(sig_total);
    let mut sig_off: Vec<usize> = Vec::with_capacity(modules.len() + 1);
    sig_off.push(0);
    let mut sig_ids: FastMap<crate::module::Signature, SigId> = FastMap::with_capacity_and_hasher(sig_total / 2, Default::default());
    for module in &mut modules {
        for sig in module.sigs.drain(..) {
            let id = match sig_ids.get(&sig) {
                Some(id) => *id,
                None => {
                    let id = SigId::new(out.sigs.len());
                    out.sigs.push(sig.clone());
                    sig_ids.insert(sig, id);
                    id
                }
            };
            sig_map.push(id);
        }
        sig_off.push(sig_map.len());
    }
    let mut moved: Vec<Moved> = Vec::with_capacity(func_source.len());
    for (id, source) in func_source.iter().enumerate() {
        let Some((module_index, index)) = source else {
            continue;
        };
        if let Some(body) = modules[*module_index].funcs[*index].body.take() {
            moved.push((id, *module_index, body));
        }
    }
    let (func_map, func_off, data_map, data_off, sig_map, sig_off) = (&func_map, &func_off, &data_map, &data_off, &sig_map, &sig_off);
    let remap_chunk = |chunk: &mut [Moved]| {
        for (_, module_index, body) in chunk.iter_mut() {
            let m = *module_index;
            remap_body(
                body,
                &func_map[func_off[m]..func_off[m + 1]],
                &data_map[data_off[m]..data_off[m + 1]],
                &sig_map[sig_off[m]..sig_off[m + 1]],
            );
        }
    };
    if threads == 1 || moved.len() < REMAP_CHUNK_FUNCTIONS * 2 {
        remap_chunk(&mut moved);
    } else {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let chunks: Vec<std::sync::Mutex<&mut [Moved]>> = moved.chunks_mut(REMAP_CHUNK_FUNCTIONS).map(std::sync::Mutex::new).collect();
        std::thread::scope(|scope| {
            for _ in 0..threads.min(chunks.len()) {
                scope.spawn(|| {
                    loop {
                        let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(chunk) = chunks.get(index) else {
                            break;
                        };
                        remap_chunk(&mut chunk.lock().expect("remap chunk"));
                    }
                });
            }
        });
    }
    for (id, _, body) in moved {
        out.funcs[id].body = Some(body);
    }
    for (id, source) in data_source.iter().enumerate() {
        let Some((module_index, index)) = source else {
            continue;
        };
        let mut init = modules[*module_index].datas[*index].init.take();
        match &mut init {
            Some(crate::module::DataInit::Bytes { relocs, .. }) => {
                for reloc in relocs.iter_mut() {
                    reloc.target = match reloc.target {
                        SymbolRef::Func(func) => SymbolRef::Func(func_map[func_off[*module_index] + func.index()]),
                        SymbolRef::Data(data) => SymbolRef::Data(data_map[data_off[*module_index] + data.index()]),
                    };
                }
            }
            Some(crate::module::DataInit::Alias(target)) => {
                *target = data_map[data_off[*module_index] + target.index()];
            }
            _ => {}
        }
        let source = &modules[*module_index].datas[*index];
        let slot = &mut out.datas[id];
        slot.align = source.align;
        slot.mutable = source.mutable;
        slot.tls = source.tls;
        slot.init = init;
    }
    Ok(out)
}
