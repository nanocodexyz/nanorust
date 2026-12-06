use crate::entity::{DataId, FuncId, SigId};
use crate::inst::{Callee, InstData};
use crate::module::{Data, Function, Linkage, Module, SymbolRef};
use std::collections::BTreeMap;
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

fn unique_local(taken: &BTreeMap<String, SymbolRef>, name: &str, module: usize) -> String {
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

pub fn link_modules_owned(mut modules: Vec<Module>) -> Result<Module, LinkError> {
    if modules.len() > LINK_MODULES_MAX {
        return Err(LinkError::TooManyModules { count: modules.len() });
    }
    let mut out = Module::new();
    let mut names: BTreeMap<String, SymbolRef> = BTreeMap::new();
    let mut func_map: Vec<Vec<FuncId>> = Vec::with_capacity(modules.len());
    let mut data_map: Vec<Vec<DataId>> = Vec::with_capacity(modules.len());
    let mut func_source: Vec<Option<(usize, usize)>> = Vec::new();
    let mut data_source: Vec<Option<(usize, usize)>> = Vec::new();
    for (module_index, module) in modules.iter().enumerate() {
        let mut funcs = Vec::with_capacity(module.funcs.len());
        for (index, function) in module.funcs.iter().enumerate() {
            if function.linkage == Linkage::Local {
                let name = unique_local(&names, &function.name, module_index);
                let id = FuncId::new(out.funcs.len());
                out.funcs.push(Function {
                    name: name.clone(),
                    sig: function.sig.clone(),
                    linkage: Linkage::Local,
                    visibility: function.visibility,
                    target_features: function.target_features,
                    inline: function.inline,
                    cold: function.cold,
                    body: None,
                });
                names.insert(name, SymbolRef::Func(id));
                func_source.push(Some((module_index, index)));
                funcs.push(id);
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
                            slot.sig = function.sig.clone();
                            slot.target_features = function.target_features;
                            slot.inline = function.inline;
                            slot.cold = function.cold;
                            func_source[id.index()] = Some((module_index, index));
                        }
                        Some(false) => {}
                        None => {
                            return Err(LinkError::DuplicateDefinition {
                                name: function.name.clone(),
                            });
                        }
                    }
                    funcs.push(id);
                }
                Some(SymbolRef::Data(_)) => {
                    return Err(LinkError::KindMismatch {
                        name: function.name.clone(),
                    });
                }
                None => {
                    let id = FuncId::new(out.funcs.len());
                    out.funcs.push(Function {
                        name: function.name.clone(),
                        sig: function.sig.clone(),
                        linkage: function.linkage,
                        visibility: function.visibility,
                        target_features: function.target_features,
                        inline: function.inline,
                        cold: function.cold,
                        body: None,
                    });
                    names.insert(function.name.clone(), SymbolRef::Func(id));
                    func_source.push((function.linkage != Linkage::Import).then_some((module_index, index)));
                    funcs.push(id);
                }
            }
        }
        func_map.push(funcs);
        let mut datas = Vec::with_capacity(module.datas.len());
        for (index, data) in module.datas.iter().enumerate() {
            let empty = Data {
                init: None,
                ..data.clone()
            };
            if data.linkage == Linkage::Local {
                let name = unique_local(&names, &data.name, module_index);
                let id = DataId::new(out.datas.len());
                out.datas.push(Data {
                    name: name.clone(),
                    ..empty
                });
                names.insert(name, SymbolRef::Data(id));
                data_source.push(Some((module_index, index)));
                datas.push(id);
                continue;
            }
            match names.get(&data.name) {
                Some(SymbolRef::Data(id)) => {
                    let id = *id;
                    let existing = out.datas[id.index()].linkage;
                    match prefer(existing, data.linkage) {
                        Some(true) => {
                            out.datas[id.index()] = empty;
                            data_source[id.index()] = Some((module_index, index));
                        }
                        Some(false) => {}
                        None => return Err(LinkError::DuplicateDefinition { name: data.name.clone() }),
                    }
                    datas.push(id);
                }
                Some(SymbolRef::Func(_)) => return Err(LinkError::KindMismatch { name: data.name.clone() }),
                None => {
                    let id = DataId::new(out.datas.len());
                    out.datas.push(empty);
                    names.insert(data.name.clone(), SymbolRef::Data(id));
                    data_source.push((data.linkage != Linkage::Import).then_some((module_index, index)));
                    datas.push(id);
                }
            }
        }
        data_map.push(datas);
    }
    let mut sig_map: Vec<Vec<SigId>> = Vec::with_capacity(modules.len());
    let mut sig_ids: std::collections::HashMap<crate::module::Signature, SigId> = std::collections::HashMap::new();
    for module in &modules {
        let mut ids = Vec::with_capacity(module.sigs.len());
        for sig in &module.sigs {
            let id = *sig_ids.entry(sig.clone()).or_insert_with(|| {
                let id = SigId::new(out.sigs.len());
                out.sigs.push(sig.clone());
                id
            });
            ids.push(id);
        }
        sig_map.push(ids);
    }
    for (id, source) in func_source.iter().enumerate() {
        let Some((module_index, index)) = source else {
            continue;
        };
        let Some(mut body) = modules[*module_index].funcs[*index].body.take() else {
            continue;
        };
        let funcs = &func_map[*module_index];
        let datas = &data_map[*module_index];
        let sigs = &sig_map[*module_index];
        for inst in body.insts.iter_mut() {
            match inst {
                InstData::FuncAddr { func } => *func = funcs[func.index()],
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = datas[data.index()],
                InstData::Call { callee, .. } | InstData::Invoke { callee, .. } => {
                    *callee = match *callee {
                        Callee::Direct(func) => Callee::Direct(funcs[func.index()]),
                        Callee::Indirect(sig) => Callee::Indirect(sigs[sig.index()]),
                    };
                }
                _ => {}
            }
        }
        out.funcs[id].body = Some(body);
    }
    for (id, source) in data_source.iter().enumerate() {
        let Some((module_index, index)) = source else {
            continue;
        };
        let mut init = modules[*module_index].datas[*index].init.take();
        if let Some(crate::module::DataInit::Bytes { relocs, .. }) = &mut init {
            for reloc in relocs.iter_mut() {
                reloc.target = match reloc.target {
                    SymbolRef::Func(func) => SymbolRef::Func(func_map[*module_index][func.index()]),
                    SymbolRef::Data(data) => SymbolRef::Data(data_map[*module_index][data.index()]),
                };
            }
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
