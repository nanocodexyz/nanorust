use crate::image::Image;
use crate::pack::Pack;
use nanorust_backend::{BackendError, CodeGenerator, CodeReloc, CodeTarget, CompiledFunction, Precompiled};
use nanorust_fncache::{Decl, FNID_SECTION, FnId, Key, KeyContext, Keyer, RecordStore, decode, encode, encode_fnids, link_id};
use nanorust_ir::{
    Body, CallConv, Callee, Data, DataId, DataInit, FuncId, Function, InlineHint, InstData, LinkError, Linkage, Module, SigId, Signature,
    SymbolRef, Visibility,
};
use nanorust_sim_core::{Canary, armed};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;

pub const OWN_MODULE_INDEX: usize = 1;
pub const CHUNK_FUNCTIONS: usize = 64;

#[derive(Debug)]
pub enum LtoError {
    Link(LinkError),
    Miss { symbol: String },
    Backend(BackendError),
}

impl fmt::Display for LtoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LtoError::Link(error) => write!(f, "linking for LTO: {error}"),
            LtoError::Miss { symbol } => write!(f, "no function record for upstream {symbol}"),
            LtoError::Backend(error) => write!(f, "{error}"),
        }
    }
}

#[derive(Clone, Copy)]
pub struct LtoInput<'a> {
    pub image: &'a Image,
    pub own: &'a Module,
    pub own_precompiled: &'a BTreeMap<String, Precompiled>,
    pub exported: &'a BTreeSet<&'a str>,
    pub always_kept: &'a (dyn Fn(&str) -> bool + Sync),
    pub context: &'a KeyContext,
    pub store: &'a (dyn RecordStore + Sync),
    pub threads: usize,
    pub identities: bool,
    pub pack: Option<&'a Pack<'a>>,
    pub upstream: Option<&'a Module>,
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct FastStats {
    pub functions: usize,
    pub datas: usize,
    pub internalized: usize,
    pub removed_funcs: usize,
    pub removed_datas: usize,
    pub hits: usize,
    pub own_misses: usize,
    pub image_misses: usize,
    pub own_live: usize,
    pub pack_hits: usize,
    pub pack_misses: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Src {
    None,
    Image(u32),
    Own(u32),
}

struct MFunc<'a> {
    name: Cow<'a, str>,
    sig: &'a Signature,
    linkage: Linkage,
    visibility: Visibility,
    target_features: u64,
    inline: InlineHint,
    cold: bool,
    src: Src,
}

enum DSrc<'a> {
    Image(&'a Data),
    Own(Data),
}

struct MData<'a> {
    src: DSrc<'a>,
    linkage: Linkage,
}

impl MData<'_> {
    fn data(&self) -> &Data {
        match &self.src {
            DSrc::Image(data) => data,
            DSrc::Own(data) => data,
        }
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

struct Names<'a> {
    image: &'a Image,
    own: HashMap<String, SymbolRef, crate::FxBuild>,
}

impl Names<'_> {
    fn get(&self, name: &str) -> Option<SymbolRef> {
        self.image.lookup(name).or_else(|| self.own.get(name).copied())
    }

    fn unique_local(&self, name: &str) -> String {
        if self.get(name).is_none() {
            return name.to_string();
        }
        let mut attempt = 0usize;
        loop {
            let candidate = format!("{name}.lto{OWN_MODULE_INDEX}.{attempt}");
            if self.get(&candidate).is_none() {
                return candidate;
            }
            attempt += 1;
        }
    }
}

fn body_refs(body: &Body, mut each: impl FnMut(SymbolRef)) {
    for inst in &body.insts {
        match inst {
            InstData::FuncAddr { func } => each(SymbolRef::Func(*func)),
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => each(SymbolRef::Data(*data)),
            InstData::Call {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Direct(func),
                ..
            } => each(SymbolRef::Func(*func)),
            _ => {}
        }
    }
}

fn remap_body(body: &mut Body, map: &dyn Fn(SymbolRef) -> SymbolRef) {
    let func = |id: FuncId| match map(SymbolRef::Func(id)) {
        SymbolRef::Func(id) => id,
        SymbolRef::Data(_) => unreachable!("functions map to functions"),
    };
    let data = |id: DataId| match map(SymbolRef::Data(id)) {
        SymbolRef::Data(id) => id,
        SymbolRef::Func(_) => unreachable!("data maps to data"),
    };
    for inst in body.insts.iter_mut() {
        match inst {
            InstData::FuncAddr { func: target } => *target = func(*target),
            InstData::DataAddr { data: target, .. } | InstData::TlsAddr { data: target } => *target = data(*target),
            InstData::Call { callee, .. } | InstData::Invoke { callee, .. } => {
                if let Callee::Direct(target) = callee {
                    *target = func(*target);
                }
            }
            _ => {}
        }
    }
}

struct Final<'a> {
    shell: Module,
    sigs: Vec<&'a Signature>,
    srcs: Vec<Src>,
    defined: Vec<bool>,
    func_of_m: Vec<u32>,
    data_of_m: Vec<u32>,
    own_func_map: Vec<FuncId>,
    own_data_map: Vec<DataId>,
    image: &'a Image,
}

const DEAD: u32 = u32::MAX;

impl Final<'_> {
    fn to_final(&self, target: SymbolRef) -> SymbolRef {
        match target {
            SymbolRef::Func(func) => {
                let id = self.func_of_m[func.index()];
                assert!(id != DEAD, "live code refers only to live functions");
                SymbolRef::Func(FuncId(id))
            }
            SymbolRef::Data(data) => {
                let id = self.data_of_m[data.index()];
                assert!(id != DEAD, "live code refers only to live data");
                SymbolRef::Data(DataId(id))
            }
        }
    }

    fn own_to_m(&self, target: SymbolRef) -> SymbolRef {
        match target {
            SymbolRef::Func(func) => SymbolRef::Func(self.own_func_map[func.index()]),
            SymbolRef::Data(data) => SymbolRef::Data(self.own_data_map[data.index()]),
        }
    }

    fn decl(&self, target: SymbolRef, addr_taken: bool) -> Decl<'_> {
        match target {
            SymbolRef::Func(func) => {
                let function = &self.shell.funcs[func.index()];
                Decl::Func {
                    sig: self.sigs[func.index()],
                    linkage: function.linkage,
                    visibility: function.visibility,
                    defined: addr_taken && self.defined[func.index()],
                    cold: function.cold,
                }
            }
            SymbolRef::Data(data) => Decl::of(&self.shell, SymbolRef::Data(data)),
        }
    }
}

struct Worker {
    keyer: Keyer,
    record: Vec<u8>,
    refs: Vec<SymbolRef>,
    addr_taken: Vec<bool>,
    generator: Option<Box<dyn CodeGenerator>>,
    hits: usize,
    own_misses: usize,
    image_misses: usize,
    pack_hits: usize,
    pack_misses: usize,
}

type Done = (usize, Result<(CompiledFunction, Key, Key), LtoError>);

impl Worker {
    fn generate(
        &mut self,
        fin: &Final<'_>,
        input: &LtoInput<'_>,
        index: usize,
        scratch: &mut Vec<u8>,
    ) -> Result<(CompiledFunction, Key, Key), LtoError> {
        let body_hash = match fin.srcs[index] {
            Src::Image(source) => {
                self.refs.clear();
                for target in fin.image.refs_of(source as usize) {
                    self.refs.push(fin.to_final(*target));
                }
                self.addr_taken.clear();
                self.addr_taken.extend_from_slice(fin.image.ref_addr_taken_of(source as usize));
                fin.image.funcs[source as usize].body_hash
            }
            Src::Own(source) => {
                let hash = self.keyer.body_hash(input.own, FuncId(source), input.context);
                self.refs.clear();
                for target in self.keyer.refs() {
                    self.refs.push(fin.to_final(fin.own_to_m(*target)));
                }
                self.addr_taken.clear();
                self.addr_taken.extend_from_slice(self.keyer.addr_taken());
                hash
            }
            Src::None => unreachable!("only defined functions are generated"),
        };
        let refs = std::mem::take(&mut self.refs);
        let addr_taken = std::mem::take(&mut self.addr_taken);
        let key = self.keyer.finish(
            body_hash,
            refs.iter().zip(addr_taken.iter()).map(|(target, taken)| fin.decl(*target, *taken)),
        );
        let link = if input.identities {
            link_id(&fin.shell, key, &refs, scratch)
        } else {
            Key([0, 0])
        };
        let result = self.lookup_or_compile(fin, input, index, key, &refs);
        self.refs = refs;
        self.addr_taken = addr_taken;
        result.map(|code| (code, key, link))
    }

    fn lookup_or_compile(
        &mut self,
        fin: &Final<'_>,
        input: &LtoInput<'_>,
        index: usize,
        key: Key,
        refs: &[SymbolRef],
    ) -> Result<CompiledFunction, LtoError> {
        if let (Src::Image(_), Some(pack)) = (fin.srcs[index], input.pack) {
            if let Some(bytes) = pack.get(key)
                && let Ok(code) = decode(key, bytes, refs)
            {
                self.hits += 1;
                self.pack_hits += 1;
                return Ok(code);
            }
            self.pack_misses += 1;
        }
        if input.store.get(key, &mut self.record)
            && let Ok(code) = decode(key, &self.record, refs)
        {
            self.hits += 1;
            return Ok(code);
        }
        let (mini, mini_refs) = match (fin.srcs[index], input.upstream) {
            (Src::Own(source), _) => {
                self.own_misses += 1;
                mini_module(fin, input.own, source as usize, index, self.keyer.refs(), &|target| {
                    fin.own_to_m(target)
                })
            }
            (Src::Image(source), Some(upstream)) => {
                self.image_misses += 1;
                let image_refs = fin.image.refs_of(source as usize);
                mini_module(fin, upstream, source as usize, index, image_refs, &|target| target)
            }
            _ => {
                return Err(LtoError::Miss {
                    symbol: fin.shell.funcs[index].name.clone(),
                });
            }
        };
        input.store.missed(key, &fin.shell.funcs[index].name);
        let generator = self
            .generator
            .get_or_insert_with(|| nanorust_backend::code_generator(input.context.target));
        let code = generator
            .compile_function(&mini, FuncId(0), input.context.opt)
            .map_err(LtoError::Backend)?;
        let mini_pos: Option<HashMap<SymbolRef, u32, crate::FxBuild>> = (mini_refs.len() > 16).then(|| {
            let mut map = HashMap::with_capacity_and_hasher(mini_refs.len(), crate::FxBuild);
            for (at, &sym) in mini_refs.iter().enumerate() {
                map.entry(sym).or_insert(at as u32);
            }
            map
        });
        let position = |target: SymbolRef| match &mini_pos {
            Some(map) => map.get(&target).copied(),
            None => mini_refs.iter().position(|candidate| *candidate == target).map(|at| at as u32),
        };
        if encode(key, &code, position, &mut self.record) {
            input.store.put(key, &self.record);
        }
        let to_final = |target: &CodeTarget| match target {
            CodeTarget::Symbol(symbol) => CodeTarget::Symbol(refs[position(*symbol).expect("mini code refers to its references") as usize]),
            CodeTarget::Extern(name) => CodeTarget::Extern(name.clone()),
        };
        Ok(CompiledFunction {
            relocs: code
                .relocs
                .iter()
                .map(|reloc| CodeReloc {
                    offset: reloc.offset,
                    kind: reloc.kind,
                    target: to_final(&reloc.target),
                    addend: reloc.addend,
                })
                .collect(),
            personality: code.personality.as_ref().map(to_final),
            code: code.code,
            align: code.align,
            cfi: code.cfi,
            call_sites: code.call_sites,
        })
    }
}

fn mini_module(
    fin: &Final<'_>,
    module: &Module,
    source: usize,
    index: usize,
    module_refs: &[SymbolRef],
    to_m: &dyn Fn(SymbolRef) -> SymbolRef,
) -> (Module, Vec<SymbolRef>) {
    let shell = &fin.shell;
    let function = &shell.funcs[index];
    let mut mini = Module::new();
    mini.funcs.push(Function {
        body: None,
        sig: fin.sigs[index].clone(),
        ..function.clone()
    });
    let mut mini_refs: Vec<SymbolRef> = Vec::with_capacity(module_refs.len());
    let mut map: HashMap<SymbolRef, SymbolRef, crate::FxBuild> = HashMap::with_capacity_and_hasher(module_refs.len(), crate::FxBuild);
    for module_ref in module_refs {
        let target = fin.to_final(to_m(*module_ref));
        let mini_ref = match target {
            SymbolRef::Func(func) if func.index() == index => SymbolRef::Func(FuncId(0)),
            SymbolRef::Func(func) => {
                let callee = &shell.funcs[func.index()];
                mini.funcs.push(Function {
                    body: fin.defined[func.index()].then(Body::default),
                    sig: fin.sigs[func.index()].clone(),
                    ..callee.clone()
                });
                SymbolRef::Func(FuncId::new(mini.funcs.len() - 1))
            }
            SymbolRef::Data(data) => {
                let data = &shell.datas[data.index()];
                mini.datas.push(Data {
                    name: data.name.clone(),
                    linkage: data.linkage,
                    visibility: data.visibility,
                    align: data.align,
                    mutable: data.mutable,
                    tls: data.tls,
                    section: None,
                    init: data
                        .init
                        .as_ref()
                        .filter(|_| !armed(Canary::LtoMiniDropsDataDefinitions))
                        .map(|_| DataInit::Zeros(0)),
                });
                SymbolRef::Data(DataId::new(mini.datas.len() - 1))
            }
        };
        mini_refs.push(mini_ref);
        map.insert(*module_ref, mini_ref);
    }
    let mut body = module.funcs[source].body.clone().expect("functions generated here have bodies");
    remap_body(&mut body, &|target| map[&target]);
    let mut sigs: HashMap<SigId, SigId, crate::FxBuild> = HashMap::default();
    for inst in body.insts.iter_mut() {
        if let InstData::Call {
            callee: Callee::Indirect(sig),
            ..
        }
        | InstData::Invoke {
            callee: Callee::Indirect(sig),
            ..
        } = inst
        {
            let local = *sigs.entry(*sig).or_insert_with(|| {
                mini.sigs.push(module.sig(*sig).clone());
                SigId::new(mini.sigs.len() - 1)
            });
            *sig = local;
        }
    }
    mini.funcs[0].body = Some(body);
    (mini, mini_refs)
}

pub struct Prepared<'a> {
    fin: Final<'a>,
    precompiled: BTreeMap<String, Precompiled>,
    pub stats: FastStats,
}

pub struct Generated {
    compiled: Vec<Option<CompiledFunction>>,
    ids: Vec<FnId>,
    image_keys: Vec<Key>,
}

impl Generated {
    pub fn take_image_keys(&mut self) -> Vec<Key> {
        std::mem::take(&mut self.image_keys)
    }
}

pub const SHELL_CHUNK_ITEMS: usize = 4096;

fn parallel_map<T: Sync, U: Send>(items: &[T], threads: usize, map: &(dyn Fn(&T) -> U + Sync)) -> Vec<U> {
    if threads == 1 || items.len() <= SHELL_CHUNK_ITEMS {
        return items.iter().map(map).collect();
    }
    let chunks: Vec<&[T]> = items.chunks(SHELL_CHUNK_ITEMS).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut parts: Vec<(usize, Vec<U>)> = Vec::with_capacity(chunks.len());
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.min(chunks.len()))
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(chunk) = chunks.get(index) else {
                            break;
                        };
                        done.push((index, chunk.iter().map(map).collect::<Vec<U>>()));
                    }
                    done
                })
            })
            .collect();
        for worker in workers {
            parts.extend(worker.join().expect("shell worker panicked"));
        }
    });
    parts.sort_by_key(|(index, _)| *index);
    let mut out = Vec::with_capacity(items.len());
    for (_, part) in parts {
        out.extend(part);
    }
    out
}

pub fn link_and_generate(input: &LtoInput<'_>) -> Result<(Vec<u8>, FastStats), LtoError> {
    let mut prepared = prepare(input)?;
    let generated = generate(&mut prepared, input)?;
    let bytes = write(&prepared, generated, input)?;
    Ok((bytes, prepared.stats))
}

pub fn prepare<'a>(input: &LtoInput<'a>) -> Result<Prepared<'a>, LtoError> {
    let image = input.image;
    let own = input.own;
    let mut stats = FastStats::default();
    let mut names = Names {
        image,
        own: HashMap::with_capacity_and_hasher(own.funcs.len() + own.datas.len(), crate::FxBuild),
    };
    let mut funcs: Vec<MFunc<'_>> = Vec::with_capacity(image.funcs.len() + own.funcs.len());
    for (index, function) in image.funcs.iter().enumerate() {
        funcs.push(MFunc {
            name: Cow::Borrowed(function.name.as_str()),
            sig: &image.sigs[function.sig as usize],
            linkage: function.linkage,
            visibility: function.visibility,
            target_features: function.target_features,
            inline: function.inline,
            cold: function.cold,
            src: if function.has_body { Src::Image(index as u32) } else { Src::None },
        });
    }
    let mut datas: Vec<MData<'_>> = Vec::with_capacity(image.datas.len() + own.datas.len());
    for data in image.datas.iter() {
        datas.push(MData {
            src: DSrc::Image(data),
            linkage: data.linkage,
        });
    }
    let mut own_func_map: Vec<FuncId> = Vec::with_capacity(own.funcs.len());
    for (index, function) in own.funcs.iter().enumerate() {
        let own_src = if function.body.is_some() {
            Src::Own(index as u32)
        } else {
            Src::None
        };
        if function.linkage == Linkage::Local {
            let name = names.unique_local(&function.name);
            let id = FuncId::new(funcs.len());
            names.own.insert(name.clone(), SymbolRef::Func(id));
            funcs.push(MFunc {
                name: Cow::Owned(name),
                sig: &function.sig,
                linkage: Linkage::Local,
                visibility: function.visibility,
                target_features: function.target_features,
                inline: function.inline,
                cold: function.cold,
                src: own_src,
            });
            own_func_map.push(id);
            continue;
        }
        match names.get(&function.name) {
            Some(SymbolRef::Func(id)) => {
                let slot = &mut funcs[id.index()];
                match prefer(slot.linkage, function.linkage) {
                    Some(true) => {
                        slot.linkage = function.linkage;
                        slot.visibility = function.visibility;
                        slot.sig = &function.sig;
                        slot.target_features = function.target_features;
                        slot.inline = function.inline;
                        slot.cold = function.cold;
                        if !armed(Canary::LtoFastKeepsUpstreamWeak) {
                            slot.src = own_src;
                        }
                    }
                    Some(false) => {}
                    None => {
                        return Err(LtoError::Link(LinkError::DuplicateDefinition {
                            name: function.name.clone(),
                        }));
                    }
                }
                own_func_map.push(id);
            }
            Some(SymbolRef::Data(_)) => {
                return Err(LtoError::Link(LinkError::KindMismatch {
                    name: function.name.clone(),
                }));
            }
            None => {
                let id = FuncId::new(funcs.len());
                names.own.insert(function.name.clone(), SymbolRef::Func(id));
                funcs.push(MFunc {
                    name: Cow::Borrowed(function.name.as_str()),
                    sig: &function.sig,
                    linkage: function.linkage,
                    visibility: function.visibility,
                    target_features: function.target_features,
                    inline: function.inline,
                    cold: function.cold,
                    src: if function.linkage != Linkage::Import { own_src } else { Src::None },
                });
                own_func_map.push(id);
            }
        }
    }
    let mut own_data_map: Vec<DataId> = Vec::with_capacity(own.datas.len());
    let mut own_data_slots: Vec<(usize, usize)> = Vec::new();
    for (index, data) in own.datas.iter().enumerate() {
        let empty = Data {
            name: data.name.clone(),
            linkage: data.linkage,
            visibility: data.visibility,
            align: data.align,
            mutable: data.mutable,
            tls: data.tls,
            section: data.section.clone(),
            init: None,
        };
        if data.linkage == Linkage::Local {
            let name = names.unique_local(&data.name);
            let id = DataId::new(datas.len());
            names.own.insert(name.clone(), SymbolRef::Data(id));
            datas.push(MData {
                src: DSrc::Own(Data { name, ..empty }),
                linkage: Linkage::Local,
            });
            own_data_slots.push((id.index(), index));
            own_data_map.push(id);
            continue;
        }
        match names.get(&data.name) {
            Some(SymbolRef::Data(id)) => {
                match prefer(datas[id.index()].linkage, data.linkage) {
                    Some(true) => {
                        datas[id.index()] = MData {
                            linkage: empty.linkage,
                            src: DSrc::Own(empty),
                        };
                        own_data_slots.push((id.index(), index));
                    }
                    Some(false) => {}
                    None => return Err(LtoError::Link(LinkError::DuplicateDefinition { name: data.name.clone() })),
                }
                own_data_map.push(id);
            }
            Some(SymbolRef::Func(_)) => return Err(LtoError::Link(LinkError::KindMismatch { name: data.name.clone() })),
            None => {
                let id = DataId::new(datas.len());
                names.own.insert(data.name.clone(), SymbolRef::Data(id));
                let defined = data.linkage != Linkage::Import;
                datas.push(MData {
                    linkage: empty.linkage,
                    src: DSrc::Own(empty),
                });
                if defined {
                    own_data_slots.push((id.index(), index));
                }
                own_data_map.push(id);
            }
        }
    }
    let own_to_m = |target: SymbolRef| match target {
        SymbolRef::Func(func) => SymbolRef::Func(own_func_map[func.index()]),
        SymbolRef::Data(data) => SymbolRef::Data(own_data_map[data.index()]),
    };
    for (slot, index) in own_data_slots {
        let source = &own.datas[index];
        let mut init = source.init.clone();
        if let Some(DataInit::Bytes { relocs, .. }) = &mut init {
            for reloc in relocs.iter_mut() {
                reloc.target = own_to_m(reloc.target);
            }
        }
        let DSrc::Own(data) = &mut datas[slot].src else {
            unreachable!("own data slots hold own data");
        };
        data.align = source.align;
        data.mutable = source.mutable;
        data.tls = source.tls;
        data.init = init;
    }
    let keep_name = |name: &str| input.exported.contains(name) || (input.always_kept)(name);
    let mut exported_funcs = vec![false; funcs.len()];
    let mut exported_datas = vec![false; datas.len()];
    for name in input.exported {
        if let Some(target) = names.get(name) {
            match target {
                SymbolRef::Func(func) => exported_funcs[func.index()] = true,
                SymbolRef::Data(data) => exported_datas[data.index()] = true,
            }
        }
    }
    for (index, function) in funcs.iter_mut().enumerate() {
        if function.src == Src::None || function.linkage == Linkage::Local {
            continue;
        }
        let kept = exported_funcs[index]
            || match image.func_kept.get(index) {
                Some(kept) => *kept,
                None => (input.always_kept)(&function.name),
            };
        if !kept {
            function.linkage = Linkage::Local;
            stats.internalized += 1;
        }
    }
    for (index, item) in datas.iter_mut().enumerate() {
        let data = item.data();
        if data.init.is_none() || item.linkage == Linkage::Local || data.section.is_some() {
            continue;
        }
        let kept = exported_datas[index]
            || match image.data_kept.get(index) {
                Some(kept) => *kept,
                None => (input.always_kept)(&data.name),
            };
        if !kept {
            item.linkage = Linkage::Local;
            stats.internalized += 1;
        }
    }
    let mut precompiled = image.precompiled.clone();
    precompiled.extend(input.own_precompiled.iter().map(|(name, helper)| (name.clone(), helper.clone())));
    let mut live_funcs = vec![false; funcs.len()];
    let mut live_datas = vec![false; datas.len()];
    let mut work: Vec<SymbolRef> = Vec::with_capacity((funcs.len() / 4).max(64));
    let mut visit = |target: SymbolRef, work: &mut Vec<SymbolRef>| {
        let live = match target {
            SymbolRef::Func(func) => &mut live_funcs[func.index()],
            SymbolRef::Data(data) => &mut live_datas[data.index()],
        };
        if !*live {
            *live = true;
            work.push(target);
        }
    };
    for (index, function) in funcs.iter().enumerate() {
        if function.linkage != Linkage::Local && function.linkage != Linkage::Import {
            visit(SymbolRef::Func(FuncId::new(index)), &mut work);
        }
    }
    for (index, item) in datas.iter().enumerate() {
        if (item.linkage != Linkage::Local && item.linkage != Linkage::Import) || item.data().section.is_some() {
            visit(SymbolRef::Data(DataId::new(index)), &mut work);
        }
    }
    for (name, helper) in &precompiled {
        if helper.linkage != Linkage::Local
            && keep_name(name)
            && let Some(target) = names.get(name)
        {
            visit(target, &mut work);
        }
    }
    if !armed(Canary::LtoRootsSkipHelperRelocs) {
        for helper in precompiled.values() {
            for reloc in &helper.relocs {
                if let Some(target) = names.get(&reloc.symbol) {
                    visit(target, &mut work);
                }
            }
        }
    }
    while let Some(item) = work.pop() {
        match item {
            SymbolRef::Func(func) => match funcs[func.index()].src {
                Src::Image(source) => {
                    for target in image.refs_of(source as usize) {
                        visit(*target, &mut work);
                    }
                }
                Src::Own(source) => {
                    let body = own.funcs[source as usize].body.as_ref().expect("own source has a body");
                    body_refs(body, |target| visit(own_to_m(target), &mut work));
                }
                Src::None => {}
            },
            SymbolRef::Data(data) => {
                if let Some(DataInit::Bytes { relocs, .. }) = &datas[data.index()].data().init
                    && !armed(Canary::LtoFastSkipsDataRefs)
                {
                    for reloc in relocs {
                        visit(reloc.target, &mut work);
                    }
                }
            }
        }
    }
    drop(visit);
    let mut func_of_m = vec![DEAD; funcs.len()];
    let mut data_of_m = vec![DEAD; datas.len()];
    let mut shell = Module::new();
    let mut srcs: Vec<Src> = Vec::with_capacity(funcs.len());
    let mut defined: Vec<bool> = Vec::with_capacity(funcs.len());
    let mut sigs: Vec<&Signature> = Vec::with_capacity(funcs.len());
    let mut live_func_list: Vec<usize> = Vec::with_capacity(funcs.len());
    for (index, function) in funcs.iter().enumerate() {
        if !live_funcs[index] {
            stats.removed_funcs += 1;
            continue;
        }
        func_of_m[index] = live_func_list.len() as u32;
        live_func_list.push(index);
        sigs.push(function.sig);
        srcs.push(function.src);
        defined.push(function.src != Src::None);
    }
    let mut live_data_list: Vec<usize> = Vec::new();
    for index in 0..datas.len() {
        if !live_datas[index] {
            stats.removed_datas += 1;
            continue;
        }
        data_of_m[index] = live_data_list.len() as u32;
        live_data_list.push(index);
    }
    let threads = input.threads.max(1);
    let build_function = |index: &usize| {
        let function = &funcs[*index];
        Function {
            name: function.name.to_string(),
            sig: Signature {
                call_conv: CallConv::C,
                params: Vec::new(),
                returns: Vec::new(),
                variadic: None,
            },
            linkage: function.linkage,
            visibility: function.visibility,
            target_features: function.target_features,
            inline: function.inline,
            cold: function.cold,
            body: None,
        }
    };
    let (func_of_m_ref, data_of_m_ref) = (&func_of_m, &data_of_m);
    let build_data = |index: &usize| {
        let item = &datas[*index];
        let source = item.data();
        let mut data = Data {
            name: source.name.clone(),
            linkage: item.linkage,
            visibility: source.visibility,
            align: source.align,
            mutable: source.mutable,
            tls: source.tls,
            section: source.section.clone(),
            init: source.init.clone(),
        };
        if let Some(DataInit::Bytes { relocs, .. }) = &mut data.init {
            for reloc in relocs.iter_mut() {
                let (id, target) = match reloc.target {
                    SymbolRef::Func(func) => (func_of_m_ref[func.index()], SymbolRef::Func(FuncId(func_of_m_ref[func.index()]))),
                    SymbolRef::Data(data) => (data_of_m_ref[data.index()], SymbolRef::Data(DataId(data_of_m_ref[data.index()]))),
                };
                assert!(id != DEAD, "live data refers only to live symbols");
                reloc.target = target;
            }
        }
        data
    };
    shell.funcs = parallel_map(&live_func_list, threads, &build_function);
    shell.datas = parallel_map(&live_data_list, threads, &build_data);
    drop(funcs);
    stats.functions = shell.funcs.len();
    stats.own_live = srcs.iter().filter(|src| matches!(src, Src::Own(_))).count();
    stats.datas = shell.datas.len();
    let fin = Final {
        shell,
        sigs,
        srcs,
        defined,
        func_of_m,
        data_of_m,
        own_func_map,
        own_data_map,
        image,
    };
    Ok(Prepared { fin, precompiled, stats })
}

pub fn generate(prepared: &mut Prepared<'_>, input: &LtoInput<'_>) -> Result<Generated, LtoError> {
    let fin = &prepared.fin;
    let stats = &mut prepared.stats;
    let count = fin.shell.funcs.len();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut parts: Vec<(Vec<Done>, [usize; 5])> = Vec::new();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..input.threads.clamp(1, count.max(1)))
            .map(|_| {
                scope.spawn(|| {
                    let mut worker = Worker {
                        keyer: Keyer::new(),
                        record: Vec::new(),
                        refs: Vec::new(),
                        addr_taken: Vec::new(),
                        generator: None,
                        hits: 0,
                        own_misses: 0,
                        image_misses: 0,
                        pack_hits: 0,
                        pack_misses: 0,
                    };
                    let mut scratch: Vec<u8> = Vec::new();
                    let mut done: Vec<Done> = Vec::new();
                    loop {
                        let start = next.fetch_add(CHUNK_FUNCTIONS, std::sync::atomic::Ordering::Relaxed);
                        if start >= count {
                            break;
                        }
                        for index in start..(start + CHUNK_FUNCTIONS).min(count) {
                            if !fin.defined[index] {
                                continue;
                            }
                            done.push((index, worker.generate(fin, input, index, &mut scratch)));
                        }
                    }
                    (
                        done,
                        [
                            worker.hits,
                            worker.own_misses,
                            worker.pack_hits,
                            worker.pack_misses,
                            worker.image_misses,
                        ],
                    )
                })
            })
            .collect();
        for worker in workers {
            parts.push(worker.join().expect("LTO worker panicked"));
        }
    });
    let mut compiled: Vec<Option<CompiledFunction>> = vec![None; count];
    let mut ids: Vec<FnId> = Vec::new();
    let mut image_keys: Vec<Key> = Vec::new();
    let mut first_error: Option<(usize, LtoError)> = None;
    for (done, [hits, own_misses, pack_hits, pack_misses, image_misses]) in parts {
        stats.image_misses += image_misses;
        stats.hits += hits;
        stats.own_misses += own_misses;
        stats.pack_hits += pack_hits;
        stats.pack_misses += pack_misses;
        for (index, result) in done {
            match result {
                Ok((code, key, link)) => {
                    compiled[index] = Some(code);
                    if matches!(fin.srcs[index], Src::Image(_)) {
                        image_keys.push(key);
                    }
                    if input.identities {
                        ids.push(FnId {
                            func: index,
                            code: key,
                            link,
                        });
                    }
                }
                Err(error) => {
                    if first_error.as_ref().is_none_or(|(at, _)| index < *at) {
                        first_error = Some((index, error));
                    }
                }
            }
        }
    }
    if let Some((_, error)) = first_error {
        return Err(error);
    }
    Ok(Generated { compiled, ids, image_keys })
}

pub fn write(prepared: &Prepared<'_>, generated: Generated, input: &LtoInput<'_>) -> Result<Vec<u8>, LtoError> {
    let Generated { compiled, mut ids, .. } = generated;
    let fin = &prepared.fin;
    let precompiled = &prepared.precompiled;
    let target = input.context.target;
    let bytes = if input.identities && target.format() == nanorust_object::Format::Elf {
        let mut table = Vec::new();
        encode_fnids(&fin.shell, &mut ids, &mut table);
        nanorust_backend::write_object_extra(&fin.shell, target, &compiled, precompiled, true, &[(FNID_SECTION, &table)])
    } else {
        nanorust_backend::write_object_sections(&fin.shell, target, &compiled, precompiled, true)
    };
    bytes.map_err(LtoError::Backend)
}
