use crate::FxBuild;
use crate::dedup::{FuncDedupInfo, deduplicate, rewrite_body_symbols};
use crate::image::Image;
use crate::pack::Pack;
use crate::thin::{CrossCguInput, optimize_cross_cgu};
use nanorust_backend::{BackendError, CodeGenerator, CodeReloc, CodeTarget, CompiledFunction, OptLevel, Precompiled};
use nanorust_fncache::{Decl, FNID_SECTION, FnId, Key, KeyContext, Keyer, RecordStore, decode, encode, encode_fnids, link_id};
use nanorust_ir::{
    Body, CallConv, Callee, Data, DataId, DataInit, FuncId, Function, InstData, LinkError, Linkage, Module, SigId, Signature, SymbolRef,
};
use nanorust_sim_core::{Canary, armed};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::sync::atomic::{AtomicUsize, Ordering};

const DEAD: u32 = u32::MAX;
const CHUNK_FUNCTIONS: usize = 64;
const HASH_CHUNK_FUNCS: usize = 128;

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
    pub thin_inlined: usize,
    pub thin_devirtualized: usize,
    pub thin_specialized: usize,
    pub dedup_funcs: usize,
    pub dedup_datas: usize,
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Src {
    Image(u32),
    Local(u32),
    None,
}

struct LocalHashed {
    body_hash: Key,
    refs: Vec<SymbolRef>,
    addr_taken: Vec<bool>,
}

struct Final<'a> {
    shell: Module,
    sigs: Vec<Signature>,
    srcs: Vec<Src>,
    defined: Vec<bool>,
    func_of_m: Vec<u32>,
    data_of_m: Vec<u32>,
    local_bodies: Vec<Body>,
    local_hashed: Vec<LocalHashed>,
    local_sigs: Vec<Signature>,
    image: &'a Image,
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

pub fn link_and_generate(input: &LtoInput<'_>) -> Result<(Vec<u8>, FastStats), LtoError> {
    let mut prepared = prepare(input)?;
    let generated = generate(&mut prepared, input)?;
    let stats = prepared.stats;
    let bytes = write(&prepared, generated, input)?;
    Ok((bytes, stats))
}

pub fn write(prepared: &Prepared<'_>, mut generated: Generated, input: &LtoInput<'_>) -> Result<Vec<u8>, LtoError> {
    let target = input.context.target;
    let shell = &prepared.fin.shell;
    if input.identities && target.format() == nanorust_object::Format::Elf {
        generated.ids.sort_by_key(|id| id.func);
        let mut table = Vec::new();
        encode_fnids(shell, &mut generated.ids, &mut table);
        nanorust_backend::write_object_extra(
            shell,
            target,
            &generated.compiled,
            &prepared.precompiled,
            true,
            &[(FNID_SECTION, &table)],
        )
        .map_err(LtoError::Backend)
    } else {
        nanorust_backend::write_object_sections(shell, target, &generated.compiled, &prepared.precompiled, true).map_err(LtoError::Backend)
    }
}

impl Final<'_> {
    #[inline(always)]
    fn to_final(&self, target: SymbolRef) -> SymbolRef {
        match target {
            SymbolRef::Func(func) => {
                let id = self.func_of_m[func.index()];
                assert!(id != DEAD, "live function refers only to live functions");
                SymbolRef::Func(FuncId(id))
            }
            SymbolRef::Data(data) => {
                let id = self.data_of_m[data.index()];
                assert!(id != DEAD, "live function refers only to live datas");
                SymbolRef::Data(DataId(id))
            }
        }
    }

    #[inline(always)]
    fn decl(&self, target: SymbolRef, addr_taken: bool) -> Decl<'_> {
        match target {
            SymbolRef::Func(func) => {
                let function = &self.shell.funcs[func.index()];
                Decl::Func {
                    sig: &self.sigs[func.index()],
                    linkage: function.linkage,
                    visibility: function.visibility,
                    defined: addr_taken && self.defined[func.index()],
                    cold: function.cold,
                }
            }
            SymbolRef::Data(data) => {
                let item = &self.shell.datas[data.index()];
                Decl::Data {
                    linkage: item.linkage,
                    visibility: item.visibility,
                    defined: item.init.is_some(),
                    tls: item.tls,
                    mutable: item.mutable,
                    align: item.align,
                }
            }
        }
    }
}

struct MiniScratch {
    mini: Module,
    refs: Vec<SymbolRef>,
    func_stamp: Vec<u32>,
    func_slot: Vec<u32>,
    data_stamp: Vec<u32>,
    data_slot: Vec<u32>,
    sig_stamp: Vec<u32>,
    sig_slot: Vec<u32>,
    mini_func_stamp: Vec<u32>,
    mini_func_pos: Vec<u32>,
    mini_data_stamp: Vec<u32>,
    mini_data_pos: Vec<u32>,
    stamp: u32,
}

impl MiniScratch {
    fn new() -> MiniScratch {
        MiniScratch {
            mini: Module::new(),
            refs: Vec::with_capacity(32),
            func_stamp: Vec::new(),
            func_slot: Vec::new(),
            data_stamp: Vec::new(),
            data_slot: Vec::new(),
            sig_stamp: Vec::new(),
            sig_slot: Vec::new(),
            mini_func_stamp: Vec::new(),
            mini_func_pos: Vec::new(),
            mini_data_stamp: Vec::new(),
            mini_data_pos: Vec::new(),
            stamp: 0,
        }
    }

    fn reset(&mut self, funcs_len: usize, datas_len: usize, sigs_len: usize) {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.func_stamp.fill(0);
            self.data_stamp.fill(0);
            self.sig_stamp.fill(0);
            self.mini_func_stamp.fill(0);
            self.mini_data_stamp.fill(0);
            self.stamp = 1;
        }
        if self.func_stamp.len() < funcs_len {
            self.func_stamp.resize(funcs_len, 0);
            self.func_slot.resize(funcs_len, 0);
        }
        if self.data_stamp.len() < datas_len {
            self.data_stamp.resize(datas_len, 0);
            self.data_slot.resize(datas_len, 0);
        }
        if self.sig_stamp.len() < sigs_len {
            self.sig_stamp.resize(sigs_len, 0);
            self.sig_slot.resize(sigs_len, 0);
        }
        self.mini.funcs.clear();
        self.mini.datas.clear();
        self.mini.sigs.clear();
        self.refs.clear();
    }

    fn prepare_mini_pos(&mut self) {
        let mini_funcs = self.mini.funcs.len();
        let mini_datas = self.mini.datas.len();
        if self.mini_func_stamp.len() < mini_funcs {
            self.mini_func_stamp.resize(mini_funcs, 0);
            self.mini_func_pos.resize(mini_funcs, 0);
        }
        if self.mini_data_stamp.len() < mini_datas {
            self.mini_data_stamp.resize(mini_datas, 0);
            self.mini_data_pos.resize(mini_datas, 0);
        }
        let s = self.stamp;
        for (pos, &sym) in self.refs.iter().enumerate() {
            match sym {
                SymbolRef::Func(f) => {
                    if self.mini_func_stamp[f.index()] != s {
                        self.mini_func_stamp[f.index()] = s;
                        self.mini_func_pos[f.index()] = pos as u32;
                    }
                }
                SymbolRef::Data(d) => {
                    if self.mini_data_stamp[d.index()] != s {
                        self.mini_data_stamp[d.index()] = s;
                        self.mini_data_pos[d.index()] = pos as u32;
                    }
                }
            }
        }
    }

    #[inline(always)]
    fn mini_pos_of(&self, sym: SymbolRef) -> Option<u32> {
        let s = self.stamp;
        match sym {
            SymbolRef::Func(f) => {
                if self.mini_func_stamp.get(f.index()).copied() == Some(s) {
                    Some(self.mini_func_pos[f.index()])
                } else {
                    None
                }
            }
            SymbolRef::Data(d) => {
                if self.mini_data_stamp.get(d.index()).copied() == Some(s) {
                    Some(self.mini_data_pos[d.index()])
                } else {
                    None
                }
            }
        }
    }

    fn map_sig(&mut self, source_sigs: &[Signature], id: SigId) -> SigId {
        let idx = id.index();
        if self.sig_stamp[idx] == self.stamp {
            return SigId(self.sig_slot[idx]);
        }
        let next = SigId::new(self.mini.sigs.len());
        self.mini.sigs.push(source_sigs[idx].clone());
        self.sig_stamp[idx] = self.stamp;
        self.sig_slot[idx] = next.0;
        next
    }

    fn seed_refs(&mut self, fin: &Final<'_>, self_index: usize, final_refs: &[SymbolRef]) {
        for &target in final_refs {
            let mini_ref = match target {
                SymbolRef::Func(func) if func.index() == self_index => {
                    self.func_stamp[self_index] = self.stamp;
                    self.func_slot[self_index] = 0;
                    SymbolRef::Func(FuncId(0))
                }
                SymbolRef::Func(func) => {
                    let idx = func.index();
                    if self.func_stamp[idx] == self.stamp {
                        SymbolRef::Func(FuncId(self.func_slot[idx]))
                    } else {
                        let next = FuncId::new(self.mini.funcs.len());
                        let callee = &fin.shell.funcs[idx];
                        self.mini.funcs.push(Function {
                            body: fin.defined[idx].then(Body::default),
                            sig: fin.sigs[idx].clone(),
                            ..callee.clone()
                        });
                        self.func_stamp[idx] = self.stamp;
                        self.func_slot[idx] = next.0;
                        SymbolRef::Func(next)
                    }
                }
                SymbolRef::Data(data) => {
                    let idx = data.index();
                    if self.data_stamp[idx] == self.stamp {
                        SymbolRef::Data(DataId(self.data_slot[idx]))
                    } else {
                        let next = DataId::new(self.mini.datas.len());
                        let src = &fin.shell.datas[idx];
                        self.mini.datas.push(Data {
                            name: src.name.clone(),
                            linkage: src.linkage,
                            visibility: src.visibility,
                            align: src.align,
                            mutable: src.mutable,
                            tls: src.tls,
                            section: None,
                            init: src
                                .init
                                .as_ref()
                                .filter(|_| !armed(Canary::LtoMiniDropsDataDefinitions))
                                .map(|_| DataInit::Zeros(0)),
                        });
                        self.data_stamp[idx] = self.stamp;
                        self.data_slot[idx] = next.0;
                        SymbolRef::Data(next)
                    }
                }
            };
            self.refs.push(mini_ref);
        }
    }

    #[inline(always)]
    fn lookup_func(&self, final_func: FuncId) -> FuncId {
        let idx = final_func.index();
        assert!(self.func_stamp[idx] == self.stamp, "referenced function was seeded");
        FuncId(self.func_slot[idx])
    }

    #[inline(always)]
    fn lookup_data(&self, final_data: DataId) -> DataId {
        let idx = final_data.index();
        assert!(self.data_stamp[idx] == self.stamp, "referenced data was seeded");
        DataId(self.data_slot[idx])
    }
}

struct Worker {
    keyer: Keyer,
    record: Vec<u8>,
    refs: Vec<SymbolRef>,
    generator: Option<Box<dyn CodeGenerator>>,
    mini: MiniScratch,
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
        let src = fin.srcs[index];
        let (body_hash, addr_taken): (Key, &[bool]) = match src {
            Src::Image(source) => {
                let source = source as usize;
                self.refs.clear();
                for &target in fin.image.refs_of(source) {
                    self.refs.push(fin.to_final(target));
                }
                (fin.image.funcs[source].body_hash, fin.image.ref_addr_taken_of(source))
            }
            Src::Local(slot) => {
                let hashed = &fin.local_hashed[slot as usize];
                self.refs.clear();
                self.refs.extend_from_slice(&hashed.refs);
                (hashed.body_hash, &hashed.addr_taken)
            }
            Src::None => unreachable!("worker generates only defined functions"),
        };

        let key = self.keyer.finish(
            body_hash,
            self.refs
                .iter()
                .zip(addr_taken.iter())
                .map(|(target, taken)| fin.decl(*target, *taken)),
        );
        let link = if input.identities {
            link_id(&fin.shell, key, &self.refs, scratch)
        } else {
            Key([0, 0])
        };

        if matches!(src, Src::Image(_))
            && let Some(pack) = input.pack
        {
            if let Some(bytes) = pack.get(key)
                && let Ok(code) = decode(key, bytes, &self.refs)
            {
                self.hits += 1;
                self.pack_hits += 1;
                return Ok((code, key, link));
            }
            self.pack_misses += 1;
        }

        if input.store.get(key, &mut self.record)
            && let Ok(code) = decode(key, &self.record, &self.refs)
        {
            self.hits += 1;
            return Ok((code, key, link));
        }

        let code = match (src, input.upstream) {
            (Src::Local(slot), _) => {
                self.own_misses += 1;
                self.compile_local_miss(fin, input, index, slot as usize, key)?
            }
            (Src::Image(source), Some(upstream)) => {
                self.image_misses += 1;
                self.compile_image_miss(fin, input, index, source as usize, upstream, key)?
            }
            _ => {
                return Err(LtoError::Miss {
                    symbol: fin.shell.funcs[index].name.clone(),
                });
            }
        };

        self.mini.prepare_mini_pos();
        let mini_ref = &self.mini;
        if encode(key, &code, |target| mini_ref.mini_pos_of(target), &mut self.record) {
            input.store.put(key, &self.record);
        }
        let refs_slice = &self.refs;
        let to_final = |target: &CodeTarget| match target {
            CodeTarget::Symbol(symbol) => {
                let pos = mini_ref.mini_pos_of(*symbol).expect("mini code refers to its references") as usize;
                CodeTarget::Symbol(refs_slice[pos])
            }
            CodeTarget::Extern(name) => CodeTarget::Extern(name.clone()),
        };
        let mapped = CompiledFunction {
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
        };
        Ok((mapped, key, link))
    }

    fn compile_local_miss(
        &mut self,
        fin: &Final<'_>,
        input: &LtoInput<'_>,
        index: usize,
        slot: usize,
        key: Key,
    ) -> Result<CompiledFunction, LtoError> {
        input.store.missed(key, &fin.shell.funcs[index].name);
        self.mini.reset(fin.shell.funcs.len(), fin.shell.datas.len(), fin.local_sigs.len());
        let function = &fin.shell.funcs[index];
        self.mini.mini.funcs.push(Function {
            body: None,
            sig: fin.sigs[index].clone(),
            ..function.clone()
        });
        self.mini.seed_refs(fin, index, &self.refs);
        let mut body = fin.local_bodies[slot].clone();
        for inst in &mut body.insts {
            match inst {
                InstData::FuncAddr { func } => *func = self.mini.lookup_func(*func),
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = self.mini.lookup_data(*data),
                InstData::Call { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                    Callee::Direct(func) => *func = self.mini.lookup_func(*func),
                    Callee::Indirect(sig) => *sig = self.mini.map_sig(&fin.local_sigs, *sig),
                },
                _ => {}
            }
        }
        self.mini.mini.funcs[0].body = Some(body);
        self.compile_mini(input)
    }

    fn compile_image_miss(
        &mut self,
        fin: &Final<'_>,
        input: &LtoInput<'_>,
        index: usize,
        source: usize,
        upstream: &Module,
        key: Key,
    ) -> Result<CompiledFunction, LtoError> {
        input.store.missed(key, &fin.shell.funcs[index].name);
        self.mini.reset(fin.shell.funcs.len(), fin.shell.datas.len(), upstream.sigs.len());
        let function = &fin.shell.funcs[index];
        self.mini.mini.funcs.push(Function {
            body: None,
            sig: fin.sigs[index].clone(),
            ..function.clone()
        });
        self.mini.seed_refs(fin, index, &self.refs);
        let mut body = upstream.funcs[source].body.clone().expect("upstream source has a body");
        for inst in &mut body.insts {
            match inst {
                InstData::FuncAddr { func } => {
                    let SymbolRef::Func(target) = fin.to_final(SymbolRef::Func(*func)) else {
                        unreachable!();
                    };
                    *func = self.mini.lookup_func(target);
                }
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                    let SymbolRef::Data(target) = fin.to_final(SymbolRef::Data(*data)) else {
                        unreachable!();
                    };
                    *data = self.mini.lookup_data(target);
                }
                InstData::Call { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                    Callee::Direct(func) => {
                        let SymbolRef::Func(target) = fin.to_final(SymbolRef::Func(*func)) else {
                            unreachable!();
                        };
                        *func = self.mini.lookup_func(target);
                    }
                    Callee::Indirect(sig) => *sig = self.mini.map_sig(&upstream.sigs, *sig),
                },
                _ => {}
            }
        }
        self.mini.mini.funcs[0].body = Some(body);
        self.compile_mini(input)
    }

    fn compile_mini(&mut self, input: &LtoInput<'_>) -> Result<CompiledFunction, LtoError> {
        let generator = self
            .generator
            .get_or_insert_with(|| nanorust_backend::code_generator(input.context.target));
        generator
            .compile_function(&self.mini.mini, FuncId(0), input.context.opt)
            .map_err(LtoError::Backend)
    }
}

struct Names<'a> {
    image: &'a Image,
    own: HashMap<Cow<'a, str>, SymbolRef, FxBuild>,
}

impl<'a> Names<'a> {
    fn new(image: &'a Image, own_capacity: usize) -> Names<'a> {
        Names {
            image,
            own: HashMap::with_capacity_and_hasher(own_capacity, FxBuild),
        }
    }

    fn get(&self, name: &str) -> Option<SymbolRef> {
        self.image.lookup(name).or_else(|| self.own.get(name).copied())
    }

    fn contains(&self, name: &str) -> bool {
        self.image.lookup(name).is_some() || self.own.contains_key(name)
    }

    fn insert_borrowed(&mut self, name: &'a str, target: SymbolRef) {
        self.own.insert(Cow::Borrowed(name), target);
    }

    fn insert_owned(&mut self, name: String, target: SymbolRef) {
        self.own.insert(Cow::Owned(name), target);
    }

    fn unique_local(&self, base: &str) -> String {
        for attempt in 0u32.. {
            let candidate = format!("{base}.lto1.{attempt}");
            if !self.contains(&candidate) {
                return candidate;
            }
        }
        unreachable!("u32 exhausted")
    }
}

fn prefer(existing: Linkage, incoming: Linkage) -> Option<bool> {
    match (existing, incoming) {
        (_, Linkage::Import) => Some(false),
        (Linkage::Import, _) => Some(true),
        (Linkage::Weak, Linkage::Export) => Some(!armed(Canary::LtoFastKeepsUpstreamWeak)),
        (Linkage::Weak, Linkage::Weak) | (Linkage::Export, Linkage::Weak) => Some(false),
        _ => None,
    }
}

fn body_refs(body: &Body, mut on_ref: impl FnMut(SymbolRef)) {
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            match body.insts[inst.index()] {
                InstData::FuncAddr { func } => on_ref(SymbolRef::Func(func)),
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => on_ref(SymbolRef::Data(data)),
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Direct(func),
                    ..
                } => on_ref(SymbolRef::Func(func)),
                _ => {}
            }
        }
    }
}

fn remap_body(body: &mut Body, func_map: &[FuncId], data_map: &[DataId]) {
    for inst in &mut body.insts {
        match inst {
            InstData::FuncAddr { func } => *func = func_map[func.index()],
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = data_map[data.index()],
            InstData::Call {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Direct(func),
                ..
            } => *func = func_map[func.index()],
            _ => {}
        }
    }
}

fn remap_body_to_final(body: &mut Body, func_of_m: &[u32], data_of_m: &[u32]) {
    for inst in &mut body.insts {
        match inst {
            InstData::FuncAddr { func } => {
                let id = func_of_m[func.index()];
                assert!(id != DEAD, "live body refers only to live functions");
                *func = FuncId(id);
            }
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                let id = data_of_m[data.index()];
                assert!(id != DEAD, "live body refers only to live datas");
                *data = DataId(id);
            }
            InstData::Call {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Direct(func),
                ..
            } => {
                let id = func_of_m[func.index()];
                assert!(id != DEAD, "live body refers only to live functions");
                *func = FuncId(id);
            }
            _ => {}
        }
    }
}

fn hash_module_targets(module: &Module, targets: &[usize], context: &KeyContext, threads: usize) -> Vec<LocalHashed> {
    if targets.is_empty() {
        return Vec::new();
    }
    let chunk_count = targets.len().div_ceil(HASH_CHUNK_FUNCS);
    if threads <= 1 || chunk_count <= 1 {
        let mut keyer = Keyer::new();
        let mut out = Vec::with_capacity(targets.len());
        for &index in targets {
            let body_hash = keyer.body_hash(module, FuncId::new(index), context);
            out.push(LocalHashed {
                body_hash,
                refs: keyer.refs().to_vec(),
                addr_taken: keyer.addr_taken().to_vec(),
            });
        }
        return out;
    }
    let next = AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Vec<LocalHashed>>> = (0..chunk_count).map(|_| std::sync::Mutex::new(Vec::new())).collect();
    std::thread::scope(|scope| {
        let workers = threads.min(chunk_count);
        for _ in 0..workers {
            scope.spawn(|| {
                let mut keyer = Keyer::new();
                loop {
                    let chunk_idx = next.fetch_add(1, Ordering::Relaxed);
                    if chunk_idx >= chunk_count {
                        break;
                    }
                    let start = chunk_idx * HASH_CHUNK_FUNCS;
                    let end = (start + HASH_CHUNK_FUNCS).min(targets.len());
                    let mut local = Vec::with_capacity(end - start);
                    for &index in &targets[start..end] {
                        let body_hash = keyer.body_hash(module, FuncId::new(index), context);
                        local.push(LocalHashed {
                            body_hash,
                            refs: keyer.refs().to_vec(),
                            addr_taken: keyer.addr_taken().to_vec(),
                        });
                    }
                    *slots[chunk_idx].lock().expect("unique slot") = local;
                }
            });
        }
    });
    let mut out = Vec::with_capacity(targets.len());
    for slot in slots {
        out.extend(slot.into_inner().expect("unique slot"));
    }
    out
}

pub fn prepare<'a>(input: &LtoInput<'a>) -> Result<Prepared<'a>, LtoError> {
    let image = input.image;
    let own = input.own;
    assert_eq!(image.target, input.context.target, "LTO image target mismatch");
    assert_eq!(image.opt, input.context.opt, "LTO image opt mismatch");
    assert_eq!(image.salt, input.context.salt, "LTO image salt mismatch");
    let threads = input.threads.max(1);
    let mut stats = FastStats::default();
    let upstream_count = image.funcs.len();

    let mut names = Names::new(image, own.funcs.len() + own.datas.len());
    let mut funcs: Vec<Function> = Vec::with_capacity(image.funcs.len() + own.funcs.len());
    let mut srcs: Vec<Src> = Vec::with_capacity(image.funcs.len() + own.funcs.len());
    let mut is_own_source: Vec<Option<usize>> = Vec::with_capacity(image.funcs.len() + own.funcs.len());

    for (index, func) in image.funcs.iter().enumerate() {
        if func.linkage == Linkage::Local {
            names.insert_borrowed(&func.name, SymbolRef::Func(FuncId::new(index)));
        }
        funcs.push(Function {
            name: func.name.clone(),
            sig: image.sigs[func.sig as usize].clone(),
            linkage: func.linkage,
            visibility: func.visibility,
            target_features: func.target_features,
            inline: func.inline,
            cold: func.cold,
            body: None,
        });
        srcs.push(if func.has_body { Src::Image(index as u32) } else { Src::None });
        is_own_source.push(None);
    }

    let mut datas: Vec<Data> = Vec::with_capacity(image.datas.len() + own.datas.len());
    for (index, data) in image.datas.iter().enumerate() {
        if data.linkage == Linkage::Local {
            names.insert_borrowed(&data.name, SymbolRef::Data(DataId::new(index)));
        }
        datas.push(data.clone());
    }

    let mut own_func_map: Vec<FuncId> = Vec::with_capacity(own.funcs.len());
    let mut own_data_map: Vec<DataId> = Vec::with_capacity(own.datas.len());

    for (index, function) in own.funcs.iter().enumerate() {
        let defined = function.body.is_some();
        if function.linkage == Linkage::Local {
            let name = if names.contains(&function.name) {
                names.unique_local(&function.name)
            } else {
                function.name.clone()
            };
            let id = FuncId::new(funcs.len());
            names.insert_owned(name.clone(), SymbolRef::Func(id));
            funcs.push(Function {
                name,
                sig: function.sig.clone(),
                linkage: function.linkage,
                visibility: function.visibility,
                target_features: function.target_features,
                inline: function.inline,
                cold: function.cold,
                body: None,
            });
            srcs.push(if defined { Src::Local(index as u32) } else { Src::None });
            is_own_source.push(if defined { Some(index) } else { None });
            own_func_map.push(id);
            continue;
        }
        match names.get(&function.name) {
            Some(SymbolRef::Func(id)) => {
                match prefer(funcs[id.index()].linkage, function.linkage) {
                    Some(true) => {
                        let slot = id.index();
                        funcs[slot].sig = function.sig.clone();
                        funcs[slot].linkage = function.linkage;
                        funcs[slot].visibility = function.visibility;
                        funcs[slot].target_features = function.target_features;
                        funcs[slot].inline = function.inline;
                        funcs[slot].cold = function.cold;
                        srcs[slot] = if defined { Src::Local(index as u32) } else { Src::None };
                        is_own_source[slot] = if defined { Some(index) } else { None };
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
                names.insert_borrowed(&function.name, SymbolRef::Func(id));
                funcs.push(Function {
                    name: function.name.clone(),
                    sig: function.sig.clone(),
                    linkage: function.linkage,
                    visibility: function.visibility,
                    target_features: function.target_features,
                    inline: function.inline,
                    cold: function.cold,
                    body: None,
                });
                srcs.push(if defined { Src::Local(index as u32) } else { Src::None });
                is_own_source.push(if defined { Some(index) } else { None });
                own_func_map.push(id);
            }
        }
    }

    let mut own_data_slots: Vec<(usize, usize)> = Vec::new();
    for (index, data) in own.datas.iter().enumerate() {
        let make_empty = |name: String| Data {
            name,
            linkage: data.linkage,
            visibility: data.visibility,
            align: data.align,
            mutable: data.mutable,
            tls: data.tls,
            section: data.section.clone(),
            init: None,
        };
        if data.linkage == Linkage::Local {
            let name = if names.contains(&data.name) {
                names.unique_local(&data.name)
            } else {
                data.name.clone()
            };
            let id = DataId::new(datas.len());
            names.insert_owned(name.clone(), SymbolRef::Data(id));
            datas.push(make_empty(name));
            if data.init.is_some() {
                own_data_slots.push((id.index(), index));
            }
            own_data_map.push(id);
            continue;
        }
        match names.get(&data.name) {
            Some(SymbolRef::Data(id)) => {
                match prefer(datas[id.index()].linkage, data.linkage) {
                    Some(true) => {
                        let name = datas[id.index()].name.clone();
                        datas[id.index()] = make_empty(name);
                        if data.init.is_some() {
                            own_data_slots.push((id.index(), index));
                        }
                    }
                    Some(false) => {}
                    None => return Err(LtoError::Link(LinkError::DuplicateDefinition { name: data.name.clone() })),
                }
                own_data_map.push(id);
            }
            Some(SymbolRef::Func(_)) => return Err(LtoError::Link(LinkError::KindMismatch { name: data.name.clone() })),
            None => {
                let id = DataId::new(datas.len());
                names.insert_borrowed(&data.name, SymbolRef::Data(id));
                datas.push(make_empty(data.name.clone()));
                if data.init.is_some() {
                    own_data_slots.push((id.index(), index));
                }
                own_data_map.push(id);
            }
        }
    }

    for (slot, index) in own_data_slots {
        let source = &own.datas[index];
        let mut init = source.init.clone();
        if let Some(DataInit::Bytes { relocs, .. }) = &mut init {
            for reloc in relocs.iter_mut() {
                reloc.target = match reloc.target {
                    SymbolRef::Func(f) => SymbolRef::Func(own_func_map[f.index()]),
                    SymbolRef::Data(d) => SymbolRef::Data(own_data_map[d.index()]),
                };
            }
        }
        datas[slot].align = source.align;
        datas[slot].mutable = source.mutable;
        datas[slot].tls = source.tls;
        datas[slot].init = init;
    }

    let mut own_func_ids: Vec<FuncId> = Vec::new();
    for (slot, own_index) in is_own_source.iter().enumerate() {
        if let Some(o_idx) = own_index {
            let mut body = own.funcs[*o_idx].body.clone().expect("own source has a body");
            remap_body(&mut body, &own_func_map, &own_data_map);
            funcs[slot].body = Some(body);
            own_func_ids.push(FuncId::new(slot));
        }
    }
    let upstream_active: Vec<bool> = (0..upstream_count).map(|u| matches!(srcs[u], Src::Image(_))).collect();

    let keep_name = |name: &str| input.exported.contains(name) || (input.always_kept)(name);
    let mut exported_funcs = vec![false; funcs.len()];
    let mut exported_datas = vec![false; datas.len()];
    for &name in input.exported {
        if let Some(target) = names.get(name) {
            match target {
                SymbolRef::Func(func) => exported_funcs[func.index()] = true,
                SymbolRef::Data(data) => exported_datas[data.index()] = true,
            }
        }
    }
    for (index, function) in funcs.iter_mut().enumerate() {
        if srcs[index] == Src::None || function.linkage == Linkage::Local {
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
    for (index, data) in datas.iter_mut().enumerate() {
        if data.init.is_none() || data.linkage == Linkage::Local || data.section.is_some() {
            continue;
        }
        let kept = exported_datas[index]
            || match image.data_kept.get(index) {
                Some(kept) => *kept,
                None => (input.always_kept)(&data.name),
            };
        if !kept {
            data.linkage = Linkage::Local;
            stats.internalized += 1;
        }
    }

    let mut sigs = own.sigs.clone();
    if input.context.opt == OptLevel::Speed && !image.inline_bodies.is_empty() && !own_func_ids.is_empty() {
        let (thin_stats, specialized_ids) = optimize_cross_cgu(CrossCguInput {
            funcs: &mut funcs,
            datas: &mut datas,
            sigs: &mut sigs,
            own_func_ids: &own_func_ids,
            upstream_count,
            summaries: &image.inline_bodies,
            summary_sigs: &image.inline_sigs,
            upstream_active: &upstream_active,
            threads,
        });
        stats.thin_inlined = thin_stats.inlined as usize;
        stats.thin_devirtualized = thin_stats.devirtualized as usize;
        stats.thin_specialized = thin_stats.specialized as usize;
        for _ in specialized_ids {
            srcs.push(Src::Local(u32::MAX));
        }
    }

    let mut precompiled = image.precompiled.clone();
    precompiled.extend(input.own_precompiled.iter().map(|(name, helper)| (name.clone(), helper.clone())));

    let mut live_funcs = vec![false; funcs.len()];
    let mut live_datas = vec![false; datas.len()];
    let mut pinned_funcs = vec![false; funcs.len()];
    let mut pinned_datas = vec![false; datas.len()];
    let mut work: Vec<SymbolRef> = Vec::with_capacity((funcs.len() / 4).max(64));

    let visit = |target: SymbolRef, live_f: &mut [bool], live_d: &mut [bool], work: &mut Vec<SymbolRef>| {
        let live = match target {
            SymbolRef::Func(func) => &mut live_f[func.index()],
            SymbolRef::Data(data) => &mut live_d[data.index()],
        };
        if !*live {
            *live = true;
            work.push(target);
        }
    };

    for (index, function) in funcs.iter().enumerate() {
        if function.linkage != Linkage::Local && function.linkage != Linkage::Import {
            visit(SymbolRef::Func(FuncId::new(index)), &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    for (index, data) in datas.iter().enumerate() {
        if (data.linkage != Linkage::Local && data.linkage != Linkage::Import) || data.section.is_some() {
            visit(SymbolRef::Data(DataId::new(index)), &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    for (name, helper) in &precompiled {
        if helper.linkage != Linkage::Local
            && keep_name(name)
            && let Some(target) = names.get(name)
        {
            match target {
                SymbolRef::Func(f) => pinned_funcs[f.index()] = true,
                SymbolRef::Data(d) => pinned_datas[d.index()] = true,
            }
            visit(target, &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    if !armed(Canary::LtoRootsSkipHelperRelocs) {
        for helper in precompiled.values() {
            for reloc in &helper.relocs {
                if let Some(target) = names.get(&reloc.symbol) {
                    match target {
                        SymbolRef::Func(f) => pinned_funcs[f.index()] = true,
                        SymbolRef::Data(d) => pinned_datas[d.index()] = true,
                    }
                    visit(target, &mut live_funcs, &mut live_datas, &mut work);
                }
            }
        }
    }

    while let Some(item) = work.pop() {
        match item {
            SymbolRef::Func(func) => match srcs[func.index()] {
                Src::Image(source) => {
                    for &target in image.refs_of(source as usize) {
                        visit(target, &mut live_funcs, &mut live_datas, &mut work);
                    }
                }
                Src::Local(_) => {
                    let body = funcs[func.index()].body.as_ref().expect("local source has body");
                    body_refs(body, |target| visit(target, &mut live_funcs, &mut live_datas, &mut work));
                }
                Src::None => {}
            },
            SymbolRef::Data(data) => {
                if let Some(DataInit::Bytes { relocs, .. }) = &datas[data.index()].init
                    && !armed(Canary::LtoFastSkipsDataRefs)
                {
                    for reloc in relocs {
                        visit(reloc.target, &mut live_funcs, &mut live_datas, &mut work);
                    }
                }
            }
        }
    }

    let mut local_targets: Vec<usize> = Vec::new();
    for (index, &live) in live_funcs.iter().enumerate() {
        if live && matches!(srcs[index], Src::Local(_)) {
            local_targets.push(index);
        }
    }
    let unified_module = Module { funcs, datas, sigs };
    let mut hashed_locals = hash_module_targets(&unified_module, &local_targets, input.context, threads);
    let Module {
        mut funcs,
        mut datas,
        sigs,
    } = unified_module;

    let mut local_hash_slot = vec![DEAD; funcs.len()];
    for (pos, &func_idx) in local_targets.iter().enumerate() {
        local_hash_slot[func_idx] = pos as u32;
    }

    let func_infos: Vec<Option<FuncDedupInfo<'_>>> = (0..funcs.len())
        .map(|idx| {
            if !live_funcs[idx] {
                return None;
            }
            match srcs[idx] {
                Src::Image(u) => Some(FuncDedupInfo {
                    body_hash: image.funcs[u as usize].body_hash,
                    refs: image.refs_of(u as usize),
                    addr_taken: image.ref_addr_taken_of(u as usize),
                    linkage: funcs[idx].linkage,
                    is_image: true,
                    defined: true,
                }),
                Src::Local(_) => {
                    let slot = local_hash_slot[idx] as usize;
                    let hashed = &hashed_locals[slot];
                    Some(FuncDedupInfo {
                        body_hash: hashed.body_hash,
                        refs: &hashed.refs,
                        addr_taken: &hashed.addr_taken,
                        linkage: funcs[idx].linkage,
                        is_image: false,
                        defined: true,
                    })
                }
                Src::None => None,
            }
        })
        .collect();

    let dedup_res = deduplicate(
        &func_infos,
        &mut datas,
        &mut live_funcs,
        &mut live_datas,
        &pinned_funcs,
        &pinned_datas,
    );
    drop(func_infos);
    stats.dedup_funcs = dedup_res.stats.funcs_merged as usize;
    stats.dedup_datas = dedup_res.stats.rodata_merged as usize;

    let final_sigs_table = if dedup_res.stats.funcs_merged > 0 || dedup_res.stats.rodata_merged > 0 {
        let mut rehash_targets: Vec<usize> = Vec::new();
        for &idx in &local_targets {
            if !live_funcs[idx] {
                continue;
            }
            let slot = local_hash_slot[idx] as usize;
            let refs = &hashed_locals[slot].refs;
            let mut changed = false;
            for &sym in refs {
                let mapped = match sym {
                    SymbolRef::Func(f) => SymbolRef::Func(dedup_res.func_alias[f.index()]),
                    SymbolRef::Data(d) => SymbolRef::Data(dedup_res.data_alias[d.index()]),
                };
                if mapped != sym {
                    changed = true;
                    break;
                }
            }
            if changed {
                let body = funcs[idx].body.as_mut().expect("local source has body");
                rewrite_body_symbols(body, &dedup_res.func_alias, &dedup_res.data_alias);
                rehash_targets.push(idx);
            }
        }
        if !rehash_targets.is_empty() {
            let temp_module = Module { funcs, datas, sigs };
            let rehashed = hash_module_targets(&temp_module, &rehash_targets, input.context, threads);
            funcs = temp_module.funcs;
            datas = temp_module.datas;
            for (&idx, updated) in rehash_targets.iter().zip(rehashed) {
                hashed_locals[local_hash_slot[idx] as usize] = updated;
            }
            temp_module.sigs
        } else {
            sigs
        }
    } else {
        sigs
    };

    finish_prepare(
        funcs,
        datas,
        final_sigs_table,
        srcs,
        live_funcs,
        live_datas,
        dedup_res.func_alias,
        dedup_res.data_alias,
        local_hash_slot,
        hashed_locals,
        precompiled,
        stats,
        image,
    )
}

#[allow(clippy::too_many_arguments)]
fn finish_prepare<'a>(
    mut funcs: Vec<Function>,
    mut datas: Vec<Data>,
    local_sigs: Vec<Signature>,
    srcs: Vec<Src>,
    live_funcs: Vec<bool>,
    live_datas: Vec<bool>,
    func_alias: Vec<FuncId>,
    data_alias: Vec<DataId>,
    local_hash_slot: Vec<u32>,
    mut hashed_locals: Vec<LocalHashed>,
    precompiled: BTreeMap<String, Precompiled>,
    mut stats: FastStats,
    image: &'a Image,
) -> Result<Prepared<'a>, LtoError> {
    let mut live_func_slot = vec![DEAD; funcs.len()];
    let mut live_func_count = 0u32;
    for (index, &live) in live_funcs.iter().enumerate() {
        if live {
            live_func_slot[index] = live_func_count;
            live_func_count += 1;
        } else {
            stats.removed_funcs += 1;
        }
    }
    let mut func_of_m = vec![DEAD; funcs.len()];
    for index in 0..funcs.len() {
        let canon = func_alias[index].index();
        if live_funcs[canon] {
            func_of_m[index] = live_func_slot[canon];
        }
    }

    let mut live_data_slot = vec![DEAD; datas.len()];
    let mut live_data_count = 0u32;
    for (index, &live) in live_datas.iter().enumerate() {
        if live {
            live_data_slot[index] = live_data_count;
            live_data_count += 1;
        } else {
            stats.removed_datas += 1;
        }
    }
    let mut data_of_m = vec![DEAD; datas.len()];
    for index in 0..datas.len() {
        let canon = data_alias[index].index();
        if live_datas[canon] {
            data_of_m[index] = live_data_slot[canon];
        }
    }

    let mut shell = Module::new();
    shell.funcs.reserve(live_func_count as usize);
    shell.datas.reserve(live_data_count as usize);
    let mut final_sigs: Vec<Signature> = Vec::with_capacity(live_func_count as usize);
    let mut final_srcs: Vec<Src> = Vec::with_capacity(live_func_count as usize);
    let mut defined: Vec<bool> = Vec::with_capacity(live_func_count as usize);
    let mut local_bodies: Vec<Body> = Vec::new();
    let mut local_hashed: Vec<LocalHashed> = Vec::new();

    for (index, mut function) in funcs.drain(..).enumerate() {
        if !live_funcs[index] {
            continue;
        }
        let sig = std::mem::replace(
            &mut function.sig,
            Signature {
                call_conv: CallConv::C,
                params: Vec::new(),
                returns: Vec::new(),
                variadic: None,
            },
        );
        final_sigs.push(sig);
        match srcs[index] {
            Src::Image(u) => {
                final_srcs.push(Src::Image(u));
                defined.push(true);
            }
            Src::Local(_) => {
                let slot = local_bodies.len() as u32;
                let mut body = function.body.take().expect("local source has body");
                remap_body_to_final(&mut body, &func_of_m, &data_of_m);
                local_bodies.push(body);
                let hash_pos = local_hash_slot[index] as usize;
                let mut hashed = std::mem::replace(
                    &mut hashed_locals[hash_pos],
                    LocalHashed {
                        body_hash: Key::from_bytes([0; 16]),
                        refs: Vec::new(),
                        addr_taken: Vec::new(),
                    },
                );
                for sym in &mut hashed.refs {
                    *sym = match *sym {
                        SymbolRef::Func(f) => SymbolRef::Func(FuncId(func_of_m[f.index()])),
                        SymbolRef::Data(d) => SymbolRef::Data(DataId(data_of_m[d.index()])),
                    };
                }
                local_hashed.push(hashed);
                final_srcs.push(Src::Local(slot));
                defined.push(true);
            }
            Src::None => {
                final_srcs.push(Src::None);
                defined.push(false);
            }
        }
        function.body = None;
        shell.funcs.push(function);
    }

    for (index, mut data) in datas.drain(..).enumerate() {
        if !live_datas[index] {
            continue;
        }
        if let Some(DataInit::Bytes { relocs, .. }) = &mut data.init {
            for reloc in relocs.iter_mut() {
                let (id, target) = match reloc.target {
                    SymbolRef::Func(f) => {
                        let id = func_of_m[f.index()];
                        (id, SymbolRef::Func(FuncId(id)))
                    }
                    SymbolRef::Data(d) => {
                        let id = data_of_m[d.index()];
                        (id, SymbolRef::Data(DataId(id)))
                    }
                };
                assert!(id != DEAD, "live data refers only to live symbols");
                reloc.target = target;
            }
        }
        shell.datas.push(data);
    }

    stats.functions = shell.funcs.len();
    stats.own_live = local_bodies.len();
    stats.datas = shell.datas.len();

    let fin = Final {
        shell,
        sigs: final_sigs,
        srcs: final_srcs,
        defined,
        func_of_m,
        data_of_m,
        local_bodies,
        local_hashed,
        local_sigs,
        image,
    };
    Ok(Prepared { fin, precompiled, stats })
}

pub fn generate(prepared: &mut Prepared<'_>, input: &LtoInput<'_>) -> Result<Generated, LtoError> {
    let fin = &prepared.fin;
    let stats = &mut prepared.stats;
    let count = fin.shell.funcs.len();
    let next = AtomicUsize::new(0);
    let mut parts: Vec<(Vec<Done>, [usize; 5])> = Vec::new();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..input.threads.clamp(1, count.max(1)))
            .map(|_| {
                scope.spawn(|| {
                    let mut worker = Worker {
                        keyer: Keyer::new(),
                        record: Vec::new(),
                        refs: Vec::new(),
                        generator: None,
                        mini: MiniScratch::new(),
                        hits: 0,
                        own_misses: 0,
                        image_misses: 0,
                        pack_hits: 0,
                        pack_misses: 0,
                    };
                    let mut scratch: Vec<u8> = Vec::new();
                    let mut done: Vec<Done> = Vec::new();
                    loop {
                        let start = next.fetch_add(CHUNK_FUNCTIONS, Ordering::Relaxed);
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
