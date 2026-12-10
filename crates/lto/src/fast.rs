use crate::dedup::{FuncDedupInfo, build_tail_call_stub, deduplicate, rewrite_body_symbols};
use crate::image::Image;
use crate::pack::Pack;
use crate::thin::{CrossCguInput, optimize_cross_cgu};
use crate::{DataTable, FxBuild};
use nanorust_backend::{BackendError, CodeGenerator, CodeTarget, CompiledFunction, OptLevel, Precompiled};
use nanorust_fncache::{
    Decl, FNID_SECTION, FnId, Key, KeyContext, Keyer, RecordStore, decode_view, encode, encode_fnids, link_id, remap_compiled,
};
use nanorust_index::{DenseBitSet, IndexSlice, IndexVec};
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
    addr_taken: DenseBitSet<usize>,
}

struct Final<'a> {
    shell: Module,
    sigs: IndexVec<FuncId, Signature>,
    srcs: IndexVec<FuncId, Src>,
    defined: DenseBitSet<FuncId>,
    func_of_m: IndexVec<FuncId, u32>,
    data_of_m: IndexVec<DataId, u32>,
    local_bodies: Vec<Body>,
    local_hashed: Vec<LocalHashed>,
    local_sigs: IndexVec<SigId, Signature>,
    image: &'a Image,
}

pub struct Prepared<'a> {
    fin: Final<'a>,
    precompiled: BTreeMap<String, Precompiled>,
    pub stats: FastStats,
}

pub struct Generated {
    compiled: IndexVec<FuncId, Option<CompiledFunction>>,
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
                let id = self.func_of_m[func];
                assert!(id != DEAD, "live function refers only to live functions");
                SymbolRef::Func(FuncId(id))
            }
            SymbolRef::Data(data) => {
                let id = self.data_of_m[data];
                assert!(id != DEAD, "live function refers only to live datas");
                SymbolRef::Data(DataId(id))
            }
        }
    }

    #[inline(always)]
    fn decl(&self, target: SymbolRef, addr_taken: bool) -> Decl<'_> {
        match target {
            SymbolRef::Func(func) => {
                let function = &self.shell.funcs[func];
                Decl::Func {
                    sig: &self.sigs[func],
                    linkage: function.linkage,
                    visibility: function.visibility,
                    defined: addr_taken && self.defined.contains(func),
                    cold: function.cold,
                }
            }
            SymbolRef::Data(data) => {
                let item = &self.shell.datas[data];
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
    func_stamp: IndexVec<FuncId, u32>,
    func_slot: IndexVec<FuncId, FuncId>,
    data_stamp: IndexVec<DataId, u32>,
    data_slot: IndexVec<DataId, DataId>,
    sig_stamp: IndexVec<SigId, u32>,
    sig_slot: IndexVec<SigId, SigId>,
    mini_func_stamp: IndexVec<FuncId, u32>,
    mini_func_pos: IndexVec<FuncId, u32>,
    mini_data_stamp: IndexVec<DataId, u32>,
    mini_data_pos: IndexVec<DataId, u32>,
    stamp: u32,
}

impl MiniScratch {
    fn new() -> MiniScratch {
        MiniScratch {
            mini: Module::new(),
            refs: Vec::with_capacity(32),
            func_stamp: IndexVec::new(),
            func_slot: IndexVec::new(),
            data_stamp: IndexVec::new(),
            data_slot: IndexVec::new(),
            sig_stamp: IndexVec::new(),
            sig_slot: IndexVec::new(),
            mini_func_stamp: IndexVec::new(),
            mini_func_pos: IndexVec::new(),
            mini_data_stamp: IndexVec::new(),
            mini_data_pos: IndexVec::new(),
            stamp: 0,
        }
    }

    fn reset(&mut self, funcs_len: usize, datas_len: usize, sigs_len: usize) {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.func_stamp.raw.fill(0);
            self.data_stamp.raw.fill(0);
            self.sig_stamp.raw.fill(0);
            self.mini_func_stamp.raw.fill(0);
            self.mini_data_stamp.raw.fill(0);
            self.stamp = 1;
        }
        if self.func_stamp.len() < funcs_len {
            self.func_stamp.resize(funcs_len, 0);
            self.func_slot.resize(funcs_len, FuncId(0));
        }
        if self.data_stamp.len() < datas_len {
            self.data_stamp.resize(datas_len, 0);
            self.data_slot.resize(datas_len, DataId(0));
        }
        if self.sig_stamp.len() < sigs_len {
            self.sig_stamp.resize(sigs_len, 0);
            self.sig_slot.resize(sigs_len, SigId(0));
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
                    if self.mini_func_stamp[f] != s {
                        self.mini_func_stamp[f] = s;
                        self.mini_func_pos[f] = pos as u32;
                    }
                }
                SymbolRef::Data(d) => {
                    if self.mini_data_stamp[d] != s {
                        self.mini_data_stamp[d] = s;
                        self.mini_data_pos[d] = pos as u32;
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
                if self.mini_func_stamp.get(f).copied() == Some(s) {
                    Some(self.mini_func_pos[f])
                } else {
                    None
                }
            }
            SymbolRef::Data(d) => {
                if self.mini_data_stamp.get(d).copied() == Some(s) {
                    Some(self.mini_data_pos[d])
                } else {
                    None
                }
            }
        }
    }

    fn map_sig(&mut self, source_sigs: &IndexSlice<SigId, Signature>, id: SigId) -> SigId {
        if self.sig_stamp[id] == self.stamp {
            return self.sig_slot[id];
        }
        let next = self.mini.sigs.push(source_sigs[id].clone());
        self.sig_stamp[id] = self.stamp;
        self.sig_slot[id] = next;
        next
    }

    fn seed_refs(&mut self, fin: &Final<'_>, self_index: FuncId, final_refs: &[SymbolRef]) {
        for &target in final_refs {
            let mini_ref = match target {
                SymbolRef::Func(func) if func == self_index => {
                    self.func_stamp[func] = self.stamp;
                    self.func_slot[func] = FuncId(0);
                    SymbolRef::Func(FuncId(0))
                }
                SymbolRef::Func(func) => {
                    if self.func_stamp[func] == self.stamp {
                        SymbolRef::Func(self.func_slot[func])
                    } else {
                        let callee = &fin.shell.funcs[func];
                        let next = self.mini.funcs.push(Function {
                            body: fin.defined.contains(func).then(Body::default),
                            sig: fin.sigs[func].clone(),
                            ..callee.clone()
                        });
                        self.func_stamp[func] = self.stamp;
                        self.func_slot[func] = next;
                        SymbolRef::Func(next)
                    }
                }
                SymbolRef::Data(data) => {
                    if self.data_stamp[data] == self.stamp {
                        SymbolRef::Data(self.data_slot[data])
                    } else {
                        let src = &fin.shell.datas[data];
                        let next = self.mini.datas.push(Data {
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
                        self.data_stamp[data] = self.stamp;
                        self.data_slot[data] = next;
                        SymbolRef::Data(next)
                    }
                }
            };
            self.refs.push(mini_ref);
        }
    }

    #[inline(always)]
    fn lookup_func(&self, final_func: FuncId) -> FuncId {
        assert!(self.func_stamp[final_func] == self.stamp, "referenced function was seeded");
        self.func_slot[final_func]
    }

    #[inline(always)]
    fn lookup_data(&self, final_data: DataId) -> DataId {
        assert!(self.data_stamp[final_data] == self.stamp, "referenced data was seeded");
        self.data_slot[final_data]
    }
}

struct Worker {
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

type Done = (FuncId, Result<(CompiledFunction, Key, Key), LtoError>);

fn fill_final_refs<'a>(fin: &'a Final<'_>, index: FuncId, out: &mut Vec<SymbolRef>) -> (Key, &'a DenseBitSet<usize>, usize) {
    out.clear();
    match fin.srcs[index] {
        Src::Image(source) => {
            let source = source as usize;
            for &target in fin.image.refs_of(source) {
                out.push(fin.to_final(target));
            }
            let function = &fin.image.funcs[source];
            (function.body_hash, &fin.image.ref_addr_taken, function.refs_start as usize)
        }
        Src::Local(slot) => {
            let hashed = &fin.local_hashed[slot as usize];
            out.extend_from_slice(&hashed.refs);
            (hashed.body_hash, &hashed.addr_taken, 0)
        }
        Src::None => unreachable!("worker generates only defined functions"),
    }
}

struct GenGroup {
    key: Key,
    primary: FuncId,
    dups_start: u32,
    dups_end: u32,
}

impl Worker {
    #[allow(clippy::too_many_arguments)]
    fn generate_group(
        &mut self,
        fin: &Final<'_>,
        input: &LtoInput<'_>,
        group: &GenGroup,
        dups: &[FuncId],
        scratch: &mut Vec<u8>,
        dup_refs: &mut Vec<SymbolRef>,
        done: &mut Vec<Done>,
    ) {
        let index = group.primary;
        let key = group.key;
        let src = fin.srcs[index];
        let _ = fill_final_refs(fin, index, &mut self.refs);
        let link = if input.identities {
            link_id(&fin.shell, key, &self.refs, scratch)
        } else {
            Key([0, 0])
        };
        let group_dups = &dups[group.dups_start as usize..group.dups_end as usize];

        if matches!(src, Src::Image(_))
            && let Some(pack) = input.pack
        {
            if let Some(bytes) = pack.get(key)
                && let Ok(view) = decode_view(key, bytes)
                && let Ok(code) = view.materialize(&self.refs)
            {
                self.hits += 1 + group_dups.len();
                self.pack_hits += 1;
                for &dup_idx in group_dups {
                    let _ = fill_final_refs(fin, dup_idx, dup_refs);
                    let dup_link = if input.identities {
                        link_id(&fin.shell, key, dup_refs, scratch)
                    } else {
                        Key([0, 0])
                    };
                    if matches!(fin.srcs[dup_idx], Src::Image(_)) {
                        self.pack_hits += 1;
                    }
                    let dup_code = if dup_refs.as_slice() == self.refs.as_slice() {
                        code.clone()
                    } else {
                        view.materialize(dup_refs).expect("validated pack record decodes for dup")
                    };
                    done.push((dup_idx, Ok((dup_code, key, dup_link))));
                }
                done.push((index, Ok((code, key, link))));
                return;
            }
            self.pack_misses += 1;
            for &dup_idx in group_dups {
                if matches!(fin.srcs[dup_idx], Src::Image(_)) {
                    self.pack_misses += 1;
                }
            }
        }

        if input.store.get(key, &mut self.record)
            && let Ok(view) = decode_view(key, &self.record)
            && let Ok(code) = view.materialize(&self.refs)
        {
            self.hits += 1 + group_dups.len();
            for &dup_idx in group_dups {
                let _ = fill_final_refs(fin, dup_idx, dup_refs);
                let dup_link = if input.identities {
                    link_id(&fin.shell, key, dup_refs, scratch)
                } else {
                    Key([0, 0])
                };
                let dup_code = if dup_refs.as_slice() == self.refs.as_slice() {
                    code.clone()
                } else {
                    view.materialize(dup_refs).expect("validated store record decodes for dup")
                };
                done.push((dup_idx, Ok((dup_code, key, dup_link))));
            }
            done.push((index, Ok((code, key, link))));
            return;
        }

        let code_res = match (src, input.upstream) {
            (Src::Local(slot), _) => {
                self.own_misses += 1;
                self.compile_local_miss(fin, input, index, slot as usize, key)
            }
            (Src::Image(source), Some(upstream)) => {
                self.image_misses += 1;
                self.compile_image_miss(fin, input, index, source as usize, upstream, key)
            }
            _ => {
                if let Some(&local_dup) = group_dups.iter().find(|&&d| matches!(fin.srcs[d], Src::Local(_))) {
                    let Src::Local(slot) = fin.srcs[local_dup] else {
                        unreachable!();
                    };
                    let _ = fill_final_refs(fin, local_dup, &mut self.refs);
                    self.own_misses += 1;
                    match self.compile_local_miss(fin, input, local_dup, slot as usize, key) {
                        Ok(local_code) => {
                            self.mini.prepare_mini_pos();
                            let mini_ref = &self.mini;
                            let encoded_ok = encode(key, &local_code, |target| mini_ref.mini_pos_of(target), &mut self.record);
                            if encoded_ok {
                                input.store.put(key, &self.record);
                            }
                            let mut local_code = local_code;
                            for reloc in &mut local_code.relocs {
                                if let CodeTarget::Symbol(symbol) = &mut reloc.target {
                                    let pos = mini_ref.mini_pos_of(*symbol).expect("mini code refers to its references") as usize;
                                    *symbol = self.refs[pos];
                                }
                            }
                            if let Some(CodeTarget::Symbol(symbol)) = &mut local_code.personality {
                                let pos = mini_ref.mini_pos_of(*symbol).expect("mini code refers to its references") as usize;
                                *symbol = self.refs[pos];
                            }
                            let _ = fill_final_refs(fin, index, dup_refs);
                            let primary_code = remap_compiled(&local_code, &self.refs, dup_refs).expect("same-key remap");
                            self.hits += group_dups.len();
                            for &dup_idx in group_dups {
                                let _ = fill_final_refs(fin, dup_idx, dup_refs);
                                let dup_link = if input.identities {
                                    link_id(&fin.shell, key, dup_refs, scratch)
                                } else {
                                    Key([0, 0])
                                };
                                if dup_idx == local_dup {
                                    done.push((dup_idx, Ok((local_code.clone(), key, dup_link))));
                                } else {
                                    let dup_code = remap_compiled(&local_code, &self.refs, dup_refs).expect("same-key remap");
                                    done.push((dup_idx, Ok((dup_code, key, dup_link))));
                                }
                            }
                            done.push((index, Ok((primary_code, key, link))));
                            return;
                        }
                        Err(err) => Err(err),
                    }
                } else {
                    Err(LtoError::Miss {
                        symbol: fin.shell.funcs[index].name.clone(),
                    })
                }
            }
        };

        let mut code = match code_res {
            Ok(c) => c,
            Err(err) => {
                done.push((index, Err(err)));
                return;
            }
        };

        self.mini.prepare_mini_pos();
        let mini_ref = &self.mini;
        let encoded_ok = encode(key, &code, |target| mini_ref.mini_pos_of(target), &mut self.record);
        if encoded_ok {
            input.store.put(key, &self.record);
        }
        let refs_slice = &self.refs;
        for reloc in &mut code.relocs {
            if let CodeTarget::Symbol(symbol) = &mut reloc.target {
                let pos = mini_ref.mini_pos_of(*symbol).expect("mini code refers to its references") as usize;
                *symbol = refs_slice[pos];
            }
        }
        if let Some(CodeTarget::Symbol(symbol)) = &mut code.personality {
            let pos = mini_ref.mini_pos_of(*symbol).expect("mini code refers to its references") as usize;
            *symbol = refs_slice[pos];
        }
        self.hits += group_dups.len();
        for &dup_idx in group_dups {
            let _ = fill_final_refs(fin, dup_idx, dup_refs);
            let dup_link = if input.identities {
                link_id(&fin.shell, key, dup_refs, scratch)
            } else {
                Key([0, 0])
            };
            let dup_code = remap_compiled(&code, &self.refs, dup_refs).expect("same-key remap");
            done.push((dup_idx, Ok((dup_code, key, dup_link))));
        }
        done.push((index, Ok((code, key, link))));
    }

    fn compile_local_miss(
        &mut self,
        fin: &Final<'_>,
        input: &LtoInput<'_>,
        index: FuncId,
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
        for &block in &body.layout {
            for &inst_id in &body.blocks[block].insts {
                match &mut body.insts[inst_id] {
                    InstData::FuncAddr { func } => *func = self.mini.lookup_func(*func),
                    InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = self.mini.lookup_data(*data),
                    InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                        Callee::Direct(func) => *func = self.mini.lookup_func(*func),
                        Callee::Indirect(sig) => *sig = self.mini.map_sig(&fin.local_sigs, *sig),
                    },
                    _ => {}
                }
            }
        }
        self.mini.mini.funcs[FuncId(0)].body = Some(body);
        self.compile_mini(input)
    }

    fn compile_image_miss(
        &mut self,
        fin: &Final<'_>,
        input: &LtoInput<'_>,
        index: FuncId,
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
        let mut body = upstream.funcs.raw[source].body.clone().expect("upstream source has a body");
        for &block in &body.layout {
            for &inst_id in &body.blocks[block].insts {
                match &mut body.insts[inst_id] {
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
                    InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => match callee {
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
        }
        self.mini.mini.funcs[FuncId(0)].body = Some(body);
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
        for &inst in &body.blocks[block].insts {
            match body.insts[inst] {
                InstData::FuncAddr { func } => on_ref(SymbolRef::Func(func)),
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => on_ref(SymbolRef::Data(data)),
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::TailCall {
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

fn remap_body(body: &mut Body, func_map: &IndexSlice<FuncId, FuncId>, data_map: &IndexSlice<DataId, DataId>) {
    for inst in &mut body.insts {
        match inst {
            InstData::FuncAddr { func } => *func = func_map[*func],
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = data_map[*data],
            InstData::Call {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::TailCall {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Direct(func),
                ..
            } => *func = func_map[*func],
            _ => {}
        }
    }
}

fn remap_body_to_final(body: &mut Body, func_of_m: &IndexSlice<FuncId, u32>, data_of_m: &IndexSlice<DataId, u32>) {
    for &block in &body.layout {
        for &inst_id in &body.blocks[block].insts {
            match &mut body.insts[inst_id] {
                InstData::FuncAddr { func } => {
                    let id = func_of_m[*func];
                    assert!(id != DEAD, "live body refers only to live functions");
                    *func = FuncId(id);
                }
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                    let id = data_of_m[*data];
                    assert!(id != DEAD, "live body refers only to live datas");
                    *data = DataId(id);
                }
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::TailCall {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Direct(func),
                    ..
                } => {
                    let id = func_of_m[*func];
                    assert!(id != DEAD, "live body refers only to live functions");
                    *func = FuncId(id);
                }
                _ => {}
            }
        }
    }
}

fn hash_module_targets(
    funcs: &IndexSlice<FuncId, Function>,
    data_count: usize,
    sigs: &IndexSlice<SigId, Signature>,
    targets: &[FuncId],
    context: &KeyContext,
    threads: usize,
) -> Vec<LocalHashed> {
    if targets.is_empty() {
        return Vec::new();
    }
    let chunk_count = targets.len().div_ceil(HASH_CHUNK_FUNCS);
    if threads <= 1 || chunk_count <= 1 {
        let mut keyer = Keyer::new();
        let mut out = Vec::with_capacity(targets.len());
        for &index in targets {
            let body_hash = keyer.body_hash_parts(funcs, data_count, sigs, index, context);
            out.push(LocalHashed {
                body_hash,
                refs: keyer.refs().to_vec(),
                addr_taken: keyer.addr_taken().clone(),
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
                        let body_hash = keyer.body_hash_parts(funcs, data_count, sigs, index, context);
                        local.push(LocalHashed {
                            body_hash,
                            refs: keyer.refs().to_vec(),
                            addr_taken: keyer.addr_taken().clone(),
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
    let mut funcs: IndexVec<FuncId, Function> = IndexVec::with_capacity(image.funcs.len() + own.funcs.len());
    let mut srcs: IndexVec<FuncId, Src> = IndexVec::with_capacity(image.funcs.len() + own.funcs.len());
    let mut is_own_source: IndexVec<FuncId, Option<FuncId>> = IndexVec::with_capacity(image.funcs.len() + own.funcs.len());

    for (index, func) in image.funcs.iter().enumerate() {
        if func.linkage == Linkage::Local {
            names.insert_borrowed(&func.name, SymbolRef::Func(FuncId::new(index)));
        }
        funcs.push(Function {
            name: String::new(),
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

    let mut datas = DataTable::from_upstream(&image.datas, own.datas.len());
    for (index, data) in image.datas.iter().enumerate() {
        if data.linkage == Linkage::Local {
            names.insert_borrowed(&data.name, SymbolRef::Data(DataId::new(index)));
        }
    }

    let mut own_func_map = IndexVec::with_capacity(own.funcs.len());
    let mut own_data_map = IndexVec::with_capacity(own.datas.len());

    for (index, function) in own.funcs.iter_enumerated() {
        let defined = function.body.is_some();
        if function.linkage == Linkage::Local {
            let name = if names.contains(&function.name) {
                names.unique_local(&function.name)
            } else {
                function.name.clone()
            };
            let id = funcs.next_index();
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
            srcs.push(if defined { Src::Local(index.index() as u32) } else { Src::None });
            is_own_source.push(if defined { Some(index) } else { None });
            own_func_map.push(id);
            continue;
        }
        let shadowed_local = match names.get(&function.name) {
            Some(SymbolRef::Func(id)) => id.index() < upstream_count && funcs[id].linkage == Linkage::Local,
            Some(SymbolRef::Data(_)) | None => false,
        };
        if shadowed_local {
            let Some(SymbolRef::Func(id)) = names.get(&function.name) else {
                unreachable!("shadowed local is a function")
            };
            let renamed = names.unique_local(&function.name);
            names.insert_owned(renamed.clone(), SymbolRef::Func(id));
            funcs[id].name = renamed;
            let own_id = FuncId::new(funcs.len());
            names.insert_borrowed(&function.name, SymbolRef::Func(own_id));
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
            srcs.push(if defined { Src::Local(index.index() as u32) } else { Src::None });
            is_own_source.push(if defined { Some(index) } else { None });
            own_func_map.push(own_id);
            continue;
        }
        match names.get(&function.name) {
            Some(SymbolRef::Func(id)) => {
                match prefer(funcs[id].linkage, function.linkage) {
                    Some(true) => {
                        funcs[id].name = function.name.clone();
                        funcs[id].sig = function.sig.clone();
                        funcs[id].linkage = function.linkage;
                        funcs[id].visibility = function.visibility;
                        funcs[id].target_features = function.target_features;
                        funcs[id].inline = function.inline;
                        funcs[id].cold = function.cold;
                        srcs[id] = if defined { Src::Local(index.index() as u32) } else { Src::None };
                        is_own_source[id] = if defined { Some(index) } else { None };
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
                let id = funcs.next_index();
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
                srcs.push(if defined { Src::Local(index.index() as u32) } else { Src::None });
                is_own_source.push(if defined { Some(index) } else { None });
                own_func_map.push(id);
            }
        }
    }

    let mut own_data_slots: Vec<(usize, DataId)> = Vec::new();
    for (index, data) in own.datas.iter_enumerated() {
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
                match prefer(datas.linkage(id.index()), data.linkage) {
                    Some(true) => {
                        let name = datas.get(id.index()).name.clone();
                        datas.set(id.index(), make_empty(name));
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
        match &mut init {
            Some(DataInit::Bytes { relocs, .. }) => {
                for reloc in relocs.iter_mut() {
                    reloc.target = match reloc.target {
                        SymbolRef::Func(f) => SymbolRef::Func(own_func_map[f]),
                        SymbolRef::Data(d) => SymbolRef::Data(own_data_map[d]),
                    };
                }
            }
            Some(DataInit::Alias(target)) => {
                *target = own_data_map[*target];
            }
            _ => {}
        }
        let target = datas.get_mut(slot);
        target.align = source.align;
        target.mutable = source.mutable;
        target.tls = source.tls;
        target.init = init;
    }

    let mut own_func_ids: Vec<FuncId> = Vec::new();
    for (slot, own_index) in is_own_source.iter_enumerated() {
        if let Some(o_idx) = own_index {
            let mut body = own.funcs[*o_idx].body.clone().expect("own source has a body");
            remap_body(&mut body, &own_func_map, &own_data_map);
            funcs[slot].body = Some(body);
            own_func_ids.push(slot);
        }
    }
    let mut upstream_active = DenseBitSet::new_empty(upstream_count);
    for (u, src) in srcs.raw[..upstream_count].iter().enumerate() {
        if matches!(src, Src::Image(_)) {
            upstream_active.insert(u);
        }
    }

    let keep_name = |name: &str| input.exported.contains(name) || (input.always_kept)(name);
    let mut exported_funcs = DenseBitSet::new_empty(funcs.len());
    let mut exported_datas = DenseBitSet::new_empty(datas.len());
    for &name in input.exported {
        if let Some(target) = names.get(name) {
            match target {
                SymbolRef::Func(func) => exported_funcs.insert(func),
                SymbolRef::Data(data) => exported_datas.insert(data.index()),
            };
        }
    }
    for (index, function) in funcs.iter_enumerated_mut() {
        if srcs[index] == Src::None || function.linkage == Linkage::Local {
            continue;
        }
        let kept = exported_funcs.contains(index)
            || if index.index() < image.func_kept.domain_size() {
                image.func_kept.contains(index.index())
            } else {
                (input.always_kept)(&function.name)
            };
        if !kept {
            function.linkage = Linkage::Local;
            stats.internalized += 1;
        }
    }
    for index in 0..datas.len() {
        let data = datas.get(index);
        if data.init.is_none() || datas.linkage(index) == Linkage::Local || data.section.is_some() {
            continue;
        }
        let kept = exported_datas.contains(index)
            || if index < image.data_kept.domain_size() {
                image.data_kept.contains(index)
            } else {
                (input.always_kept)(&data.name)
            };
        if !kept {
            datas.set_linkage(index, Linkage::Local);
            stats.internalized += 1;
        }
    }

    let mut sigs = own.sigs.clone();
    if input.context.opt == OptLevel::Speed && !own_func_ids.is_empty() {
        let (thin_stats, specialized_ids) = optimize_cross_cgu(CrossCguInput {
            funcs: &mut funcs,
            datas: &datas,
            sigs: &mut sigs,
            own_func_ids: &own_func_ids,
            upstream_count,
            upstream_funcs: Some(&image.funcs),
            summaries: &image.inline_bodies,
            summary_bodies: &image.inline_body_bytes,
            summary_sigs: &image.inline_sigs,
            upstream_active: &upstream_active,
            threads,
        });
        stats.thin_inlined = thin_stats.inlined;
        stats.thin_devirtualized = thin_stats.devirtualized;
        stats.thin_specialized = thin_stats.specialized;
        for _ in specialized_ids {
            srcs.push(Src::Local(u32::MAX));
        }
    }

    let mut precompiled = image.precompiled.clone();
    precompiled.extend(input.own_precompiled.iter().map(|(name, helper)| (name.clone(), helper.clone())));

    let mut live_funcs = DenseBitSet::new_empty(funcs.len());
    let mut live_datas = DenseBitSet::new_empty(datas.len());
    let mut pinned_funcs = DenseBitSet::new_empty(funcs.len());
    let mut pinned_datas = DenseBitSet::new_empty(datas.len());
    let mut work: Vec<SymbolRef> = Vec::with_capacity((funcs.len() / 4).max(64));

    let visit = |target: SymbolRef, live_f: &mut DenseBitSet<usize>, live_d: &mut DenseBitSet<usize>, work: &mut Vec<SymbolRef>| {
        let newly = match target {
            SymbolRef::Func(func) => live_f.insert(func.index()),
            SymbolRef::Data(data) => live_d.insert(data.index()),
        };
        if newly {
            work.push(target);
        }
    };

    for (index, function) in funcs.iter_enumerated() {
        if function.linkage != Linkage::Local && function.linkage != Linkage::Import {
            visit(SymbolRef::Func(index), &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    for index in 0..datas.len() {
        let linkage = datas.linkage(index);
        if (linkage != Linkage::Local && linkage != Linkage::Import) || datas.get(index).section.is_some() {
            visit(SymbolRef::Data(DataId::new(index)), &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    for (name, helper) in &precompiled {
        if (helper.linkage != Linkage::Local && keep_name(name) || !helper.symbols.is_empty())
            && let Some(target) = names.get(name)
        {
            match target {
                SymbolRef::Func(f) => pinned_funcs.insert(f.index()),
                SymbolRef::Data(d) => pinned_datas.insert(d.index()),
            };
            visit(target, &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    if !armed(Canary::LtoRootsSkipHelperRelocs) {
        for helper in precompiled.values() {
            for reloc in &helper.relocs {
                if let Some(target) = names.get(&reloc.symbol) {
                    match target {
                        SymbolRef::Func(f) => pinned_funcs.insert(f.index()),
                        SymbolRef::Data(d) => pinned_datas.insert(d.index()),
                    };
                    visit(target, &mut live_funcs, &mut live_datas, &mut work);
                }
            }
        }
    }

    while let Some(item) = work.pop() {
        match item {
            SymbolRef::Func(func) => match srcs[func] {
                Src::Image(source) => {
                    for &target in image.refs_of(source as usize) {
                        visit(target, &mut live_funcs, &mut live_datas, &mut work);
                    }
                }
                Src::Local(_) => {
                    let body = funcs[func].body.as_ref().expect("local source has body");
                    body_refs(body, |target| visit(target, &mut live_funcs, &mut live_datas, &mut work));
                }
                Src::None => {}
            },
            SymbolRef::Data(data) => match &datas.get(data.index()).init {
                Some(DataInit::Bytes { relocs, .. }) if !armed(Canary::LtoFastSkipsDataRefs) => {
                    for reloc in relocs {
                        visit(reloc.target, &mut live_funcs, &mut live_datas, &mut work);
                    }
                }
                Some(DataInit::Alias(target)) => {
                    visit(SymbolRef::Data(*target), &mut live_funcs, &mut live_datas, &mut work);
                }
                _ => {}
            },
        }
    }

    let mut local_targets: Vec<FuncId> = Vec::new();
    for index in live_funcs.iter() {
        let func = FuncId::new(index);
        if matches!(srcs[func], Src::Local(_)) {
            local_targets.push(func);
        }
    }
    let mut hashed_locals = hash_module_targets(&funcs, datas.len(), &sigs, &local_targets, input.context, threads);

    let mut local_hash_slot = IndexVec::from_elem_n(DEAD, funcs.len());
    for (pos, &func_idx) in local_targets.iter().enumerate() {
        local_hash_slot[func_idx] = pos as u32;
    }

    let func_infos: Vec<Option<FuncDedupInfo<'_>>> = funcs
        .indices()
        .map(|idx| {
            if !live_funcs.contains(idx.index()) {
                return None;
            }
            match srcs[idx] {
                Src::Image(u) => Some(FuncDedupInfo {
                    body_insts: image.funcs[u as usize].body_insts,
                    body_hash: image.funcs[u as usize].body_hash,
                    refs: image.refs_of(u as usize),
                    addr_taken: &image.ref_addr_taken,
                    addr_taken_start: image.funcs[u as usize].refs_start as usize,
                    is_image: true,
                }),
                Src::Local(_) => {
                    let slot = local_hash_slot[idx] as usize;
                    let hashed = &hashed_locals[slot];
                    let body_insts = funcs[idx]
                        .body
                        .as_ref()
                        .map_or(0, |b| b.insts.len().min(usize::from(u16::MAX)) as u16);
                    Some(FuncDedupInfo {
                        body_insts,
                        body_hash: hashed.body_hash,
                        refs: &hashed.refs,
                        addr_taken: &hashed.addr_taken,
                        addr_taken_start: 0,
                        is_image: false,
                    })
                }
                Src::None => None,
            }
        })
        .collect();

    let dedup_res = deduplicate(
        &funcs.raw,
        &datas,
        &func_infos,
        &mut live_funcs,
        &pinned_funcs,
        &mut live_datas,
        &pinned_datas,
    );
    drop(func_infos);
    stats.dedup_funcs = dedup_res.stats.funcs_merged as usize;
    stats.dedup_datas = dedup_res.stats.rodata_merged as usize;

    if dedup_res.stats.funcs_merged > 0 || dedup_res.stats.rodata_merged > 0 {
        let mut rehash_targets: Vec<FuncId> = Vec::new();
        for &idx in &local_targets {
            if !live_funcs.contains(idx.index()) || dedup_res.stub_target[idx].is_some() {
                continue;
            }
            let slot = local_hash_slot[idx] as usize;
            let refs = &mut hashed_locals[slot].refs;
            let mut changed = false;
            for &sym in refs.iter() {
                let mapped = match sym {
                    SymbolRef::Func(f) => SymbolRef::Func(dedup_res.func_alias[f]),
                    SymbolRef::Data(d) => SymbolRef::Data(dedup_res.data_alias[d]),
                };
                if mapped != sym {
                    changed = true;
                    break;
                }
            }
            if changed {
                let body = funcs[idx].body.as_mut().expect("local source has body");
                rewrite_body_symbols(body, &dedup_res.func_alias, &dedup_res.data_alias);
                for sym in refs.iter_mut() {
                    *sym = match *sym {
                        SymbolRef::Func(f) => SymbolRef::Func(dedup_res.func_alias[f]),
                        SymbolRef::Data(d) => SymbolRef::Data(dedup_res.data_alias[d]),
                    };
                }
                let collided = if refs.len() <= 16 {
                    let mut found = false;
                    'outer: for i in 0..refs.len() {
                        for j in (i + 1)..refs.len() {
                            if refs[i] == refs[j] {
                                found = true;
                                break 'outer;
                            }
                        }
                    }
                    found
                } else {
                    let mut sorted = refs.clone();
                    sorted.sort_unstable();
                    sorted.windows(2).any(|w| w[0] == w[1])
                };
                if collided {
                    rehash_targets.push(idx);
                }
            }
        }
        for (cand, target) in dedup_res.stub_target.iter_enumerated() {
            if let Some(rep) = *target {
                funcs[cand].body = Some(build_tail_call_stub(&funcs[cand].sig, rep));
                srcs[cand] = Src::Local(0);
                if local_hash_slot[cand] == DEAD {
                    let slot = hashed_locals.len() as u32;
                    local_hash_slot[cand] = slot;
                    hashed_locals.push(LocalHashed {
                        body_hash: Key::from_bytes([0; 16]),
                        refs: Vec::new(),
                        addr_taken: DenseBitSet::new_empty(0),
                    });
                }
                rehash_targets.push(cand);
            }
        }
        if !rehash_targets.is_empty() {
            let rehashed = hash_module_targets(&funcs, datas.len(), &sigs, &rehash_targets, input.context, threads);
            for (&idx, updated) in rehash_targets.iter().zip(rehashed) {
                hashed_locals[local_hash_slot[idx] as usize] = updated;
            }
        }
    }
    let final_sigs_table = sigs;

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
    funcs: IndexVec<FuncId, Function>,
    mut datas: DataTable<'a>,
    local_sigs: IndexVec<SigId, Signature>,
    srcs: IndexVec<FuncId, Src>,
    live_funcs: DenseBitSet<usize>,
    live_datas: DenseBitSet<usize>,
    func_alias: IndexVec<FuncId, FuncId>,
    data_alias: IndexVec<DataId, DataId>,
    local_hash_slot: IndexVec<FuncId, u32>,
    mut hashed_locals: Vec<LocalHashed>,
    precompiled: BTreeMap<String, Precompiled>,
    mut stats: FastStats,
    image: &'a Image,
) -> Result<Prepared<'a>, LtoError> {
    let mut live_func_slot = vec![DEAD; funcs.len()];
    let mut live_func_count = 0u32;
    for index in live_funcs.iter() {
        live_func_slot[index] = live_func_count;
        live_func_count += 1;
    }
    stats.removed_funcs += funcs.len() - live_func_count as usize;
    let mut func_of_m = IndexVec::from_elem_n(DEAD, funcs.len());
    for (index, canon) in func_alias.iter_enumerated() {
        let canon = canon.index();
        if live_funcs.contains(canon) {
            func_of_m[index] = live_func_slot[canon];
        }
    }

    let mut live_data_slot = vec![DEAD; datas.len()];
    let mut live_data_count = 0u32;
    for index in live_datas.iter() {
        live_data_slot[index] = live_data_count;
        live_data_count += 1;
    }
    stats.removed_datas += datas.len() - live_data_count as usize;
    let mut data_of_m = IndexVec::from_elem_n(DEAD, datas.len());
    for (index, canon) in data_alias.iter_enumerated() {
        let canon = canon.index();
        if live_datas.contains(canon) {
            data_of_m[index] = live_data_slot[canon];
        }
    }

    let mut shell = Module::new();
    shell.funcs.reserve(live_func_count as usize);
    shell.datas.reserve(live_data_count as usize);
    let mut final_sigs: IndexVec<FuncId, Signature> = IndexVec::with_capacity(live_func_count as usize);
    let mut final_srcs: IndexVec<FuncId, Src> = IndexVec::with_capacity(live_func_count as usize);
    let mut defined = DenseBitSet::new_empty(live_func_count as usize);
    let mut local_bodies: Vec<Body> = Vec::new();
    let mut local_hashed: Vec<LocalHashed> = Vec::new();

    let upstream_count = image.funcs.len();
    for (index, mut function) in funcs.into_iter_enumerated() {
        if !live_funcs.contains(index.index()) {
            continue;
        }
        if function.name.is_empty() && index.index() < upstream_count {
            function.name = image.funcs[index.index()].name.clone();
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
                defined.insert(shell.funcs.next_index());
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
                        addr_taken: DenseBitSet::new_empty(0),
                    },
                );
                for sym in &mut hashed.refs {
                    *sym = match *sym {
                        SymbolRef::Func(f) => SymbolRef::Func(FuncId(func_of_m[f])),
                        SymbolRef::Data(d) => SymbolRef::Data(DataId(data_of_m[d])),
                    };
                }
                local_hashed.push(hashed);
                final_srcs.push(Src::Local(slot));
                defined.insert(shell.funcs.next_index());
            }
            Src::None => {
                final_srcs.push(Src::None);
            }
        }
        function.body = None;
        shell.funcs.push(function);
    }

    for index in live_datas.iter() {
        let mut data = datas.take_or_clone(index);
        if let Some(DataInit::Alias(target)) = &mut data.init {
            let id = data_of_m[*target];
            assert!(id != DEAD, "live data alias references dead target");
            *target = DataId(id);
        }
        if let Some(DataInit::Bytes { relocs, .. }) = &mut data.init {
            for reloc in relocs.iter_mut() {
                let (id, target) = match reloc.target {
                    SymbolRef::Func(f) => {
                        let id = func_of_m[f];
                        (id, SymbolRef::Func(FuncId(id)))
                    }
                    SymbolRef::Data(d) => {
                        let id = data_of_m[d];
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

fn group_for_generate(fin: &Final<'_>, threads: usize) -> (Vec<GenGroup>, Vec<FuncId>) {
    let count = fin.shell.funcs.len();
    let keyed: Vec<(FuncId, Key)> = if threads <= 1 || count <= 256 {
        let keyer = Keyer::new();
        let mut refs = Vec::new();
        let mut out = Vec::with_capacity(count);
        for index in fin.defined.iter() {
            let (body_hash, addr_taken, start) = fill_final_refs(fin, index, &mut refs);
            let key = keyer.finish(
                body_hash,
                refs.iter()
                    .enumerate()
                    .map(|(offset, target)| fin.decl(*target, addr_taken.contains(start + offset))),
            );
            out.push((index, key));
        }
        out
    } else {
        let chunk_size = (count / (threads * 4)).max(64);
        let chunks = count.div_ceil(chunk_size);
        let next = AtomicUsize::new(0);
        let mut parts: Vec<Option<Vec<(FuncId, Key)>>> = (0..chunks).map(|_| None).collect();
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads.min(chunks))
                .map(|_| {
                    scope.spawn(|| {
                        let keyer = Keyer::new();
                        let mut refs = Vec::new();
                        let mut done = Vec::new();
                        loop {
                            let cid = next.fetch_add(1, Ordering::Relaxed);
                            if cid >= chunks {
                                break;
                            }
                            let start = cid * chunk_size;
                            let end = (start + chunk_size).min(count);
                            let mut local = Vec::with_capacity(end - start);
                            for index in start..end {
                                let index = FuncId::new(index);
                                if !fin.defined.contains(index) {
                                    continue;
                                }
                                let (body_hash, addr_taken, start) = fill_final_refs(fin, index, &mut refs);
                                let key = keyer.finish(
                                    body_hash,
                                    refs.iter()
                                        .enumerate()
                                        .map(|(offset, target)| fin.decl(*target, addr_taken.contains(start + offset))),
                                );
                                local.push((index, key));
                            }
                            done.push((cid, local));
                        }
                        done
                    })
                })
                .collect();
            for w in workers {
                for (cid, local) in w.join().expect("LTO key worker panicked") {
                    parts[cid] = Some(local);
                }
            }
        });
        let total: usize = parts.iter().filter_map(|p| p.as_ref()).map(Vec::len).sum();
        let mut out = Vec::with_capacity(total);
        for part in parts.into_iter().flatten() {
            out.extend(part);
        }
        out
    };

    let table_cap = (keyed.len().saturating_mul(2)).next_power_of_two().max(64);
    let table_mask = table_cap - 1;
    let mut key_table: Vec<u32> = vec![u32::MAX; table_cap];
    let mut group_first: Vec<usize> = Vec::with_capacity(keyed.len());
    let mut group_keys: Vec<Key> = Vec::with_capacity(keyed.len());
    let mut group_next: Vec<usize> = vec![usize::MAX; keyed.len()];
    let mut group_tail: Vec<usize> = Vec::with_capacity(keyed.len());
    for (pos, &(_func_idx, key)) in keyed.iter().enumerate() {
        let mut slot = (key.0[0] as usize) & table_mask;
        let found = loop {
            let gid = key_table[slot];
            if gid == u32::MAX {
                break None;
            }
            if group_keys[gid as usize] == key {
                break Some(gid as usize);
            }
            slot = (slot + 1) & table_mask;
        };
        if let Some(gid) = found {
            let prev = group_tail[gid];
            group_next[prev] = pos;
            group_tail[gid] = pos;
        } else {
            let gid = group_first.len();
            key_table[slot] = gid as u32;
            group_first.push(pos);
            group_keys.push(key);
            group_tail.push(pos);
        }
    }

    let mut groups: Vec<GenGroup> = Vec::with_capacity(group_first.len());
    let mut dups: Vec<FuncId> = Vec::with_capacity(keyed.len().saturating_sub(group_first.len()));
    for (gid, &first_pos) in group_first.iter().enumerate() {
        let mut primary = keyed[first_pos].0;
        let d_start = dups.len() as u32;
        let mut cur = group_next[first_pos];
        if cur != usize::MAX && !matches!(fin.srcs[primary], Src::Image(_)) {
            let mut img_pos = None;
            let mut scan = cur;
            while scan != usize::MAX {
                if matches!(fin.srcs[keyed[scan].0], Src::Image(_)) {
                    img_pos = Some(keyed[scan].0);
                    break;
                }
                scan = group_next[scan];
            }
            if let Some(img_idx) = img_pos {
                dups.push(primary);
                primary = img_idx;
                while cur != usize::MAX {
                    let f = keyed[cur].0;
                    if f != img_idx {
                        dups.push(f);
                    }
                    cur = group_next[cur];
                }
            } else {
                while cur != usize::MAX {
                    dups.push(keyed[cur].0);
                    cur = group_next[cur];
                }
            }
        } else {
            while cur != usize::MAX {
                dups.push(keyed[cur].0);
                cur = group_next[cur];
            }
        }
        let d_end = dups.len() as u32;
        groups.push(GenGroup {
            key: group_keys[gid],
            primary,
            dups_start: d_start,
            dups_end: d_end,
        });
    }
    (groups, dups)
}

pub fn generate(prepared: &mut Prepared<'_>, input: &LtoInput<'_>) -> Result<Generated, LtoError> {
    let fin = &prepared.fin;
    let stats = &mut prepared.stats;
    let count = fin.shell.funcs.len();
    let (groups, dups) = group_for_generate(fin, input.threads);
    let group_count = groups.len();
    let next = AtomicUsize::new(0);
    let mut parts: Vec<(Vec<Done>, [usize; 5])> = Vec::new();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..input.threads.clamp(1, group_count.max(1)))
            .map(|_| {
                scope.spawn(|| {
                    let mut worker = Worker {
                        record: Vec::with_capacity(4096),
                        refs: Vec::with_capacity(32),
                        generator: None,
                        mini: MiniScratch::new(),
                        hits: 0,
                        own_misses: 0,
                        image_misses: 0,
                        pack_hits: 0,
                        pack_misses: 0,
                    };
                    let mut scratch: Vec<u8> = Vec::new();
                    let mut dup_refs: Vec<SymbolRef> = Vec::new();
                    let mut done: Vec<Done> = Vec::new();
                    loop {
                        let start = next.fetch_add(CHUNK_FUNCTIONS, Ordering::Relaxed);
                        if start >= group_count {
                            break;
                        }
                        for group in &groups[start..(start + CHUNK_FUNCTIONS).min(group_count)] {
                            worker.generate_group(fin, input, group, &dups, &mut scratch, &mut dup_refs, &mut done);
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
    let mut compiled = IndexVec::from_elem_n(None, count);
    let mut ids: Vec<FnId> = Vec::new();
    let mut image_keys: Vec<Key> = Vec::new();
    let mut first_error: Option<(FuncId, LtoError)> = None;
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
