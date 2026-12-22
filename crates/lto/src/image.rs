use crate::FxBuild;
use crate::codec::{Reader, Writer};
use crate::thin::{ThinSummary, extract_summaries, extract_summaries_auto};
use nanorust_backend::{OptLevel, Precompiled, Target};
use nanorust_fncache::{Key, KeyContext, SALT_BYTES, with_pooled_keyer};
use nanorust_ir::{Data, FuncId, InlineHint, Linkage, Module, Signature, SymbolRef, Visibility};
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};

pub const IMAGE_MAGIC: &[u8; 8] = b"NRLTOIMG";
pub const IMAGE_VERSION: u32 = 10;
pub const CHUNK_ITEMS: usize = 512;
pub const EMPTY_SLOT: u32 = u32::MAX;
const DATA_TAG: u32 = 1 << 31;
const SUMMARIZE_BATCH_MAX: usize = 32;

fn table_size(symbols: usize) -> usize {
    (symbols * 2).max(2).next_power_of_two()
}

#[inline(always)]
fn name_hash(name: &str) -> u64 {
    let mut h = 0x517cc1b727220a95u64 ^ (name.len() as u64);
    let bytes = name.as_bytes();
    let (chunks, rest) = bytes.as_chunks::<8>();
    for chunk in chunks {
        let word = u64::from_le_bytes(*chunk);
        h = (h ^ word).wrapping_mul(0x9e3779b97f4a7c15);
        h ^= h >> 31;
    }
    if !rest.is_empty() {
        let mut tail = 0u64;
        for (i, &b) in rest.iter().enumerate() {
            tail |= u64::from(b) << (i * 8);
        }
        h = (h ^ tail).wrapping_mul(0x9e3779b97f4a7c15);
        h ^= h >> 31;
    }
    h
}

fn encode_symbol(target: SymbolRef) -> u32 {
    match target {
        SymbolRef::Func(func) => func.0,
        SymbolRef::Data(data) => data.0 | DATA_TAG,
    }
}

fn decode_symbol(slot: u32) -> SymbolRef {
    if slot & DATA_TAG != 0 {
        SymbolRef::Data(nanorust_ir::DataId(slot & !DATA_TAG))
    } else {
        SymbolRef::Func(FuncId(slot))
    }
}

fn lookup_in<'a>(names: &[u32], name: &str, name_of: impl Fn(SymbolRef) -> &'a str) -> Option<SymbolRef> {
    if names.is_empty() {
        return None;
    }
    let mask = names.len() - 1;
    let mut slot = name_hash(name) as usize & mask;
    for _ in 0..names.len() {
        let entry = names[slot];
        if entry == EMPTY_SLOT {
            return None;
        }
        let target = decode_symbol(entry);
        if name_of(target) == name {
            return Some(target);
        }
        slot = (slot + 1) & mask;
    }
    None
}

fn build_name_table(funcs: &[ShellFunc], datas: &[Data]) -> Vec<u32> {
    let non_local =
        funcs.iter().filter(|f| f.linkage != Linkage::Local).count() + datas.iter().filter(|d| d.linkage != Linkage::Local).count();
    let mut table = vec![EMPTY_SLOT; table_size(non_local)];
    let mask = table.len() - 1;
    let mut insert = |name: &str, target: SymbolRef| {
        let mut slot = name_hash(name) as usize & mask;
        while table[slot] != EMPTY_SLOT {
            slot = (slot + 1) & mask;
        }
        table[slot] = encode_symbol(target);
    };
    for (index, function) in funcs.iter().enumerate() {
        if function.linkage != Linkage::Local {
            insert(&function.name, SymbolRef::Func(FuncId::new(index)));
        }
    }
    for (index, data) in datas.iter().enumerate() {
        if data.linkage != Linkage::Local {
            insert(&data.name, SymbolRef::Data(nanorust_ir::DataId::new(index)));
        }
    }
    table
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ShellFunc {
    pub name: String,
    pub sig: u32,
    pub linkage: Linkage,
    pub visibility: Visibility,
    pub target_features: u64,
    pub inline: InlineHint,
    pub cold: bool,
    pub has_body: bool,
    pub body_insts: u16,
    pub body_hash: Key,
    pub refs_start: u32,
    pub refs_end: u32,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Image {
    pub target: Target,
    pub opt: OptLevel,
    pub salt: [u8; SALT_BYTES],
    pub sigs: Vec<Signature>,
    pub funcs: Vec<ShellFunc>,
    pub refs: Vec<SymbolRef>,
    pub ref_addr_taken: Vec<bool>,
    pub datas: Vec<Data>,
    pub precompiled: BTreeMap<String, Precompiled>,
    pub func_kept: Vec<bool>,
    pub data_kept: Vec<bool>,
    pub names: Vec<u32>,
    pub(crate) inline_sigs: Vec<Signature>,
    pub(crate) inline_bodies: Vec<ThinSummary>,
    pub(crate) inline_body_bytes: Vec<u8>,
}

impl Image {
    pub fn name_of(&self, target: SymbolRef) -> &str {
        match target {
            SymbolRef::Func(func) => &self.funcs[func.index()].name,
            SymbolRef::Data(data) => &self.datas[data.index()].name,
        }
    }

    pub fn lookup(&self, name: &str) -> Option<SymbolRef> {
        lookup_in(&self.names, name, |target| self.name_of(target))
    }

    pub fn refs_of(&self, func: usize) -> &[SymbolRef] {
        let function = &self.funcs[func];
        &self.refs[function.refs_start as usize..function.refs_end as usize]
    }

    pub fn ref_addr_taken_of(&self, func: usize) -> &[bool] {
        let function = &self.funcs[func];
        &self.ref_addr_taken[function.refs_start as usize..function.refs_end as usize]
    }
}

pub fn summarize(
    upstream: &Module,
    context: &KeyContext,
    precompiled: &BTreeMap<String, Precompiled>,
    always_kept: &(dyn Fn(&str) -> bool + Sync),
    threads: usize,
) -> Image {
    let threads = threads.max(1);
    let func_count = upstream.funcs.len();
    let mut work: Vec<(usize, u32)> = Vec::new();
    for (idx, function) in upstream.funcs.iter().enumerate() {
        if let Some(body) = &function.body {
            work.push((idx, (body.insts.len() + body.blocks.len()).max(1) as u32));
        }
    }
    let mut refs: Vec<SymbolRef>;
    let mut ref_addr_taken: Vec<bool>;
    let mut func_spans: Vec<(Key, u32, u32)> = vec![(Key::from_bytes([0; 16]), 0, 0); func_count];

    if threads <= 1 || work.len() < 16 {
        refs = Vec::with_capacity(work.len() * 4);
        ref_addr_taken = Vec::with_capacity(work.len() * 4);
        with_pooled_keyer(|keyer| {
            for &(idx, _) in &work {
                let hash = keyer.body_hash(upstream, FuncId::new(idx), context);
                let start = refs.len() as u32;
                refs.extend_from_slice(keyer.refs());
                ref_addr_taken.extend_from_slice(keyer.addr_taken());
                let end = refs.len() as u32;
                func_spans[idx] = (hash, start, end);
            }
        });
    } else {
        work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let heavy_end = work.partition_point(|&(_, w)| w >= 64);
        let workers = threads.min(work.len());
        let next_heavy = AtomicUsize::new(0);
        let next_light = AtomicUsize::new(heavy_end);
        let work_slice = work.as_slice();
        let mut slabs: Vec<(Vec<SymbolRef>, Vec<bool>)> = Vec::with_capacity(workers);
        let mut loc_map: Vec<Option<(usize, Key, u32, u32)>> = vec![None; func_count];
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..workers)
                .map(|_| {
                    scope.spawn(|| {
                        let mut local_meta: Vec<(usize, Key, u32, u32)> = Vec::new();
                        let mut local_refs: Vec<SymbolRef> = Vec::new();
                        let mut local_addr: Vec<bool> = Vec::new();
                        with_pooled_keyer(|keyer| {
                            loop {
                                let (start, stop) = {
                                    let h = next_heavy.fetch_add(1, Ordering::Relaxed);
                                    if h < heavy_end {
                                        (h, h + 1)
                                    } else {
                                        let cur = next_light.load(Ordering::Relaxed);
                                        if cur >= work_slice.len() {
                                            break;
                                        }
                                        let rem = work_slice.len() - cur;
                                        let step = (rem / (workers * 2)).clamp(1, SUMMARIZE_BATCH_MAX);
                                        let s = next_light.fetch_add(step, Ordering::Relaxed);
                                        if s >= work_slice.len() {
                                            break;
                                        }
                                        (s, (s + step).min(work_slice.len()))
                                    }
                                };
                                for &(idx, _) in &work_slice[start..stop] {
                                    let hash = keyer.body_hash(upstream, FuncId::new(idx), context);
                                    let rs = local_refs.len() as u32;
                                    local_refs.extend_from_slice(keyer.refs());
                                    local_addr.extend_from_slice(keyer.addr_taken());
                                    let re = local_refs.len() as u32;
                                    local_meta.push((idx, hash, rs, re));
                                }
                            }
                        });
                        (local_meta, local_refs, local_addr)
                    })
                })
                .collect();
            for h in handles {
                let (local_meta, local_refs, local_addr) = h.join().expect("LTO image worker panicked");
                let slab_id = slabs.len();
                for (idx, hash, rs, re) in local_meta {
                    loc_map[idx] = Some((slab_id, hash, rs, re));
                }
                slabs.push((local_refs, local_addr));
            }
        });
        let total_refs: usize = slabs.iter().map(|(r, _)| r.len()).sum();
        refs = Vec::with_capacity(total_refs);
        ref_addr_taken = Vec::with_capacity(total_refs);
        for (idx, loc) in loc_map.into_iter().enumerate() {
            let start = refs.len() as u32;
            let hash = if let Some((slab_id, hash, rs, re)) = loc {
                refs.extend_from_slice(&slabs[slab_id].0[rs as usize..re as usize]);
                ref_addr_taken.extend_from_slice(&slabs[slab_id].1[rs as usize..re as usize]);
                hash
            } else {
                Key::from_bytes([0; 16])
            };
            let end = refs.len() as u32;
            func_spans[idx] = (hash, start, end);
        }
    }

    let mut funcs = Vec::with_capacity(func_count);
    let mut func_kept = Vec::with_capacity(func_count);
    let mut sigs: Vec<Signature> = Vec::with_capacity(func_count.min(256));
    let mut sig_intern: HashMap<&Signature, u32, FxBuild> = HashMap::with_capacity_and_hasher(func_count.min(256), FxBuild);

    for (idx, (hash, start, end)) in func_spans.into_iter().enumerate() {
        let function = &upstream.funcs[FuncId::new(idx)];
        let sig = if let Some(&id) = sig_intern.get(&function.sig) {
            id
        } else {
            let id = sigs.len() as u32;
            sigs.push(function.sig.clone());
            sig_intern.insert(&function.sig, id);
            id
        };
        func_kept.push(always_kept(&function.name));
        funcs.push(ShellFunc {
            name: function.name.clone(),
            sig,
            linkage: function.linkage,
            visibility: function.visibility,
            target_features: function.target_features,
            inline: function.inline,
            cold: function.cold,
            has_body: function.body.is_some(),
            body_insts: function
                .body
                .as_ref()
                .map_or(0, |b| b.insts.len().min(usize::from(u16::MAX)) as u16),
            body_hash: hash,
            refs_start: start,
            refs_end: end,
        });
    }

    let datas = upstream.datas.clone();
    let data_kept: Vec<bool> = datas.iter().map(|data| always_kept(&data.name)).collect();
    let names = build_name_table(&funcs, &datas.raw);
    let (inline_sigs, inline_bodies, inline_body_bytes) = if nanorust_backend::auto_tier() {
        extract_summaries_auto(upstream, threads)
    } else if context.opt.is_optimized() {
        extract_summaries(upstream, threads)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };

    Image {
        target: context.target,
        opt: context.opt,
        salt: context.salt,
        sigs,
        funcs,
        refs,
        ref_addr_taken,
        datas: datas.raw,
        precompiled: precompiled.clone(),
        func_kept,
        data_kept,
        names,
        inline_sigs,
        inline_bodies,
        inline_body_bytes,
    }
}

fn opt_to_u8(opt: OptLevel) -> u8 {
    opt.tag_byte()
}

fn opt_from_u8(tag: u8) -> Result<OptLevel, String> {
    OptLevel::from_tag_byte(tag).ok_or_else(|| format!("LTO image bad opt level {tag}"))
}

pub fn encode_image(image: &Image, chunk_items: usize, threads: usize) -> Vec<u8> {
    let chunk_items = chunk_items.max(1);
    let threads = threads.max(1);
    let mut out = Writer::with_capacity(96 + image.funcs.len() * 48 + image.datas.len() * 32);
    out.bytes.extend_from_slice(IMAGE_MAGIC);
    out.u32(IMAGE_VERSION);
    out.index_of(&Target::ALL, &image.target);
    out.u8(opt_to_u8(image.opt));
    out.bytes.extend_from_slice(&image.salt);
    out.u32(image.sigs.len() as u32);
    out.u32(image.funcs.len() as u32);
    out.u32(image.refs.len() as u32);
    out.u32(image.datas.len() as u32);
    out.u32(image.precompiled.len() as u32);
    out.u32(image.inline_sigs.len() as u32);
    out.u32(image.inline_bodies.len() as u32);
    out.u32(u32::try_from(image.inline_body_bytes.len()).expect("inline body bytes fit in u32"));

    for sig in &image.sigs {
        out.signature(sig);
    }

    write_chunked(&mut out, image.funcs.len(), chunk_items, threads, |writer, range| {
        for index in range {
            let func = &image.funcs[index];
            writer.bytes(func.name.as_bytes());
            writer.uv32(func.sig);
            writer.u8(func.linkage as u8);
            writer.u8(func.visibility as u8);
            writer.uv(func.target_features);
            writer.u8(func.inline as u8);
            writer.u8((u8::from(func.cold)) | (u8::from(func.has_body) << 1));
            writer.uv32(u32::from(func.body_insts));
            writer.key(func.body_hash);
            let refs = image.refs_of(index);
            let taken = image.ref_addr_taken_of(index);
            writer.uv32(refs.len() as u32);
            for (target, &addr) in refs.iter().zip(taken) {
                writer.symbol_with_flag(*target, addr);
            }
        }
    });

    write_chunked(&mut out, image.datas.len(), chunk_items, threads, |writer, range| {
        for data in &image.datas[range] {
            writer.data(data);
        }
    });

    let helpers: Vec<(&String, &Precompiled)> = image.precompiled.iter().collect();
    write_chunked(&mut out, helpers.len(), chunk_items, threads, |writer, range| {
        for (name, helper) in &helpers[range] {
            writer.bytes(name.as_bytes());
            writer.precompiled(helper);
        }
    });

    out.bitset_bools(&image.func_kept);
    out.bitset_bools(&image.data_kept);

    for sig in &image.inline_sigs {
        out.signature(sig);
    }

    write_chunked(&mut out, image.inline_bodies.len(), chunk_items, threads, |writer, range| {
        for summary in &image.inline_bodies[range] {
            writer.thin_summary(summary);
        }
    });
    out.bytes.extend_from_slice(&image.inline_body_bytes);

    out.bytes
}

pub fn decode_image(bytes: &[u8], threads: usize) -> Result<Image, String> {
    let threads = threads.max(1);
    let mut reader = Reader { bytes, pos: 0 };
    if reader.slice(8)? != IMAGE_MAGIC {
        return Err("LTO image bad magic".to_string());
    }
    let version = reader.u32()?;
    if version != IMAGE_VERSION {
        return Err(format!("LTO image version {version}, expected {IMAGE_VERSION}"));
    }
    let target = reader.read_index(&Target::ALL, "target")?;
    let opt = opt_from_u8(reader.u8()?)?;
    let mut salt = [0u8; SALT_BYTES];
    salt.copy_from_slice(reader.slice(SALT_BYTES)?);
    let sig_count = reader.u32()? as usize;
    let func_count = reader.u32()? as usize;
    let ref_count = reader.u32()? as usize;
    let data_count = reader.u32()? as usize;
    let precompiled_count = reader.u32()? as usize;
    let inline_sig_count = reader.u32()? as usize;
    let inline_body_count = reader.u32()? as usize;
    let inline_body_bytes_len = reader.u32()? as usize;

    let mut sigs = Vec::with_capacity(sig_count);
    for _ in 0..sig_count {
        sigs.push(reader.signature()?);
    }

    let func_chunks = read_chunked(&mut reader, threads, |chunk, count| {
        let mut funcs = Vec::with_capacity(count);
        let mut refs = Vec::with_capacity(count * 4);
        let mut taken = Vec::with_capacity(count * 4);
        for _ in 0..count {
            let name = chunk.string()?;
            let sig = chunk.uv32()?;
            let linkage = chunk.read_index(Linkage::ALL, "function linkage")?;
            let visibility = chunk.read_index(Visibility::ALL, "function visibility")?;
            let target_features = chunk.uv()?;
            let inline = chunk.read_index(InlineHint::ALL, "inline hint")?;
            let flags = chunk.u8()?;
            let cold = (flags & 1) != 0;
            let has_body = (flags & 2) != 0;
            let body_insts = chunk.uv32()?.min(u32::from(u16::MAX)) as u16;
            let body_hash = chunk.key()?;
            let refs_len = chunk.uv32()?;
            for _ in 0..refs_len {
                let (sym, addr) = chunk.symbol_with_flag()?;
                refs.push(sym);
                taken.push(addr);
            }
            funcs.push(ShellFunc {
                name,
                sig,
                linkage,
                visibility,
                target_features,
                inline,
                cold,
                has_body,
                body_insts,
                body_hash,
                refs_start: 0,
                refs_end: refs_len,
            });
        }
        Ok((funcs, refs, taken))
    })?;

    let mut funcs = Vec::with_capacity(func_count);
    let mut refs = Vec::with_capacity(ref_count);
    let mut ref_addr_taken = Vec::with_capacity(ref_count);
    for (part_funcs, part_refs, part_taken) in func_chunks {
        let mut offset = refs.len() as u32;
        refs.extend(part_refs);
        ref_addr_taken.extend(part_taken);
        for mut func in part_funcs {
            let len = func.refs_end;
            func.refs_start = offset;
            func.refs_end = offset + len;
            offset += len;
            funcs.push(func);
        }
    }
    if funcs.len() != func_count || refs.len() != ref_count {
        return Err("LTO image function count mismatch".to_string());
    }

    let data_chunks = read_chunked(&mut reader, threads, |chunk, count| {
        let mut datas = Vec::with_capacity(count);
        for _ in 0..count {
            datas.push(chunk.data()?);
        }
        Ok(datas)
    })?;
    let mut datas = Vec::with_capacity(data_count);
    for part in data_chunks {
        datas.extend(part);
    }
    if datas.len() != data_count {
        return Err("LTO image data count mismatch".to_string());
    }

    let helper_chunks = read_chunked(&mut reader, threads, |chunk, count| {
        let mut helpers = Vec::with_capacity(count);
        for _ in 0..count {
            helpers.push((chunk.string()?, chunk.precompiled()?));
        }
        Ok(helpers)
    })?;
    let mut precompiled = BTreeMap::new();
    for part in helper_chunks {
        for (name, helper) in part {
            precompiled.insert(name, helper);
        }
    }
    if precompiled.len() != precompiled_count {
        return Err("LTO image helper count mismatch".to_string());
    }

    let func_kept = reader.bitset_bools()?;
    let data_kept = reader.bitset_bools()?;
    if func_kept.len() != func_count || data_kept.len() != data_count {
        return Err("LTO image kept flag count mismatch".to_string());
    }

    let mut inline_sigs = Vec::with_capacity(inline_sig_count);
    for _ in 0..inline_sig_count {
        inline_sigs.push(reader.signature()?);
    }

    let summary_chunks = read_chunked(&mut reader, threads, |chunk, count| {
        let mut summaries = Vec::with_capacity(count);
        for _ in 0..count {
            summaries.push(chunk.thin_summary()?);
        }
        Ok(summaries)
    })?;
    let mut inline_bodies = Vec::with_capacity(inline_body_count);
    for part in summary_chunks {
        inline_bodies.extend(part);
    }
    if inline_bodies.len() != inline_body_count {
        return Err("LTO image inline summary count mismatch".to_string());
    }
    let inline_body_bytes = reader.slice(inline_body_bytes_len)?.to_vec();
    if reader.pos != bytes.len() {
        return Err("LTO image trailing bytes".to_string());
    }
    for summary in &inline_bodies {
        let start = summary.body_start as usize;
        let end = summary.body_end as usize;
        if start > end || end > inline_body_bytes.len() {
            return Err("LTO image inline body span out of bounds".to_string());
        }
    }
    let names = build_name_table(&funcs, &datas);
    Ok(Image {
        target,
        opt,
        salt,
        sigs,
        funcs,
        refs,
        ref_addr_taken,
        datas,
        precompiled,
        func_kept,
        data_kept,
        names,
        inline_sigs,
        inline_bodies,
        inline_body_bytes,
    })
}

fn write_chunked<F>(out: &mut Writer, total: usize, chunk_items: usize, threads: usize, encode: F)
where
    F: Fn(&mut Writer, std::ops::Range<usize>) + Sync,
{
    let count = total.div_ceil(chunk_items);
    out.u32(count as u32);
    if count == 0 {
        return;
    }
    let encode_ref = &encode;
    if threads <= 1 || count <= 1 {
        let mut scratch = Writer::with_capacity(chunk_items * 64);
        let mut spans: Vec<(usize, usize, usize)> = Vec::with_capacity(count);
        for index in 0..count {
            let start = index * chunk_items;
            let end = (start + chunk_items).min(total);
            let byte_start = scratch.bytes.len();
            encode_ref(&mut scratch, start..end);
            spans.push((end - start, byte_start, scratch.bytes.len()));
        }
        for (items, byte_start, byte_end) in &spans {
            out.u32(*items as u32);
            out.u64((byte_end - byte_start) as u64);
        }
        out.bytes.extend_from_slice(&scratch.bytes);
        return;
    }

    let next = AtomicUsize::new(0);
    let workers = threads.min(count);
    type ChunkSpan = (usize, usize, usize, usize);
    let mut worker_results: Vec<(Vec<u8>, Vec<ChunkSpan>)> = Vec::with_capacity(workers);
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut scratch = Writer::with_capacity(chunk_items * 64);
                    let mut spans: Vec<(usize, usize, usize, usize)> = Vec::new();
                    loop {
                        let index = next.fetch_add(1, Ordering::Relaxed);
                        if index >= count {
                            break;
                        }
                        let start = index * chunk_items;
                        let end = (start + chunk_items).min(total);
                        let byte_start = scratch.bytes.len();
                        encode_ref(&mut scratch, start..end);
                        spans.push((index, end - start, byte_start, scratch.bytes.len()));
                    }
                    (scratch.bytes, spans)
                })
            })
            .collect();
        for handle in handles {
            worker_results.push(handle.join().expect("LTO image encode worker panicked"));
        }
    });

    let mut chunk_loc: Vec<(usize, usize, usize, usize)> = vec![(0, 0, 0, 0); count];
    let mut total_bytes = 0usize;
    for (worker_idx, (_, spans)) in worker_results.iter().enumerate() {
        for &(chunk_idx, items, byte_start, byte_end) in spans {
            chunk_loc[chunk_idx] = (worker_idx, items, byte_start, byte_end);
            total_bytes += byte_end - byte_start;
        }
    }
    for &(_, items, byte_start, byte_end) in &chunk_loc {
        out.u32(items as u32);
        out.u64((byte_end - byte_start) as u64);
    }
    out.bytes.reserve(total_bytes);
    for &(worker_idx, _, byte_start, byte_end) in &chunk_loc {
        out.bytes.extend_from_slice(&worker_results[worker_idx].0[byte_start..byte_end]);
    }
}

fn read_chunked<T, F>(reader: &mut Reader<'_>, threads: usize, decode: F) -> Result<Vec<T>, String>
where
    T: Send,
    F: Fn(&mut Reader<'_>, usize) -> Result<T, String> + Sync,
{
    let count = reader.u32()? as usize;
    let mut table: Vec<(usize, usize)> = Vec::with_capacity(count);
    for _ in 0..count {
        let items = reader.u32()? as usize;
        let len = reader.u64()? as usize;
        table.push((items, len));
    }
    let mut slices: Vec<(usize, &[u8])> = Vec::with_capacity(count);
    for (items, len) in table {
        slices.push((items, reader.slice(len)?));
    }
    let decode_one = |&(items, bytes): &(usize, &[u8])| {
        let mut chunk = Reader { bytes, pos: 0 };
        let value = decode(&mut chunk, items)?;
        if chunk.pos != bytes.len() {
            return Err("LTO image trailing chunk bytes".to_string());
        }
        Ok(value)
    };
    if threads <= 1 || slices.len() <= 1 {
        return slices.iter().map(decode_one).collect();
    }
    let mut order: Vec<usize> = (0..slices.len()).collect();
    order.sort_unstable_by(|&a, &b| slices[b].1.len().cmp(&slices[a].1.len()).then_with(|| a.cmp(&b)));
    let order_slice = order.as_slice();
    let next = AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Option<Result<T, String>>>> = (0..slices.len()).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        let workers = threads.min(slices.len());
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&index) = order_slice.get(pos) else {
                        break;
                    };
                    let result = decode_one(&slices[index]);
                    *slots[index].lock().expect("unique chunk slot") = Some(result);
                }
            });
        }
    });
    let mut out = Vec::with_capacity(slices.len());
    for slot in slots {
        out.push(slot.into_inner().expect("unique chunk slot").expect("decoded chunk")?);
    }
    Ok(out)
}
