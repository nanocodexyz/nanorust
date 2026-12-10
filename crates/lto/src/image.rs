use crate::FxBuild;
use crate::codec::{Reader, Writer};
use crate::thin::{ThinSummary, extract_summaries};
use nanorust_backend::{OptLevel, Precompiled, Target};
use nanorust_fncache::{Key, KeyContext, Keyer, SALT_BYTES};
use nanorust_index::{DenseBitSet, GrowableBitSet};
use nanorust_ir::{Data, FuncId, InlineHint, Linkage, Module, Signature, SymbolRef, Visibility};
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};

pub const IMAGE_MAGIC: &[u8; 8] = b"NRLTOIMG";
pub const IMAGE_VERSION: u32 = 9;
pub const CHUNK_ITEMS: usize = 512;
pub const EMPTY_SLOT: u32 = u32::MAX;
const DATA_TAG: u32 = 1 << 31;
const SUMMARIZE_CHUNK_FUNCS: usize = 256;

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
    pub ref_addr_taken: DenseBitSet<usize>,
    pub datas: Vec<Data>,
    pub precompiled: BTreeMap<String, Precompiled>,
    pub func_kept: DenseBitSet<usize>,
    pub data_kept: DenseBitSet<usize>,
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
}

struct ChunkHashed {
    hashes: Vec<Key>,
    ref_lens: Vec<u32>,
    refs: Vec<SymbolRef>,
    addr_taken: GrowableBitSet<usize>,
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
    let chunk_count = func_count.div_ceil(SUMMARIZE_CHUNK_FUNCS);
    let mut chunks: Vec<Option<ChunkHashed>> = (0..chunk_count).map(|_| None).collect();

    if threads <= 1 || chunk_count <= 1 {
        let mut keyer = Keyer::new();
        for (chunk_idx, slot) in chunks.iter_mut().enumerate() {
            *slot = Some(summarize_chunk(upstream, context, chunk_idx, &mut keyer));
        }
    } else {
        let next = AtomicUsize::new(0);
        let slots: Vec<std::sync::Mutex<Option<ChunkHashed>>> = (0..chunk_count).map(|_| std::sync::Mutex::new(None)).collect();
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
                        let hashed = summarize_chunk(upstream, context, chunk_idx, &mut keyer);
                        *slots[chunk_idx].lock().expect("unique chunk slot") = Some(hashed);
                    }
                });
            }
        });
        for (dst, slot) in chunks.iter_mut().zip(slots) {
            *dst = slot.into_inner().expect("unique chunk slot");
        }
    }

    let total_refs: usize = chunks.iter().filter_map(|c| c.as_ref()).map(|c| c.refs.len()).sum();
    let mut refs = Vec::with_capacity(total_refs);
    let mut ref_addr_taken = DenseBitSet::new_empty(total_refs);
    let mut funcs = Vec::with_capacity(func_count);
    let mut func_kept = DenseBitSet::new_empty(func_count);
    let mut sigs: Vec<Signature> = Vec::with_capacity(func_count.min(256));
    let mut sig_intern: HashMap<&Signature, u32, FxBuild> = HashMap::with_capacity_and_hasher(func_count.min(256), FxBuild);

    for (chunk_idx, chunk) in chunks.into_iter().enumerate() {
        let Some(chunk) = chunk else { continue };
        let base = chunk_idx * SUMMARIZE_CHUNK_FUNCS;
        for index in chunk.addr_taken.iter() {
            ref_addr_taken.insert(refs.len() + index);
        }
        let mut ref_cursor = 0usize;
        for (offset, (&hash, &len)) in chunk.hashes.iter().zip(&chunk.ref_lens).enumerate() {
            let function = &upstream.funcs.raw[base + offset];
            let sig = if let Some(&id) = sig_intern.get(&function.sig) {
                id
            } else {
                let id = sigs.len() as u32;
                sigs.push(function.sig.clone());
                sig_intern.insert(&function.sig, id);
                id
            };
            let start = refs.len() as u32;
            let count = len as usize;
            refs.extend_from_slice(&chunk.refs[ref_cursor..ref_cursor + count]);
            ref_cursor += count;
            let end = refs.len() as u32;
            func_kept.set(funcs.len(), always_kept(&function.name));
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
    }

    let datas = upstream.datas.raw.clone();
    let mut data_kept = DenseBitSet::new_empty(datas.len());
    for (index, data) in datas.iter().enumerate() {
        data_kept.set(index, always_kept(&data.name));
    }
    let names = build_name_table(&funcs, &datas);
    let (inline_sigs, inline_bodies, inline_body_bytes) = if context.opt == OptLevel::Speed {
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
        datas,
        precompiled: precompiled.clone(),
        func_kept,
        data_kept,
        names,
        inline_sigs,
        inline_bodies,
        inline_body_bytes,
    }
}

fn summarize_chunk(upstream: &Module, context: &KeyContext, chunk_idx: usize, keyer: &mut Keyer) -> ChunkHashed {
    let start = chunk_idx * SUMMARIZE_CHUNK_FUNCS;
    let end = (start + SUMMARIZE_CHUNK_FUNCS).min(upstream.funcs.len());
    let len = end - start;
    let mut hashes = Vec::with_capacity(len);
    let mut ref_lens = Vec::with_capacity(len);
    let mut refs = Vec::with_capacity(len * 4);
    let mut addr_taken = GrowableBitSet::with_capacity(len * 4);
    for (offset, function) in upstream.funcs.raw[start..end].iter().enumerate() {
        if function.body.is_none() {
            hashes.push(Key::from_bytes([0; 16]));
            ref_lens.push(0);
        } else {
            let hash = keyer.body_hash(upstream, FuncId::new(start + offset), context);
            let slice = keyer.refs();
            hashes.push(hash);
            ref_lens.push(slice.len() as u32);
            for index in keyer.addr_taken().iter() {
                addr_taken.insert(refs.len() + index);
            }
            refs.extend_from_slice(slice);
        }
    }
    ChunkHashed {
        hashes,
        ref_lens,
        refs,
        addr_taken,
    }
}

fn opt_to_u8(opt: OptLevel) -> u8 {
    match opt {
        OptLevel::None => 0,
        OptLevel::Template => 1,
        OptLevel::Speed => 2,
    }
}

fn opt_from_u8(tag: u8) -> Result<OptLevel, String> {
    match tag {
        0 => Ok(OptLevel::None),
        1 => Ok(OptLevel::Template),
        2 => Ok(OptLevel::Speed),
        other => Err(format!("LTO image bad opt level {other}")),
    }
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
            writer.uv32(refs.len() as u32);
            for (offset, target) in refs.iter().enumerate() {
                writer.symbol_with_flag(*target, image.ref_addr_taken.contains(func.refs_start as usize + offset));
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
        let mut taken = GrowableBitSet::with_capacity(count * 4);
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
                if addr {
                    taken.insert(refs.len());
                }
                refs.push(sym);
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
    let mut ref_addr_taken = DenseBitSet::new_empty(ref_count);
    for (part_funcs, part_refs, part_taken) in func_chunks {
        let mut offset = refs.len() as u32;
        refs.extend(part_refs);
        if refs.len() > ref_count {
            return Err("LTO image function count mismatch".to_string());
        }
        for index in part_taken.iter() {
            ref_addr_taken.insert(offset as usize + index);
        }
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
    if func_kept.domain_size() != func_count || data_kept.domain_size() != data_count {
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
    let next = AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Option<Result<T, String>>>> = (0..slices.len()).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        let workers = threads.min(slices.len());
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(slice) = slices.get(index) else {
                        break;
                    };
                    let result = decode_one(slice);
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
