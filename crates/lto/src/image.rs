use crate::codec::{Reader, Writer};
use nanorust_backend::{OptLevel, Precompiled, Target};
use nanorust_fncache::{Key, KeyContext, Keyer, SALT_BYTES};
use nanorust_ir::{Data, FuncId, InlineHint, Linkage, Module, Signature, SymbolRef, Visibility};
use std::collections::{BTreeMap, HashMap};

pub const IMAGE_MAGIC: &[u8; 8] = b"NRLTOIMG";
pub const IMAGE_VERSION: u32 = 5;
pub const EMPTY_SLOT: u32 = u32::MAX;
const DATA_TAG: u32 = 1 << 31;

fn table_size(symbols: usize) -> usize {
    (symbols * 2).max(2).next_power_of_two()
}

fn name_hash(name: &str) -> u64 {
    nanorust_fncache::digest(name.as_bytes()).0[0]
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

pub const SUMMARY_CHUNK_ITEMS: usize = 1024;

fn par_map<T: Send>(count: usize, threads: usize, each: &(dyn Fn(&mut Keyer, usize) -> T + Sync)) -> Vec<T> {
    let chunks = count.div_ceil(SUMMARY_CHUNK_ITEMS);
    if threads <= 1 || chunks <= 1 {
        let mut keyer = Keyer::new();
        return (0..count).map(|index| each(&mut keyer, index)).collect();
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut parts: Vec<(usize, Vec<T>)> = Vec::with_capacity(chunks);
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.min(chunks))
            .map(|_| {
                scope.spawn(|| {
                    let mut keyer = Keyer::new();
                    let mut done = Vec::new();
                    loop {
                        let chunk = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if chunk >= chunks {
                            break;
                        }
                        let start = chunk * SUMMARY_CHUNK_ITEMS;
                        let end = (start + SUMMARY_CHUNK_ITEMS).min(count);
                        done.push((chunk, (start..end).map(|index| each(&mut keyer, index)).collect::<Vec<T>>()));
                    }
                    done
                })
            })
            .collect();
        for worker in workers {
            parts.extend(worker.join().expect("summary worker panicked"));
        }
    });
    parts.sort_by_key(|(chunk, _)| *chunk);
    let mut out = Vec::with_capacity(count);
    for (_, part) in parts {
        out.extend(part);
    }
    out
}

pub fn summarize(
    module: &Module,
    context: &KeyContext,
    precompiled: &BTreeMap<String, Precompiled>,
    always_kept: &(dyn Fn(&str) -> bool + Sync),
    threads: usize,
) -> Image {
    struct HashedFunc {
        hash: Key,
        refs: Vec<SymbolRef>,
        addr_taken: Vec<bool>,
    }
    let hashed: Vec<Option<HashedFunc>> = par_map(module.funcs.len(), threads, &|keyer: &mut Keyer, index| {
        module.funcs[index].body.as_ref()?;
        let hash = keyer.body_hash(module, FuncId::new(index), context);
        Some(HashedFunc {
            hash,
            refs: keyer.refs().to_vec(),
            addr_taken: keyer.addr_taken().to_vec(),
        })
    });
    let total_refs: usize = hashed.iter().flatten().map(|item| item.refs.len()).sum();
    let mut sigs: Vec<Signature> = Vec::new();
    let mut sig_ids: HashMap<&Signature, u32, crate::FxBuild> = HashMap::with_capacity_and_hasher(module.funcs.len() / 4, crate::FxBuild);
    let mut funcs = Vec::with_capacity(module.funcs.len());
    let mut refs: Vec<SymbolRef> = Vec::with_capacity(total_refs);
    let mut ref_addr_taken: Vec<bool> = Vec::with_capacity(total_refs);
    for (index, function) in module.funcs.iter().enumerate() {
        let sig = *sig_ids.entry(&function.sig).or_insert_with(|| {
            sigs.push(function.sig.clone());
            (sigs.len() - 1) as u32
        });
        let refs_start = refs.len() as u32;
        let body_hash = match &hashed[index] {
            Some(item) => {
                refs.extend_from_slice(&item.refs);
                ref_addr_taken.extend_from_slice(&item.addr_taken);
                item.hash
            }
            None => Key([0, 0]),
        };
        funcs.push(ShellFunc {
            name: function.name.clone(),
            sig,
            linkage: function.linkage,
            visibility: function.visibility,
            target_features: function.target_features,
            inline: function.inline,
            cold: function.cold,
            has_body: function.body.is_some(),
            body_hash,
            refs_start,
            refs_end: refs.len() as u32,
        });
    }
    let func_kept = par_map(funcs.len(), threads, &|_: &mut Keyer, index| always_kept(&funcs[index].name));
    let data_kept = par_map(module.datas.len(), threads, &|_: &mut Keyer, index| {
        always_kept(&module.datas[index].name)
    });
    let symbols = funcs.len() + module.datas.len();
    let mut names: Vec<u32> = vec![EMPTY_SLOT; table_size(symbols)];
    let mask = names.len() - 1;
    let all = (0..funcs.len())
        .map(|index| (SymbolRef::Func(FuncId::new(index)), funcs[index].name.as_str()))
        .chain((0..module.datas.len()).map(|index| (SymbolRef::Data(nanorust_ir::DataId::new(index)), module.datas[index].name.as_str())));
    for (target, name) in all {
        let mut slot = name_hash(name) as usize & mask;
        while names[slot] != EMPTY_SLOT {
            slot = (slot + 1) & mask;
        }
        names[slot] = encode_symbol(target);
    }
    Image {
        target: context.target,
        opt: context.opt,
        salt: context.salt,
        sigs,
        funcs,
        refs,
        ref_addr_taken,
        datas: module.datas.clone(),
        precompiled: precompiled.clone(),
        func_kept,
        data_kept,
        names,
    }
}

fn write_chunked<T: Sync>(out: &mut Writer, items: &[T], chunk_items: usize, threads: usize, encode: &(dyn Fn(&mut Writer, &T) + Sync)) {
    let chunks = chunk_count(items.len(), chunk_items);
    let encode_chunk = |chunk: usize| {
        let mut part = Writer { bytes: Vec::new() };
        let start = chunk * chunk_items;
        for item in &items[start..(start + chunk_items).min(items.len())] {
            encode(&mut part, item);
        }
        part.bytes
    };
    let mut parts: Vec<(usize, Vec<u8>)> = Vec::with_capacity(chunks);
    if threads <= 1 || chunks <= 1 {
        parts.extend((0..chunks).map(|chunk| (chunk, encode_chunk(chunk))));
    } else {
        let next = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads.min(chunks))
                .map(|_| {
                    scope.spawn(|| {
                        let mut done = Vec::new();
                        loop {
                            let chunk = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if chunk >= chunks {
                                break;
                            }
                            done.push((chunk, encode_chunk(chunk)));
                        }
                        done
                    })
                })
                .collect();
            for worker in workers {
                parts.extend(worker.join().expect("image encoder panicked"));
            }
        });
        parts.sort_by_key(|(chunk, _)| *chunk);
    }
    out.u32(items.len() as u32);
    let mut at = (out.bytes.len() + (chunks + 1) * 8) as u64;
    for (_, part) in &parts {
        out.u64(at);
        at += part.len() as u64;
    }
    out.u64(at);
    for (_, part) in parts {
        out.bytes.extend_from_slice(&part);
    }
}

pub fn encode_image(image: &Image, chunk_items: usize, threads: usize) -> Vec<u8> {
    assert!((1..=CHUNK_ITEMS_MAX).contains(&chunk_items));
    let mut out = Writer { bytes: Vec::new() };
    out.bytes.extend_from_slice(IMAGE_MAGIC);
    out.u32(IMAGE_VERSION);
    out.index_of(&Target::ALL, image.target);
    out.u8(match image.opt {
        OptLevel::None => 0,
        OptLevel::Speed => 1,
        OptLevel::Template => 2,
    });
    out.bytes.extend_from_slice(&image.salt);
    out.u32(chunk_items as u32);
    out.u32(image.sigs.len() as u32);
    for sig in &image.sigs {
        out.signature(sig);
    }
    out.u32(image.refs.len() as u32);
    for target in &image.refs {
        out.symbol(*target);
    }
    for chunk in image.ref_addr_taken.chunks(8) {
        let mut byte = 0u8;
        for (bit, &taken) in chunk.iter().enumerate() {
            if taken {
                byte |= 1u8 << bit;
            }
        }
        out.u8(byte);
    }
    write_chunked(
        &mut out,
        &image.funcs,
        chunk_items,
        threads,
        &|out: &mut Writer, function: &ShellFunc| {
            out.bytes(function.name.as_bytes());
            out.u32(function.sig);
            out.index_of(Linkage::ALL, function.linkage);
            out.index_of(Visibility::ALL, function.visibility);
            out.u64(function.target_features);
            out.index_of(InlineHint::ALL, function.inline);
            out.u8(u8::from(function.cold));
            out.u8(u8::from(function.has_body));
            out.key(function.body_hash);
            out.u32(function.refs_start);
            out.u32(function.refs_end);
        },
    );
    write_chunked(&mut out, &image.datas, chunk_items, threads, &|out: &mut Writer, data: &Data| {
        out.data(data)
    });
    out.u32(image.precompiled.len() as u32);
    for (name, helper) in &image.precompiled {
        out.precompiled(name, helper);
    }
    for kept in image.func_kept.iter().chain(&image.data_kept) {
        out.u8(u8::from(*kept));
    }
    out.u32(image.names.len() as u32);
    for slot in &image.names {
        out.u32(*slot);
    }
    out.bytes
}

pub const CHUNK_ITEMS: usize = 8192;
pub const CHUNK_ITEMS_MAX: usize = 1 << 20;

fn chunk_count(items: usize, chunk_items: usize) -> usize {
    items.div_ceil(chunk_items)
}

fn read_chunked<T: Send>(
    reader: &mut Reader<'_>,
    threads: usize,
    chunk_items: usize,
    item_bytes_min: usize,
    decode: &(dyn Fn(&mut Reader<'_>) -> Result<T, String> + Sync),
) -> Result<Vec<T>, String> {
    let items = reader.count(item_bytes_min)?;
    let chunks = chunk_count(items, chunk_items);
    let mut offsets = Vec::with_capacity(chunks + 1);
    for _ in 0..=chunks {
        let offset = reader.u64()? as usize;
        if offset > reader.data.len() || offsets.last().is_some_and(|last| offset < *last) || offset < reader.at {
            return Err("LTO image chunk offset out of order".to_string());
        }
        offsets.push(offset);
    }
    let data = reader.data;
    let decode_chunk = |chunk: usize| -> Result<Vec<T>, String> {
        let count = chunk_items.min(items - chunk * chunk_items);
        let mut part = Reader { data, at: offsets[chunk] };
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push(decode(&mut part)?);
        }
        if part.at != offsets[chunk + 1] {
            return Err("LTO image chunk length mismatch".to_string());
        }
        Ok(out)
    };
    let mut results: Vec<(usize, Result<Vec<T>, String>)> = Vec::with_capacity(chunks);
    if threads <= 1 || chunks <= 1 {
        for chunk in 0..chunks {
            results.push((chunk, decode_chunk(chunk)));
        }
    } else {
        let next = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads.min(chunks))
                .map(|_| {
                    scope.spawn(|| {
                        let mut done = Vec::new();
                        loop {
                            let chunk = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if chunk >= chunks {
                                break;
                            }
                            done.push((chunk, decode_chunk(chunk)));
                        }
                        done
                    })
                })
                .collect();
            for worker in workers {
                results.extend(worker.join().expect("image decoder panicked"));
            }
        });
        results.sort_by_key(|(chunk, _)| *chunk);
    }
    let mut out = Vec::with_capacity(items);
    for (_, part) in results {
        out.extend(part?);
    }
    reader.at = offsets[chunks];
    Ok(out)
}

pub fn decode_image(bytes: &[u8], threads: usize) -> Result<Image, String> {
    let mut reader = Reader { data: bytes, at: 0 };
    if reader.take(IMAGE_MAGIC.len())? != IMAGE_MAGIC {
        return Err("not an LTO image".to_string());
    }
    let version = reader.u32()?;
    if version != IMAGE_VERSION {
        return Err(format!("LTO image version {version}"));
    }
    let target = reader.of(&Target::ALL)?;
    let opt = match reader.u8()? {
        0 => OptLevel::None,
        1 => OptLevel::Speed,
        2 => OptLevel::Template,
        other => return Err(format!("opt level {other}")),
    };
    let salt: [u8; SALT_BYTES] = reader.take(SALT_BYTES)?.try_into().expect("salt bytes");
    let chunk_items = reader.u32()? as usize;
    if chunk_items == 0 || chunk_items > CHUNK_ITEMS_MAX {
        return Err(format!("LTO image chunk size {chunk_items}"));
    }
    let count = reader.count(4)?;
    let mut sigs = Vec::with_capacity(count);
    for _ in 0..count {
        sigs.push(reader.signature()?);
    }
    let count = reader.count(4)?;
    let mut refs = Vec::with_capacity(count);
    for _ in 0..count {
        refs.push(reader.symbol()?);
    }
    let mask_bytes = reader.take(count.div_ceil(8))?;
    let mut ref_addr_taken = Vec::with_capacity(count);
    for index in 0..count {
        ref_addr_taken.push((mask_bytes[index >> 3] & (1u8 << (index & 7))) != 0);
    }
    let (sig_count, ref_count) = (sigs.len(), refs.len());
    let funcs = read_chunked(&mut reader, threads, chunk_items, 48, &|reader: &mut Reader<'_>| {
        let function = ShellFunc {
            name: reader.string()?,
            sig: reader.u32()?,
            linkage: reader.of(Linkage::ALL)?,
            visibility: reader.of(Visibility::ALL)?,
            target_features: reader.u64()?,
            inline: reader.inline()?,
            cold: reader.flag()?,
            has_body: reader.flag()?,
            body_hash: reader.key()?,
            refs_start: reader.u32()?,
            refs_end: reader.u32()?,
        };
        if function.sig as usize >= sig_count || function.refs_start > function.refs_end || function.refs_end as usize > ref_count {
            return Err(format!("LTO image function {} out of range", function.name));
        }
        Ok(function)
    })?;
    let datas = read_chunked(&mut reader, threads, chunk_items, 8, &|reader: &mut Reader<'_>| reader.data())?;
    let in_range = |target: &SymbolRef| match target {
        SymbolRef::Func(func) => func.index() < funcs.len(),
        SymbolRef::Data(data) => data.index() < datas.len(),
    };
    let relocs_in_range = datas.iter().all(|data| match &data.init {
        Some(nanorust_ir::DataInit::Bytes { relocs, .. }) => relocs.iter().all(|reloc| in_range(&reloc.target)),
        _ => true,
    });
    if !refs.iter().all(in_range) || !relocs_in_range {
        return Err("LTO image reference out of range".to_string());
    }
    let count = reader.count(8)?;
    let mut precompiled = BTreeMap::new();
    for _ in 0..count {
        let (name, helper) = reader.precompiled()?;
        precompiled.insert(name, helper);
    }
    let mut func_kept = Vec::with_capacity(funcs.len());
    for _ in 0..funcs.len() {
        func_kept.push(reader.flag()?);
    }
    let mut data_kept = Vec::with_capacity(datas.len());
    for _ in 0..datas.len() {
        data_kept.push(reader.flag()?);
    }
    let count = reader.count(4)?;
    if count != table_size(funcs.len() + datas.len()) {
        return Err("LTO image name table has the wrong size".to_string());
    }
    let mut names = Vec::with_capacity(count);
    for _ in 0..count {
        let slot = reader.u32()?;
        if slot != EMPTY_SLOT && !in_range(&decode_symbol(slot)) {
            return Err("LTO image name table out of range".to_string());
        }
        names.push(slot);
    }
    if reader.at != bytes.len() {
        return Err("trailing bytes after LTO image".to_string());
    }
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
    })
}
