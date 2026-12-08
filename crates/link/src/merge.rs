use crate::elf::{self, align_up};
use crate::input::STATE_LIVE;
use crate::resolve::{Linker, State};
use crate::{FastHasher, FastMap};
use std::hash::Hasher;

const R_X86_64_NONE: u32 = 0;
const R_X86_64_64: u32 = 1;
const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11;
const R_AARCH64_ABS64: u32 = 257;
const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
const R_AARCH64_LDST8_ABS_LO12_NC: u32 = 278;
const R_AARCH64_LDST16_ABS_LO12_NC: u32 = 284;
const R_AARCH64_LDST32_ABS_LO12_NC: u32 = 285;
const R_AARCH64_LDST64_ABS_LO12_NC: u32 = 286;
const R_AARCH64_LDST128_ABS_LO12_NC: u32 = 299;
const MERGE_ALIGN_MAX: u64 = 32;
const MERGE_ENTSIZE_MAX: u64 = 32;
const MERGE_SHARDS: usize = 128;
const TAIL_BUCKETS: usize = 256;

pub struct MergePool {
    pub align: u64,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Copy)]
struct PoolPiece<'a> {
    section: u32,
    piece: u32,
    hash: u64,
    bytes: &'a [u8],
}

struct TailItem<'a> {
    shard: u8,
    local_id: u32,
    bytes: &'a [u8],
}

struct StringShard<'a> {
    uniques: Vec<&'a [u8]>,
    refs: Vec<(u32, u32, u32)>,
}

struct TailBucket {
    bytes: Vec<u8>,
    placements: Vec<(u8, u32, u32)>,
}

struct FixedShard {
    bytes: Vec<u8>,
    refs: Vec<(u32, u32, u32)>,
}

fn shard_of(hash: u64) -> usize {
    let mixed = hash ^ (hash >> 31);
    (mixed >> (64 - 7)) as usize
}

fn rev_cmp(a: &[u8], b: &[u8]) -> std::cmp::Ordering {
    a[..a.len() - 1].iter().rev().cmp(b[..b.len() - 1].iter().rev())
}

fn build_tail_string_pool<'a>(linker: &Linker<'a>, items: &[Prepared], section_ids: &[u32], sections: &mut [MergedSection]) -> MergePool {
    let workers = crate::par::threads().max(1);
    let sharded: Vec<StringShard<'a>> = if section_ids.len() >= 32 && workers > 1 {
        let chunks = (workers * 2).min(section_ids.len()).max(1);
        let step = section_ids.len().div_ceil(chunks);
        let tiled: Vec<Vec<Vec<PoolPiece<'a>>>> = crate::par::map_unit(chunks, |chunk| {
            let start = chunk * step;
            let end = (start + step).min(section_ids.len());
            let mut local: Vec<Vec<PoolPiece<'a>>> = (0..MERGE_SHARDS).map(|_| Vec::new()).collect();
            for &sid in &section_ids[start..end] {
                let item = &items[sid as usize];
                let data = linker.objects[item.object as usize].data(item.section);
                for (piece_idx, piece) in item.pieces.iter().enumerate() {
                    let slice = &data[piece.start as usize..piece.end as usize];
                    local[shard_of(piece.hash)].push(PoolPiece {
                        section: sid,
                        piece: piece_idx as u32,
                        hash: piece.hash,
                        bytes: slice,
                    });
                }
            }
            local
        });
        let tiled_ref: &[Vec<Vec<PoolPiece<'a>>>] = &tiled;
        crate::par::map_unit(MERGE_SHARDS, |shard_idx| {
            let total: usize = tiled_ref.iter().map(|w| w[shard_idx].len()).sum();
            let mut map: FastMap<(u64, &'a [u8]), u32> = FastMap::default();
            map.reserve(total / 2);
            let mut uniques: Vec<&'a [u8]> = Vec::new();
            let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(total);
            for w in tiled_ref {
                for entry in &w[shard_idx] {
                    let uid = match map.get(&(entry.hash, entry.bytes)) {
                        Some(&existing) => existing,
                        None => {
                            let id = uniques.len() as u32;
                            uniques.push(entry.bytes);
                            map.insert((entry.hash, entry.bytes), id);
                            id
                        }
                    };
                    refs.push((entry.section, entry.piece, uid));
                }
            }
            StringShard { uniques, refs }
        })
    } else {
        let mut counts = [0usize; MERGE_SHARDS];
        for &sid in section_ids {
            let item = &items[sid as usize];
            for piece in &item.pieces {
                counts[shard_of(piece.hash)] += 1;
            }
        }
        let mut buckets: Vec<Vec<PoolPiece<'a>>> = counts.iter().map(|&c| Vec::with_capacity(c)).collect();
        for &sid in section_ids {
            let item = &items[sid as usize];
            let data = linker.objects[item.object as usize].data(item.section);
            for (piece_idx, piece) in item.pieces.iter().enumerate() {
                let slice = &data[piece.start as usize..piece.end as usize];
                buckets[shard_of(piece.hash)].push(PoolPiece {
                    section: sid,
                    piece: piece_idx as u32,
                    hash: piece.hash,
                    bytes: slice,
                });
            }
        }
        crate::par::map_unit(MERGE_SHARDS, |shard_idx| {
            let list = &buckets[shard_idx];
            let mut map: FastMap<(u64, &'a [u8]), u32> = FastMap::default();
            map.reserve(list.len() / 2);
            let mut uniques: Vec<&'a [u8]> = Vec::new();
            let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(list.len());
            for entry in list {
                let uid = match map.get(&(entry.hash, entry.bytes)) {
                    Some(&existing) => existing,
                    None => {
                        let id = uniques.len() as u32;
                        uniques.push(entry.bytes);
                        map.insert((entry.hash, entry.bytes), id);
                        id
                    }
                };
                refs.push((entry.section, entry.piece, uid));
            }
            StringShard { uniques, refs }
        })
    };
    let mut tail_buckets: Vec<Vec<TailItem<'a>>> = (0..TAIL_BUCKETS).map(|_| Vec::new()).collect();
    let mut empty_refs: Vec<(u8, u32)> = Vec::new();
    for (shard_idx, shard) in sharded.iter().enumerate() {
        for (local_id, &bytes) in shard.uniques.iter().enumerate() {
            if bytes.len() <= 1 {
                empty_refs.push((shard_idx as u8, local_id as u32));
            } else {
                let last = bytes[bytes.len() - 2] as usize;
                tail_buckets[last].push(TailItem {
                    shard: shard_idx as u8,
                    local_id: local_id as u32,
                    bytes,
                });
            }
        }
    }
    let built_buckets: Vec<TailBucket> = crate::par::map_unit(TAIL_BUCKETS, |b_idx| {
        let items_slice = &tail_buckets[b_idx];
        if items_slice.is_empty() {
            return TailBucket {
                bytes: Vec::new(),
                placements: Vec::new(),
            };
        }
        let mut order: Vec<usize> = (0..items_slice.len()).collect();
        order.sort_unstable_by(|&a, &b| rev_cmp(items_slice[a].bytes, items_slice[b].bytes));
        let mut bytes: Vec<u8> = Vec::new();
        let mut placements: Vec<(u8, u32, u32)> = Vec::with_capacity(order.len());
        let mut prev_bytes: &[u8] = &[];
        let mut prev_end: u32 = 0;
        for &idx in order.iter().rev() {
            let item = &items_slice[idx];
            let off = if !prev_bytes.is_empty() && prev_bytes.ends_with(item.bytes) {
                prev_end - item.bytes.len() as u32
            } else {
                let at = bytes.len() as u32;
                bytes.extend_from_slice(item.bytes);
                prev_bytes = item.bytes;
                prev_end = bytes.len() as u32;
                at
            };
            placements.push((item.shard, item.local_id, off));
        }
        TailBucket { bytes, placements }
    });
    let mut total_bytes = 0usize;
    let mut bucket_bases = [0u32; TAIL_BUCKETS];
    for (b_idx, bucket) in built_buckets.iter().enumerate() {
        bucket_bases[b_idx] = total_bytes as u32;
        total_bytes += bucket.bytes.len();
    }
    let mut pool_bytes = Vec::with_capacity(total_bytes.max(1));
    let mut shard_offsets: Vec<Vec<u32>> = sharded.iter().map(|s| vec![0u32; s.uniques.len()]).collect();
    for (b_idx, bucket) in built_buckets.into_iter().enumerate() {
        let base = bucket_bases[b_idx];
        pool_bytes.extend_from_slice(&bucket.bytes);
        for (shard, local_id, off) in bucket.placements {
            shard_offsets[shard as usize][local_id as usize] = base + off;
        }
    }
    if !empty_refs.is_empty() {
        let empty_off = if pool_bytes.is_empty() {
            pool_bytes.push(0);
            0u32
        } else {
            (pool_bytes.len() - 1) as u32
        };
        for (shard, local_id) in empty_refs {
            shard_offsets[shard as usize][local_id as usize] = empty_off;
        }
    }
    for (shard_idx, shard) in sharded.iter().enumerate() {
        let table = &shard_offsets[shard_idx];
        for &(sid, pidx, uid) in &shard.refs {
            sections[sid as usize].outputs[pidx as usize] = table[uid as usize];
        }
    }
    MergePool {
        align: 1,
        bytes: pool_bytes,
    }
}

fn build_fixed_pool<'a>(
    linker: &Linker<'a>,
    items: &[Prepared],
    section_ids: &[u32],
    align: u64,
    sections: &mut [MergedSection],
) -> MergePool {
    let workers = crate::par::threads().max(1);
    let sharded: Vec<FixedShard> = if section_ids.len() >= 32 && workers > 1 {
        let chunks = (workers * 2).min(section_ids.len()).max(1);
        let step = section_ids.len().div_ceil(chunks);
        let tiled: Vec<Vec<Vec<PoolPiece<'a>>>> = crate::par::map(chunks, |chunk| {
            let start = chunk * step;
            let end = (start + step).min(section_ids.len());
            let mut local: Vec<Vec<PoolPiece<'a>>> = (0..MERGE_SHARDS).map(|_| Vec::new()).collect();
            for &sid in &section_ids[start..end] {
                let item = &items[sid as usize];
                let data = linker.objects[item.object as usize].data(item.section);
                for (piece_idx, piece) in item.pieces.iter().enumerate() {
                    let slice = &data[piece.start as usize..piece.end as usize];
                    local[shard_of(piece.hash)].push(PoolPiece {
                        section: sid,
                        piece: piece_idx as u32,
                        hash: piece.hash,
                        bytes: slice,
                    });
                }
            }
            local
        });
        let tiled_ref: &[Vec<Vec<PoolPiece<'a>>>] = &tiled;
        crate::par::map(MERGE_SHARDS, |shard_idx| {
            let total: usize = tiled_ref.iter().map(|w| w[shard_idx].len()).sum();
            let mut map: FastMap<(u64, &'a [u8]), u32> = FastMap::default();
            map.reserve(total / 2);
            let mut bytes: Vec<u8> = Vec::new();
            let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(total);
            for w in tiled_ref {
                for entry in &w[shard_idx] {
                    let out_off = match map.get(&(entry.hash, entry.bytes)) {
                        Some(&existing) => existing,
                        None => {
                            let aligned = align_up(bytes.len() as u64, align) as usize;
                            if aligned > bytes.len() {
                                bytes.resize(aligned, 0);
                            }
                            let at = bytes.len() as u32;
                            bytes.extend_from_slice(entry.bytes);
                            map.insert((entry.hash, entry.bytes), at);
                            at
                        }
                    };
                    refs.push((entry.section, entry.piece, out_off));
                }
            }
            FixedShard { bytes, refs }
        })
    } else {
        let mut counts = [0usize; MERGE_SHARDS];
        for &sid in section_ids {
            let item = &items[sid as usize];
            for piece in &item.pieces {
                counts[shard_of(piece.hash)] += 1;
            }
        }
        let mut buckets: Vec<Vec<PoolPiece<'a>>> = counts.iter().map(|&c| Vec::with_capacity(c)).collect();
        for &sid in section_ids {
            let item = &items[sid as usize];
            let data = linker.objects[item.object as usize].data(item.section);
            for (piece_idx, piece) in item.pieces.iter().enumerate() {
                let slice = &data[piece.start as usize..piece.end as usize];
                buckets[shard_of(piece.hash)].push(PoolPiece {
                    section: sid,
                    piece: piece_idx as u32,
                    hash: piece.hash,
                    bytes: slice,
                });
            }
        }
        crate::par::map(MERGE_SHARDS, |shard_idx| {
            let list = &buckets[shard_idx];
            let mut map: FastMap<(u64, &'a [u8]), u32> = FastMap::default();
            map.reserve(list.len() / 2);
            let mut bytes: Vec<u8> = Vec::new();
            let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(list.len());
            for entry in list {
                let out_off = match map.get(&(entry.hash, entry.bytes)) {
                    Some(&existing) => existing,
                    None => {
                        let aligned = align_up(bytes.len() as u64, align) as usize;
                        if aligned > bytes.len() {
                            bytes.resize(aligned, 0);
                        }
                        let at = bytes.len() as u32;
                        bytes.extend_from_slice(entry.bytes);
                        map.insert((entry.hash, entry.bytes), at);
                        at
                    }
                };
                refs.push((entry.section, entry.piece, out_off));
            }
            FixedShard { bytes, refs }
        })
    };
    let mut total_bytes = 0usize;
    let mut bases = [0u32; MERGE_SHARDS];
    for (shard_idx, shard) in sharded.iter().enumerate() {
        if !shard.bytes.is_empty() {
            total_bytes = align_up(total_bytes as u64, align) as usize;
            bases[shard_idx] = total_bytes as u32;
            total_bytes += shard.bytes.len();
        }
    }
    let mut pool_bytes = Vec::with_capacity(total_bytes);
    for (shard_idx, shard) in sharded.into_iter().enumerate() {
        if shard.bytes.is_empty() {
            continue;
        }
        let base = bases[shard_idx];
        if pool_bytes.len() < base as usize {
            pool_bytes.resize(base as usize, 0);
        }
        pool_bytes.extend_from_slice(&shard.bytes);
        for (sid, pidx, off) in shard.refs {
            sections[sid as usize].outputs[pidx as usize] = base + off;
        }
    }
    MergePool { align, bytes: pool_bytes }
}

pub struct MergedSection {
    pub starts: Vec<u32>,
    pub outputs: Vec<u32>,
}

#[derive(Default)]
pub struct MergeTable {
    pub align: u64,
    pub bytes: Vec<u8>,
    pub sections: Vec<MergedSection>,
    pub map: Vec<Vec<u32>>,
    pub object_has: Vec<bool>,
}

struct Piece {
    start: u32,
    end: u32,
    hash: u64,
}

struct Prepared {
    object: u32,
    section: u32,
    is_strings: bool,
    align: u64,
    pieces: Vec<Piece>,
}

fn hash_slice(bytes: &[u8]) -> u64 {
    let mut hasher = FastHasher::default();
    hasher.write_usize(bytes.len());
    hasher.write(bytes);
    hasher.finish()
}

fn is_candidate(linker: &Linker, object_index: usize, section_index: usize) -> Option<(bool, u64)> {
    let object = &linker.objects[object_index];
    if object.state[section_index] != STATE_LIVE {
        return None;
    }
    let header = object.sections[section_index];
    if header.kind != elf::SHT_PROGBITS
        || header.size == 0
        || header.size > u32::MAX as u64
        || header.flags & elf::SHF_ALLOC == 0
        || header.flags & elf::SHF_MERGE == 0
        || header.flags & (elf::SHF_WRITE | elf::SHF_EXECINSTR | elf::SHF_TLS | elf::SHF_GNU_RETAIN) != 0
        || header.align > MERGE_ALIGN_MAX
        || !object.relocations(section_index as u32).is_empty()
    {
        return None;
    }
    let is_strings = header.flags & elf::SHF_STRINGS != 0;
    if is_strings {
        if header.entsize != 1 {
            return None;
        }
        let data = object.data(section_index as u32);
        if data.last() != Some(&0) {
            return None;
        }
        Some((true, header.align.max(1)))
    } else {
        if header.entsize == 0 || header.entsize > MERGE_ENTSIZE_MAX || !header.size.is_multiple_of(header.entsize) {
            return None;
        }
        Some((false, header.align.max(1)))
    }
}

impl MergeTable {
    pub fn build<'a>(linker: &Linker<'a>) -> MergeTable {
        let obj_count = linker.objects.len();
        let eligible_rows: Vec<(Vec<bool>, bool)> = crate::par::map_unit(obj_count, |object_index| {
            let object = &linker.objects[object_index];
            let mut flags = vec![false; object.sections.len()];
            let mut has = false;
            for (section_index, flag) in flags.iter_mut().enumerate() {
                if is_candidate(linker, object_index, section_index).is_some() {
                    *flag = true;
                    has = true;
                }
            }
            (flags, has)
        });
        let mut eligible: Vec<Vec<bool>> = Vec::with_capacity(obj_count);
        let mut has_eligible: Vec<bool> = Vec::with_capacity(obj_count);
        let mut any_candidate = false;
        for (flags, has) in eligible_rows {
            if has {
                any_candidate = true;
            }
            eligible.push(flags);
            has_eligible.push(has);
        }
        let mut map: Vec<Vec<u32>> = crate::par::map(obj_count, |i| vec![u32::MAX; linker.objects[i].sections.len()]);
        if !any_candidate {
            return MergeTable {
                align: 1,
                bytes: Vec::new(),
                sections: Vec::new(),
                map,
                object_has: vec![false; obj_count],
            };
        }
        let sym_checks = crate::par::map_unit(obj_count, |object_index| {
            if !has_eligible[object_index] {
                return (Vec::new(), false);
            }
            let object = &linker.objects[object_index];
            let mut bad: Vec<u32> = Vec::new();
            let mut has_global = false;
            for sym_index in 1..object.symbol_count() {
                let sym = object.symbol(sym_index);
                if !sym.regular() {
                    continue;
                }
                let sec = sym.shndx as usize;
                if !eligible[object_index][sec] {
                    continue;
                }
                if sym_index >= object.first_global {
                    has_global = true;
                }
                let size = object.sections[sec].size;
                if sym.kind() == elf::STT_SECTION {
                    if sym.value != 0 {
                        bad.push(sym.shndx);
                    }
                } else if sym.value >= size {
                    bad.push(sym.shndx);
                }
            }
            (bad, has_global)
        });
        let mut any_global_in_merge = false;
        for (object_index, (bad, has_global)) in sym_checks.into_iter().enumerate() {
            any_global_in_merge |= has_global;
            for sec in bad {
                eligible[object_index][sec as usize] = false;
            }
        }
        let disqualifications = crate::par::map(obj_count, |object_index| {
            if !has_eligible[object_index] && !any_global_in_merge {
                return Vec::new();
            }
            let object = &linker.objects[object_index];
            let local_eligible = has_eligible[object_index];
            let mut bad: Vec<(u32, u32)> = Vec::new();
            for section_index in 0..object.sections.len() {
                if object.state[section_index] != STATE_LIVE {
                    continue;
                }
                let table = object.relocations(section_index as u32);
                for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
                    let rela = elf::rela_at(chunk, 0);
                    if rela.kind == R_X86_64_NONE || rela.symbol == 0 {
                        continue;
                    }
                    if rela.symbol < object.first_global {
                        if !local_eligible {
                            continue;
                        }
                        let sym = object.symbol(rela.symbol);
                        if sym.regular() && eligible[object_index][sym.shndx as usize] {
                            let target_size = object.sections[sym.shndx as usize].size;
                            if sym.kind() == elf::STT_SECTION {
                                let ok_kind = if object.machine == elf::EM_X86_64 {
                                    matches!(rela.kind, R_X86_64_64 | R_X86_64_32 | R_X86_64_32S)
                                } else {
                                    matches!(
                                        rela.kind,
                                        R_AARCH64_ABS64
                                            | R_AARCH64_ADR_PREL_PG_HI21
                                            | R_AARCH64_ADD_ABS_LO12_NC
                                            | R_AARCH64_LDST8_ABS_LO12_NC
                                            | R_AARCH64_LDST16_ABS_LO12_NC
                                            | R_AARCH64_LDST32_ABS_LO12_NC
                                            | R_AARCH64_LDST64_ABS_LO12_NC
                                            | R_AARCH64_LDST128_ABS_LO12_NC
                                    )
                                };
                                if !ok_kind || rela.addend < 0 || (rela.addend as u64) >= target_size {
                                    bad.push((object_index as u32, sym.shndx));
                                }
                            }
                        }
                    } else if any_global_in_merge
                        && let Some(id) = object.global(rela.symbol)
                        && id != u32::MAX
                        && let State::Defined {
                            object: def_obj,
                            index: def_sym,
                        } = linker.symbols[id as usize].state
                    {
                        let def_file = &linker.objects[def_obj as usize];
                        let sym = def_file.symbol(def_sym);
                        if sym.regular() && eligible[def_obj as usize][sym.shndx as usize] {
                            let target_size = def_file.sections[sym.shndx as usize].size;
                            if sym.kind() == elf::STT_SECTION || sym.value >= target_size {
                                bad.push((def_obj, sym.shndx));
                            }
                        }
                    }
                }
            }
            bad
        });
        for bad in disqualifications {
            for (object_index, section_index) in bad {
                eligible[object_index as usize][section_index as usize] = false;
            }
        }
        let mut candidates: Vec<(u32, u32, bool, u64)> = Vec::new();
        for (object_index, flags) in eligible.iter().enumerate() {
            for (section_index, &ok) in flags.iter().enumerate() {
                if ok && let Some((is_strings, align)) = is_candidate(linker, object_index, section_index) {
                    candidates.push((object_index as u32, section_index as u32, is_strings, align));
                }
            }
        }
        if candidates.is_empty() {
            return MergeTable {
                align: 1,
                bytes: Vec::new(),
                sections: Vec::new(),
                map,
                object_has: vec![false; obj_count],
            };
        }
        let prepared: Vec<Prepared> = crate::par::map_unit(candidates.len(), |idx| {
            let (object_index, section_index, is_strings, align) = candidates[idx];
            let object = &linker.objects[object_index as usize];
            let header = object.sections[section_index as usize];
            let data = object.data(section_index);
            let mut pieces = Vec::new();
            if is_strings {
                let mut start = 0usize;
                while start < data.len() {
                    let rel = data[start..].iter().position(|&b| b == 0).unwrap_or(data.len() - start - 1);
                    let end = start + rel + 1;
                    pieces.push(Piece {
                        start: start as u32,
                        end: end as u32,
                        hash: hash_slice(&data[start..end]),
                    });
                    start = end;
                }
            } else {
                let stride = header.entsize as usize;
                let mut start = 0usize;
                while start + stride <= data.len() {
                    let end = start + stride;
                    pieces.push(Piece {
                        start: start as u32,
                        end: end as u32,
                        hash: hash_slice(&data[start..end]),
                    });
                    start = end;
                }
            }
            Prepared {
                object: object_index,
                section: section_index,
                is_strings,
                align,
                pieces,
            }
        });
        let mut pool_index: FastMap<(bool, u64), usize> = FastMap::default();
        let mut pool_keys: Vec<(bool, u64)> = Vec::new();
        let mut pool_members: Vec<Vec<u32>> = Vec::new();
        let mut sections: Vec<MergedSection> = Vec::with_capacity(prepared.len());
        let mut section_pool: Vec<u32> = Vec::with_capacity(prepared.len());
        for (sid, item) in prepared.iter().enumerate() {
            let key = (item.is_strings, item.align);
            let pid = match pool_index.get(&key) {
                Some(&pid) => pid,
                None => {
                    let pid = pool_keys.len();
                    pool_keys.push(key);
                    pool_members.push(Vec::new());
                    pool_index.insert(key, pid);
                    pid
                }
            };
            let starts: Vec<u32> = item.pieces.iter().map(|piece| piece.start).collect();
            let outputs = vec![0u32; item.pieces.len()];
            map[item.object as usize][item.section as usize] = sid as u32;
            pool_members[pid].push(sid as u32);
            section_pool.push(pid as u32);
            sections.push(MergedSection { starts, outputs });
        }
        let mut pools: Vec<MergePool> = Vec::with_capacity(pool_keys.len());
        for (pid, &(is_strings, align)) in pool_keys.iter().enumerate() {
            let pool = if is_strings && align == 1 {
                build_tail_string_pool(linker, &prepared, &pool_members[pid], &mut sections)
            } else {
                build_fixed_pool(linker, &prepared, &pool_members[pid], align, &mut sections)
            };
            pools.push(pool);
        }
        let mut order: Vec<usize> = (0..pools.len()).collect();
        order.sort_by(|&a, &b| pools[b].align.cmp(&pools[a].align).then(a.cmp(&b)));
        let mut pool_base = vec![0u32; pools.len()];
        let mut max_align = 1u64;
        let total_hint: usize = pools.iter().map(|p| p.bytes.len()).sum();
        let mut bytes = Vec::with_capacity(total_hint + pools.len() * 32);
        for pid in order {
            let pool = &pools[pid];
            max_align = max_align.max(pool.align);
            let aligned = align_up(bytes.len() as u64, pool.align) as usize;
            if aligned > bytes.len() {
                bytes.resize(aligned, 0);
            }
            pool_base[pid] = bytes.len() as u32;
            bytes.extend_from_slice(&pool.bytes);
        }
        crate::par::for_each_mut(&mut sections, |idx, sec| {
            let base = pool_base[section_pool[idx] as usize];
            if base != 0 {
                for out in &mut sec.outputs {
                    *out += base;
                }
            }
        });
        let mut object_has = vec![false; obj_count];
        for item in &prepared {
            object_has[item.object as usize] = true;
        }
        MergeTable {
            align: max_align,
            bytes,
            sections,
            map,
            object_has,
        }
    }

    pub fn object_has(&self, object: u32) -> bool {
        self.object_has.get(object as usize).copied().unwrap_or(false)
    }

    pub fn is_merged(&self, object: u32, section: u32) -> bool {
        self.map
            .get(object as usize)
            .and_then(|row| row.get(section as usize))
            .is_some_and(|&id| id != u32::MAX)
    }

    pub fn resolve(&self, object: u32, section: u32, offset: u64, base_addr: u64) -> Option<u64> {
        let id = *self.map.get(object as usize)?.get(section as usize)?;
        if id == u32::MAX {
            return None;
        }
        let merged = &self.sections[id as usize];
        let pos = merged.starts.partition_point(|&start| u64::from(start) <= offset);
        if pos == 0 {
            return None;
        }
        let index = pos - 1;
        let delta = offset - u64::from(merged.starts[index]);
        Some(base_addr + u64::from(merged.outputs[index]) + delta)
    }
}
