use crate::elf::{self, align_up};
use crate::input::STATE_LIVE;
use crate::resolve::Linker;
use crate::{FastHasher, FastMap};
use std::hash::Hasher;
use std::sync::atomic::{AtomicU32, Ordering};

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
const MERGE_ALIGN_MAX: u64 = 64;
const MERGE_ENTSIZE_MAX: u64 = 64;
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

#[derive(Clone, Copy)]
struct TailItem<'a> {
    tail_key: u64,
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

struct MergeIndex {
    slots: Vec<u64>,
}

impl MergeIndex {
    fn with_capacity(entries: usize) -> MergeIndex {
        let cap = entries.saturating_mul(2).next_power_of_two().max(16);
        MergeIndex { slots: vec![0u64; cap] }
    }

    #[inline]
    fn get_or_insert_str<'a>(&mut self, hash: u64, bytes: &'a [u8], hashes: &mut Vec<u64>, uniques: &mut Vec<&'a [u8]>) -> u32 {
        if (uniques.len() + 1) * 2 > self.slots.len() {
            self.grow(hashes);
        }
        let tag = hash & !0xffff_ffff;
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let val = self.slots[slot];
            if val == 0 {
                let id = uniques.len() as u32;
                hashes.push(hash);
                uniques.push(bytes);
                self.slots[slot] = tag | (u64::from(id) + 1);
                return id;
            }
            if (val & !0xffff_ffff) == tag {
                let id = (val as u32 - 1) as usize;
                if hashes[id] == hash && uniques[id] == bytes {
                    return id as u32;
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn get_or_insert_fixed<'a>(
        &mut self,
        hash: u64,
        bytes: &'a [u8],
        align: u64,
        hashes: &mut Vec<u64>,
        slices: &mut Vec<&'a [u8]>,
        offsets: &mut Vec<u32>,
        out_bytes: &mut Vec<u8>,
    ) -> u32 {
        if (slices.len() + 1) * 2 > self.slots.len() {
            self.grow(hashes);
        }
        let tag = hash & !0xffff_ffff;
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let val = self.slots[slot];
            if val == 0 {
                let id = slices.len() as u32;
                let aligned = align_up(out_bytes.len() as u64, align) as usize;
                if aligned > out_bytes.len() {
                    out_bytes.resize(aligned, 0);
                }
                let at = out_bytes.len() as u32;
                out_bytes.extend_from_slice(bytes);
                hashes.push(hash);
                slices.push(bytes);
                offsets.push(at);
                self.slots[slot] = tag | (u64::from(id) + 1);
                return at;
            }
            if (val & !0xffff_ffff) == tag {
                let id = (val as u32 - 1) as usize;
                if hashes[id] == hash && slices[id] == bytes {
                    return offsets[id];
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    fn grow(&mut self, hashes: &[u64]) {
        let new_len = self.slots.len() * 2;
        let mut next = vec![0u64; new_len];
        let mask = new_len - 1;
        for (id, &hash) in hashes.iter().enumerate() {
            let tag = hash & !0xffff_ffff;
            let mut slot = hash as usize & mask;
            while next[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            next[slot] = tag | (id as u64 + 1);
        }
        self.slots = next;
    }
}

#[inline]
fn shard_of(hash: u64) -> usize {
    let mixed = hash ^ (hash >> 31);
    (mixed >> (64 - 7)) as usize
}

#[inline]
fn tail_key(bytes: &[u8]) -> u64 {
    let n = bytes.len() - 1;
    let take = n.min(8);
    let mut key = 0u64;
    let mut i = 0usize;
    while i < take {
        key |= u64::from(bytes[n - 1 - i]) << (56 - i * 8);
        i += 1;
    }
    key
}

#[inline]
fn rev_cmp_tail(a: &TailItem<'_>, b: &TailItem<'_>) -> std::cmp::Ordering {
    match a.tail_key.cmp(&b.tail_key) {
        std::cmp::Ordering::Equal => {
            let an = a.bytes.len() - 1;
            let bn = b.bytes.len() - 1;
            if an <= 8 && bn <= 8 {
                an.cmp(&bn)
            } else {
                a.bytes[..an.saturating_sub(8)]
                    .iter()
                    .rev()
                    .cmp(b.bytes[..bn.saturating_sub(8)].iter().rev())
            }
        }
        other => other,
    }
}

#[inline]
fn find_nul(bytes: &[u8]) -> Option<usize> {
    let len = bytes.len();
    let mut i = 0usize;
    while i + 8 <= len {
        let word = u64::from_ne_bytes([
            bytes[i],
            bytes[i + 1],
            bytes[i + 2],
            bytes[i + 3],
            bytes[i + 4],
            bytes[i + 5],
            bytes[i + 6],
            bytes[i + 7],
        ]);
        let has_zero = word.wrapping_sub(0x0101_0101_0101_0101) & !word & 0x8080_8080_8080_8080;
        if has_zero != 0 {
            #[cfg(target_endian = "little")]
            let tz = (has_zero.trailing_zeros() >> 3) as usize;
            #[cfg(target_endian = "big")]
            let tz = (has_zero.leading_zeros() >> 3) as usize;
            return Some(i + tz);
        }
        i += 8;
    }
    while i < len {
        if bytes[i] == 0 {
            return Some(i);
        }
        i += 1;
    }
    None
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
        crate::par::map_unit(MERGE_SHARDS, |shard_idx| {
            let total: usize = tiled.iter().map(|w| w[shard_idx].len()).sum();
            let mut index = MergeIndex::with_capacity(total / 2);
            let mut hashes: Vec<u64> = Vec::with_capacity(total / 2);
            let mut uniques: Vec<&'a [u8]> = Vec::with_capacity(total / 2);
            let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(total);
            for worker in &tiled {
                for entry in &worker[shard_idx] {
                    let uid = index.get_or_insert_str(entry.hash, entry.bytes, &mut hashes, &mut uniques);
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
            let mut index = MergeIndex::with_capacity(list.len() / 2);
            let mut hashes: Vec<u64> = Vec::with_capacity(list.len() / 2);
            let mut uniques: Vec<&'a [u8]> = Vec::with_capacity(list.len() / 2);
            let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(list.len());
            for entry in list {
                let uid = index.get_or_insert_str(entry.hash, entry.bytes, &mut hashes, &mut uniques);
                refs.push((entry.section, entry.piece, uid));
            }
            StringShard { uniques, refs }
        })
    };

    let per_shard_tail: Vec<Vec<Vec<TailItem<'a>>>> = crate::par::map_unit(MERGE_SHARDS, |shard_idx| {
        let shard = &sharded[shard_idx];
        let mut local: Vec<Vec<TailItem<'a>>> = (0..TAIL_BUCKETS).map(|_| Vec::new()).collect();
        for (local_id, &bytes) in shard.uniques.iter().enumerate() {
            let last = if bytes.len() >= 2 { bytes[bytes.len() - 2] as usize } else { 0 };
            local[last].push(TailItem {
                tail_key: tail_key(bytes),
                shard: shard_idx as u8,
                local_id: local_id as u32,
                bytes,
            });
        }
        local
    });

    let built_buckets: Vec<TailBucket> = crate::par::map_unit(TAIL_BUCKETS, |bucket_idx| {
        let total: usize = per_shard_tail.iter().map(|s| s[bucket_idx].len()).sum();
        if total == 0 {
            return TailBucket {
                bytes: Vec::new(),
                placements: Vec::new(),
            };
        }
        let mut bucket_items: Vec<TailItem<'a>> = Vec::with_capacity(total);
        let mut raw_bytes = 0usize;
        for s in &per_shard_tail {
            for &item in &s[bucket_idx] {
                raw_bytes += item.bytes.len();
                bucket_items.push(item);
            }
        }
        bucket_items.sort_unstable_by(rev_cmp_tail);
        let mut bytes: Vec<u8> = Vec::with_capacity(raw_bytes);
        let mut placements: Vec<(u8, u32, u32)> = Vec::with_capacity(bucket_items.len());
        let mut prev_bytes: &[u8] = &[];
        let mut prev_offset = 0u32;
        for item in bucket_items.iter().rev() {
            let s = item.bytes;
            let offset = if !prev_bytes.is_empty() && prev_bytes.ends_with(s) {
                prev_offset + (prev_bytes.len() - s.len()) as u32
            } else {
                let at = bytes.len() as u32;
                bytes.extend_from_slice(s);
                prev_bytes = s;
                prev_offset = at;
                at
            };
            placements.push((item.shard, item.local_id, offset));
        }
        TailBucket { bytes, placements }
    });
    drop(per_shard_tail);

    let mut bucket_starts = [0usize; TAIL_BUCKETS];
    let mut total_pool_bytes = 0usize;
    for (idx, bucket) in built_buckets.iter().enumerate() {
        bucket_starts[idx] = total_pool_bytes;
        total_pool_bytes += bucket.bytes.len();
    }
    let mut pool_bytes = vec![0u8; total_pool_bytes];
    {
        let mut rest: &mut [u8] = &mut pool_bytes;
        let mut slabs: Vec<(usize, &mut [u8])> = Vec::with_capacity(TAIL_BUCKETS);
        for (idx, bucket) in built_buckets.iter().enumerate() {
            let (mine, tail) = std::mem::take(&mut rest).split_at_mut(bucket.bytes.len());
            rest = tail;
            if !mine.is_empty() {
                slabs.push((idx, mine));
            }
        }
        crate::par::for_each_mut(&mut slabs, |_, (idx, dst)| {
            dst.copy_from_slice(&built_buckets[*idx].bytes);
        });
    }

    let mut shard_bases = [0usize; MERGE_SHARDS + 1];
    for (shard_idx, shard) in sharded.iter().enumerate() {
        shard_bases[shard_idx + 1] = shard_bases[shard_idx] + shard.uniques.len();
    }
    let total_uniques = shard_bases[MERGE_SHARDS];
    let flat_offsets: Vec<AtomicU32> = (0..total_uniques).map(|_| AtomicU32::new(0)).collect();
    crate::par::for_each(TAIL_BUCKETS, |bucket_idx| {
        let base = bucket_starts[bucket_idx] as u32;
        for &(shard_idx, local_id, rel) in &built_buckets[bucket_idx].placements {
            let slot = shard_bases[shard_idx as usize] + local_id as usize;
            flat_offsets[slot].store(base + rel, Ordering::Relaxed);
        }
    });

    scatter_section_outputs(sections, &sharded, &shard_bases, &flat_offsets);

    MergePool {
        align: 1,
        bytes: pool_bytes,
    }
}

fn scatter_section_outputs(
    sections: &mut [MergedSection],
    sharded: &[StringShard<'_>],
    shard_bases: &[usize; MERGE_SHARDS + 1],
    flat_offsets: &[AtomicU32],
) {
    let sec_ptr = sections.as_mut_ptr() as usize;
    crate::par::for_each(MERGE_SHARDS, |shard_idx| {
        let shard = &sharded[shard_idx];
        let base = shard_bases[shard_idx];
        let secs = sec_ptr as *const MergedSection;
        for &(sid, pidx, uid) in &shard.refs {
            let offset = flat_offsets[base + uid as usize].load(Ordering::Relaxed);
            unsafe {
                let sec = &*secs.add(sid as usize);
                let out_ptr = sec.outputs.as_ptr() as *const AtomicU32;
                (*out_ptr.add(pidx as usize)).store(offset, Ordering::Relaxed);
            }
        }
    });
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
        crate::par::map(MERGE_SHARDS, |shard_idx| {
            let total: usize = tiled.iter().map(|w| w[shard_idx].len()).sum();
            let mut index = MergeIndex::with_capacity(total / 2);
            let mut hashes: Vec<u64> = Vec::with_capacity(total / 2);
            let mut slices: Vec<&'a [u8]> = Vec::with_capacity(total / 2);
            let mut offsets: Vec<u32> = Vec::with_capacity(total / 2);
            let mut bytes: Vec<u8> = Vec::new();
            let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(total);
            for worker in &tiled {
                for entry in &worker[shard_idx] {
                    let out_off =
                        index.get_or_insert_fixed(entry.hash, entry.bytes, align, &mut hashes, &mut slices, &mut offsets, &mut bytes);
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
            let mut index = MergeIndex::with_capacity(list.len() / 2);
            let mut hashes: Vec<u64> = Vec::with_capacity(list.len() / 2);
            let mut slices: Vec<&'a [u8]> = Vec::with_capacity(list.len() / 2);
            let mut offsets: Vec<u32> = Vec::with_capacity(list.len() / 2);
            let mut bytes: Vec<u8> = Vec::new();
            let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(list.len());
            for entry in list {
                let out_off = index.get_or_insert_fixed(entry.hash, entry.bytes, align, &mut hashes, &mut slices, &mut offsets, &mut bytes);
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
    let mut pool_bytes = vec![0u8; total_bytes];
    {
        let mut cursor = 0usize;
        let mut rest: &mut [u8] = &mut pool_bytes;
        let mut slabs: Vec<(usize, &mut [u8])> = Vec::with_capacity(MERGE_SHARDS);
        for (shard_idx, shard) in sharded.iter().enumerate() {
            if shard.bytes.is_empty() {
                continue;
            }
            let base = bases[shard_idx] as usize;
            let (_, tail) = std::mem::take(&mut rest).split_at_mut(base - cursor);
            let (mine, tail) = tail.split_at_mut(shard.bytes.len());
            rest = tail;
            cursor = base + shard.bytes.len();
            slabs.push((shard_idx, mine));
        }
        crate::par::for_each_mut(&mut slabs, |_, (shard_idx, dst)| {
            dst.copy_from_slice(&sharded[*shard_idx].bytes);
        });
    }
    let sec_ptr = sections.as_mut_ptr() as usize;
    crate::par::for_each(MERGE_SHARDS, |shard_idx| {
        let shard = &sharded[shard_idx];
        if shard.refs.is_empty() {
            return;
        }
        let base = bases[shard_idx];
        let secs = sec_ptr as *const MergedSection;
        for &(sid, pidx, off) in &shard.refs {
            unsafe {
                let sec = &*secs.add(sid as usize);
                let out_ptr = sec.outputs.as_ptr() as *const AtomicU32;
                (*out_ptr.add(pidx as usize)).store(base + off, Ordering::Relaxed);
            }
        }
    });
    MergePool { align, bytes: pool_bytes }
}

pub struct MergedSection {
    pub object: u32,
    pub section: u32,
    pub starts: Vec<u32>,
    pub outputs: Vec<u32>,
}

#[derive(Default)]
pub struct MergeTable {
    pub align: u64,
    pub bytes: Vec<u8>,
    pub sections: Vec<MergedSection>,
    pub sec_base: Vec<usize>,
    pub map: Vec<u32>,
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
        let mut sec_base = Vec::with_capacity(obj_count + 1);
        let mut total_sections = 0usize;
        for object in &linker.objects {
            sec_base.push(total_sections);
            total_sections += object.sections.len();
        }
        sec_base.push(total_sections);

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
        if !any_candidate {
            return MergeTable {
                align: 1,
                bytes: Vec::new(),
                sections: Vec::new(),
                sec_base,
                map: Vec::new(),
                object_has: vec![false; obj_count],
            };
        }

        struct ObjCheck {
            bad: Vec<u32>,
            sec_syms: Vec<(u32, u32)>,
        }
        let sym_checks: Vec<ObjCheck> = crate::par::map_unit(obj_count, |object_index| {
            if !has_eligible[object_index] {
                return ObjCheck {
                    bad: Vec::new(),
                    sec_syms: Vec::new(),
                };
            }
            let object = &linker.objects[object_index];
            let mut bad: Vec<u32> = Vec::new();
            let mut sec_syms: Vec<(u32, u32)> = Vec::new();
            for sym_index in 1..object.symbol_count() {
                let sym = object.symbol(sym_index);
                if !sym.regular() {
                    continue;
                }
                let sec = sym.shndx as usize;
                if !eligible[object_index][sec] {
                    continue;
                }
                let size = object.sections[sec].size;
                if sym.kind() == elf::STT_SECTION {
                    if sym.value != 0 || sym_index >= object.first_global {
                        bad.push(sym.shndx);
                    } else {
                        sec_syms.push((sym_index, sym.shndx));
                    }
                } else if sym.value >= size {
                    bad.push(sym.shndx);
                }
            }
            ObjCheck { bad, sec_syms }
        });
        let mut obj_sec_syms: Vec<Vec<(u32, u32)>> = Vec::with_capacity(obj_count);
        for (object_index, check) in sym_checks.into_iter().enumerate() {
            for sec in check.bad {
                eligible[object_index][sec as usize] = false;
            }
            obj_sec_syms.push(check.sec_syms);
        }

        let disqualifications = crate::par::map_unit(obj_count, |object_index| {
            let sec_syms = &obj_sec_syms[object_index];
            if sec_syms.is_empty() {
                return Vec::new();
            }
            let mut min_sym = u32::MAX;
            let mut max_sym = 0u32;
            for &(sym_idx, shndx) in sec_syms {
                if eligible[object_index][shndx as usize] {
                    min_sym = min_sym.min(sym_idx);
                    max_sym = max_sym.max(sym_idx);
                }
            }
            if min_sym > max_sym {
                return Vec::new();
            }
            let span = (max_sym - min_sym + 1) as usize;
            let mut sym_to_sec = vec![u32::MAX; span];
            for &(sym_idx, shndx) in sec_syms {
                if eligible[object_index][shndx as usize] {
                    sym_to_sec[(sym_idx - min_sym) as usize] = shndx;
                }
            }
            let object = &linker.objects[object_index];
            let is_x86_64 = object.machine == elf::EM_X86_64;
            let mut bad: Vec<u32> = Vec::new();
            for section_index in 0..object.sections.len() {
                if object.state[section_index] != STATE_LIVE {
                    continue;
                }
                let table = object.relocations(section_index as u32);
                for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
                    let rela = elf::rela_at(chunk, 0);
                    if rela.symbol < min_sym || rela.symbol > max_sym || rela.kind == R_X86_64_NONE {
                        continue;
                    }
                    let shndx = sym_to_sec[(rela.symbol - min_sym) as usize];
                    if shndx == u32::MAX {
                        continue;
                    }
                    let target_size = object.sections[shndx as usize].size;
                    let ok_kind = if is_x86_64 {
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
                        bad.push(shndx);
                    }
                }
            }
            bad
        });
        for (object_index, bad) in disqualifications.into_iter().enumerate() {
            for section_index in bad {
                eligible[object_index][section_index as usize] = false;
            }
        }
        let mut candidates: Vec<(u32, u32, bool, u64)> = Vec::new();
        for (object_index, flags) in eligible.iter().enumerate() {
            if !has_eligible[object_index] {
                continue;
            }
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
                sec_base,
                map: Vec::new(),
                object_has: vec![false; obj_count],
            };
        }
        let prepared: Vec<Prepared> = crate::par::map_unit(candidates.len(), |idx| {
            let (object_index, section_index, is_strings, align) = candidates[idx];
            let object = &linker.objects[object_index as usize];
            let header = object.sections[section_index as usize];
            let data = object.data(section_index);
            let mut pieces = if is_strings {
                Vec::with_capacity((data.len() / 24).max(1))
            } else {
                Vec::with_capacity(data.len() / (header.entsize as usize).max(1))
            };
            if is_strings {
                let mut start = 0usize;
                while start < data.len() {
                    let rel = find_nul(&data[start..]).unwrap_or(data.len() - start - 1);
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
        let mut map = vec![u32::MAX; total_sections];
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
            map[sec_base[item.object as usize] + item.section as usize] = sid as u32;
            pool_members[pid].push(sid as u32);
            section_pool.push(pid as u32);
            sections.push(MergedSection {
                object: item.object,
                section: item.section,
                starts,
                outputs,
            });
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
        let mut bytes = Vec::with_capacity(total_hint + pools.len() * 64);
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
            sec_base,
            map,
            object_has,
        }
    }

    #[inline]
    pub fn object_has(&self, object: u32) -> bool {
        self.object_has.get(object as usize).copied().unwrap_or(false)
    }

    #[inline]
    pub fn is_merged(&self, object: u32, section: u32) -> bool {
        if self.map.is_empty() {
            return false;
        }
        let base = self.sec_base[object as usize];
        self.map[base + section as usize] != u32::MAX
    }

    #[inline]
    pub fn resolve(&self, object: u32, section: u32, offset: u64, base_addr: u64) -> Option<u64> {
        if self.map.is_empty() {
            return None;
        }
        let id = self.map[self.sec_base[object as usize] + section as usize];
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
