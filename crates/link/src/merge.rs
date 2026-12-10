use crate::elf::{self, align_up, find_nul};
use crate::input::{STATE_EH_FRAME, STATE_LIVE};
use crate::resolve::Linker;
use crate::{FastHasher, FastMap};
use nanorust_index::DenseBitSet;
use std::hash::Hasher;
use std::sync::atomic::{AtomicU32, Ordering};

const R_X86_64_NONE: u32 = 0;
const R_X86_64_64: u32 = 1;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_PLT32: u32 = 4;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11;
const R_X86_64_PC64: u32 = 24;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;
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
const MERGE_SHARDS: usize = 64;
const TAIL_BUCKETS: usize = 256;
const PAR_PIECE_THRESHOLD: usize = 4096;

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
                let off = out_bytes.len() as u32;
                out_bytes.extend_from_slice(bytes);
                hashes.push(hash);
                slices.push(bytes);
                offsets.push(off);
                self.slots[slot] = tag | (u64::from(id) + 1);
                return off;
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
        let cap = (self.slots.len() * 2).max(16);
        let mask = cap - 1;
        let mut slots = vec![0u64; cap];
        for (id, &hash) in hashes.iter().enumerate() {
            let tag = hash & !0xffff_ffff;
            let mut slot = hash as usize & mask;
            while slots[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            slots[slot] = tag | (id as u64 + 1);
        }
        self.slots = slots;
    }
}

#[inline]
fn shard_of(hash: u64) -> usize {
    ((hash >> 58) as usize) & (MERGE_SHARDS - 1)
}

#[inline]
fn tail_bucket_of(bytes: &[u8]) -> usize {
    let n = bytes.len();
    if n >= 2 { bytes[n - 2] as usize } else { 0 }
}

#[inline]
fn tail_key_of(bytes: &[u8]) -> u64 {
    let len = bytes.len();
    let mut k = 0u64;
    let take = len.min(8);
    let mut i = 0usize;
    while i < take {
        k = (k << 8) | u64::from(bytes[len - 1 - i]);
        i += 1;
    }
    k << (8 * (8 - take))
}

#[inline]
fn cmp_rev_tail(a: &TailItem<'_>, b: &TailItem<'_>) -> std::cmp::Ordering {
    if a.tail_key != b.tail_key {
        return a.tail_key.cmp(&b.tail_key);
    }
    let ab = a.bytes;
    let bb = b.bytes;
    let al = ab.len();
    let bl = bb.len();
    let common = al.min(bl);
    let mut i = 8usize;
    while i + 8 <= common {
        let wa = u64::from_be_bytes(ab[al - i - 8..al - i].try_into().unwrap());
        let wb = u64::from_be_bytes(bb[bl - i - 8..bl - i].try_into().unwrap());
        if wa != wb {
            return wa.swap_bytes().cmp(&wb.swap_bytes());
        }
        i += 8;
    }
    while i < common {
        let ca = ab[al - 1 - i];
        let cb = bb[bl - 1 - i];
        if ca != cb {
            return ca.cmp(&cb);
        }
        i += 1;
    }
    bl.cmp(&al)
}

fn process_tail_bucket(items: &mut [TailItem<'_>]) -> TailBucket {
    if items.is_empty() {
        return TailBucket {
            bytes: Vec::new(),
            placements: Vec::new(),
        };
    }
    items.sort_unstable_by(cmp_rev_tail);
    let mut cap = 0usize;
    for item in items.iter() {
        cap += item.bytes.len();
    }
    let mut bytes = Vec::with_capacity(cap.min(64 << 20));
    let mut placements = Vec::with_capacity(items.len());
    let mut prev_bytes: &[u8] = &[];
    let mut prev_off = 0u32;
    for item in items.iter() {
        let s = item.bytes;
        let off = if prev_bytes.len() >= s.len() && &prev_bytes[prev_bytes.len() - s.len()..] == s {
            prev_off + (prev_bytes.len() - s.len()) as u32
        } else {
            let at = bytes.len() as u32;
            bytes.extend_from_slice(s);
            prev_bytes = s;
            prev_off = at;
            at
        };
        placements.push((item.shard, item.local_id, off));
    }
    TailBucket { bytes, placements }
}

fn build_tail_string_pool_serial<'a>(
    linker: &Linker<'a>,
    items: &[Prepared],
    section_ids: &[u32],
    total_pieces: usize,
    sections: &mut [MergedSection],
) -> MergePool {
    let mut index = MergeIndex::with_capacity(total_pieces / 2);
    let mut hashes = Vec::with_capacity(total_pieces / 2);
    let mut uniques: Vec<&'a [u8]> = Vec::with_capacity(total_pieces / 2);
    let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(total_pieces);
    for &sid in section_ids {
        let item = &items[sid as usize];
        let data = linker.objects[item.object as usize].data(item.section);
        for (piece_idx, piece) in item.pieces.iter().enumerate() {
            let slice = &data[piece.start as usize..piece.end as usize];
            let uid = index.get_or_insert_str(piece.hash, slice, &mut hashes, &mut uniques);
            refs.push((sid, piece_idx as u32, uid));
        }
    }
    let mut counts = [0u32; TAIL_BUCKETS];
    for &s in &uniques {
        counts[tail_bucket_of(s)] += 1;
    }
    let mut starts = [0usize; TAIL_BUCKETS + 1];
    for b in 0..TAIL_BUCKETS {
        starts[b + 1] = starts[b] + counts[b] as usize;
    }
    let dummy = TailItem {
        tail_key: 0,
        shard: 0,
        local_id: 0,
        bytes: &[],
    };
    let mut flat = vec![dummy; uniques.len()];
    let mut cursor = [0usize; TAIL_BUCKETS];
    cursor.copy_from_slice(&starts[..TAIL_BUCKETS]);
    for (uid, &s) in uniques.iter().enumerate() {
        let b = tail_bucket_of(s);
        let pos = cursor[b];
        cursor[b] = pos + 1;
        flat[pos] = TailItem {
            tail_key: tail_key_of(s),
            shard: 0,
            local_id: uid as u32,
            bytes: s,
        };
    }
    let mut uid_offsets = vec![0u32; uniques.len()];
    let mut pool_bytes = Vec::with_capacity(uniques.iter().map(|s| s.len()).sum());
    for b in 0..TAIL_BUCKETS {
        let s0 = starts[b];
        let s1 = starts[b + 1];
        if s0 == s1 {
            continue;
        }
        let slice = &mut flat[s0..s1];
        slice.sort_unstable_by(cmp_rev_tail);
        let mut prev_bytes: &[u8] = &[];
        let mut prev_off = 0u32;
        for item in slice.iter() {
            let s = item.bytes;
            let off = if prev_bytes.len() >= s.len() && &prev_bytes[prev_bytes.len() - s.len()..] == s {
                prev_off + (prev_bytes.len() - s.len()) as u32
            } else {
                let at = pool_bytes.len() as u32;
                pool_bytes.extend_from_slice(s);
                prev_bytes = s;
                prev_off = at;
                at
            };
            uid_offsets[item.local_id as usize] = off;
        }
    }
    for (sid, pidx, uid) in refs {
        sections[sid as usize].outputs[pidx as usize] = uid_offsets[uid as usize];
    }
    MergePool {
        align: 1,
        bytes: pool_bytes,
    }
}

fn build_tail_string_pool<'a>(
    linker: &Linker<'a>,
    items: &[Prepared],
    section_ids: &[u32],
    total_pieces: usize,
    sections: &mut [MergedSection],
) -> MergePool {
    if total_pieces < PAR_PIECE_THRESHOLD || crate::par::threads() <= 1 {
        return build_tail_string_pool_serial(linker, items, section_ids, total_pieces, sections);
    }
    let workers = crate::par::threads().max(1);
    let target_chunks = (workers * 2).min(section_ids.len()).max(1);
    let step = section_ids.len().div_ceil(target_chunks).max(1);
    let chunks = section_ids.len().div_ceil(step);
    let chunk_data: Vec<([u32; MERGE_SHARDS], Vec<PoolPiece<'a>>)> = crate::par::map_unit(chunks, |chunk| {
        let start = (chunk * step).min(section_ids.len());
        let end = (start + step).min(section_ids.len());
        let mut counts = [0u32; MERGE_SHARDS];
        let mut total = 0usize;
        for &sid in &section_ids[start..end] {
            let item = &items[sid as usize];
            total += item.pieces.len();
            for piece in &item.pieces {
                counts[shard_of(piece.hash)] += 1;
            }
        }
        let mut offsets = [0usize; MERGE_SHARDS];
        let mut acc = 0usize;
        for s in 0..MERGE_SHARDS {
            offsets[s] = acc;
            acc += counts[s] as usize;
        }
        let dummy = PoolPiece {
            section: 0,
            piece: 0,
            hash: 0,
            bytes: &[],
        };
        let mut flat = vec![dummy; total];
        for &sid in &section_ids[start..end] {
            let item = &items[sid as usize];
            let data = linker.objects[item.object as usize].data(item.section);
            for (piece_idx, piece) in item.pieces.iter().enumerate() {
                let s = shard_of(piece.hash);
                let pos = offsets[s];
                offsets[s] = pos + 1;
                flat[pos] = PoolPiece {
                    section: sid,
                    piece: piece_idx as u32,
                    hash: piece.hash,
                    bytes: &data[piece.start as usize..piece.end as usize],
                };
            }
        }
        (counts, flat)
    });
    let mut chunk_starts: Vec<[usize; MERGE_SHARDS]> = Vec::with_capacity(chunks);
    for (counts, _) in &chunk_data {
        let mut st = [0usize; MERGE_SHARDS];
        let mut acc = 0usize;
        for s in 0..MERGE_SHARDS {
            st[s] = acc;
            acc += counts[s] as usize;
        }
        chunk_starts.push(st);
    }
    let sharded: Vec<StringShard<'a>> = crate::par::map_unit(MERGE_SHARDS, |shard_idx| {
        let total: usize = chunk_data.iter().map(|(c, _)| c[shard_idx] as usize).sum();
        let mut index = MergeIndex::with_capacity(total / 2);
        let mut hashes: Vec<u64> = Vec::with_capacity(total / 2);
        let mut uniques: Vec<&'a [u8]> = Vec::with_capacity(total / 2);
        let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(total);
        for (c_idx, (counts, flat)) in chunk_data.iter().enumerate() {
            let len = counts[shard_idx] as usize;
            if len == 0 {
                continue;
            }
            let st = chunk_starts[c_idx][shard_idx];
            for entry in &flat[st..st + len] {
                let uid = index.get_or_insert_str(entry.hash, entry.bytes, &mut hashes, &mut uniques);
                refs.push((entry.section, entry.piece, uid));
            }
        }
        StringShard { uniques, refs }
    });
    let shard_hist: Vec<[u32; TAIL_BUCKETS]> = crate::par::map_unit(MERGE_SHARDS, |shard_idx| {
        let mut counts = [0u32; TAIL_BUCKETS];
        for &s in &sharded[shard_idx].uniques {
            counts[tail_bucket_of(s)] += 1;
        }
        counts
    });
    let mut bucket_starts = [0usize; TAIL_BUCKETS + 1];
    let mut shard_bucket_off: Vec<[usize; TAIL_BUCKETS]> = vec![[0usize; TAIL_BUCKETS]; MERGE_SHARDS];
    let mut cursor = 0usize;
    for b in 0..TAIL_BUCKETS {
        bucket_starts[b] = cursor;
        for s in 0..MERGE_SHARDS {
            shard_bucket_off[s][b] = cursor;
            cursor += shard_hist[s][b] as usize;
        }
    }
    bucket_starts[TAIL_BUCKETS] = cursor;
    let dummy = TailItem {
        tail_key: 0,
        shard: 0,
        local_id: 0,
        bytes: &[],
    };
    let mut flat_tails = vec![dummy; cursor];
    let flat_ptr = flat_tails.as_mut_ptr() as usize;
    crate::par::for_each(MERGE_SHARDS, |shard_idx| {
        let mut local_off = shard_bucket_off[shard_idx];
        let base_ptr = flat_ptr as *mut TailItem<'a>;
        for (uid, &s) in sharded[shard_idx].uniques.iter().enumerate() {
            let b = tail_bucket_of(s);
            let pos = local_off[b];
            local_off[b] = pos + 1;
            unsafe {
                base_ptr.add(pos).write(TailItem {
                    tail_key: tail_key_of(s),
                    shard: shard_idx as u8,
                    local_id: uid as u32,
                    bytes: s,
                });
            }
        }
    });
    let non_empty: Vec<usize> = (0..TAIL_BUCKETS).filter(|&b| bucket_starts[b] < bucket_starts[b + 1]).collect();
    let flat_ptr_mut = flat_tails.as_mut_ptr() as usize;
    let active_buckets: Vec<TailBucket> = crate::par::map_unit(non_empty.len(), |idx| {
        let b = non_empty[idx];
        let s0 = bucket_starts[b];
        let s1 = bucket_starts[b + 1];
        let slice = unsafe { std::slice::from_raw_parts_mut((flat_ptr_mut as *mut TailItem<'a>).add(s0), s1 - s0) };
        process_tail_bucket(slice)
    });
    let mut total_bytes = 0usize;
    let mut bases = Vec::with_capacity(active_buckets.len());
    for bucket in &active_buckets {
        bases.push(total_bytes as u32);
        total_bytes += bucket.bytes.len();
    }
    let mut raw_pool: Vec<std::mem::MaybeUninit<u8>> = Vec::with_capacity(total_bytes);
    unsafe {
        raw_pool.set_len(total_bytes);
    }
    if total_bytes > 0 {
        let mut rest = raw_pool.as_mut_slice();
        let mut slabs: Vec<(usize, &mut [std::mem::MaybeUninit<u8>])> = Vec::with_capacity(active_buckets.len());
        for (idx, bucket) in active_buckets.iter().enumerate() {
            let (mine, tail) = rest.split_at_mut(bucket.bytes.len());
            rest = tail;
            slabs.push((idx, mine));
        }
        crate::par::for_each_mut(&mut slabs, |_, (idx, dst)| {
            let src = &active_buckets[*idx].bytes;
            unsafe {
                std::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr() as *mut u8, src.len());
            }
        });
    }
    let pool_ptr = raw_pool.as_mut_ptr() as *mut u8;
    let pool_cap = raw_pool.capacity();
    std::mem::forget(raw_pool);
    let pool_bytes: Vec<u8> = unsafe { Vec::from_raw_parts(pool_ptr, total_bytes, pool_cap) };
    let shard_offsets: Vec<Vec<u32>> = sharded.iter().map(|s| vec![0u32; s.uniques.len()]).collect();
    let shard_ptrs: Vec<usize> = shard_offsets.iter().map(|v| v.as_ptr() as usize).collect();
    crate::par::for_each(active_buckets.len(), |idx| {
        let base = bases[idx];
        for &(shard_idx, uid, off) in &active_buckets[idx].placements {
            unsafe {
                let ptr = shard_ptrs[shard_idx as usize] as *const AtomicU32;
                (*ptr.add(uid as usize)).store(base + off, Ordering::Relaxed);
            }
        }
    });
    let sec_ptr = sections.as_mut_ptr() as usize;
    crate::par::for_each(MERGE_SHARDS, |shard_idx| {
        let shard = &sharded[shard_idx];
        if shard.refs.is_empty() {
            return;
        }
        let offsets = &shard_offsets[shard_idx];
        let secs = sec_ptr as *const MergedSection;
        for &(sid, pidx, uid) in &shard.refs {
            let off = offsets[uid as usize];
            unsafe {
                let sec = &*secs.add(sid as usize);
                let out_ptr = sec.outputs.as_ptr() as *const AtomicU32;
                (*out_ptr.add(pidx as usize)).store(off, Ordering::Relaxed);
            }
        }
    });
    MergePool {
        align: 1,
        bytes: pool_bytes,
    }
}

fn build_fixed_pool_serial<'a>(
    linker: &Linker<'a>,
    items: &[Prepared],
    section_ids: &[u32],
    total_pieces: usize,
    align: u64,
    sections: &mut [MergedSection],
) -> MergePool {
    let mut index = MergeIndex::with_capacity(total_pieces / 2);
    let mut hashes = Vec::with_capacity(total_pieces / 2);
    let mut slices: Vec<&'a [u8]> = Vec::with_capacity(total_pieces / 2);
    let mut offsets: Vec<u32> = Vec::with_capacity(total_pieces / 2);
    let mut pool_bytes = Vec::with_capacity((total_pieces * align as usize).min(4 << 20));
    for &sid in section_ids {
        let item = &items[sid as usize];
        let data = linker.objects[item.object as usize].data(item.section);
        let outputs = &mut sections[sid as usize].outputs;
        for (piece_idx, piece) in item.pieces.iter().enumerate() {
            let slice = &data[piece.start as usize..piece.end as usize];
            let off = index.get_or_insert_fixed(piece.hash, slice, align, &mut hashes, &mut slices, &mut offsets, &mut pool_bytes);
            outputs[piece_idx] = off;
        }
    }
    MergePool { align, bytes: pool_bytes }
}

fn build_fixed_pool<'a>(
    linker: &Linker<'a>,
    items: &[Prepared],
    section_ids: &[u32],
    total_pieces: usize,
    align: u64,
    sections: &mut [MergedSection],
) -> MergePool {
    if total_pieces < PAR_PIECE_THRESHOLD || crate::par::threads() <= 1 {
        return build_fixed_pool_serial(linker, items, section_ids, total_pieces, align, sections);
    }
    let workers = crate::par::threads().max(1);
    let target_chunks = (workers * 2).min(section_ids.len()).max(1);
    let step = section_ids.len().div_ceil(target_chunks).max(1);
    let chunks = section_ids.len().div_ceil(step);
    let chunk_data: Vec<([u32; MERGE_SHARDS], Vec<PoolPiece<'a>>)> = crate::par::map_unit(chunks, |chunk| {
        let start = (chunk * step).min(section_ids.len());
        let end = (start + step).min(section_ids.len());
        let mut counts = [0u32; MERGE_SHARDS];
        let mut total = 0usize;
        for &sid in &section_ids[start..end] {
            let item = &items[sid as usize];
            total += item.pieces.len();
            for piece in &item.pieces {
                counts[shard_of(piece.hash)] += 1;
            }
        }
        let mut offsets = [0usize; MERGE_SHARDS];
        let mut acc = 0usize;
        for s in 0..MERGE_SHARDS {
            offsets[s] = acc;
            acc += counts[s] as usize;
        }
        let dummy = PoolPiece {
            section: 0,
            piece: 0,
            hash: 0,
            bytes: &[],
        };
        let mut flat = vec![dummy; total];
        for &sid in &section_ids[start..end] {
            let item = &items[sid as usize];
            let data = linker.objects[item.object as usize].data(item.section);
            for (piece_idx, piece) in item.pieces.iter().enumerate() {
                let s = shard_of(piece.hash);
                let pos = offsets[s];
                offsets[s] = pos + 1;
                flat[pos] = PoolPiece {
                    section: sid,
                    piece: piece_idx as u32,
                    hash: piece.hash,
                    bytes: &data[piece.start as usize..piece.end as usize],
                };
            }
        }
        (counts, flat)
    });
    let mut chunk_starts: Vec<[usize; MERGE_SHARDS]> = Vec::with_capacity(chunks);
    for (counts, _) in &chunk_data {
        let mut st = [0usize; MERGE_SHARDS];
        let mut acc = 0usize;
        for s in 0..MERGE_SHARDS {
            st[s] = acc;
            acc += counts[s] as usize;
        }
        chunk_starts.push(st);
    }
    let sharded: Vec<FixedShard> = crate::par::map_unit(MERGE_SHARDS, |shard_idx| {
        let total: usize = chunk_data.iter().map(|(c, _)| c[shard_idx] as usize).sum();
        let mut index = MergeIndex::with_capacity(total / 2);
        let mut hashes: Vec<u64> = Vec::with_capacity(total / 2);
        let mut slices: Vec<&'a [u8]> = Vec::with_capacity(total / 2);
        let mut offsets: Vec<u32> = Vec::with_capacity(total / 2);
        let mut bytes: Vec<u8> = Vec::new();
        let mut refs: Vec<(u32, u32, u32)> = Vec::with_capacity(total);
        for (c_idx, (counts, flat)) in chunk_data.iter().enumerate() {
            let len = counts[shard_idx] as usize;
            if len == 0 {
                continue;
            }
            let st = chunk_starts[c_idx][shard_idx];
            for entry in &flat[st..st + len] {
                let off = index.get_or_insert_fixed(entry.hash, entry.bytes, align, &mut hashes, &mut slices, &mut offsets, &mut bytes);
                refs.push((entry.section, entry.piece, off));
            }
        }
        FixedShard { bytes, refs }
    });
    let mut total_bytes = 0usize;
    let mut bases = [0u32; MERGE_SHARDS];
    for (shard_idx, shard) in sharded.iter().enumerate() {
        if shard.bytes.is_empty() {
            continue;
        }
        let aligned = align_up(total_bytes as u64, align) as usize;
        bases[shard_idx] = aligned as u32;
        total_bytes = aligned + shard.bytes.len();
    }
    let mut pool_bytes = vec![0u8; total_bytes];
    if total_bytes > 0 {
        let mut cursor = 0usize;
        let mut rest = pool_bytes.as_mut_slice();
        let mut slabs: Vec<(usize, &mut [u8])> = Vec::with_capacity(MERGE_SHARDS);
        for (shard_idx, shard) in sharded.iter().enumerate() {
            if shard.bytes.is_empty() {
                continue;
            }
            let pad = bases[shard_idx] as usize - cursor;
            let (_, after_pad) = rest.split_at_mut(pad);
            let (mine, tail) = after_pad.split_at_mut(shard.bytes.len());
            rest = tail;
            cursor = bases[shard_idx] as usize + shard.bytes.len();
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
    pub ends: Vec<u32>,
    pub outputs: Vec<u32>,
}

#[derive(Default)]
pub struct MergeTable {
    pub align: u64,
    pub bytes: Vec<u8>,
    pub sections: Vec<MergedSection>,
    pub sec_base: Vec<usize>,
    pub map: Vec<u32>,
    pub object_has: DenseBitSet<usize>,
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

#[inline]
fn hash_slice(bytes: &[u8]) -> u64 {
    let mut hasher = FastHasher::default();
    hasher.write_usize(bytes.len());
    hasher.write(bytes);
    hasher.finish()
}

#[inline]
fn is_candidate(object: &crate::input::Object, section_index: usize) -> Option<(bool, u64)> {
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

fn prepare_object(object: &crate::input::Object, object_index: usize, aarch64: bool, gc_sections: bool) -> Vec<Prepared> {
    let sec_len = object.sections.len();
    let mut cand_list: Vec<(u32, bool, u64)> = Vec::new();
    for section_index in 0..sec_len {
        if let Some((is_strings, align)) = is_candidate(object, section_index) {
            cand_list.push((section_index as u32, is_strings, align));
        }
    }
    if cand_list.is_empty() {
        return Vec::new();
    }
    let cand_count = cand_list.len();
    let mut sec_slot = vec![u32::MAX; sec_len];
    let mut keep_all = if gc_sections {
        DenseBitSet::new_empty(cand_count)
    } else {
        DenseBitSet::new_filled(cand_count)
    };
    for (slot, &(sec, _, _)) in cand_list.iter().enumerate() {
        sec_slot[sec as usize] = slot as u32;
        if gc_sections && !object.section_name(sec).starts_with(b".") {
            keep_all.insert(slot);
        }
    }
    let mut eligible = DenseBitSet::new_filled(cand_count);
    let first_global = object.first_global;
    let mut sym_target = vec![u32::MAX; first_global as usize];
    let mut has_local_target = false;
    let count = object.symbol_count();
    let symtab = object.symtab;
    let shndx_table = object.shndx;
    let has_shndx = !shndx_table.is_empty();
    for sym_index in 0..count {
        let at = sym_index as usize * elf::SYM_BYTES;
        let raw = elf::u16_at(symtab, at + 6) as u32;
        let shndx = if raw == elf::SHN_XINDEX && has_shndx {
            elf::u32_at(shndx_table, sym_index as usize * 4)
        } else if raw >= elf::RAW_LORESERVE {
            continue;
        } else {
            raw
        };
        if shndx == elf::SHN_UNDEF || (shndx as usize) >= sec_len {
            continue;
        }
        let slot = sec_slot[shndx as usize];
        if slot == u32::MAX || !eligible.contains(slot as usize) {
            continue;
        }
        let kind = symtab[at + 4] & 0xf;
        let value = elf::u64_at(symtab, at + 8);
        if kind == elf::STT_SECTION {
            if sym_index < first_global && value == 0 {
                sym_target[sym_index as usize] = (slot << 1) | 1;
                has_local_target = true;
            } else {
                eligible.remove(slot as usize);
            }
            continue;
        }
        if value >= object.sections[shndx as usize].size {
            eligible.remove(slot as usize);
            continue;
        }
        if sym_index < first_global {
            sym_target[sym_index as usize] = slot << 1;
            has_local_target = true;
        } else {
            keep_all.insert(slot as usize);
        }
    }
    let mut live_refs: Vec<Vec<u32>> = vec![Vec::new(); cand_count];
    if has_local_target {
        for (section_index, &state) in object.state.iter().enumerate() {
            if state != STATE_LIVE && state != STATE_EH_FRAME {
                continue;
            }
            let table = object.relocations(section_index as u32);
            if table.is_empty() {
                continue;
            }
            let rel_count = table.len() / elf::RELA_BYTES;
            for r in 0..rel_count {
                let at = r * elf::RELA_BYTES;
                let info = elf::u64_at(table, at + 8);
                let sym = (info >> 32) as u32;
                if sym >= first_global {
                    continue;
                }
                let tag = sym_target[sym as usize];
                if tag == u32::MAX {
                    continue;
                }
                let slot = (tag >> 1) as usize;
                if !eligible.contains(slot) {
                    continue;
                }
                let kind = info as u32;
                if kind == R_X86_64_NONE {
                    continue;
                }
                let target_sec = cand_list[slot].0;
                let sec_size = object.sections[target_sec as usize].size;
                let addend = elf::u64_at(table, at + 16) as i64;
                if tag & 1 != 0 {
                    let ok_kind = if aarch64 {
                        matches!(
                            kind,
                            R_AARCH64_ABS64
                                | R_AARCH64_ADR_PREL_PG_HI21
                                | R_AARCH64_ADD_ABS_LO12_NC
                                | R_AARCH64_LDST8_ABS_LO12_NC
                                | R_AARCH64_LDST16_ABS_LO12_NC
                                | R_AARCH64_LDST32_ABS_LO12_NC
                                | R_AARCH64_LDST64_ABS_LO12_NC
                                | R_AARCH64_LDST128_ABS_LO12_NC
                        )
                    } else {
                        matches!(kind, R_X86_64_64 | R_X86_64_32 | R_X86_64_32S)
                    };
                    if !ok_kind || addend < 0 || addend as u64 >= sec_size {
                        eligible.remove(slot);
                    } else if !keep_all.contains(slot) {
                        live_refs[slot].push(addend as u32);
                    }
                } else if !keep_all.contains(slot) {
                    let value = elf::u64_at(symtab, sym as usize * elf::SYM_BYTES + 8);
                    live_refs[slot].push(value as u32);
                    if addend != 0 {
                        let is_x86_pc = !aarch64
                            && matches!(
                                kind,
                                R_X86_64_PC32
                                    | R_X86_64_PLT32
                                    | R_X86_64_PC64
                                    | R_X86_64_GOTPCREL
                                    | R_X86_64_GOTPCRELX
                                    | R_X86_64_REX_GOTPCRELX
                            );
                        if is_x86_pc {
                            if addend != -4 {
                                let off = (value as i64).wrapping_add(addend).wrapping_add(4);
                                if off >= 0 && (off as u64) < sec_size {
                                    live_refs[slot].push(off as u32);
                                } else {
                                    keep_all.insert(slot);
                                }
                            }
                        } else {
                            let off = (value as i64).wrapping_add(addend);
                            if off >= 0 && (off as u64) < sec_size {
                                live_refs[slot].push(off as u32);
                            } else {
                                keep_all.insert(slot);
                            }
                        }
                    }
                }
            }
        }
    }
    let mut out = Vec::with_capacity(cand_count);
    for slot in eligible.iter() {
        let (section, is_strings, align) = cand_list[slot];
        let header = object.sections[section as usize];
        let data = object.data(section);
        let mut pieces = Vec::new();
        if keep_all.contains(slot) {
            if is_strings {
                let mut at = 0usize;
                while at < data.len() {
                    let rel = find_nul(&data[at..]).unwrap_or(data.len() - at - 1);
                    let end = at + rel + 1;
                    pieces.push(Piece {
                        start: at as u32,
                        end: end as u32,
                        hash: hash_slice(&data[at..end]),
                    });
                    at = end;
                }
            } else {
                let stride = header.entsize as usize;
                let count = data.len() / stride;
                pieces.reserve(count);
                for idx in 0..count {
                    let start = idx * stride;
                    let end = start + stride;
                    pieces.push(Piece {
                        start: start as u32,
                        end: end as u32,
                        hash: hash_slice(&data[start..end]),
                    });
                }
            }
        } else {
            let refs = &mut live_refs[slot];
            refs.sort_unstable();
            refs.dedup();
            if !refs.is_empty() {
                if is_strings {
                    let mut r = 0usize;
                    let mut at = 0usize;
                    while at < data.len() && r < refs.len() {
                        let rel = find_nul(&data[at..]).unwrap_or(data.len() - at - 1);
                        let end = at + rel + 1;
                        if (refs[r] as usize) < end {
                            pieces.push(Piece {
                                start: at as u32,
                                end: end as u32,
                                hash: hash_slice(&data[at..end]),
                            });
                            while r < refs.len() && (refs[r] as usize) < end {
                                r += 1;
                            }
                        }
                        at = end;
                    }
                } else {
                    let stride = header.entsize as usize;
                    pieces.reserve(refs.len());
                    let mut last_start = usize::MAX;
                    for &off in refs.iter() {
                        let start = (off as usize / stride) * stride;
                        if start == last_start || start + stride > data.len() {
                            continue;
                        }
                        last_start = start;
                        let end = start + stride;
                        pieces.push(Piece {
                            start: start as u32,
                            end: end as u32,
                            hash: hash_slice(&data[start..end]),
                        });
                    }
                }
            }
        }
        out.push(Prepared {
            object: object_index as u32,
            section,
            is_strings,
            align,
            pieces,
        });
    }
    out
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

        let gc_sections = linker.options.gc_sections;
        let per_obj: Vec<Vec<Prepared>> = crate::par::map_unit(obj_count, |object_index| {
            let object = &linker.objects[object_index];
            prepare_object(object, object_index, object.machine != elf::EM_X86_64, gc_sections)
        });
        let total_prepared: usize = per_obj.iter().map(Vec::len).sum();
        if total_prepared == 0 {
            return MergeTable::default();
        }
        let mut prepared = Vec::with_capacity(total_prepared);
        let mut object_has = DenseBitSet::new_empty(obj_count);
        for (obj_idx, list) in per_obj.into_iter().enumerate() {
            if !list.is_empty() {
                object_has.insert(obj_idx);
                prepared.extend(list);
            }
        }

        let mut map = vec![0u32; total_sections];
        let mut pool_keys: Vec<(bool, u64)> = Vec::new();
        let mut pool_members: Vec<Vec<u32>> = Vec::new();
        let mut pool_pieces: Vec<usize> = Vec::new();
        let mut pool_index: FastMap<(bool, u64), usize> = FastMap::default();
        let mut sections = Vec::with_capacity(prepared.len());
        let mut section_pool = Vec::with_capacity(prepared.len());

        for (sid, item) in prepared.iter().enumerate() {
            let key = (item.is_strings, item.align);
            let pid = match pool_index.get(&key) {
                Some(&pid) => pid,
                None => {
                    let pid = pool_keys.len();
                    pool_keys.push(key);
                    pool_members.push(Vec::new());
                    pool_pieces.push(0);
                    pool_index.insert(key, pid);
                    pid
                }
            };
            let starts: Vec<u32> = item.pieces.iter().map(|piece| piece.start).collect();
            let ends: Vec<u32> = item.pieces.iter().map(|piece| piece.end).collect();
            let outputs = vec![0u32; item.pieces.len()];
            map[sec_base[item.object as usize] + item.section as usize] = sid as u32 + 1;
            pool_members[pid].push(sid as u32);
            pool_pieces[pid] += item.pieces.len();
            section_pool.push(pid as u32);
            sections.push(MergedSection {
                object: item.object,
                section: item.section,
                starts,
                ends,
                outputs,
            });
        }
        let mut pools: Vec<MergePool> = Vec::with_capacity(pool_keys.len());
        for (pid, &(is_strings, align)) in pool_keys.iter().enumerate() {
            let pool = if pool_pieces[pid] == 0 {
                MergePool { align, bytes: Vec::new() }
            } else if is_strings && align == 1 {
                build_tail_string_pool(linker, &prepared, &pool_members[pid], pool_pieces[pid], &mut sections)
            } else {
                build_fixed_pool(linker, &prepared, &pool_members[pid], pool_pieces[pid], align, &mut sections)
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
        (object as usize) < self.object_has.domain_size() && self.object_has.contains(object as usize)
    }

    #[inline]
    pub fn is_merged(&self, object: u32, section: u32) -> bool {
        if self.map.is_empty() {
            return false;
        }
        let base = self.sec_base[object as usize];
        self.map[base + section as usize] != 0
    }

    #[inline]
    pub fn resolve(&self, object: u32, section: u32, offset: u64, base_addr: u64) -> Option<u64> {
        if self.map.is_empty() {
            return None;
        }
        let raw = self.map[self.sec_base[object as usize] + section as usize];
        if raw == 0 {
            return None;
        }
        let merged = &self.sections[(raw - 1) as usize];
        let pos = merged.starts.partition_point(|&start| u64::from(start) <= offset);
        if pos == 0 {
            return None;
        }
        let index = pos - 1;
        if offset >= u64::from(merged.ends[index]) {
            return None;
        }
        let delta = offset - u64::from(merged.starts[index]);
        Some(base_addr + u64::from(merged.outputs[index]) + delta)
    }
}
