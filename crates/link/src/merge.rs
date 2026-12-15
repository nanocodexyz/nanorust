use crate::elf::{self, align_up, find_nul};
use crate::input::{STATE_EH_FRAME, STATE_LIVE};
use crate::resolve::Linker;
use crate::{FastHasher, FastMap};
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
const MERGE_SHARDS: usize = 256;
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
    ((hash >> 56) as usize) & (MERGE_SHARDS - 1)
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
    sections: &[MergedSection],
    piece_outputs: &[AtomicU32],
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
        let base = sections[sid as usize].piece_start as usize;
        piece_outputs[base + pidx as usize].store(uid_offsets[uid as usize], Ordering::Relaxed);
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
    sections: &[MergedSection],
    piece_outputs: &[AtomicU32],
) -> MergePool {
    if total_pieces < PAR_PIECE_THRESHOLD {
        return build_tail_string_pool_serial(linker, items, section_ids, total_pieces, sections, piece_outputs);
    }
    let workers = crate::par::threads().max(1);
    let target_chunks = (workers * 4).min(section_ids.len()).max(1);
    let step = section_ids.len().div_ceil(target_chunks).max(1);
    let chunks = section_ids.len().div_ceil(step);
    let chunk_data: Vec<([u32; MERGE_SHARDS], Vec<PoolPiece<'a>>)> = crate::par::map_work_steal(chunks, |chunk| {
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
    let shard_weights: Vec<u64> = (0..MERGE_SHARDS)
        .map(|s| chunk_data.iter().map(|(c, _)| c[s] as u64).sum())
        .collect();
    let sharded: Vec<StringShard<'a>> = crate::par::map_work_steal_lpt(&shard_weights, |shard_idx| {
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
    let shard_hist: Vec<[u32; TAIL_BUCKETS]> = crate::par::map_work_steal(MERGE_SHARDS, |shard_idx| {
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
    crate::par::for_each_work_steal(MERGE_SHARDS, |shard_idx| {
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
    let bucket_weights: Vec<u64> = non_empty
        .iter()
        .map(|&b| (bucket_starts[b + 1] - bucket_starts[b]) as u64)
        .collect();
    let active_buckets: Vec<TailBucket> = crate::par::map_work_steal_lpt(&bucket_weights, |idx| {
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
        let slab_weights: Vec<u64> = slabs.iter().map(|(_, dst)| dst.len() as u64).collect();
        crate::par::for_each_mut_work_steal_lpt(&mut slabs, &slab_weights, |_, (idx, dst)| {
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
    let place_weights: Vec<u64> = active_buckets.iter().map(|bucket| bucket.placements.len() as u64).collect();
    crate::par::for_each_work_steal_lpt(&place_weights, |idx| {
        let base = bases[idx];
        for &(shard_idx, uid, off) in &active_buckets[idx].placements {
            unsafe {
                let ptr = shard_ptrs[shard_idx as usize] as *const AtomicU32;
                (*ptr.add(uid as usize)).store(base + off, Ordering::Relaxed);
            }
        }
    });
    let ref_weights: Vec<u64> = sharded.iter().map(|shard| shard.refs.len() as u64).collect();
    crate::par::for_each_work_steal_lpt(&ref_weights, |shard_idx| {
        let shard = &sharded[shard_idx];
        if shard.refs.is_empty() {
            return;
        }
        let offsets = &shard_offsets[shard_idx];
        for &(sid, pidx, uid) in &shard.refs {
            let base = sections[sid as usize].piece_start as usize;
            piece_outputs[base + pidx as usize].store(offsets[uid as usize], Ordering::Relaxed);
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
    sections: &[MergedSection],
    piece_outputs: &[AtomicU32],
) -> MergePool {
    let mut index = MergeIndex::with_capacity(total_pieces / 2);
    let mut hashes = Vec::with_capacity(total_pieces / 2);
    let mut slices: Vec<&'a [u8]> = Vec::with_capacity(total_pieces / 2);
    let mut offsets: Vec<u32> = Vec::with_capacity(total_pieces / 2);
    let mut pool_bytes = Vec::with_capacity((total_pieces * align as usize).min(4 << 20));
    for &sid in section_ids {
        let item = &items[sid as usize];
        let data = linker.objects[item.object as usize].data(item.section);
        let base = sections[sid as usize].piece_start as usize;
        for (piece_idx, piece) in item.pieces.iter().enumerate() {
            let slice = &data[piece.start as usize..piece.end as usize];
            let off = index.get_or_insert_fixed(piece.hash, slice, align, &mut hashes, &mut slices, &mut offsets, &mut pool_bytes);
            piece_outputs[base + piece_idx].store(off, Ordering::Relaxed);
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
    sections: &[MergedSection],
    piece_outputs: &[AtomicU32],
) -> MergePool {
    if total_pieces < PAR_PIECE_THRESHOLD {
        return build_fixed_pool_serial(linker, items, section_ids, total_pieces, align, sections, piece_outputs);
    }
    let workers = crate::par::threads().max(1);
    let target_chunks = (workers * 4).min(section_ids.len()).max(1);
    let step = section_ids.len().div_ceil(target_chunks).max(1);
    let chunks = section_ids.len().div_ceil(step);
    let chunk_data: Vec<([u32; MERGE_SHARDS], Vec<PoolPiece<'a>>)> = crate::par::map_work_steal(chunks, |chunk| {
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
    let shard_weights: Vec<u64> = (0..MERGE_SHARDS)
        .map(|s| chunk_data.iter().map(|(c, _)| c[s] as u64).sum())
        .collect();
    let sharded: Vec<FixedShard> = crate::par::map_work_steal_lpt(&shard_weights, |shard_idx| {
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
        let slab_weights: Vec<u64> = slabs.iter().map(|(_, dst)| dst.len() as u64).collect();
        crate::par::for_each_mut_work_steal_lpt(&mut slabs, &slab_weights, |_, (shard_idx, dst)| {
            dst.copy_from_slice(&sharded[*shard_idx].bytes);
        });
    }
    let ref_weights: Vec<u64> = sharded.iter().map(|shard| shard.refs.len() as u64).collect();
    crate::par::for_each_work_steal_lpt(&ref_weights, |shard_idx| {
        let shard = &sharded[shard_idx];
        if shard.refs.is_empty() {
            return;
        }
        let base = bases[shard_idx];
        for &(sid, pidx, off) in &shard.refs {
            let sec_base = sections[sid as usize].piece_start as usize;
            piece_outputs[sec_base + pidx as usize].store(base + off, Ordering::Relaxed);
        }
    });
    MergePool { align, bytes: pool_bytes }
}

pub struct MergedSection {
    pub object: u32,
    pub section: u32,
    pub piece_start: u32,
    pub piece_len: u32,
}

#[derive(Default)]
pub struct MergeTable {
    pub align: u64,
    pub bytes: Vec<u8>,
    pub sections: Vec<MergedSection>,
    pub piece_starts: Vec<u32>,
    pub piece_ends: Vec<u32>,
    pub piece_outputs: Vec<u32>,
    pub sec_base: Vec<usize>,
    pub map: Vec<u32>,
    pub object_has: Vec<bool>,
}

struct Piece {
    start: u32,
    end: u32,
    hash: u64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CandKind {
    MergeStrings,
    MergeFixed,
    AnonBlob,
}

struct Prepared {
    object: u32,
    section: u32,
    kind: CandKind,
    align: u64,
    pieces: Vec<Piece>,
}

const SHF_EXCLUDE: u64 = 0x8000_0000;
const ANON_BLOB_MAX_BYTES: u64 = 1 << 20;
const SUBSTR_INDEX_MAX_BLOB: usize = 2048;
const SUBSTR_TABLE_BITS: usize = 16;
const SUBSTR_TABLE_LEN: usize = 1 << SUBSTR_TABLE_BITS;

#[inline]
fn is_anon_rodata_name(name: &[u8]) -> bool {
    let Some(rest) = name.strip_prefix(b".rodata.") else {
        return false;
    };
    if rest.starts_with(b"__nanorust_lsda.")
        || rest.starts_with(b"__nanorust_asm_anchor.")
        || rest.starts_with(b"__nanorust_global_asm_data.")
    {
        return false;
    }
    rest.starts_with(b"__nanorust_alloc.")
        || rest.starts_with(b".L")
        || rest.starts_with(b"anon.")
        || rest.starts_with(b"alloc_")
        || rest.starts_with(b"__unnamed_")
        || rest.starts_with(b"local.")
        || rest.starts_with(b"const.")
        || rest.starts_with(b"switch.table.")
        || rest.starts_with(b"str")
        || rest.starts_with(b"cst")
        || rest.starts_with(b"type_id.")
        || rest.starts_with(b"_MergedGlobals")
        || rest.starts_with(b"__const.")
        || rest.starts_with(b"ref.tmp")
        || rest.starts_with(b".Lanon.")
}

#[inline]
fn hash_slice(bytes: &[u8]) -> u64 {
    let mut hasher = FastHasher::default();
    hasher.write_usize(bytes.len());
    hasher.write(bytes);
    hasher.finish()
}

#[inline]
fn is_candidate(object: &crate::input::Object, section_index: usize, allow_anon: bool) -> Option<(CandKind, u64)> {
    if object.state[section_index] != STATE_LIVE {
        return None;
    }
    let header = object.sections[section_index];
    if header.kind != elf::SHT_PROGBITS
        || header.size == 0
        || header.size > u32::MAX as u64
        || header.flags & elf::SHF_ALLOC == 0
        || header.flags & (elf::SHF_WRITE | elf::SHF_EXECINSTR | elf::SHF_TLS | elf::SHF_GNU_RETAIN | SHF_EXCLUDE) != 0
        || header.align > MERGE_ALIGN_MAX
        || !object.relocations(section_index as u32).is_empty()
    {
        return None;
    }
    if header.flags & elf::SHF_MERGE != 0 {
        let is_strings = header.flags & elf::SHF_STRINGS != 0;
        if is_strings {
            if header.entsize != 1 {
                return None;
            }
            let data = object.data(section_index as u32);
            if data.last() != Some(&0) {
                return None;
            }
            Some((CandKind::MergeStrings, header.align.max(1)))
        } else {
            if header.entsize == 0 || header.entsize > MERGE_ENTSIZE_MAX || !header.size.is_multiple_of(header.entsize) {
                return None;
            }
            Some((CandKind::MergeFixed, header.align.max(1)))
        }
    } else if allow_anon && header.size <= ANON_BLOB_MAX_BYTES && is_anon_rodata_name(object.section_name(section_index as u32)) {
        Some((CandKind::AnonBlob, header.align.max(1)))
    } else {
        None
    }
}

fn prepare_object(object: &crate::input::Object, object_index: usize, aarch64: bool, gc_sections: bool, allow_anon: bool) -> Vec<Prepared> {
    let sec_len = object.sections.len();
    let mut cand_list: Vec<(u32, CandKind, u64)> = Vec::new();
    for section_index in 0..sec_len {
        if let Some((kind, align)) = is_candidate(object, section_index, allow_anon) {
            cand_list.push((section_index as u32, kind, align));
        }
    }
    if cand_list.is_empty() {
        return Vec::new();
    }
    let cand_count = cand_list.len();
    let mut sec_slot = vec![u32::MAX; sec_len];
    let mut keep_all = vec![!gc_sections; cand_count];
    for (slot, &(sec, kind, _)) in cand_list.iter().enumerate() {
        sec_slot[sec as usize] = slot as u32;
        if kind == CandKind::AnonBlob || (gc_sections && !object.section_name(sec).starts_with(b".")) {
            keep_all[slot] = true;
        }
    }
    let mut eligible = vec![true; cand_count];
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
        if slot == u32::MAX || !eligible[slot as usize] {
            continue;
        }
        let kind = symtab[at + 4] & 0xf;
        let value = elf::u64_at(symtab, at + 8);
        if kind == elf::STT_SECTION {
            if sym_index < first_global && value == 0 {
                sym_target[sym_index as usize] = (slot << 1) | 1;
                has_local_target = true;
            } else {
                eligible[slot as usize] = false;
            }
            continue;
        }
        if value >= object.sections[shndx as usize].size {
            eligible[slot as usize] = false;
            continue;
        }
        if sym_index < first_global {
            sym_target[sym_index as usize] = slot << 1;
            has_local_target = true;
        } else if cand_list[slot as usize].1 == CandKind::AnonBlob {
            eligible[slot as usize] = false;
        } else {
            keep_all[slot as usize] = true;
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
                if !eligible[slot] {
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
                        eligible[slot] = false;
                    } else if !keep_all[slot] {
                        live_refs[slot].push(addend as u32);
                    }
                } else if !keep_all[slot] {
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
                                    keep_all[slot] = true;
                                }
                            }
                        } else {
                            let off = (value as i64).wrapping_add(addend);
                            if off >= 0 && (off as u64) < sec_size {
                                live_refs[slot].push(off as u32);
                            } else {
                                keep_all[slot] = true;
                            }
                        }
                    }
                }
            }
        }
    }
    let mut out = Vec::with_capacity(cand_count);
    for (slot, &(section, kind, align)) in cand_list.iter().enumerate() {
        if !eligible[slot] {
            continue;
        }
        let header = object.sections[section as usize];
        let data = object.data(section);
        let mut pieces = Vec::new();
        let is_strings = kind == CandKind::MergeStrings;
        if kind == CandKind::AnonBlob {
            pieces.push(Piece {
                start: 0,
                end: data.len() as u32,
                hash: hash_slice(data),
            });
        } else if keep_all[slot] {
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
            kind,
            align,
            pieces,
        });
    }
    out
}

impl MergeTable {
    pub fn build<'a>(linker: &Linker<'a>, skip_direct_anon: bool) -> MergeTable {
        let obj_count = linker.objects.len();
        let mut sec_base = Vec::with_capacity(obj_count + 1);
        let mut total_sections = 0usize;
        for object in &linker.objects {
            sec_base.push(total_sections);
            total_sections += object.sections.len();
        }
        sec_base.push(total_sections);

        let gc_sections = linker.options.gc_sections;
        let obj_weights: Vec<u64> = linker.objects.iter().map(|object| object.bytes.len() as u64).collect();
        let per_obj: Vec<Vec<Prepared>> = crate::par::map_work_steal_lpt(&obj_weights, |object_index| {
            let object = &linker.objects[object_index];
            let allow_anon = !skip_direct_anon || linker.is_member(object.file);
            prepare_object(object, object_index, object.machine != elf::EM_X86_64, gc_sections, allow_anon)
        });
        let total_prepared: usize = per_obj.iter().map(Vec::len).sum();
        if total_prepared == 0 {
            return MergeTable::default();
        }
        let mut prepared = Vec::with_capacity(total_prepared);
        let mut object_has = vec![false; obj_count];
        for (obj_idx, list) in per_obj.into_iter().enumerate() {
            if !list.is_empty() {
                object_has[obj_idx] = true;
                prepared.extend(list);
            }
        }

        let mut map = vec![0u32; total_sections];
        let mut pool_keys: Vec<(bool, u64)> = Vec::new();
        let mut pool_members: Vec<Vec<u32>> = Vec::new();
        let mut pool_pieces: Vec<usize> = Vec::new();
        let mut pool_index: FastMap<(bool, u64), usize> = FastMap::default();
        let mut blob_a1_members: Vec<u32> = Vec::new();
        let total_all_pieces: usize = prepared.iter().map(|item| item.pieces.len()).sum();
        let mut piece_starts = Vec::with_capacity(total_all_pieces);
        let mut piece_ends = Vec::with_capacity(total_all_pieces);
        let mut raw_outputs = vec![0u32; total_all_pieces];
        let out_ptr = raw_outputs.as_mut_ptr() as *mut AtomicU32;
        let out_cap = raw_outputs.capacity();
        std::mem::forget(raw_outputs);
        let atomic_outputs: Vec<AtomicU32> = unsafe { Vec::from_raw_parts(out_ptr, total_all_pieces, out_cap) };
        let mut sections = Vec::with_capacity(prepared.len());
        let mut section_pool = Vec::with_capacity(prepared.len());

        for (sid, item) in prepared.iter().enumerate() {
            let is_blob_a1 = item.kind == CandKind::AnonBlob && item.align == 1;
            let key = if is_blob_a1 {
                (true, 1u64)
            } else {
                (item.kind == CandKind::MergeStrings, item.align)
            };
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
            let piece_start = piece_starts.len() as u32;
            for piece in &item.pieces {
                piece_starts.push(piece.start);
                piece_ends.push(piece.end);
            }
            let piece_len = item.pieces.len() as u32;
            map[sec_base[item.object as usize] + item.section as usize] = sid as u32 + 1;
            if is_blob_a1 {
                blob_a1_members.push(sid as u32);
            } else {
                pool_members[pid].push(sid as u32);
                pool_pieces[pid] += item.pieces.len();
            }
            section_pool.push(pid as u32);
            sections.push(MergedSection {
                object: item.object,
                section: item.section,
                piece_start,
                piece_len,
            });
        }
        let pool_weights: Vec<u64> = pool_keys
            .iter()
            .enumerate()
            .map(|(pid, &(is_strings, align))| {
                let extra = if is_strings && align == 1 { blob_a1_members.len() } else { 0 };
                (pool_pieces[pid] + extra) as u64
            })
            .collect();
        let pools: Vec<MergePool> = if pool_keys.len() > 1 && pool_pieces.iter().all(|&c| c < PAR_PIECE_THRESHOLD) {
            crate::par::map_work_steal_lpt(&pool_weights, |pid| {
                let (is_strings, align) = pool_keys[pid];
                let mut pool = if pool_pieces[pid] == 0 {
                    MergePool { align, bytes: Vec::new() }
                } else if is_strings && align == 1 {
                    build_tail_string_pool(linker, &prepared, &pool_members[pid], pool_pieces[pid], &sections, &atomic_outputs)
                } else {
                    build_fixed_pool(
                        linker,
                        &prepared,
                        &pool_members[pid],
                        pool_pieces[pid],
                        align,
                        &sections,
                        &atomic_outputs,
                    )
                };
                if is_strings && align == 1 && !blob_a1_members.is_empty() {
                    append_substring_blobs(&mut pool.bytes, linker, &prepared, &blob_a1_members, &sections, &atomic_outputs);
                }
                pool
            })
        } else {
            let mut pools: Vec<MergePool> = Vec::with_capacity(pool_keys.len());
            for (pid, &(is_strings, align)) in pool_keys.iter().enumerate() {
                let mut pool = if pool_pieces[pid] == 0 {
                    MergePool { align, bytes: Vec::new() }
                } else if is_strings && align == 1 {
                    build_tail_string_pool(linker, &prepared, &pool_members[pid], pool_pieces[pid], &sections, &atomic_outputs)
                } else {
                    build_fixed_pool(
                        linker,
                        &prepared,
                        &pool_members[pid],
                        pool_pieces[pid],
                        align,
                        &sections,
                        &atomic_outputs,
                    )
                };
                if is_strings && align == 1 && !blob_a1_members.is_empty() {
                    append_substring_blobs(&mut pool.bytes, linker, &prepared, &blob_a1_members, &sections, &atomic_outputs);
                }
                pools.push(pool);
            }
            pools
        };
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
        crate::par::for_each(sections.len(), |idx| {
            let base = pool_base[section_pool[idx] as usize];
            if base != 0 {
                let sec = &sections[idx];
                let s = sec.piece_start as usize;
                let e = s + sec.piece_len as usize;
                for slot in &atomic_outputs[s..e] {
                    slot.fetch_add(base, Ordering::Relaxed);
                }
            }
        });
        let mut atomic_outputs = atomic_outputs;
        let out_ptr = atomic_outputs.as_mut_ptr() as *mut u32;
        let out_len = atomic_outputs.len();
        let out_cap = atomic_outputs.capacity();
        std::mem::forget(atomic_outputs);
        let piece_outputs: Vec<u32> = unsafe { Vec::from_raw_parts(out_ptr, out_len, out_cap) };
        MergeTable {
            align: max_align,
            bytes,
            sections,
            piece_starts,
            piece_ends,
            piece_outputs,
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
        let ps = merged.piece_start as usize;
        let pl = merged.piece_len as usize;
        let starts = &self.piece_starts[ps..ps + pl];
        let pos = starts.partition_point(|&start| u64::from(start) <= offset);
        if pos == 0 {
            return None;
        }
        let index = pos - 1;
        let end = u64::from(self.piece_ends[ps + index]);
        if offset > end || (offset == end && index + 1 != pl) {
            return None;
        }
        let delta = offset - u64::from(starts[index]);
        Some(base_addr + u64::from(self.piece_outputs[ps + index]) + delta)
    }
}

#[inline]
fn kmer_hash(key: u32) -> usize {
    (key.wrapping_mul(0x9e37_79b1) >> (32 - SUBSTR_TABLE_BITS)) as usize
}

struct SubstringIndex {
    slots: Vec<[u32; 2]>,
}

impl SubstringIndex {
    fn new() -> SubstringIndex {
        SubstringIndex {
            slots: vec![[u32::MAX; 2]; SUBSTR_TABLE_LEN],
        }
    }

    #[inline]
    fn insert(&mut self, buf: &[u8], pos: usize) {
        if pos + 4 > buf.len() {
            return;
        }
        let key = u32::from_le_bytes([buf[pos], buf[pos + 1], buf[pos + 2], buf[pos + 3]]);
        let bucket = &mut self.slots[kmer_hash(key)];
        let p = pos as u32;
        if bucket[0] == u32::MAX {
            bucket[0] = p;
        } else if bucket[1] == u32::MAX {
            bucket[1] = p;
        }
    }

    fn index_span(&mut self, buf: &[u8], start: usize, end: usize) {
        let len = end.saturating_sub(start);
        if len < 4 {
            return;
        }
        let limit = end - 3;
        let step = if len <= 128 {
            1
        } else if len <= 512 {
            2
        } else {
            4
        };
        let mut pos = start;
        while pos < limit {
            self.insert(buf, pos);
            pos += step;
        }
        if limit > start && !(limit - 1 - start).is_multiple_of(step) {
            self.insert(buf, limit - 1);
        }
    }

    #[inline]
    fn find(&self, buf: &[u8], needle: &[u8]) -> Option<u32> {
        let nlen = needle.len();
        if nlen < 4 {
            return None;
        }
        let key = u32::from_le_bytes([needle[0], needle[1], needle[2], needle[3]]);
        let bucket = self.slots[kmer_hash(key)];
        for pos in bucket {
            if pos == u32::MAX {
                break;
            }
            let p = pos as usize;
            if p + nlen <= buf.len() && &buf[p..p + nlen] == needle {
                return Some(pos);
            }
        }
        None
    }
}

fn find_short(buf: &[u8], needle: &[u8], byte_pos: &[u32; 256]) -> Option<u32> {
    let nlen = needle.len();
    if nlen == 0 || buf.len() < nlen {
        return None;
    }
    if nlen == 1 {
        let p = byte_pos[needle[0] as usize];
        return if p != u32::MAX { Some(p) } else { None };
    }
    let scan_end = (buf.len() - nlen + 1).min(4096);
    let first = needle[0];
    let mut i = 0usize;
    while i < scan_end {
        if buf[i] == first && &buf[i..i + nlen] == needle {
            return Some(i as u32);
        }
        i += 1;
    }
    None
}

fn append_substring_blobs(
    bytes: &mut Vec<u8>,
    linker: &Linker<'_>,
    prepared: &[Prepared],
    members: &[u32],
    sections: &[MergedSection],
    piece_outputs: &[AtomicU32],
) {
    let mut items: Vec<(u64, &[u8], u32)> = Vec::with_capacity(members.len());
    for &sid in members {
        let item = &prepared[sid as usize];
        if item.pieces.is_empty() {
            continue;
        }
        let data = linker.objects[item.object as usize].data(item.section);
        items.push((item.pieces[0].hash, data, sid));
    }
    if items.is_empty() {
        return;
    }
    items.sort_unstable_by(|a, b| {
        b.1.len()
            .cmp(&a.1.len())
            .then_with(|| a.0.cmp(&b.0))
            .then_with(|| a.1.cmp(b.1))
            .then_with(|| a.2.cmp(&b.2))
    });
    let mut unique_groups: Vec<(&[u8], usize, usize)> = Vec::with_capacity(items.len());
    let mut i = 0usize;
    while i < items.len() {
        let data = items[i].1;
        let hash = items[i].0;
        let start = i;
        i += 1;
        while i < items.len() && items[i].0 == hash && items[i].1 == data {
            i += 1;
        }
        unique_groups.push((data, start, i));
    }
    let pre_len = bytes.len();
    let mut index = SubstringIndex::new();
    let mut byte_pos = [u32::MAX; 256];
    let pre_scan = pre_len.min(65536);
    for (pos, &b) in bytes[..pre_scan].iter().enumerate() {
        let slot = &mut byte_pos[b as usize];
        if *slot == u32::MAX {
            *slot = pos as u32;
        }
    }
    if pre_len >= 4 {
        let pre_step = if pre_len <= 65536 { 1 } else { 2 };
        let limit = pre_len - 3;
        let mut pos = 0usize;
        while pos < limit {
            index.insert(bytes, pos);
            pos += pre_step;
        }
    }
    for (data, start, end) in unique_groups {
        let found = if data.len() >= 4 {
            index.find(bytes, data)
        } else {
            find_short(bytes, data, &byte_pos)
        };
        let out_off = match found {
            Some(off) => off,
            None => {
                let off = bytes.len() as u32;
                let append_start = bytes.len();
                bytes.extend_from_slice(data);
                for (delta, &b) in data.iter().enumerate() {
                    let slot = &mut byte_pos[b as usize];
                    if *slot == u32::MAX {
                        *slot = (append_start + delta) as u32;
                    }
                }
                if data.len() >= 4 && data.len() <= SUBSTR_INDEX_MAX_BLOB {
                    index.index_span(bytes, append_start, bytes.len());
                }
                off
            }
        };
        for item in &items[start..end] {
            let base = sections[item.2 as usize].piece_start as usize;
            piece_outputs[base].store(out_off, Ordering::Relaxed);
        }
    }
}
