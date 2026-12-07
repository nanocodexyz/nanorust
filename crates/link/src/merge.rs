use crate::elf::{self, align_up};
use crate::input::STATE_LIVE;
use crate::resolve::{Linker, State};
use crate::{FastHasher, FastMap};
use std::hash::Hasher;

const R_X86_64_NONE: u32 = 0;
const R_X86_64_64: u32 = 1;
const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11;
const MERGE_ALIGN_MAX: u64 = 32;
const MERGE_ENTSIZE_MAX: u64 = 32;

pub struct MergePool {
    pub align: u64,
    pub bytes: Vec<u8>,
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
        let mut eligible: Vec<Vec<bool>> = Vec::with_capacity(obj_count);
        let mut any_candidate = false;
        for (object_index, object) in linker.objects.iter().enumerate() {
            let mut flags = vec![false; object.sections.len()];
            for (section_index, flag) in flags.iter_mut().enumerate() {
                if is_candidate(linker, object_index, section_index).is_some() {
                    *flag = true;
                    any_candidate = true;
                }
            }
            eligible.push(flags);
        }
        let mut map: Vec<Vec<u32>> = linker.objects.iter().map(|object| vec![u32::MAX; object.sections.len()]).collect();
        if !any_candidate {
            return MergeTable {
                align: 1,
                bytes: Vec::new(),
                sections: Vec::new(),
                map,
            };
        }
        let has_eligible: Vec<bool> = eligible.iter().map(|row| row.iter().any(|&ok| ok)).collect();
        let sym_checks = crate::par::map(obj_count, |object_index| {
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
                                let ok_kind = matches!(rela.kind, R_X86_64_64 | R_X86_64_32 | R_X86_64_32S);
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
            };
        }
        let prepared: Vec<Prepared> = crate::par::map(candidates.len(), |idx| {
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
        let mut pool_index: FastMap<(bool, u64), u32> = FastMap::default();
        let mut pools: Vec<MergePool> = Vec::new();
        let mut pool_maps: Vec<FastMap<(u64, &'a [u8]), u32>> = Vec::new();
        let mut sections: Vec<MergedSection> = Vec::with_capacity(prepared.len());
        let mut section_pool: Vec<u32> = Vec::with_capacity(prepared.len());
        for item in prepared {
            let pid = match pool_index.get(&(item.is_strings, item.align)) {
                Some(&pid) => pid,
                None => {
                    let pid = pools.len() as u32;
                    pools.push(MergePool {
                        align: item.align,
                        bytes: Vec::new(),
                    });
                    pool_maps.push(FastMap::default());
                    pool_index.insert((item.is_strings, item.align), pid);
                    pid
                }
            };
            let pool = &mut pools[pid as usize];
            let dedup = &mut pool_maps[pid as usize];
            let data = linker.objects[item.object as usize].data(item.section);
            let mut starts = Vec::with_capacity(item.pieces.len());
            let mut outputs = Vec::with_capacity(item.pieces.len());
            for piece in item.pieces {
                let slice = &data[piece.start as usize..piece.end as usize];
                let out_off = match dedup.get(&(piece.hash, slice)) {
                    Some(&existing) => existing,
                    None => {
                        let aligned = align_up(pool.bytes.len() as u64, pool.align) as usize;
                        if aligned > pool.bytes.len() {
                            pool.bytes.resize(aligned, 0);
                        }
                        let at = pool.bytes.len() as u32;
                        pool.bytes.extend_from_slice(slice);
                        dedup.insert((piece.hash, slice), at);
                        at
                    }
                };
                starts.push(piece.start);
                outputs.push(out_off);
            }
            let merged_id = sections.len() as u32;
            map[item.object as usize][item.section as usize] = merged_id;
            section_pool.push(pid);
            sections.push(MergedSection { starts, outputs });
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
        for (sec, pid) in sections.iter_mut().zip(section_pool) {
            let base = pool_base[pid as usize];
            if base != 0 {
                for out in &mut sec.outputs {
                    *out += base;
                }
            }
        }
        MergeTable {
            align: max_align,
            bytes,
            sections,
            map,
        }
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
