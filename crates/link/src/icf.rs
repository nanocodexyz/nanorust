use crate::args::Icf;
use crate::ehframe::{self, EhFrame, NONE};
use crate::elf;
use crate::input::STATE_LIVE;
use crate::merge::MergeTable;
use crate::resolve::{EXPORT, Linker, State};
use crate::{FastHasher, FastMap};
use std::hash::Hasher;

const R_X86_64_NONE: u32 = 0;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_PLT32: u32 = 4;
const REFINE_ROUNDS_MAX: usize = 12;
const ICF_SHARDS: usize = 64;
const KIND_EXEC: u8 = 0;
const KIND_RODATA: u8 = 1;
const KIND_RELRO: u8 = 2;
const SEC_EXCLUDED: u8 = 1;
const SEC_TAKEN: u8 = 2;
const SEC_GLOBAL: u8 = 4;
const SEC_FDE_SEEN: u8 = 8;

#[derive(Default)]
pub struct IcfMap {
    pub folded: Vec<Vec<u64>>,
    pub align: Vec<Vec<u64>>,
}

impl IcfMap {
    pub fn empty(linker: &Linker) -> IcfMap {
        IcfMap {
            folded: linker.objects.iter().map(|o| vec![u64::MAX; o.sections.len()]).collect(),
            align: linker.objects.iter().map(|o| vec![0; o.sections.len()]).collect(),
        }
    }

    pub fn is_folded(&self, object: u32, section: u32) -> bool {
        self.folded
            .get(object as usize)
            .and_then(|row| row.get(section as usize))
            .is_some_and(|&v| v != u64::MAX)
    }

    pub fn section_align(&self, object: u32, section: u32, default: u64) -> u64 {
        let raised = self
            .align
            .get(object as usize)
            .and_then(|row| row.get(section as usize))
            .copied()
            .unwrap_or(0);
        default.max(raised)
    }
}

#[derive(Clone, Copy)]
struct Candidate {
    object: u32,
    section: u32,
    lsda: u32,
    kind_tag: u8,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RelocTarget {
    Candidate { class: u32, offset: u64 },
    Section { object: u32, section: u32, offset: u64 },
    Merged(u64),
    Global(u32),
    Absolute(u64),
    Zero,
}

fn direct_branch(data: &[u8], offset: u64) -> bool {
    let at = offset as usize;
    if at >= 1 && matches!(data.get(at - 1), Some(0xe8 | 0xe9)) {
        return true;
    }
    if at >= 2 && data.get(at - 2) == Some(&0x0f) && matches!(data.get(at - 1), Some(0x80..=0x8f)) {
        return true;
    }
    false
}

fn resolve_symbol_section(linker: &Linker, object_index: usize, sym_index: u32) -> Option<(u32, u32)> {
    let object = &linker.objects[object_index];
    if sym_index == 0 {
        return None;
    }
    if sym_index < object.first_global {
        let shndx = object.symbol_shndx(sym_index);
        if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
            Some((object_index as u32, shndx))
        } else {
            None
        }
    } else if let Some(id) = object.global(sym_index)
        && id != u32::MAX
        && let State::Defined {
            object: def_obj,
            index: def_sym,
        } = linker.symbols[id as usize].state
    {
        let shndx = linker.objects[def_obj as usize].symbol_shndx(def_sym);
        if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
            Some((def_obj, shndx))
        } else {
            None
        }
    } else {
        None
    }
}

struct MergeHint {
    any: bool,
    any_global: bool,
    object_has: Vec<bool>,
}

impl MergeHint {
    fn build(linker: &Linker, merge: &MergeTable) -> MergeHint {
        let object_has: Vec<bool> = merge.map.iter().map(|row| row.iter().any(|&id| id != u32::MAX)).collect();
        let any = object_has.iter().any(|&has| has);
        let any_global = any
            && linker.symbols.iter().any(|symbol| {
                if let State::Defined { object, index } = symbol.state
                    && object_has[object as usize]
                {
                    let shndx = linker.objects[object as usize].symbol_shndx(index);
                    shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE && merge.is_merged(object, shndx)
                } else {
                    false
                }
            });
        MergeHint {
            any,
            any_global,
            object_has,
        }
    }
}

fn merged_reloc(linker: &Linker, merge: &MergeTable, hint: &MergeHint, object_index: u32, rela: elf::Rela) -> Option<(u64, i64)> {
    if !hint.any || rela.symbol == 0 || rela.kind == R_X86_64_PLT32 || rela.kind == R_X86_64_NONE {
        return None;
    }
    let object = &linker.objects[object_index as usize];
    if rela.symbol >= object.first_global {
        if !hint.any_global {
            return None;
        }
        let id = object.global(rela.symbol)?;
        if id == u32::MAX {
            return None;
        }
        if let State::Defined {
            object: def_obj,
            index: def_sym,
        } = linker.symbols[id as usize].state
        {
            if !hint.object_has[def_obj as usize] {
                return None;
            }
            let def_file = &linker.objects[def_obj as usize];
            let (shndx, value) = def_file.symbol_shndx_value(def_sym);
            if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE && merge.is_merged(def_obj, shndx) {
                let sym = def_file.symbol(def_sym);
                if sym.kind() == elf::STT_SECTION {
                    let resolved = merge.resolve(def_obj, shndx, rela.addend as u64, 0)?;
                    return Some((resolved, 0));
                }
                let resolved = merge.resolve(def_obj, shndx, value, 0)?;
                return Some((resolved, rela.addend));
            }
        }
        return None;
    }
    if !hint.object_has[object_index as usize] {
        return None;
    }
    let (shndx, value) = object.symbol_shndx_value(rela.symbol);
    if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE && merge.is_merged(object_index, shndx) {
        let sym = object.symbol(rela.symbol);
        if sym.kind() == elf::STT_SECTION {
            let resolved = merge.resolve(object_index, shndx, rela.addend as u64, 0)?;
            return Some((resolved, 0));
        }
        let resolved = merge.resolve(object_index, shndx, value, 0)?;
        return Some((resolved, rela.addend));
    }
    None
}

fn reloc_target(
    linker: &Linker,
    merge: &MergeTable,
    hint: &MergeHint,
    object_index: u32,
    rela: elf::Rela,
    cand_of: &[Vec<u32>],
    class_of: &[u32],
) -> (RelocTarget, i64) {
    if let Some((resolved, addend)) = merged_reloc(linker, merge, hint, object_index, rela) {
        return (RelocTarget::Merged(resolved), addend);
    }
    let object = &linker.objects[object_index as usize];
    if rela.symbol == 0 {
        return (RelocTarget::Zero, rela.addend);
    }
    if let Some(id) = object.global(rela.symbol)
        && id != u32::MAX
    {
        if let State::Defined {
            object: def_obj,
            index: def_sym,
        } = linker.symbols[id as usize].state
        {
            let (shndx, value) = linker.objects[def_obj as usize].symbol_shndx_value(def_sym);
            if shndx == elf::SHN_ABS {
                return (RelocTarget::Absolute(value), rela.addend);
            }
            if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                let cid = cand_of[def_obj as usize][shndx as usize];
                if cid != u32::MAX {
                    return (
                        RelocTarget::Candidate {
                            class: class_of[cid as usize],
                            offset: value,
                        },
                        rela.addend,
                    );
                }
                return (
                    RelocTarget::Section {
                        object: def_obj,
                        section: shndx,
                        offset: value,
                    },
                    rela.addend,
                );
            }
            return (RelocTarget::Zero, rela.addend);
        }
        return (RelocTarget::Global(id), rela.addend);
    }
    let (shndx, value) = object.symbol_shndx_value(rela.symbol);
    if shndx == elf::SHN_ABS {
        (RelocTarget::Absolute(value), rela.addend)
    } else if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
        let cid = cand_of[object_index as usize][shndx as usize];
        if cid != u32::MAX {
            (
                RelocTarget::Candidate {
                    class: class_of[cid as usize],
                    offset: value,
                },
                rela.addend,
            )
        } else {
            (
                RelocTarget::Section {
                    object: object_index,
                    section: shndx,
                    offset: value,
                },
                rela.addend,
            )
        }
    } else {
        (RelocTarget::Zero, rela.addend)
    }
}

fn hash_target(hasher: &mut FastHasher, target: RelocTarget) {
    match target {
        RelocTarget::Candidate { class, offset } => {
            hasher.write_u8(1);
            hasher.write_u32(class);
            hasher.write_u64(offset);
        }
        RelocTarget::Section { object, section, offset } => {
            hasher.write_u8(2);
            hasher.write_u32(object);
            hasher.write_u32(section);
            hasher.write_u64(offset);
        }
        RelocTarget::Merged(offset) => {
            hasher.write_u8(6);
            hasher.write_u64(offset);
        }
        RelocTarget::Global(id) => {
            hasher.write_u8(3);
            hasher.write_u32(id);
        }
        RelocTarget::Absolute(val) => {
            hasher.write_u8(4);
            hasher.write_u64(val);
        }
        RelocTarget::Zero => {
            hasher.write_u8(5);
        }
    }
}

fn is_pic_jump_table(object: &crate::input::Object, section_index: u32) -> bool {
    let table = object.relocations(section_index);
    if table.is_empty() {
        return false;
    }
    for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
        let rela = elf::rela_at(chunk, 0);
        if rela.kind != R_X86_64_PC32 {
            return false;
        }
    }
    true
}

fn is_safe_rodata_name(name: &[u8]) -> bool {
    name.starts_with(b".rodata..Lanon.")
        || name.starts_with(b".rodata..L__unnamed_")
        || name.starts_with(b".rodata..Lswitch.table")
        || name.starts_with(b".rodata..LJTI")
        || name.starts_with(b".rodata.cst")
        || name.starts_with(b".rodata.str")
}

fn is_safe_relro_name(name: &[u8]) -> bool {
    name.starts_with(b".data.rel.ro..Lanon.") || name.starts_with(b".data.rel.ro..L__unnamed_")
}

fn sections_equal(
    linker: &Linker,
    merge: &MergeTable,
    hint: &MergeHint,
    a: Candidate,
    b: Candidate,
    cand_of: &[Vec<u32>],
    class_of: &[u32],
) -> bool {
    if a.kind_tag != b.kind_tag {
        return false;
    }
    let oa = &linker.objects[a.object as usize];
    let ob = &linker.objects[b.object as usize];
    if oa.data(a.section) != ob.data(b.section) {
        return false;
    }
    let lsda_a: &[u8] = if a.lsda != NONE { oa.data(a.lsda) } else { &[] };
    let lsda_b: &[u8] = if b.lsda != NONE { ob.data(b.lsda) } else { &[] };
    if (a.lsda != NONE) != (b.lsda != NONE) || lsda_a != lsda_b {
        return false;
    }
    let ra = oa.relocations(a.section);
    let rb = ob.relocations(b.section);
    if ra.len() != rb.len() {
        return false;
    }
    let ca = ra.as_chunks::<{ elf::RELA_BYTES }>().0;
    let cb = rb.as_chunks::<{ elf::RELA_BYTES }>().0;
    for (ea, eb) in ca.iter().zip(cb.iter()) {
        let xa = elf::rela_at(ea, 0);
        let xb = elf::rela_at(eb, 0);
        if xa.offset != xb.offset || xa.kind != xb.kind {
            return false;
        }
        if reloc_target(linker, merge, hint, a.object, xa, cand_of, class_of)
            != reloc_target(linker, merge, hint, b.object, xb, cand_of, class_of)
        {
            return false;
        }
    }
    true
}

pub fn fold(linker: &Linker, frames: &mut [EhFrame], mode: Icf, merge: &MergeTable) -> IcfMap {
    let mut result = IcfMap::empty(linker);
    if mode == Icf::None {
        return result;
    }
    let obj_count = linker.objects.len();
    let hint = MergeHint::build(linker, merge);
    let mut sec_flags: Vec<Vec<u8>> = crate::par::map(obj_count, |i| vec![0u8; linker.objects[i].sections.len()]);
    let mut lsda_of: Vec<Vec<u32>> = crate::par::map(obj_count, |i| vec![NONE; linker.objects[i].sections.len()]);
    for frame in frames.iter() {
        let object = &linker.objects[frame.object as usize];
        let table = object.relocations(frame.section);
        let flags = &mut sec_flags[frame.object as usize];
        let lsdas = &mut lsda_of[frame.object as usize];
        for record in frame.records.iter().filter(|r| r.live && r.cie != NONE && r.target != NONE) {
            let sec = record.target as usize;
            if flags[sec] & SEC_FDE_SEEN != 0 {
                flags[sec] |= SEC_EXCLUDED;
                continue;
            }
            flags[sec] |= SEC_FDE_SEEN;
            if record.relocation_end > record.relocation_first + 1 {
                if record.relocation_end > record.relocation_first + 2 {
                    flags[sec] |= SEC_EXCLUDED;
                    continue;
                }
                let lsda_rela = elf::rela_at(table, (record.relocation_first + 1) as usize);
                if lsda_rela.symbol < object.first_global {
                    let sym = object.symbol(lsda_rela.symbol);
                    if sym.regular() && sym.value == 0 && lsda_rela.addend == 0 && object.relocations(sym.shndx).is_empty() {
                        lsdas[sec] = sym.shndx;
                    } else {
                        flags[sec] |= SEC_EXCLUDED;
                    }
                } else {
                    flags[sec] |= SEC_EXCLUDED;
                }
            }
        }
    }
    let mut synthetic_bounds: Vec<&[u8]> = Vec::new();
    for symbol in &linker.symbols {
        if symbol.state == State::Synthetic {
            if let Some(name) = symbol.name.strip_prefix(b"__start_") {
                synthetic_bounds.push(name);
            } else if let Some(name) = symbol.name.strip_prefix(b"__stop_") {
                synthetic_bounds.push(name);
            }
        }
        if let State::Defined { object, index } = symbol.state {
            let is_entry = symbol.name == linker.options.entry.as_bytes();
            let is_export = symbol.flags & EXPORT != 0 || linker.options.export_dynamic;
            if is_entry || is_export || mode == Icf::Safe {
                let shndx = linker.objects[object as usize].symbol_shndx(index);
                if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                    if is_entry || is_export {
                        sec_flags[object as usize][shndx as usize] |= SEC_EXCLUDED;
                    }
                    if mode == Icf::Safe {
                        sec_flags[object as usize][shndx as usize] |= SEC_GLOBAL;
                    }
                }
            }
        }
    }
    if mode == Icf::Safe {
        let taken = crate::par::map(obj_count, |object_index| {
            let object = &linker.objects[object_index];
            let mut marked: Vec<(u32, u32)> = Vec::new();
            for section_index in 0..object.sections.len() {
                if object.state[section_index] != STATE_LIVE {
                    continue;
                }
                let header = object.sections[section_index];
                let exec = header.flags & elf::SHF_EXECINSTR != 0;
                let data = object.data(section_index as u32);
                let table = object.relocations(section_index as u32);
                for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
                    let rela = elf::rela_at(chunk, 0);
                    if rela.kind == R_X86_64_NONE {
                        continue;
                    }
                    let safe_call = rela.kind == R_X86_64_PLT32 || (rela.kind == R_X86_64_PC32 && exec && direct_branch(data, rela.offset));
                    if !safe_call && let Some((target_obj, target_sec)) = resolve_symbol_section(linker, object_index, rela.symbol) {
                        marked.push((target_obj, target_sec));
                    }
                }
            }
            marked
        });
        for batch in taken {
            for (object_index, section_index) in batch {
                sec_flags[object_index as usize][section_index as usize] |= SEC_TAKEN;
            }
        }
    }
    let mut candidates: Vec<Candidate> = Vec::new();
    let mut cand_of: Vec<Vec<u32>> = crate::par::map(obj_count, |i| vec![u32::MAX; linker.objects[i].sections.len()]);
    for (object_index, object) in linker.objects.iter().enumerate() {
        let flags = &sec_flags[object_index];
        let lsdas = &lsda_of[object_index];
        for (section_index, header) in object.sections.iter().enumerate() {
            if object.state[section_index] != STATE_LIVE
                || flags[section_index] & SEC_EXCLUDED != 0
                || merge.is_merged(object_index as u32, section_index as u32)
                || header.kind != elf::SHT_PROGBITS
                || header.size == 0
                || header.flags & elf::SHF_ALLOC == 0
                || header.flags & (elf::SHF_TLS | elf::SHF_GNU_RETAIN) != 0
            {
                continue;
            }
            let is_exec = header.flags & elf::SHF_EXECINSTR != 0;
            let is_write = header.flags & elf::SHF_WRITE != 0;
            let name = object.section_name(section_index as u32);
            if matches!(name, b".init" | b".fini" | b".eh_frame" | b".interp" | b".plt")
                || name.starts_with(b".note")
                || name.starts_with(b".gcc_except_table")
                || synthetic_bounds.contains(&name)
            {
                continue;
            }
            let kind_tag = if is_exec {
                if is_write || (mode == Icf::Safe && flags[section_index] & SEC_TAKEN != 0) {
                    continue;
                }
                KIND_EXEC
            } else if is_write {
                if !is_safe_relro_name(name) {
                    continue;
                }
                KIND_RELRO
            } else {
                if mode == Icf::Safe {
                    let safe = header.flags & elf::SHF_MERGE != 0
                        || is_safe_rodata_name(name)
                        || (flags[section_index] & SEC_GLOBAL == 0 && is_pic_jump_table(object, section_index as u32));
                    if !safe {
                        continue;
                    }
                }
                KIND_RODATA
            };
            let id = candidates.len() as u32;
            cand_of[object_index][section_index] = id;
            candidates.push(Candidate {
                object: object_index as u32,
                section: section_index as u32,
                lsda: lsdas[section_index],
                kind_tag,
            });
        }
    }
    if candidates.len() < 2 {
        return result;
    }
    let initial_hashes: Vec<u64> = crate::par::map(candidates.len(), |idx| {
        let cand = candidates[idx];
        let object = &linker.objects[cand.object as usize];
        let data = object.data(cand.section);
        let relas = object.relocations(cand.section);
        let mut hasher = FastHasher::default();
        hasher.write_u8(cand.kind_tag);
        hasher.write_usize(data.len());
        hasher.write(data);
        if cand.lsda != NONE {
            let lsda = object.data(cand.lsda);
            hasher.write_u8(1);
            hasher.write_usize(lsda.len());
            hasher.write(lsda);
        } else {
            hasher.write_u8(0);
        }
        hasher.write_usize(relas.len());
        for chunk in relas.as_chunks::<{ elf::RELA_BYTES }>().0 {
            let rela = elf::rela_at(chunk, 0);
            hasher.write_u64(rela.offset);
            hasher.write_u32(rela.kind);
            if let Some((resolved, addend)) = merged_reloc(linker, merge, &hint, cand.object, rela) {
                hasher.write_u8(1);
                hasher.write_u64(resolved);
                hasher.write_u64(addend as u64);
            } else {
                hasher.write_u8(0);
                hasher.write_u64(rela.addend as u64);
            }
        }
        hasher.finish()
    });
    let mut class_of: Vec<u32> = (0..candidates.len() as u32).collect();
    let mut groups: Vec<Vec<u32>> = Vec::new();
    {
        let mut counts = [0usize; ICF_SHARDS];
        for &hash in &initial_hashes {
            let s = ((hash ^ (hash >> 31)) >> (64 - 6)) as usize;
            counts[s] += 1;
        }
        let mut shards: Vec<Vec<(u64, u32)>> = counts.iter().map(|&c| Vec::with_capacity(c)).collect();
        for (idx, &hash) in initial_hashes.iter().enumerate() {
            let s = ((hash ^ (hash >> 31)) >> (64 - 6)) as usize;
            shards[s].push((hash, idx as u32));
        }
        let grouped: Vec<Vec<Vec<u32>>> = crate::par::map(ICF_SHARDS, |s| {
            let list = &shards[s];
            let mut by_hash: FastMap<u64, Vec<u32>> = FastMap::default();
            by_hash.reserve(list.len());
            let mut order: Vec<u64> = Vec::new();
            for &(hash, idx) in list {
                let entry = by_hash.entry(hash).or_insert_with(|| {
                    order.push(hash);
                    Vec::new()
                });
                entry.push(idx);
            }
            let mut out = Vec::with_capacity(order.len());
            for hash in order {
                out.push(by_hash.remove(&hash).expect("bucket exists"));
            }
            out
        });
        let mut next_class = 0u32;
        for shard_groups in grouped {
            for members in shard_groups {
                for &m in &members {
                    class_of[m as usize] = next_class;
                }
                next_class += 1;
                if members.len() > 1 {
                    groups.push(members);
                }
            }
        }
    }
    for _ in 0..REFINE_ROUNDS_MAX {
        if groups.is_empty() {
            return result;
        }
        let split_groups: Vec<Option<Vec<Vec<u32>>>> = crate::par::map(groups.len(), |gi| {
            let group = &groups[gi];
            let mut hashes = Vec::with_capacity(group.len());
            for &member in group {
                let idx = member as usize;
                let cand = candidates[idx];
                let object = &linker.objects[cand.object as usize];
                let relas = object.relocations(cand.section);
                let mut hasher = FastHasher::default();
                hasher.write_u32(class_of[idx]);
                for chunk in relas.as_chunks::<{ elf::RELA_BYTES }>().0 {
                    let rela = elf::rela_at(chunk, 0);
                    let (target, addend) = reloc_target(linker, merge, &hint, cand.object, rela, &cand_of, &class_of);
                    hash_target(&mut hasher, target);
                    hasher.write_u64(addend as u64);
                }
                hashes.push(hasher.finish());
            }
            let first = hashes[0];
            if hashes.iter().all(|&h| h == first) {
                return None;
            }
            let mut sub: FastMap<u64, Vec<u32>> = FastMap::default();
            let mut sub_order: Vec<u64> = Vec::new();
            for (&member, &hash) in group.iter().zip(hashes.iter()) {
                let bucket = sub.entry(hash).or_insert_with(|| {
                    sub_order.push(hash);
                    Vec::new()
                });
                bucket.push(member);
            }
            let mut out = Vec::with_capacity(sub_order.len());
            for hash in sub_order {
                out.push(sub.remove(&hash).expect("sub-bucket exists"));
            }
            Some(out)
        });
        let mut next_groups: Vec<Vec<u32>> = Vec::new();
        let mut next_class = class_of.iter().copied().max().unwrap_or(0) + 1;
        let mut changed = false;
        for (group, split) in groups.into_iter().zip(split_groups) {
            let Some(bins) = split else {
                next_groups.push(group);
                continue;
            };
            changed = true;
            for (sub_index, members) in bins.into_iter().enumerate() {
                if sub_index > 0 {
                    for &m in &members {
                        class_of[m as usize] = next_class;
                    }
                    next_class += 1;
                }
                if members.len() > 1 {
                    next_groups.push(members);
                }
            }
        }
        groups = next_groups;
        if !changed {
            break;
        }
    }
    loop {
        let split_results: Vec<Vec<Vec<u32>>> = crate::par::map(groups.len(), |gi| {
            let group = &groups[gi];
            let mut bins: Vec<Vec<u32>> = Vec::new();
            for &member in group {
                let cand = candidates[member as usize];
                if let Some(bin) = bins
                    .iter_mut()
                    .find(|bin| sections_equal(linker, merge, &hint, candidates[bin[0] as usize], cand, &cand_of, &class_of))
                {
                    bin.push(member);
                } else {
                    bins.push(vec![member]);
                }
            }
            bins
        });
        let mut split = false;
        let mut next_class = class_of.iter().copied().max().unwrap_or(0) + 1;
        let mut verified: Vec<Vec<u32>> = Vec::new();
        for bins in split_results {
            if bins.len() > 1 {
                split = true;
                for (bin_index, bin) in bins.into_iter().enumerate() {
                    if bin_index > 0 {
                        for &m in &bin {
                            class_of[m as usize] = next_class;
                        }
                        next_class += 1;
                    }
                    if bin.len() > 1 {
                        verified.push(bin);
                    }
                }
            } else if let Some(bin) = bins.into_iter().next()
                && bin.len() > 1
            {
                verified.push(bin);
            }
        }
        groups = verified;
        if !split {
            break;
        }
    }
    let mut any_folded = false;
    for group in groups {
        let rep = candidates[group[0] as usize];
        let mut max_align = linker.objects[rep.object as usize].sections[rep.section as usize].align;
        for &member in &group[1..] {
            let cand = candidates[member as usize];
            max_align = max_align.max(linker.objects[cand.object as usize].sections[cand.section as usize].align);
            result.folded[cand.object as usize][cand.section as usize] = ((rep.object as u64) << 32) | rep.section as u64;
            any_folded = true;
        }
        result.align[rep.object as usize][rep.section as usize] = max_align;
    }
    if any_folded {
        ehframe::drop_folded(frames, &result.folded);
    }
    result
}
