use crate::args::Icf;
use crate::ehframe::{self, EhFrame, NONE};
use crate::elf;
use crate::input::STATE_LIVE;
use crate::merge::MergeTable;
use crate::resolve::{EXPORT, Linker, State};
use crate::{FastHasher, FastMap};
use std::hash::Hasher;
use std::sync::atomic::{AtomicU8, Ordering};

const R_X86_64_NONE: u32 = 0;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_PLT32: u32 = 4;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;
const R_AARCH64_JUMP26: u32 = 282;
const R_AARCH64_CALL26: u32 = 283;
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
    pub align: FastMap<(u32, u32), u64>,
}

impl IcfMap {
    pub fn empty() -> IcfMap {
        IcfMap::default()
    }

    fn set_folded(&mut self, linker: &Linker, obj: u32, sec: u32, rep_obj: u32, rep_sec: u32) {
        if self.folded.is_empty() {
            self.folded = vec![Vec::new(); linker.objects.len()];
        }
        let row = &mut self.folded[obj as usize];
        if row.is_empty() {
            row.resize(linker.objects[obj as usize].sections.len(), u64::MAX);
        }
        row[sec as usize] = ((rep_obj as u64) << 32) | rep_sec as u64;
    }

    fn raise_align(&mut self, obj: u32, sec: u32, default: u64, align: u64) {
        if align > default {
            let slot = self.align.entry((obj, sec)).or_insert(default);
            *slot = (*slot).max(align);
        }
    }

    pub fn is_folded(&self, object: u32, section: u32) -> bool {
        self.folded
            .get(object as usize)
            .and_then(|row| row.get(section as usize))
            .is_some_and(|&v| v != u64::MAX)
    }

    pub fn section_align(&self, object: u32, section: u32, default: u64) -> u64 {
        if self.align.is_empty() {
            return default;
        }
        self.align
            .get(&(object, section))
            .copied()
            .map_or(default, |raised| default.max(raised))
    }
}

#[derive(Clone, Copy)]
struct GlobalDef {
    object: u32,
    section: u32,
    value: u64,
    tag: u8,
}

const DEF_NONE: u8 = 0;
const DEF_SECTION: u8 = 1;
const DEF_ABS: u8 = 2;
const DEF_OTHER: u8 = 3;

impl GlobalDef {
    const NONE: GlobalDef = GlobalDef {
        object: NONE,
        section: NONE,
        value: 0,
        tag: DEF_NONE,
    };
}

fn build_global_defs_and_flags<'a>(
    linker: &'a Linker<'a>,
    sec_flags: &[Vec<AtomicU8>],
    mark_global: bool,
) -> (Vec<GlobalDef>, Vec<&'a [u8]>) {
    let count = linker.symbols.len();
    const CHUNK: usize = 8192;
    let mut defs = vec![GlobalDef::NONE; count];
    let entry_bytes = linker.options.entry.as_bytes();
    let export_dynamic = linker.options.export_dynamic;
    type DefChunk<'b, 'c> = (usize, &'b mut [GlobalDef], Vec<&'c [u8]>);
    let mut slices: Vec<DefChunk<'_, 'a>> = defs
        .chunks_mut(CHUNK)
        .enumerate()
        .map(|(i, s)| (i * CHUNK, s, Vec::new()))
        .collect();
    crate::par::for_each_mut(&mut slices, |_, (start, out, bounds)| {
        let base = *start;
        for (pos, slot) in out.iter_mut().enumerate() {
            let symbol = &linker.symbols[base + pos];
            match symbol.state {
                State::Defined { object, index } => {
                    let (shndx, value) = linker.objects[object as usize].symbol_shndx_value(index);
                    if shndx == elf::SHN_ABS {
                        *slot = GlobalDef {
                            object,
                            section: NONE,
                            value,
                            tag: DEF_ABS,
                        };
                    } else if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                        *slot = GlobalDef {
                            object,
                            section: shndx,
                            value,
                            tag: DEF_SECTION,
                        };
                        let mut bits = 0u8;
                        if export_dynamic || symbol.flags & EXPORT != 0 || symbol.name == entry_bytes {
                            bits |= SEC_EXCLUDED;
                        }
                        if mark_global {
                            bits |= SEC_GLOBAL;
                        }
                        if bits != 0 {
                            let target = &sec_flags[object as usize][shndx as usize];
                            if target.load(Ordering::Relaxed) & bits != bits {
                                target.fetch_or(bits, Ordering::Relaxed);
                            }
                        }
                    } else {
                        *slot = GlobalDef {
                            object: NONE,
                            section: NONE,
                            value: 0,
                            tag: DEF_OTHER,
                        };
                    }
                }
                State::Synthetic => {
                    if let Some(name) = symbol.name.strip_prefix(b"__start_") {
                        bounds.push(name);
                    } else if let Some(name) = symbol.name.strip_prefix(b"__stop_") {
                        bounds.push(name);
                    }
                }
                _ => {}
            }
        }
    });
    let mut synthetic_bounds: Vec<&'a [u8]> = Vec::new();
    for (_, _, bounds) in slices {
        synthetic_bounds.extend(bounds);
    }
    (defs, synthetic_bounds)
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

fn indirect_got_branch(data: &[u8], offset: u64) -> bool {
    let at = offset as usize;
    at >= 2 && data.get(at - 2) == Some(&0xff) && matches!(data.get(at - 1), Some(0x15 | 0x25))
}

fn resolve_symbol_section(linker: &Linker, global_defs: &[GlobalDef], object_index: usize, sym_index: u32) -> Option<(u32, u32)> {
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
    {
        let def = global_defs[id as usize];
        if def.tag == DEF_SECTION {
            Some((def.object, def.section))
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
    fn build(global_defs: &[GlobalDef], merge: &MergeTable) -> MergeHint {
        let object_has: Vec<bool> = merge.map.iter().map(|row| row.iter().any(|&id| id != u32::MAX)).collect();
        let any = object_has.iter().any(|&has| has);
        let any_global = any
            && global_defs
                .iter()
                .any(|def| def.tag == DEF_SECTION && object_has[def.object as usize] && merge.is_merged(def.object, def.section));
        MergeHint {
            any,
            any_global,
            object_has,
        }
    }
}

fn merged_reloc(
    linker: &Linker,
    global_defs: &[GlobalDef],
    merge: &MergeTable,
    hint: &MergeHint,
    object_index: u32,
    rela: elf::Rela,
) -> Option<(u64, i64)> {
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
        let def = global_defs[id as usize];
        if def.tag == DEF_SECTION
            && hint.object_has[def.object as usize]
            && merge.is_merged(def.object, def.section)
            && let State::Defined { index: def_sym, .. } = linker.symbols[id as usize].state
        {
            let sym = linker.objects[def.object as usize].symbol(def_sym);
            if sym.kind() == elf::STT_SECTION {
                let resolved = merge.resolve(def.object, def.section, rela.addend as u64, 0)?;
                return Some((resolved, 0));
            }
            let resolved = merge.resolve(def.object, def.section, def.value, 0)?;
            return Some((resolved, rela.addend));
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

#[inline]
fn lookup_cand(cand_of: &[Vec<u32>], object: u32, section: u32) -> u32 {
    let row = &cand_of[object as usize];
    if row.is_empty() { u32::MAX } else { row[section as usize] }
}

#[allow(clippy::too_many_arguments)]
fn reloc_target(
    linker: &Linker,
    global_defs: &[GlobalDef],
    merge: &MergeTable,
    hint: &MergeHint,
    object_index: u32,
    rela: elf::Rela,
    cand_of: &[Vec<u32>],
    class_of: &[u32],
) -> (RelocTarget, i64) {
    if let Some((resolved, addend)) = merged_reloc(linker, global_defs, merge, hint, object_index, rela) {
        return (RelocTarget::Merged(resolved), addend);
    }
    let object = &linker.objects[object_index as usize];
    if rela.symbol == 0 {
        return (RelocTarget::Zero, rela.addend);
    }
    if let Some(id) = object.global(rela.symbol)
        && id != u32::MAX
    {
        let def = global_defs[id as usize];
        return match def.tag {
            DEF_SECTION => {
                let cid = lookup_cand(cand_of, def.object, def.section);
                if cid != u32::MAX {
                    let class = if class_of.is_empty() { 0 } else { class_of[cid as usize] };
                    (RelocTarget::Candidate { class, offset: def.value }, rela.addend)
                } else {
                    (
                        RelocTarget::Section {
                            object: def.object,
                            section: def.section,
                            offset: def.value,
                        },
                        rela.addend,
                    )
                }
            }
            DEF_ABS => (RelocTarget::Absolute(def.value), rela.addend),
            DEF_OTHER => (RelocTarget::Zero, rela.addend),
            _ => (RelocTarget::Global(id), rela.addend),
        };
    }
    let (shndx, value) = object.symbol_shndx_value(rela.symbol);
    if shndx == elf::SHN_ABS {
        (RelocTarget::Absolute(value), rela.addend)
    } else if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
        let cid = lookup_cand(cand_of, object_index, shndx);
        if cid != u32::MAX {
            let class = if class_of.is_empty() { 0 } else { class_of[cid as usize] };
            (RelocTarget::Candidate { class, offset: value }, rela.addend)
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
        || name.starts_with(b".rodata..Lstr.")
        || name.starts_with(b".rodata..L.str")
        || name.starts_with(b".rodata..Lalloc_")
        || name.starts_with(b".rodata.anon.")
        || name.starts_with(b".rodata.__unnamed_")
        || name.starts_with(b".rodata.__nanorust_alloc.")
        || name.starts_with(b".rodata.cst")
        || name.starts_with(b".rodata.str")
}

fn is_safe_relro_name(name: &[u8]) -> bool {
    name.starts_with(b".data.rel.ro..Lanon.")
        || name.starts_with(b".data.rel.ro..L__unnamed_")
        || name.starts_with(b".data.rel.ro..Lalloc_")
        || name.starts_with(b".data.rel.ro.anon.")
        || name.starts_with(b".data.rel.ro.__unnamed_")
        || name.starts_with(b".data.rel.ro.__nanorust_alloc.")
}

#[allow(clippy::too_many_arguments)]
fn sections_equal(
    linker: &Linker,
    global_defs: &[GlobalDef],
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
    if ra.is_empty() {
        return true;
    }
    let ca = ra.as_chunks::<{ elf::RELA_BYTES }>().0;
    let cb = rb.as_chunks::<{ elf::RELA_BYTES }>().0;
    for (ea, eb) in ca.iter().zip(cb.iter()) {
        let xa = elf::rela_at(ea, 0);
        let xb = elf::rela_at(eb, 0);
        if xa.offset != xb.offset || xa.kind != xb.kind {
            return false;
        }
        if reloc_target(linker, global_defs, merge, hint, a.object, xa, cand_of, class_of)
            != reloc_target(linker, global_defs, merge, hint, b.object, xb, cand_of, class_of)
        {
            return false;
        }
    }
    true
}

fn fold_lsdas(linker: &Linker, sec_flags: Option<&[Vec<AtomicU8>]>, merge: &MergeTable, result: &mut IcfMap) {
    let obj_count = linker.objects.len();
    let per_object = crate::par::map(obj_count, |object_index| {
        let object = &linker.objects[object_index];
        let flags = sec_flags.map(|sf| &sf[object_index]);
        let mut has_global: Vec<bool> = Vec::new();
        let mut found: Vec<(u32, u32, usize)> = Vec::new();
        for (section_index, header) in object.sections.iter().enumerate() {
            if object.state[section_index] != STATE_LIVE
                || header.kind != elf::SHT_PROGBITS
                || header.size == 0
                || header.flags & elf::SHF_ALLOC == 0
                || header.flags & (elf::SHF_WRITE | elf::SHF_EXECINSTR | elf::SHF_TLS | elf::SHF_GNU_RETAIN) != 0
                || merge.is_merged(object_index as u32, section_index as u32)
            {
                continue;
            }
            let name = object.section_name(section_index as u32);
            let is_lsda = if flags.is_some() {
                name == b".gcc_except_table" || name.starts_with(b".gcc_except_table.")
            } else {
                name.starts_with(b".gcc_except_table.")
            };
            if !is_lsda {
                continue;
            }
            if let Some(f) = flags
                && f[section_index].load(Ordering::Relaxed) & (SEC_TAKEN | SEC_EXCLUDED | SEC_GLOBAL) != 0
            {
                continue;
            }
            if !object.relocations(section_index as u32).is_empty() {
                continue;
            }
            if flags.is_none() {
                if has_global.is_empty() {
                    has_global = vec![false; object.sections.len()];
                    for sym_idx in object.first_global..object.symbol_count() {
                        let shndx = object.symbol_shndx(sym_idx);
                        if shndx != elf::SHN_UNDEF && (shndx as usize) < has_global.len() {
                            has_global[shndx as usize] = true;
                        }
                    }
                }
                if has_global[section_index] {
                    continue;
                }
            }
            found.push((object_index as u32, section_index as u32, header.size as usize));
        }
        found
    });
    let total: usize = per_object.iter().map(Vec::len).sum();
    if total < 2 {
        return;
    }
    let mut size_counts: FastMap<usize, u32> = FastMap::default();
    for batch in &per_object {
        for &(_, _, sz) in batch {
            *size_counts.entry(sz).or_insert(0) += 1;
        }
    }
    let mut cands: Vec<(u32, u32)> = Vec::new();
    for batch in per_object {
        for (obj, sec, sz) in batch {
            if size_counts.get(&sz).copied().unwrap_or(0) > 1 {
                cands.push((obj, sec));
            }
        }
    }
    if cands.len() < 2 {
        return;
    }
    let hashes: Vec<u64> = crate::par::map(cands.len(), |idx| {
        let (obj, sec) = cands[idx];
        let mut hasher = FastHasher::default();
        hasher.write(linker.objects[obj as usize].data(sec));
        hasher.finish()
    });
    let mut buckets: FastMap<u64, Vec<usize>> = FastMap::default();
    for (idx, &h) in hashes.iter().enumerate() {
        buckets.entry(h).or_default().push(idx);
    }
    for (_, list) in buckets {
        if list.len() < 2 {
            continue;
        }
        let mut bins: Vec<Vec<(u32, u32)>> = Vec::new();
        for idx in list {
            let (obj, sec) = cands[idx];
            let data = linker.objects[obj as usize].data(sec);
            if let Some(bin) = bins.iter_mut().find(|bin| linker.objects[bin[0].0 as usize].data(bin[0].1) == data) {
                bin.push((obj, sec));
            } else {
                bins.push(vec![(obj, sec)]);
            }
        }
        for mut bin in bins {
            if bin.len() < 2 {
                continue;
            }
            bin.sort_unstable();
            let (rep_obj, rep_sec) = bin[0];
            let default_align = linker.objects[rep_obj as usize].sections[rep_sec as usize].align;
            let mut max_align = default_align;
            for &(obj, sec) in &bin[1..] {
                max_align = max_align.max(linker.objects[obj as usize].sections[sec as usize].align);
                result.set_folded(linker, obj, sec, rep_obj, rep_sec);
            }
            result.raise_align(rep_obj, rep_sec, default_align, max_align);
        }
    }
}

pub fn fold(linker: &Linker, frames: &mut [EhFrame], mode: Icf, dedup_lsdas: bool, merge: &MergeTable) -> IcfMap {
    let mut result = IcfMap::empty();
    if mode == Icf::None {
        if dedup_lsdas {
            fold_lsdas(linker, None, merge, &mut result);
        }
        return result;
    }
    let obj_count = linker.objects.len();
    let sec_flags: Vec<Vec<AtomicU8>> = crate::par::map(obj_count, |i| {
        (0..linker.objects[i].sections.len()).map(|_| AtomicU8::new(0)).collect()
    });
    let mut lsda_of: Vec<Vec<u32>> = crate::par::map(obj_count, |i| vec![NONE; linker.objects[i].sections.len()]);
    for frame in frames.iter() {
        let object = &linker.objects[frame.object as usize];
        let table = object.relocations(frame.section);
        let flags = &sec_flags[frame.object as usize];
        let lsdas = &mut lsda_of[frame.object as usize];
        for record in frame.records.iter().filter(|r| r.live && r.cie != NONE && r.target != NONE) {
            let sec = record.target as usize;
            let prev = flags[sec].load(Ordering::Relaxed);
            if prev & SEC_FDE_SEEN != 0 {
                flags[sec].store(prev | SEC_EXCLUDED, Ordering::Relaxed);
                continue;
            }
            flags[sec].store(prev | SEC_FDE_SEEN, Ordering::Relaxed);
            if record.relocation_end > record.relocation_first + 1 {
                if record.relocation_end > record.relocation_first + 2 {
                    flags[sec].fetch_or(SEC_EXCLUDED, Ordering::Relaxed);
                    continue;
                }
                let lsda_rela = elf::rela_at(table, (record.relocation_first + 1) as usize);
                if lsda_rela.symbol < object.first_global {
                    let sym = object.symbol(lsda_rela.symbol);
                    if sym.regular() && sym.value == 0 && lsda_rela.addend == 0 && object.relocations(sym.shndx).is_empty() {
                        lsdas[sec] = sym.shndx;
                    } else {
                        flags[sec].fetch_or(SEC_EXCLUDED, Ordering::Relaxed);
                    }
                } else {
                    flags[sec].fetch_or(SEC_EXCLUDED, Ordering::Relaxed);
                }
            }
        }
    }
    let (global_defs, synthetic_bounds) = build_global_defs_and_flags(linker, &sec_flags, mode == Icf::Safe || dedup_lsdas);
    let hint = MergeHint::build(&global_defs, merge);
    if mode == Icf::Safe || dedup_lsdas {
        let sec_flags_ref: &[Vec<AtomicU8>] = &sec_flags;
        crate::par::for_each(obj_count, |object_index| {
            let object = &linker.objects[object_index];
            for section_index in 0..object.sections.len() {
                if object.state[section_index] != STATE_LIVE {
                    continue;
                }
                let header = object.sections[section_index];
                if header.flags & elf::SHF_ALLOC == 0 {
                    continue;
                }
                let exec = header.flags & elf::SHF_EXECINSTR != 0;
                let is_rodata = !exec && header.flags & elf::SHF_WRITE == 0 && object.name_starts(section_index as u32, b".rodata.");
                let data = object.data(section_index as u32);
                let table = object.relocations(section_index as u32);
                for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
                    let rela = elf::rela_at(chunk, 0);
                    if rela.kind == R_X86_64_NONE {
                        continue;
                    }
                    let safe_call = rela.kind == R_X86_64_PLT32
                        || (exec
                            && (matches!(rela.kind, R_AARCH64_CALL26 | R_AARCH64_JUMP26)
                                || (rela.kind == R_X86_64_PC32 && direct_branch(data, rela.offset))
                                || (matches!(rela.kind, R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX)
                                    && indirect_got_branch(data, rela.offset))));
                    if safe_call {
                        continue;
                    }
                    if is_rodata && rela.kind == R_X86_64_PC32 && rela.symbol < object.first_global && rela.symbol != 0 {
                        let sym = object.symbol(rela.symbol);
                        if sym.regular()
                            && sym.kind() != elf::STT_FUNC
                            && object.sections[sym.shndx as usize].flags & elf::SHF_EXECINSTR != 0
                        {
                            continue;
                        }
                    }
                    if let Some((target_obj, target_sec)) = resolve_symbol_section(linker, &global_defs, object_index, rela.symbol) {
                        let target_header = linker.objects[target_obj as usize].sections[target_sec as usize];
                        let relevant = target_header.flags & elf::SHF_EXECINSTR != 0
                            || (target_header.flags & elf::SHF_WRITE == 0
                                && linker.objects[target_obj as usize].name_starts(target_sec, b".gcc_except_table"));
                        if relevant {
                            let slot = &sec_flags_ref[target_obj as usize][target_sec as usize];
                            if slot.load(Ordering::Relaxed) & SEC_TAKEN == 0 {
                                slot.fetch_or(SEC_TAKEN, Ordering::Relaxed);
                            }
                        }
                    }
                }
            }
        });
    }
    type CandSig = (u8, u64, usize, u64);
    let per_obj_raw: Vec<Vec<(Candidate, CandSig)>> = crate::par::map(obj_count, |object_index| {
        let object = &linker.objects[object_index];
        let flags = &sec_flags[object_index];
        let lsdas = &lsda_of[object_index];
        let mut out = Vec::new();
        for (section_index, header) in object.sections.iter().enumerate() {
            if object.state[section_index] != STATE_LIVE
                || flags[section_index].load(Ordering::Relaxed) & SEC_EXCLUDED != 0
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
            if is_exec && (is_write || (mode == Icf::Safe && flags[section_index].load(Ordering::Relaxed) & SEC_TAKEN != 0)) {
                continue;
            }
            let name = object.section_name(section_index as u32);
            if matches!(name, b".init" | b".fini" | b".eh_frame" | b".interp" | b".plt")
                || name.starts_with(b".note")
                || name.starts_with(b".gcc_except_table")
                || synthetic_bounds.contains(&name)
            {
                continue;
            }
            let kind_tag = if is_exec {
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
                        || (flags[section_index].load(Ordering::Relaxed) & SEC_GLOBAL == 0
                            && is_pic_jump_table(object, section_index as u32));
                    if !safe {
                        continue;
                    }
                }
                KIND_RODATA
            };
            let lsda = lsdas[section_index];
            let lsda_tag = if lsda != NONE { object.sections[lsda as usize].size + 1 } else { 0 };
            let relas_len = object.relocations(section_index as u32).len();
            let sig = (kind_tag, header.size, relas_len, lsda_tag);
            out.push((
                Candidate {
                    object: object_index as u32,
                    section: section_index as u32,
                    lsda,
                    kind_tag,
                },
                sig,
            ));
        }
        out
    });
    let mut sig_counts: FastMap<(u8, u64, usize, u64), u32> = FastMap::default();
    for batch in &per_obj_raw {
        for &(_, sig) in batch {
            *sig_counts.entry(sig).or_insert(0) += 1;
        }
    }
    let mut candidates: Vec<Candidate> = Vec::new();
    let mut cand_of: Vec<Vec<u32>> = vec![Vec::new(); obj_count];
    for batch in per_obj_raw {
        for (cand, sig) in batch {
            if sig_counts.get(&sig).copied().unwrap_or(0) > 1 {
                let id = candidates.len() as u32;
                let row = &mut cand_of[cand.object as usize];
                if row.is_empty() {
                    row.resize(linker.objects[cand.object as usize].sections.len(), u32::MAX);
                }
                row[cand.section as usize] = id;
                candidates.push(cand);
            }
        }
    }
    if candidates.len() >= 2 {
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
                let lsda_data = object.data(cand.lsda);
                hasher.write_u8(1);
                hasher.write_usize(lsda_data.len());
                hasher.write(lsda_data);
            } else {
                hasher.write_u8(0);
            }
            hasher.write_usize(relas.len());
            for chunk in relas.as_chunks::<{ elf::RELA_BYTES }>().0 {
                let rela = elf::rela_at(chunk, 0);
                hasher.write_u64(rela.offset);
                hasher.write_u32(rela.kind);
                let (target, addend) = reloc_target(linker, &global_defs, merge, &hint, cand.object, rela, &cand_of, &[]);
                hash_target(&mut hasher, target);
                hasher.write_i64(addend);
            }
            hasher.finish()
        });
        let mut class_of: Vec<u32> = vec![0; candidates.len()];
        let mut groups: Vec<Vec<u32>> = Vec::new();
        let mut final_groups: Vec<Vec<u32>> = Vec::new();
        {
            let mut shards: Vec<Vec<(u64, u32)>> = (0..ICF_SHARDS).map(|_| Vec::new()).collect();
            for (idx, &hash) in initial_hashes.iter().enumerate() {
                shards[(hash as usize) & (ICF_SHARDS - 1)].push((hash, idx as u32));
            }
            let shard_groups = crate::par::map(ICF_SHARDS, |shard_index| {
                let mut map: FastMap<u64, Vec<u32>> = FastMap::default();
                for &(hash, idx) in &shards[shard_index] {
                    map.entry(hash).or_default().push(idx);
                }
                let mut out: Vec<Vec<u32>> = map.into_values().collect();
                out.sort_unstable_by_key(|group| group[0]);
                out
            });
            let mut next_class = 1u32;
            for mut list in shard_groups {
                for group in list.drain(..) {
                    let class = next_class;
                    next_class += 1;
                    for &member in &group {
                        class_of[member as usize] = class;
                    }
                    if group.len() > 1 {
                        let rep = candidates[group[0] as usize];
                        if linker.objects[rep.object as usize].relocations(rep.section).is_empty() {
                            final_groups.push(group);
                        } else {
                            groups.push(group);
                        }
                    }
                }
            }
            groups.sort_unstable_by_key(|group| group[0]);
        }
        let mut next_class = class_of.iter().copied().max().unwrap_or(0) + 1;
        for _round in 0..REFINE_ROUNDS_MAX {
            if groups.is_empty() {
                break;
            }
            let split_results: Vec<Vec<Vec<u32>>> = crate::par::map_unit(groups.len(), |gi| {
                let group = &groups[gi];
                let mut sub: FastMap<u64, Vec<u32>> = FastMap::default();
                for &member in group {
                    let cand = candidates[member as usize];
                    let object = &linker.objects[cand.object as usize];
                    let relas = object.relocations(cand.section);
                    let mut hasher = FastHasher::default();
                    for chunk in relas.as_chunks::<{ elf::RELA_BYTES }>().0 {
                        let rela = elf::rela_at(chunk, 0);
                        let (target, addend) = reloc_target(linker, &global_defs, merge, &hint, cand.object, rela, &cand_of, &class_of);
                        hash_target(&mut hasher, target);
                        hasher.write_i64(addend);
                    }
                    sub.entry(hasher.finish()).or_default().push(member);
                }
                let mut bins: Vec<Vec<u32>> = sub.into_values().collect();
                bins.sort_unstable_by_key(|bin| bin[0]);
                bins
            });
            let mut changed = false;
            let mut next_groups: Vec<Vec<u32>> = Vec::new();
            for bins in split_results {
                if bins.len() > 1 {
                    changed = true;
                    for (bin_index, bin) in bins.into_iter().enumerate() {
                        if bin_index > 0 {
                            let class = next_class;
                            next_class += 1;
                            for &member in &bin {
                                class_of[member as usize] = class;
                            }
                        }
                        if bin.len() > 1 {
                            next_groups.push(bin);
                        }
                    }
                } else if let Some(bin) = bins.into_iter().next()
                    && bin.len() > 1
                {
                    next_groups.push(bin);
                }
            }
            groups = next_groups;
            if !changed {
                break;
            }
        }
        groups.extend(final_groups);
        groups.sort_unstable_by_key(|group| group[0]);
        loop {
            let split_results: Vec<Vec<Vec<u32>>> = crate::par::map_unit(groups.len(), |gi| {
                let group = &groups[gi];
                let mut bins: Vec<Vec<u32>> = Vec::new();
                for &member in group {
                    let cand = candidates[member as usize];
                    if let Some(bin) = bins.iter_mut().find(|bin| {
                        sections_equal(
                            linker,
                            &global_defs,
                            merge,
                            &hint,
                            candidates[bin[0] as usize],
                            cand,
                            &cand_of,
                            &class_of,
                        )
                    }) {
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
            let default_align = linker.objects[rep.object as usize].sections[rep.section as usize].align;
            let mut max_align = default_align;
            for &member in &group[1..] {
                let cand = candidates[member as usize];
                max_align = max_align.max(linker.objects[cand.object as usize].sections[cand.section as usize].align);
                result.set_folded(linker, cand.object, cand.section, rep.object, rep.section);
                any_folded = true;
            }
            result.raise_align(rep.object, rep.section, default_align, max_align);
        }
        if any_folded {
            ehframe::drop_folded(frames, &result.folded);
        }
    }
    fold_lsdas(linker, Some(&sec_flags), merge, &mut result);
    result
}
