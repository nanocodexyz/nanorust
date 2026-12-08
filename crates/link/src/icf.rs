use crate::args::Icf;
use crate::ehframe::{self, EhFrame, NONE};
use crate::elf;
use crate::input::STATE_LIVE;
use crate::merge::MergeTable;
use crate::resolve::{EXPORT, Linker, State};
use crate::{FastHasher, FastMap};
use std::hash::Hasher;
use std::sync::atomic::{AtomicU8, AtomicU32, Ordering};

const R_X86_64_NONE: u32 = 0;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_PLT32: u32 = 4;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;
const R_AARCH64_JUMP26: u32 = 282;
const R_AARCH64_CALL26: u32 = 283;
const REFINE_ROUNDS_MAX: usize = 12;
const ICF_SHARDS: usize = 128;

fn canonical_reloc_kind(machine: u16, kind: u32) -> u32 {
    if machine == elf::EM_X86_64 && kind == R_X86_64_PLT32 {
        R_X86_64_PC32
    } else {
        kind
    }
}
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
        || name.starts_with(b".rodata..LCPI")
        || name.starts_with(b".rodata..LC")
        || name.starts_with(b".rodata.local.")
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
        || name.starts_with(b".data.rel.ro.DW.ref.")
        || name.starts_with(b".data.rel.ro.local..Lanon.")
        || name.starts_with(b".data.rel.ro.local..L__unnamed_")
        || name.starts_with(b".data.rel.ro.local..Lalloc_")
        || name.starts_with(b".data.rel.ro.local.anon.")
        || name.starts_with(b".data.rel.ro.local.__unnamed_")
        || name.starts_with(b".data.rel.ro.local.__nanorust_alloc.")
}

fn quick_signature(kind_tag: u8, data: &[u8], relas_len: usize, lsda_data: &[u8], lsda_relas_len: usize) -> u64 {
    let mut hasher = FastHasher::default();
    hasher.write_u8(kind_tag);
    hasher.write_u64(data.len() as u64);
    hasher.write_u64(relas_len as u64);
    hasher.write_u64(lsda_data.len() as u64);
    hasher.write_u64(lsda_relas_len as u64);
    let head = data.len().min(16);
    hasher.write(&data[..head]);
    if data.len() > 16 {
        let tail_start = data.len() - 16;
        hasher.write(&data[tail_start..]);
    }
    if !lsda_data.is_empty() {
        let lhead = lsda_data.len().min(16);
        hasher.write(&lsda_data[..lhead]);
    }
    let mut h = hasher.finish();
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^ (h >> 33)
}

#[allow(clippy::too_many_arguments)]
fn relas_equal(
    linker: &Linker,
    global_defs: &[GlobalDef],
    merge: &MergeTable,
    hint: &MergeHint,
    obj_a: u32,
    ra: &[u8],
    obj_b: u32,
    rb: &[u8],
    cand_of: &[Vec<u32>],
    class_of: &[u32],
) -> bool {
    if ra.len() != rb.len() {
        return false;
    }
    if ra.is_empty() {
        return true;
    }
    let ca = ra.as_chunks::<{ elf::RELA_BYTES }>().0;
    let cb = rb.as_chunks::<{ elf::RELA_BYTES }>().0;
    let ma = linker.objects[obj_a as usize].machine;
    let mb = linker.objects[obj_b as usize].machine;
    for (ea, eb) in ca.iter().zip(cb.iter()) {
        let xa = elf::rela_at(ea, 0);
        let xb = elf::rela_at(eb, 0);
        if xa.offset != xb.offset || canonical_reloc_kind(ma, xa.kind) != canonical_reloc_kind(mb, xb.kind) {
            return false;
        }
        if reloc_target(linker, global_defs, merge, hint, obj_a, xa, cand_of, class_of)
            != reloc_target(linker, global_defs, merge, hint, obj_b, xb, cand_of, class_of)
        {
            return false;
        }
    }
    true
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
    if (a.lsda != NONE) != (b.lsda != NONE) {
        return false;
    }
    if a.lsda != NONE {
        if oa.data(a.lsda) != ob.data(b.lsda) {
            return false;
        }
        if !relas_equal(
            linker,
            global_defs,
            merge,
            hint,
            a.object,
            oa.relocations(a.lsda),
            b.object,
            ob.relocations(b.lsda),
            cand_of,
            class_of,
        ) {
            return false;
        }
    }
    relas_equal(
        linker,
        global_defs,
        merge,
        hint,
        a.object,
        oa.relocations(a.section),
        b.object,
        ob.relocations(b.section),
        cand_of,
        class_of,
    )
}

fn shard_groups_from_hashes(items: Vec<(u64, u32)>) -> Vec<Vec<u32>> {
    if items.len() < 2 {
        return Vec::new();
    }
    let workers = crate::par::threads();
    let per_shard: Vec<Vec<Vec<u32>>> = if items.len() >= 4096 && workers > 1 {
        let chunks = (workers * 2).min(items.len().div_ceil(1024)).max(1);
        let step = items.len().div_ceil(chunks);
        let items_ref: &[(u64, u32)] = &items;
        let tiled: Vec<Vec<Vec<(u64, u32)>>> = crate::par::map(chunks, |chunk| {
            let start = chunk * step;
            let end = (start + step).min(items_ref.len());
            let mut counts = [0usize; ICF_SHARDS];
            for &(h, _) in &items_ref[start..end] {
                counts[(h >> 57) as usize] += 1;
            }
            let mut local: Vec<Vec<(u64, u32)>> = counts.iter().map(|&c| Vec::with_capacity(c)).collect();
            for &item in &items_ref[start..end] {
                local[(item.0 >> 57) as usize].push(item);
            }
            local
        });
        let tiled_ref: &[Vec<Vec<(u64, u32)>>] = &tiled;
        crate::par::map(ICF_SHARDS, |shard_idx| {
            let total: usize = tiled_ref.iter().map(|w| w[shard_idx].len()).sum();
            if total < 2 {
                return Vec::new();
            }
            let mut bucket = Vec::with_capacity(total);
            for w in tiled_ref {
                bucket.extend_from_slice(&w[shard_idx]);
            }
            bucket.sort_unstable();
            let mut out = Vec::new();
            let mut i = 0;
            while i < bucket.len() {
                let h = bucket[i].0;
                let mut j = i + 1;
                while j < bucket.len() && bucket[j].0 == h {
                    j += 1;
                }
                if j - i > 1 {
                    let mut group = Vec::with_capacity(j - i);
                    for &(_, idx) in &bucket[i..j] {
                        group.push(idx);
                    }
                    out.push(group);
                }
                i = j;
            }
            out
        })
    } else {
        let mut counts = [0usize; ICF_SHARDS];
        for &(h, _) in &items {
            counts[(h >> 57) as usize] += 1;
        }
        type ShardSlot = (Vec<(u64, u32)>, Vec<Vec<u32>>);
        let mut shards: Vec<ShardSlot> = counts.iter().map(|&c| (Vec::with_capacity(c), Vec::new())).collect();
        for item in items {
            shards[(item.0 >> 57) as usize].0.push(item);
        }
        crate::par::for_each_mut(&mut shards, |_, (bucket, out)| {
            if bucket.len() < 2 {
                return;
            }
            bucket.sort_unstable();
            let mut i = 0;
            while i < bucket.len() {
                let h = bucket[i].0;
                let mut j = i + 1;
                while j < bucket.len() && bucket[j].0 == h {
                    j += 1;
                }
                if j - i > 1 {
                    let mut group = Vec::with_capacity(j - i);
                    for &(_, idx) in &bucket[i..j] {
                        group.push(idx);
                    }
                    out.push(group);
                }
                i = j;
            }
        });
        shards.into_iter().map(|(_, out)| out).collect()
    };
    let total: usize = per_shard.iter().map(Vec::len).sum();
    let mut groups = Vec::with_capacity(total);
    for out in per_shard {
        groups.extend(out);
    }
    groups
}

fn fold_lsdas(
    linker: &Linker,
    global_defs: &[GlobalDef],
    hint: &MergeHint,
    sec_flags: Option<&[Vec<AtomicU8>]>,
    merge: &MergeTable,
    result: &mut IcfMap,
) {
    let obj_count = linker.objects.len();
    let per_object = crate::par::map(obj_count, |object_index| {
        let object = &linker.objects[object_index];
        let flags = sec_flags.map(|sf| &sf[object_index]);
        let mut has_global: Vec<bool> = Vec::new();
        let mut found: Vec<(u32, u32, u64)> = Vec::new();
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
            let excluded = match flags {
                Some(sf) => sf[section_index].load(Ordering::Relaxed) & (SEC_TAKEN | SEC_GLOBAL) != 0,
                None => {
                    if has_global.is_empty() {
                        has_global = vec![false; object.sections.len()];
                        for sym_index in object.first_global..object.symbol_count() {
                            let shndx = object.symbol_shndx(sym_index);
                            if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                                has_global[shndx as usize] = true;
                            }
                        }
                    }
                    has_global[section_index]
                }
            };
            if excluded || result.is_folded(object_index as u32, section_index as u32) {
                continue;
            }
            let data = object.data(section_index as u32);
            let relas = object.relocations(section_index as u32);
            let mut hasher = FastHasher::default();
            hasher.write_u64(data.len() as u64);
            hasher.write(data);
            hasher.write_u64(relas.len() as u64);
            for chunk in relas.as_chunks::<{ elf::RELA_BYTES }>().0 {
                let rela = elf::rela_at(chunk, 0);
                hasher.write_u64(rela.offset);
                hasher.write_u32(rela.kind);
                let (target, addend) = reloc_target(linker, global_defs, merge, hint, object_index as u32, rela, &[], &[]);
                hash_target(&mut hasher, target);
                hasher.write_u64(addend as u64);
            }
            let mut h = hasher.finish();
            h ^= h >> 33;
            h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
            h ^= h >> 33;
            found.push((object_index as u32, section_index as u32, h));
        }
        found
    });
    let total: usize = per_object.iter().map(Vec::len).sum();
    if total < 2 {
        return;
    }
    let mut cands: Vec<(u32, u32)> = Vec::with_capacity(total);
    let mut hashed: Vec<(u64, u32)> = Vec::with_capacity(total);
    for list in per_object {
        for (obj, sec, h) in list {
            let idx = cands.len() as u32;
            cands.push((obj, sec));
            hashed.push((h, idx));
        }
    }
    let groups = shard_groups_from_hashes(hashed);
    if groups.is_empty() {
        return;
    }
    let verified: Vec<Vec<Vec<u32>>> = crate::par::map(groups.len(), |gi| {
        let group = &groups[gi];
        let mut bins: Vec<Vec<u32>> = Vec::new();
        for &idx in group {
            let (obj, sec) = cands[idx as usize];
            let oa = &linker.objects[obj as usize];
            let data = oa.data(sec);
            let relas = oa.relocations(sec);
            let mut matched = false;
            for bin in &mut bins {
                let (rep_obj, rep_sec) = cands[bin[0] as usize];
                let ob = &linker.objects[rep_obj as usize];
                if data == ob.data(rep_sec)
                    && relas_equal(
                        linker,
                        global_defs,
                        merge,
                        hint,
                        obj,
                        relas,
                        rep_obj,
                        ob.relocations(rep_sec),
                        &[],
                        &[],
                    )
                {
                    bin.push(idx);
                    matched = true;
                    break;
                }
            }
            if !matched {
                bins.push(vec![idx]);
            }
        }
        bins.retain(|bin| bin.len() > 1);
        bins
    });
    for bins in verified {
        for bin in bins {
            let (rep_obj, rep_sec) = cands[bin[0] as usize];
            let default_align = linker.objects[rep_obj as usize].sections[rep_sec as usize].align;
            let mut max_align = default_align;
            for &idx in &bin[1..] {
                let (obj, sec) = cands[idx as usize];
                max_align = max_align.max(linker.objects[obj as usize].sections[sec as usize].align);
                result.set_folded(linker, obj, sec, rep_obj, rep_sec);
            }
            result.raise_align(rep_obj, rep_sec, default_align, max_align);
        }
    }
}

#[derive(Clone, Copy)]
struct RefineEdge {
    tag: u64,
    target: u32,
}

#[allow(clippy::too_many_arguments)]
fn verify_group(
    linker: &Linker,
    global_defs: &[GlobalDef],
    merge: &MergeTable,
    hint: &MergeHint,
    candidates: &[Candidate],
    group: &[u32],
    cand_of: &[Vec<u32>],
    class_of: &[u32],
) -> Vec<Vec<u32>> {
    let mut bins: Vec<Vec<u32>> = Vec::new();
    for &idx in group {
        let mut matched = false;
        for bin in &mut bins {
            if sections_equal(
                linker,
                global_defs,
                merge,
                hint,
                candidates[idx as usize],
                candidates[bin[0] as usize],
                cand_of,
                class_of,
            ) {
                bin.push(idx);
                matched = true;
                break;
            }
        }
        if !matched {
            bins.push(vec![idx]);
        }
    }
    bins
}

pub fn fold(linker: &Linker, frames: &mut [EhFrame], mode: Icf, dedup_lsdas: bool, merge: &MergeTable) -> IcfMap {
    let mut result = IcfMap::empty();
    if mode == Icf::None && !dedup_lsdas {
        return result;
    }
    let obj_count = linker.objects.len();
    if obj_count == 0 {
        return result;
    }
    let sec_flags: Vec<Vec<AtomicU8>> = crate::par::map(obj_count, |i| {
        (0..linker.objects[i].sections.len()).map(|_| AtomicU8::new(0)).collect()
    });
    let (global_defs, mut synthetic_bounds) = build_global_defs_and_flags(linker, &sec_flags, mode == Icf::Safe || dedup_lsdas);
    let hint = MergeHint::build(&global_defs, merge);
    if mode == Icf::None {
        fold_lsdas(linker, &global_defs, &hint, None, merge, &mut result);
        return result;
    }
    synthetic_bounds.sort_unstable();
    synthetic_bounds.dedup();
    let lsda_of: Vec<Vec<AtomicU32>> = crate::par::map(obj_count, |i| {
        (0..linker.objects[i].sections.len()).map(|_| AtomicU32::new(NONE)).collect()
    });
    let frames_ref: &[EhFrame] = frames;
    crate::par::for_each(frames_ref.len(), |fi| {
        let frame = &frames_ref[fi];
        let obj = frame.object as usize;
        let object = &linker.objects[obj];
        let table = object.relocations(frame.section);
        let flags = &sec_flags[obj];
        let lsdas = &lsda_of[obj];
        for record in frame.records.iter().filter(|r| r.live && r.cie != NONE && r.target != NONE) {
            let sec = record.target as usize;
            let prev = flags[sec].fetch_or(SEC_FDE_SEEN, Ordering::Relaxed);
            if prev & SEC_FDE_SEEN != 0 {
                flags[sec].fetch_or(SEC_EXCLUDED, Ordering::Relaxed);
                continue;
            }
            if record.relocation_end > record.relocation_first + 1 {
                if record.relocation_end > record.relocation_first + 2 {
                    flags[sec].fetch_or(SEC_EXCLUDED, Ordering::Relaxed);
                    continue;
                }
                let lsda_rela = elf::rela_at(table, (record.relocation_first + 1) as usize);
                if lsda_rela.symbol < object.first_global {
                    let sym = object.symbol(lsda_rela.symbol);
                    if sym.regular() && sym.value == 0 && lsda_rela.addend == 0 {
                        lsdas[sec].store(sym.shndx, Ordering::Relaxed);
                    } else {
                        flags[sec].fetch_or(SEC_EXCLUDED, Ordering::Relaxed);
                    }
                } else {
                    flags[sec].fetch_or(SEC_EXCLUDED, Ordering::Relaxed);
                }
            }
        }
    });
    let need_taken = mode == Icf::Safe || dedup_lsdas;
    let only_lsda_taken = mode != Icf::Safe;
    let global_icf_target: Vec<u64> = if need_taken {
        crate::par::map(global_defs.len(), |id| {
            let def = global_defs[id];
            if def.tag != DEF_SECTION {
                return u64::MAX;
            }
            let target_obj = &linker.objects[def.object as usize];
            let target_header = target_obj.sections[def.section as usize];
            let relevant = if only_lsda_taken {
                target_header.flags & elf::SHF_WRITE == 0 && target_obj.name_starts(def.section, b".gcc_except_table")
            } else {
                target_header.flags & elf::SHF_EXECINSTR != 0
                    || (target_header.flags & elf::SHF_WRITE == 0 && target_obj.name_starts(def.section, b".gcc_except_table"))
            };
            if relevant {
                ((def.object as u64) << 32) | def.section as u64
            } else {
                u64::MAX
            }
        })
    } else {
        Vec::new()
    };
    if need_taken {
        crate::par::for_each(obj_count, |object_index| {
            let object = &linker.objects[object_index];
            let own_flags = &sec_flags[object_index];
            let is_x86 = object.machine == elf::EM_X86_64;
            let first_global = object.first_global;
            let globals = object.globals.as_slice();
            for section_index in 0..object.sections.len() {
                if object.state[section_index] != STATE_LIVE {
                    continue;
                }
                let header = object.sections[section_index];
                if header.flags & elf::SHF_ALLOC == 0 {
                    continue;
                }
                let table = object.relocations(section_index as u32);
                if table.is_empty() {
                    continue;
                }
                let exec = header.flags & elf::SHF_EXECINSTR != 0;
                let data = if exec && is_x86 { object.data(section_index as u32) } else { &[] };
                let is_rodata = !exec && header.flags & elf::SHF_WRITE == 0 && object.name_starts(section_index as u32, b".rodata.");
                for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
                    let rela = elf::rela_at(chunk, 0);
                    if rela.kind == R_X86_64_NONE || rela.kind == R_X86_64_PLT32 {
                        continue;
                    }
                    if exec {
                        if is_x86 {
                            if (rela.kind == R_X86_64_PC32 && direct_branch(data, rela.offset))
                                || (matches!(rela.kind, R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX)
                                    && indirect_got_branch(data, rela.offset))
                            {
                                continue;
                            }
                        } else if matches!(rela.kind, R_AARCH64_CALL26 | R_AARCH64_JUMP26) {
                            continue;
                        }
                    }
                    if rela.symbol == 0 {
                        continue;
                    }
                    if is_rodata && rela.kind == R_X86_64_PC32 && rela.symbol < first_global {
                        let sym = object.symbol(rela.symbol);
                        if sym.regular()
                            && sym.kind() != elf::STT_FUNC
                            && object.sections[sym.shndx as usize].flags & elf::SHF_EXECINSTR != 0
                        {
                            continue;
                        }
                    }
                    if rela.symbol >= first_global {
                        let id = globals[(rela.symbol - first_global) as usize];
                        if id != u32::MAX {
                            let packed = global_icf_target[id as usize];
                            if packed != u64::MAX {
                                let target_obj = (packed >> 32) as usize;
                                let target_sec = packed as u32 as usize;
                                let slot = &sec_flags[target_obj][target_sec];
                                if slot.load(Ordering::Relaxed) & SEC_TAKEN == 0 {
                                    slot.fetch_or(SEC_TAKEN, Ordering::Relaxed);
                                }
                            }
                            continue;
                        }
                    }
                    let shndx = object.symbol_shndx(rela.symbol);
                    if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                        let target_header = object.sections[shndx as usize];
                        let relevant = if only_lsda_taken {
                            target_header.flags & elf::SHF_WRITE == 0 && object.name_starts(shndx, b".gcc_except_table")
                        } else {
                            target_header.flags & elf::SHF_EXECINSTR != 0
                                || (target_header.flags & elf::SHF_WRITE == 0 && object.name_starts(shndx, b".gcc_except_table"))
                        };
                        if relevant {
                            let slot = &own_flags[shndx as usize];
                            if slot.load(Ordering::Relaxed) & SEC_TAKEN == 0 {
                                slot.fetch_or(SEC_TAKEN, Ordering::Relaxed);
                            }
                        }
                    }
                }
            }
        });
    }
    let per_object: Vec<Vec<(Candidate, u64)>> = crate::par::map(obj_count, |object_index| {
        let object = &linker.objects[object_index];
        let flags = &sec_flags[object_index];
        let lsdas = &lsda_of[object_index];
        let mut local = Vec::new();
        for (section_index, header) in object.sections.iter().enumerate() {
            if object.state[section_index] != STATE_LIVE
                || header.kind != elf::SHT_PROGBITS
                || header.size == 0
                || header.flags & elf::SHF_ALLOC == 0
                || header.flags & (elf::SHF_TLS | elf::SHF_GNU_RETAIN) != 0
                || merge.is_merged(object_index as u32, section_index as u32)
            {
                continue;
            }
            let sec_flag = flags[section_index].load(Ordering::Relaxed);
            if sec_flag & SEC_EXCLUDED != 0 {
                continue;
            }
            let is_exec = header.flags & elf::SHF_EXECINSTR != 0;
            let is_write = header.flags & elf::SHF_WRITE != 0;
            if is_exec && (is_write || (mode == Icf::Safe && sec_flag & SEC_TAKEN != 0)) {
                continue;
            }
            let name = object.section_name(section_index as u32);
            if matches!(name, b".init" | b".fini" | b".eh_frame" | b".interp" | b".plt")
                || name.starts_with(b".note")
                || name.starts_with(b".gcc_except_table")
                || (!synthetic_bounds.is_empty() && synthetic_bounds.binary_search(&name).is_ok())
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
                        || (sec_flag & SEC_GLOBAL == 0 && is_pic_jump_table(object, section_index as u32));
                    if !safe {
                        continue;
                    }
                }
                KIND_RODATA
            };
            let lsda = lsdas[section_index].load(Ordering::Relaxed);
            let data = object.data(section_index as u32);
            let relas_len = object.relocations(section_index as u32).len();
            let (lsda_data, lsda_relas_len) = if lsda != NONE {
                (object.data(lsda), object.relocations(lsda).len())
            } else {
                (&[][..], 0)
            };
            let quick = quick_signature(kind_tag, data, relas_len, lsda_data, lsda_relas_len);
            local.push((
                Candidate {
                    object: object_index as u32,
                    section: section_index as u32,
                    lsda,
                    kind_tag,
                },
                quick,
            ));
        }
        local
    });
    let total_cands: usize = per_object.iter().map(Vec::len).sum();
    if total_cands >= 2 {
        let mut all_cands: Vec<Candidate> = Vec::with_capacity(total_cands);
        let mut quick_items: Vec<(u64, u32)> = Vec::with_capacity(total_cands);
        for list in per_object {
            for (cand, qh) in list {
                let idx = all_cands.len() as u32;
                all_cands.push(cand);
                quick_items.push((qh, idx));
            }
        }
        let quick_groups = shard_groups_from_hashes(quick_items);
        let surviving_count: usize = quick_groups.iter().map(Vec::len).sum();
        if surviving_count >= 2 {
            let mut candidates: Vec<Candidate> = Vec::with_capacity(surviving_count);
            for group in quick_groups {
                for idx in group {
                    candidates.push(all_cands[idx as usize]);
                }
            }
            drop(all_cands);
            candidates.sort_unstable_by_key(|c| (c.object, c.section));
            let mut cand_of: Vec<Vec<u32>> = vec![Vec::new(); obj_count];
            for (ci, cand) in candidates.iter().enumerate() {
                let row = &mut cand_of[cand.object as usize];
                if row.is_empty() {
                    row.resize(linker.objects[cand.object as usize].sections.len(), u32::MAX);
                }
                row[cand.section as usize] = ci as u32;
            }
            let cand_count = candidates.len();
            let stage2: Vec<(u64, bool)> = crate::par::map(cand_count, |ci| {
                let cand = candidates[ci];
                let object = &linker.objects[cand.object as usize];
                let mut hasher = FastHasher::default();
                hasher.write_u8(cand.kind_tag);
                let data = object.data(cand.section);
                hasher.write_u64(data.len() as u64);
                hasher.write(data);
                let mut has_cand_reloc = false;
                if cand.lsda != NONE {
                    let lsda_data = object.data(cand.lsda);
                    hasher.write_u8(1);
                    hasher.write_u64(lsda_data.len() as u64);
                    hasher.write(lsda_data);
                    let lsda_relas = object.relocations(cand.lsda);
                    hasher.write_u64(lsda_relas.len() as u64);
                    for chunk in lsda_relas.as_chunks::<{ elf::RELA_BYTES }>().0 {
                        let rela = elf::rela_at(chunk, 0);
                        hasher.write_u64(rela.offset);
                        hasher.write_u32(canonical_reloc_kind(object.machine, rela.kind));
                        let (target, addend) = reloc_target(linker, &global_defs, merge, &hint, cand.object, rela, &cand_of, &[]);
                        if matches!(target, RelocTarget::Candidate { .. }) {
                            has_cand_reloc = true;
                        }
                        hash_target(&mut hasher, target);
                        hasher.write_u64(addend as u64);
                    }
                } else {
                    hasher.write_u8(0);
                }
                let table = object.relocations(cand.section);
                hasher.write_u64(table.len() as u64);
                for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
                    let rela = elf::rela_at(chunk, 0);
                    hasher.write_u64(rela.offset);
                    hasher.write_u32(canonical_reloc_kind(object.machine, rela.kind));
                    let (target, addend) = reloc_target(linker, &global_defs, merge, &hint, cand.object, rela, &cand_of, &[]);
                    if matches!(target, RelocTarget::Candidate { .. }) {
                        has_cand_reloc = true;
                    }
                    hash_target(&mut hasher, target);
                    hasher.write_u64(addend as u64);
                }
                let mut h = hasher.finish();
                h ^= h >> 33;
                h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
                h ^= h >> 33;
                (h, has_cand_reloc)
            });
            let full_items: Vec<(u64, u32)> = stage2.iter().enumerate().map(|(i, &(h, _))| (h, i as u32)).collect();
            let initial_groups = shard_groups_from_hashes(full_items);
            let mut static_groups: Vec<Vec<u32>> = Vec::new();
            let mut refine_groups: Vec<Vec<u32>> = Vec::new();
            for group in initial_groups {
                if group.iter().any(|&ci| stage2[ci as usize].1) {
                    refine_groups.push(group);
                } else {
                    static_groups.push(group);
                }
            }
            const SINGLETON_BIT: u32 = 0x8000_0000;
            let mut class_of: Vec<u32> = (0..cand_count as u32).map(|ci| SINGLETON_BIT | ci).collect();
            let mut final_groups: Vec<Vec<u32>> = Vec::new();
            if !static_groups.is_empty() {
                let verified_static: Vec<Vec<Vec<u32>>> = crate::par::map(static_groups.len(), |gi| {
                    verify_group(linker, &global_defs, merge, &hint, &candidates, &static_groups[gi], &cand_of, &[])
                });
                let mut next_class = 0u32;
                for bins in verified_static {
                    for bin in bins {
                        if bin.len() > 1 {
                            let cid = next_class;
                            next_class += 1;
                            for &ci in &bin {
                                class_of[ci as usize] = cid;
                            }
                            final_groups.push(bin);
                        }
                    }
                }
            }
            if !refine_groups.is_empty() {
                let mut next_class = final_groups.len() as u32;
                let mut refine_members: Vec<u32> = Vec::new();
                for group in &refine_groups {
                    let cid = next_class;
                    next_class += 1;
                    for &ci in group {
                        class_of[ci as usize] = cid;
                        refine_members.push(ci);
                    }
                }
                let mut member_slot: Vec<u32> = vec![u32::MAX; cand_count];
                for (slot, &ci) in refine_members.iter().enumerate() {
                    member_slot[ci as usize] = slot as u32;
                }
                let extracted: Vec<Vec<RefineEdge>> = crate::par::map(refine_members.len(), |slot| {
                    let cand = candidates[refine_members[slot] as usize];
                    let object = &linker.objects[cand.object as usize];
                    let mut edges = Vec::new();
                    let mut push_relas = |is_lsda: u8, table: &[u8]| {
                        for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
                            let rela = elf::rela_at(chunk, 0);
                            if merged_reloc(linker, &global_defs, merge, &hint, cand.object, rela).is_some() {
                                continue;
                            }
                            if rela.symbol == 0 {
                                continue;
                            }
                            let target = if let Some(id) = object.global(rela.symbol)
                                && id != u32::MAX
                            {
                                let def = global_defs[id as usize];
                                if def.tag == DEF_SECTION {
                                    let cid = lookup_cand(&cand_of, def.object, def.section);
                                    if cid != u32::MAX { Some((cid, def.value)) } else { None }
                                } else {
                                    None
                                }
                            } else {
                                let (shndx, value) = object.symbol_shndx_value(rela.symbol);
                                if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                                    let cid = lookup_cand(&cand_of, cand.object, shndx);
                                    if cid != u32::MAX { Some((cid, value)) } else { None }
                                } else {
                                    None
                                }
                            };
                            if let Some((target_cid, target_offset)) = target {
                                let mut h = FastHasher::default();
                                h.write_u8(is_lsda);
                                h.write_u64(rela.offset);
                                h.write_u32(canonical_reloc_kind(object.machine, rela.kind));
                                h.write_u64(target_offset);
                                h.write_u64(rela.addend as u64);
                                edges.push(RefineEdge {
                                    tag: h.finish(),
                                    target: target_cid,
                                });
                            }
                        }
                    };
                    if cand.lsda != NONE {
                        push_relas(1, object.relocations(cand.lsda));
                    }
                    push_relas(0, object.relocations(cand.section));
                    edges
                });
                let total_edges: usize = extracted.iter().map(Vec::len).sum();
                let mut edge_offsets: Vec<u32> = Vec::with_capacity(refine_members.len() + 1);
                let mut flat_edges: Vec<RefineEdge> = Vec::with_capacity(total_edges);
                edge_offsets.push(0);
                for edges in extracted {
                    flat_edges.extend_from_slice(&edges);
                    edge_offsets.push(flat_edges.len() as u32);
                }
                let mut dirty_gen: Vec<u32> = vec![1; next_class as usize];
                let mut cur_gen = 1u32;
                let mut groups = refine_groups;
                for round in 0..REFINE_ROUNDS_MAX {
                    let prev_gen = cur_gen;
                    let class_ref = &class_of;
                    let dirty_ref = &dirty_gen;
                    let member_slot_ref = &member_slot;
                    let offsets_ref = &edge_offsets;
                    let edges_ref = &flat_edges;
                    let splits: Vec<Option<Vec<Vec<u32>>>> = crate::par::map(groups.len(), |gi| {
                        let group = &groups[gi];
                        if round > 0 {
                            let mut any_dirty = false;
                            'outer: for &ci in group {
                                let slot = member_slot_ref[ci as usize] as usize;
                                let e0 = offsets_ref[slot] as usize;
                                let e1 = offsets_ref[slot + 1] as usize;
                                for edge in &edges_ref[e0..e1] {
                                    let tc = class_ref[edge.target as usize] as usize;
                                    if tc < dirty_ref.len() && dirty_ref[tc] == prev_gen {
                                        any_dirty = true;
                                        break 'outer;
                                    }
                                }
                            }
                            if !any_dirty {
                                return None;
                            }
                        }
                        let mut scored: Vec<(u64, u32)> = Vec::with_capacity(group.len());
                        for &ci in group {
                            let slot = member_slot_ref[ci as usize] as usize;
                            let e0 = offsets_ref[slot] as usize;
                            let e1 = offsets_ref[slot + 1] as usize;
                            let mut hasher = FastHasher::default();
                            for edge in &edges_ref[e0..e1] {
                                hasher.write_u64(edge.tag);
                                hasher.write_u32(class_ref[edge.target as usize]);
                            }
                            scored.push((hasher.finish(), ci));
                        }
                        scored.sort_unstable();
                        let first_h = scored[0].0;
                        if scored[scored.len() - 1].0 == first_h {
                            return None;
                        }
                        let mut parts = Vec::new();
                        let mut i = 0;
                        while i < scored.len() {
                            let h = scored[i].0;
                            let mut j = i + 1;
                            while j < scored.len() && scored[j].0 == h {
                                j += 1;
                            }
                            let mut sub = Vec::with_capacity(j - i);
                            for &(_, ci) in &scored[i..j] {
                                sub.push(ci);
                            }
                            parts.push(sub);
                            i = j;
                        }
                        Some(parts)
                    });
                    cur_gen += 1;
                    let mut changed = false;
                    let mut next_groups: Vec<Vec<u32>> = Vec::with_capacity(groups.len());
                    for (group, split) in groups.into_iter().zip(splits) {
                        match split {
                            None => next_groups.push(group),
                            Some(parts) => {
                                changed = true;
                                let old_cid = class_of[group[0] as usize];
                                if (old_cid as usize) < dirty_gen.len() {
                                    dirty_gen[old_cid as usize] = cur_gen;
                                }
                                let mut first_multi = true;
                                for part in parts {
                                    if part.len() == 1 {
                                        let ci = part[0];
                                        class_of[ci as usize] = SINGLETON_BIT | ci;
                                    } else if first_multi {
                                        first_multi = false;
                                        for &ci in &part {
                                            class_of[ci as usize] = old_cid;
                                        }
                                        next_groups.push(part);
                                    } else {
                                        let new_cid = dirty_gen.len() as u32;
                                        dirty_gen.push(cur_gen);
                                        for &ci in &part {
                                            class_of[ci as usize] = new_cid;
                                        }
                                        next_groups.push(part);
                                    }
                                }
                            }
                        }
                    }
                    groups = next_groups;
                    if !changed || groups.is_empty() {
                        break;
                    }
                }
                for _ in 0..4 {
                    if groups.is_empty() {
                        break;
                    }
                    let class_ref = &class_of;
                    let checked: Vec<Vec<Vec<u32>>> = crate::par::map(groups.len(), |gi| {
                        verify_group(linker, &global_defs, merge, &hint, &candidates, &groups[gi], &cand_of, class_ref)
                    });
                    let mut split = false;
                    let mut verified = Vec::with_capacity(groups.len());
                    for bins in checked {
                        if bins.len() > 1 {
                            split = true;
                            for bin in bins {
                                if bin.len() == 1 {
                                    let ci = bin[0];
                                    class_of[ci as usize] = SINGLETON_BIT | ci;
                                } else {
                                    let new_cid = dirty_gen.len() as u32;
                                    dirty_gen.push(cur_gen);
                                    for &ci in &bin {
                                        class_of[ci as usize] = new_cid;
                                    }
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
                final_groups.extend(groups);
            }
            let mut any_folded = false;
            for group in final_groups {
                let rep = candidates[group[0] as usize];
                let default_align = linker.objects[rep.object as usize].sections[rep.section as usize].align;
                let mut max_align = default_align;
                for &member in &group[1..] {
                    let cand = candidates[member as usize];
                    max_align = max_align.max(linker.objects[cand.object as usize].sections[cand.section as usize].align);
                    result.set_folded(linker, cand.object, cand.section, rep.object, rep.section);
                    if cand.lsda != NONE
                        && rep.lsda != NONE
                        && sec_flags[cand.object as usize][cand.lsda as usize].load(Ordering::Relaxed)
                            & (SEC_TAKEN | SEC_GLOBAL | SEC_EXCLUDED)
                            == 0
                    {
                        result.set_folded(linker, cand.object, cand.lsda, rep.object, rep.lsda);
                    }
                    any_folded = true;
                }
                result.raise_align(rep.object, rep.section, default_align, max_align);
            }
            if any_folded {
                ehframe::drop_folded(frames, &result.folded);
            }
        }
    }
    fold_lsdas(linker, &global_defs, &hint, Some(&sec_flags), merge, &mut result);
    result
}
