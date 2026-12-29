use crate::args::Icf;
use crate::ehframe::{self, EhFrame, NONE};
use crate::elf;
use crate::input::STATE_LIVE;
use crate::merge::MergeTable;
use crate::resolve::{EXPORT, Linker, State};
use crate::{FastHasher, FastMap};
use nanorust_index::DenseBitSet;
use std::hash::Hasher;
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicU64, Ordering};

const R_X86_64_NONE: u32 = 0;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_PLT32: u32 = 4;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;
const R_AARCH64_PREL32: u32 = 261;
const R_AARCH64_TSTBR14: u32 = 279;
const R_AARCH64_CONDBR19: u32 = 280;
const R_AARCH64_JUMP26: u32 = 282;
const R_AARCH64_CALL26: u32 = 283;
const REFINE_ROUNDS_MAX: usize = 16;
const ICF_SHARDS: usize = 256;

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
const SEC_GLOBAL: u8 = 4;
const SEC_FDE_SEEN: u8 = 8;
const SEC_EH_LSDA: u8 = 16;

#[inline]
fn bit_is_set(bits: &[AtomicU64], flat: usize) -> bool {
    (bits[flat >> 6].load(Ordering::Relaxed) >> (flat & 63)) & 1 != 0
}

#[inline]
fn set_bit(bits: &[AtomicU64], flat: usize) {
    let word = &bits[flat >> 6];
    let mask = 1u64 << (flat & 63);
    if word.load(Ordering::Relaxed) & mask == 0 {
        word.fetch_or(mask, Ordering::Relaxed);
    }
}

#[inline]
fn quick_lsda_sig(data: &[u8], relas: &[u8]) -> u64 {
    let mut hasher = FastHasher::default();
    hasher.write_usize(data.len());
    hasher.write_usize(relas.len());
    let head = data.len().min(16);
    hasher.write(&data[..head]);
    if data.len() > 16 {
        hasher.write(&data[data.len() - 16..]);
    }
    let mut h = hasher.finish();
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^ (h >> 33)
}

#[derive(Default)]
pub struct IcfMap {
    pub sec_base: Vec<usize>,
    pub folded: Vec<u64>,
    pub shared: DenseBitSet<usize>,
    pub folded_list: Vec<(u32, u32, u32, u32)>,
    pub align: FastMap<(u32, u32), u64>,
}

impl IcfMap {
    pub fn empty() -> IcfMap {
        IcfMap::default()
    }

    fn set_folded(&mut self, sec_base: &[usize], total_sections: usize, obj: u32, sec: u32, rep_obj: u32, rep_sec: u32) {
        if self.folded.is_empty() {
            self.sec_base = sec_base.to_vec();
            self.folded = vec![0u64; total_sections];
            self.shared = DenseBitSet::new_empty(total_sections);
        }
        let slot = self.sec_base[obj as usize] + sec as usize;
        let rep_slot = self.sec_base[rep_obj as usize] + rep_sec as usize;
        if self.folded[slot] == 0 {
            self.folded_list.push((obj, sec, rep_obj, rep_sec));
        }
        self.folded[slot] = ((rep_obj as u64) << 32) | (rep_sec as u64 + 1);
        self.shared.insert(slot);
        self.shared.insert(rep_slot);
    }

    fn raise_align(&mut self, obj: u32, sec: u32, default: u64, align: u64) {
        if align > default {
            let slot = self.align.entry((obj, sec)).or_insert(default);
            *slot = (*slot).max(align);
        }
    }

    #[inline]
    pub fn is_folded(&self, object: u32, section: u32) -> bool {
        if self.folded.is_empty() {
            return false;
        }
        self.folded[self.sec_base[object as usize] + section as usize] != 0
    }

    #[inline]
    pub fn is_shared(&self, object: u32, section: u32) -> bool {
        if self.shared.domain_size() == 0 {
            return false;
        }
        self.shared.contains(self.sec_base[object as usize] + section as usize)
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
        object: 0,
        section: 0,
        value: 0,
        tag: DEF_NONE,
    };
}

fn build_global_defs_and_flags<'a>(
    linker: &'a Linker<'a>,
    sec_base: &[usize],
    sec_flags: &[AtomicU8],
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
                            let target = &sec_flags[sec_base[object as usize] + shndx as usize];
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
    object_has: DenseBitSet<usize>,
}

impl MergeHint {
    fn build(global_defs: &[GlobalDef], merge: &MergeTable) -> MergeHint {
        let mut object_has = DenseBitSet::new_empty(merge.object_has.len());
        for (object, &has) in merge.object_has.iter().enumerate() {
            if has {
                object_has.insert(object);
            }
        }
        let any = !object_has.is_empty();
        let any_global = any
            && global_defs
                .iter()
                .any(|def| def.tag == DEF_SECTION && object_has.contains(def.object as usize) && merge.is_merged(def.object, def.section));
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
            && hint.object_has.contains(def.object as usize)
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
    if !hint.object_has.contains(object_index as usize) {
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
fn lookup_cand(sec_base: &[usize], cand_of: &[u32], object: u32, section: u32) -> u32 {
    if cand_of.is_empty() {
        u32::MAX
    } else {
        let raw = cand_of[sec_base[object as usize] + section as usize];
        if raw == 0 { u32::MAX } else { raw - 1 }
    }
}

#[allow(clippy::too_many_arguments)]
fn reloc_target(
    linker: &Linker,
    global_defs: &[GlobalDef],
    merge: &MergeTable,
    hint: &MergeHint,
    object_index: u32,
    rela: elf::Rela,
    sec_base: &[usize],
    cand_of: &[u32],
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
                let cid = lookup_cand(sec_base, cand_of, def.object, def.section);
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
        let cid = lookup_cand(sec_base, cand_of, object_index, shndx);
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

fn read_uleb128(data: &[u8], pos: &mut usize) -> Option<u32> {
    let mut result = 0u32;
    let mut shift = 0u32;
    while *pos < data.len() {
        let byte = data[*pos];
        *pos += 1;
        if shift < 32 {
            result |= u32::from(byte & 0x7f) << shift;
        }
        if byte & 0x80 == 0 {
            return Some(result);
        }
        shift += 7;
    }
    None
}

fn is_pic_jump_table(object: &crate::input::Object, section_index: u32) -> bool {
    let table = object.relocations(section_index);
    if table.is_empty() {
        return false;
    }
    let expected = if object.machine == elf::EM_X86_64 {
        R_X86_64_PC32
    } else {
        R_AARCH64_PREL32
    };
    for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
        let rela = elf::rela_at(chunk, 0);
        if rela.kind != expected {
            return false;
        }
    }
    true
}

#[inline]
fn is_drop_glue_name(name: &[u8]) -> bool {
    let sym = name
        .strip_prefix(b".text.unlikely.")
        .or_else(|| name.strip_prefix(b".text.cold."))
        .or_else(|| name.strip_prefix(b".text.hot."))
        .or_else(|| name.strip_prefix(b".text."));
    let Some(sym) = sym else {
        return false;
    };
    if let Some(rest) = sym.strip_prefix(b"_RINvNtCs") {
        let mut i = 0usize;
        while i < rest.len() && rest[i].is_ascii_alphanumeric() {
            i += 1;
        }
        return i > 0 && (rest[i..].starts_with(b"_4core3ptr9drop_glue") || rest[i..].starts_with(b"_4core3ptr13drop_in_place"));
    }
    sym.starts_with(b"_ZN4core3ptr") && sym.windows(13).any(|w| w == b"drop_in_place")
}

#[inline]
fn is_panic_format_name(name: &[u8]) -> bool {
    let sym = name
        .strip_prefix(b".text.unlikely.")
        .or_else(|| name.strip_prefix(b".text.cold."))
        .or_else(|| name.strip_prefix(b".text."));
    let Some(sym) = sym else {
        return false;
    };
    if sym.windows(9).any(|w| w == b"panic_fmt") {
        return true;
    }
    if sym.windows(13).any(|w| w == b"assert_failed") {
        return true;
    }
    if sym
        .windows(16)
        .any(|w| w == b"panic_bounds_chk" || w == b"panic_const_add_" || w == b"panic_const_sub_" || w == b"panic_const_mul_")
    {
        return true;
    }
    sym.windows(10).any(|w| w == b"expect_err" || w == b"unwrap_err")
        || sym.windows(13).any(|w| w == b"unwrap_failed" || w == b"expect_failed")
        || sym.windows(14).any(|w| w == b"panic_nounwind" || w == b"panic_explicit")
        || sym.windows(11).any(|w| w == b"panic_cold_")
}

#[inline]
fn is_safe_text_shim_name(name: &[u8]) -> bool {
    let sym = name
        .strip_prefix(b".text.unlikely.")
        .or_else(|| name.strip_prefix(b".text.cold."))
        .or_else(|| name.strip_prefix(b".text.hot."))
        .or_else(|| name.strip_prefix(b".text."));
    let Some(sym) = sym else {
        return false;
    };
    if sym.starts_with(b"_RNS") {
        return true;
    }
    if sym.windows(12).any(|w| w == b"3fmt5Debug3f" || w == b"drop_box_raw")
        || sym.windows(14).any(|w| w == b"3fmt7Display3f")
        || sym.windows(15).any(|w| w == b"4drop4Drop4drop")
        || sym.windows(19).any(|w| w == b"3fmt5Write9write_fm")
        || sym.windows(19).any(|w| w == b"3fmt5Write9write_st")
        || sym.windows(20).any(|w| w == b"3fmt5Write10write_ch")
        || sym.windows(17).any(|w| w == b"default_write_fmt")
    {
        return true;
    }
    if sym.windows(12).any(|w| w == b"5error5Error")
        && (sym.windows(6).any(|w| w == b"5cause")
            || sym.windows(7).any(|w| w == b"6source")
            || sym.windows(8).any(|w| w == b"7provide")
            || sym.windows(13).any(|w| w == b"11description"))
    {
        return true;
    }
    if sym.windows(9).any(|w| w == b"2io5write")
        && (sym.windows(6).any(|w| w == b"5flush")
            || sym.windows(19).any(|w| w == b"17is_write_vectored")
            || sym.windows(10).any(|w| w == b"9write_fmt"))
    {
        return true;
    }
    false
}

fn is_safe_rodata_name(name: &[u8]) -> bool {
    let Some(rest) = name.strip_prefix(b".rodata.") else {
        return false;
    };
    rest.starts_with(b".L")
        || rest.starts_with(b"local.")
        || rest.starts_with(b"anon.")
        || rest.starts_with(b"alloc_")
        || rest.starts_with(b"__unnamed_")
        || rest.starts_with(b"__nanorust_")
        || rest.starts_with(b"switch.table")
        || rest.starts_with(b"const.")
        || rest.starts_with(b"unlikely.")
        || rest.starts_with(b"cst")
        || rest.starts_with(b"str")
}

#[inline]
fn is_safe_relro_name(name: &[u8]) -> bool {
    let Some(rest) = name.strip_prefix(b".data.rel.ro.") else {
        return false;
    };
    let rest = rest.strip_prefix(b"local.").unwrap_or(rest);
    rest.starts_with(b".L")
        || rest.starts_with(b"anon.")
        || rest.starts_with(b"alloc_")
        || rest.starts_with(b"__unnamed_")
        || rest.starts_with(b"__nanorust_")
        || rest.starts_with(b"vtable.")
        || rest.starts_with(b"__vtable")
        || rest.starts_with(b"DW.ref.")
}

#[inline]
fn quick_signature(machine: u16, kind_tag: u8, data: &[u8], relas: &[u8], lsda_data: &[u8], lsda_relas_len: usize) -> u64 {
    let mut hasher = FastHasher::default();
    hasher.write_u8(kind_tag);
    hasher.write_u64(data.len() as u64);
    hasher.write_u64(relas.len() as u64);
    hasher.write_u64(lsda_data.len() as u64);
    hasher.write_u64(lsda_relas_len as u64);
    if data.len() <= 64 {
        hasher.write(data);
    } else {
        hasher.write(&data[..16]);
        let q1 = data.len() / 4;
        hasher.write(&data[q1..q1 + 8]);
        let mid = data.len() / 2 - 8;
        hasher.write(&data[mid..mid + 16]);
        let q3 = (data.len() * 3) / 4 - 8;
        hasher.write(&data[q3..q3 + 8]);
        hasher.write(&data[data.len() - 16..]);
    }
    if relas.len() >= elf::RELA_BYTES {
        let first = elf::rela_at(relas, 0);
        hasher.write_u64(first.offset);
        hasher.write_u32(canonical_reloc_kind(machine, first.kind));
        let count = relas.len() / elf::RELA_BYTES;
        if count > 2 {
            let mid_r = elf::rela_at(relas, count / 2);
            hasher.write_u64(mid_r.offset);
            hasher.write_u32(canonical_reloc_kind(machine, mid_r.kind));
        }
        if count > 1 {
            let last = elf::rela_at(relas, count - 1);
            hasher.write_u64(last.offset);
            hasher.write_u32(canonical_reloc_kind(machine, last.kind));
        }
    }
    if !lsda_data.is_empty() {
        let lhead = lsda_data.len().min(32);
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
    sec_base: &[usize],
    cand_of: &[u32],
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
        if reloc_target(linker, global_defs, merge, hint, obj_a, xa, sec_base, cand_of, class_of)
            != reloc_target(linker, global_defs, merge, hint, obj_b, xb, sec_base, cand_of, class_of)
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
    sec_base: &[usize],
    cand_of: &[u32],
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
            sec_base,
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
        sec_base,
        cand_of,
        class_of,
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PairCmp {
    NotEqual,
    EqualStatic,
    EqualDynamic,
}

#[allow(clippy::too_many_arguments)]
fn relas_compare_pair(
    linker: &Linker,
    global_defs: &[GlobalDef],
    merge: &MergeTable,
    hint: &MergeHint,
    obj_a: u32,
    ra: &[u8],
    obj_b: u32,
    rb: &[u8],
    sec_base: &[usize],
    cand_of: &[u32],
    class_of: &[u32],
) -> PairCmp {
    if ra.len() != rb.len() {
        return PairCmp::NotEqual;
    }
    if ra.is_empty() {
        return PairCmp::EqualStatic;
    }
    let ca = ra.as_chunks::<{ elf::RELA_BYTES }>().0;
    let cb = rb.as_chunks::<{ elf::RELA_BYTES }>().0;
    let ma = linker.objects[obj_a as usize].machine;
    let mb = linker.objects[obj_b as usize].machine;
    let mut dynamic = false;
    for (ea, eb) in ca.iter().zip(cb.iter()) {
        let xa = elf::rela_at(ea, 0);
        let xb = elf::rela_at(eb, 0);
        if xa.offset != xb.offset || canonical_reloc_kind(ma, xa.kind) != canonical_reloc_kind(mb, xb.kind) {
            return PairCmp::NotEqual;
        }
        let ta = reloc_target(linker, global_defs, merge, hint, obj_a, xa, sec_base, cand_of, class_of);
        let tb = reloc_target(linker, global_defs, merge, hint, obj_b, xb, sec_base, cand_of, class_of);
        if ta != tb {
            return PairCmp::NotEqual;
        }
        if matches!(ta.0, RelocTarget::Candidate { .. }) {
            dynamic = true;
        }
    }
    if dynamic { PairCmp::EqualDynamic } else { PairCmp::EqualStatic }
}

#[allow(clippy::too_many_arguments)]
fn sections_compare_pair(
    linker: &Linker,
    global_defs: &[GlobalDef],
    merge: &MergeTable,
    hint: &MergeHint,
    a: Candidate,
    b: Candidate,
    sec_base: &[usize],
    cand_of: &[u32],
    class_of: &[u32],
) -> PairCmp {
    if a.kind_tag != b.kind_tag {
        return PairCmp::NotEqual;
    }
    let oa = &linker.objects[a.object as usize];
    let ob = &linker.objects[b.object as usize];
    if oa.data(a.section) != ob.data(b.section) {
        return PairCmp::NotEqual;
    }
    if (a.lsda != NONE) != (b.lsda != NONE) {
        return PairCmp::NotEqual;
    }
    let mut dynamic = false;
    if a.lsda != NONE {
        if oa.data(a.lsda) != ob.data(b.lsda) {
            return PairCmp::NotEqual;
        }
        match relas_compare_pair(
            linker,
            global_defs,
            merge,
            hint,
            a.object,
            oa.relocations(a.lsda),
            b.object,
            ob.relocations(b.lsda),
            sec_base,
            cand_of,
            class_of,
        ) {
            PairCmp::NotEqual => return PairCmp::NotEqual,
            PairCmp::EqualDynamic => dynamic = true,
            PairCmp::EqualStatic => {}
        }
    }
    match relas_compare_pair(
        linker,
        global_defs,
        merge,
        hint,
        a.object,
        oa.relocations(a.section),
        b.object,
        ob.relocations(b.section),
        sec_base,
        cand_of,
        class_of,
    ) {
        PairCmp::NotEqual => PairCmp::NotEqual,
        PairCmp::EqualDynamic => PairCmp::EqualDynamic,
        PairCmp::EqualStatic => {
            if dynamic {
                PairCmp::EqualDynamic
            } else {
                PairCmp::EqualStatic
            }
        }
    }
}

struct FlatGroups {
    items: Vec<u32>,
    starts: Vec<u32>,
}

impl FlatGroups {
    fn empty() -> FlatGroups {
        FlatGroups {
            items: Vec::new(),
            starts: vec![0],
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.starts.len().saturating_sub(1)
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    fn group(&self, index: usize) -> &[u32] {
        let s = self.starts[index] as usize;
        let e = self.starts[index + 1] as usize;
        &self.items[s..e]
    }
}

fn shard_groups_from_hashes(mut items: Vec<(u64, u32)>) -> FlatGroups {
    if items.len() < 2 {
        return FlatGroups::empty();
    }
    let workers = crate::par::threads();
    if items.len() < 4096 || workers <= 1 {
        items.sort_unstable();
        let mut flat_items = Vec::new();
        let mut starts = Vec::new();
        starts.push(0u32);
        let mut i = 0usize;
        while i < items.len() {
            let h = items[i].0;
            let mut j = i + 1;
            while j < items.len() && items[j].0 == h {
                j += 1;
            }
            if j - i > 1 {
                for &(_, idx) in &items[i..j] {
                    flat_items.push(idx);
                }
                starts.push(flat_items.len() as u32);
            }
            i = j;
        }
        return FlatGroups { items: flat_items, starts };
    }
    let target_chunks = (workers * 4).min(items.len().div_ceil(1024)).max(1);
    let step = items.len().div_ceil(target_chunks).max(1);
    let chunks = items.len().div_ceil(step);
    let items_ref: &[(u64, u32)] = &items;
    let chunk_data = crate::par::map_work_steal(chunks, |chunk| {
        let start = (chunk * step).min(items_ref.len());
        let end = (start + step).min(items_ref.len());
        let slice = &items_ref[start..end];
        let mut counts = [0u32; ICF_SHARDS];
        for &(h, _) in slice {
            counts[(h >> 56) as usize] += 1;
        }
        let mut offsets = [0usize; ICF_SHARDS];
        let mut acc = 0usize;
        for s in 0..ICF_SHARDS {
            offsets[s] = acc;
            acc += counts[s] as usize;
        }
        let mut flat: Vec<std::mem::MaybeUninit<(u64, u32)>> = Vec::with_capacity(slice.len());
        unsafe {
            flat.set_len(slice.len());
        }
        for &item in slice {
            let s = (item.0 >> 56) as usize;
            let pos = offsets[s];
            offsets[s] = pos + 1;
            flat[pos].write(item);
        }
        let ptr = flat.as_mut_ptr() as *mut (u64, u32);
        let cap = flat.capacity();
        let len = flat.len();
        std::mem::forget(flat);
        let flat: Vec<(u64, u32)> = unsafe { Vec::from_raw_parts(ptr, len, cap) };
        (counts, flat)
    });
    let mut chunk_starts: Vec<[usize; ICF_SHARDS]> = Vec::with_capacity(chunks);
    for (counts, _) in &chunk_data {
        let mut st = [0usize; ICF_SHARDS];
        let mut acc = 0usize;
        for s in 0..ICF_SHARDS {
            st[s] = acc;
            acc += counts[s] as usize;
        }
        chunk_starts.push(st);
    }
    let shard_weights: Vec<u64> = (0..ICF_SHARDS).map(|s| chunk_data.iter().map(|(c, _)| c[s] as u64).sum()).collect();
    let per_shard: Vec<(Vec<u32>, Vec<u32>)> = crate::par::map_work_steal_lpt(&shard_weights, |shard_idx| {
        let total: usize = chunk_data.iter().map(|(c, _)| c[shard_idx] as usize).sum();
        if total < 2 {
            return (Vec::new(), Vec::new());
        }
        let mut bucket = Vec::with_capacity(total);
        for (c_idx, (counts, flat)) in chunk_data.iter().enumerate() {
            let len = counts[shard_idx] as usize;
            if len == 0 {
                continue;
            }
            let st = chunk_starts[c_idx][shard_idx];
            bucket.extend_from_slice(&flat[st..st + len]);
        }
        bucket.sort_unstable();
        let mut flat_items = Vec::new();
        let mut lens = Vec::new();
        let mut i = 0;
        while i < bucket.len() {
            let h = bucket[i].0;
            let mut j = i + 1;
            while j < bucket.len() && bucket[j].0 == h {
                j += 1;
            }
            if j - i > 1 {
                for &(_, idx) in &bucket[i..j] {
                    flat_items.push(idx);
                }
                lens.push((j - i) as u32);
            }
            i = j;
        }
        (flat_items, lens)
    });
    let total_items: usize = per_shard.iter().map(|(it, _)| it.len()).sum();
    let total_groups: usize = per_shard.iter().map(|(_, ln)| ln.len()).sum();
    let mut flat_items = Vec::with_capacity(total_items);
    let mut starts = Vec::with_capacity(total_groups + 1);
    starts.push(0);
    for (it, ln) in per_shard {
        flat_items.extend_from_slice(&it);
        for len in ln {
            let prev = *starts.last().unwrap();
            starts.push(prev + len);
        }
    }
    FlatGroups { items: flat_items, starts }
}

#[allow(clippy::too_many_arguments)]
fn fold_lsdas(
    linker: &Linker,
    global_defs: &[GlobalDef],
    hint: &MergeHint,
    sec_base: &[usize],
    total_sections: usize,
    sec_flags: Option<&[AtomicU8]>,
    taken_bits: Option<&[AtomicU64]>,
    skip_direct: bool,
    merge: &MergeTable,
    result: &mut IcfMap,
) {
    let _ = skip_direct;
    let obj_weights: Vec<u64> = linker.objects.iter().map(|object| object.sections.len() as u64).collect();
    let per_object = crate::par::map_work_steal_lpt(&obj_weights, |object_index| {
        let object = &linker.objects[object_index];
        let base = sec_base[object_index];
        let flags = sec_flags.map(|sf| &sf[base..base + object.sections.len()]);
        let mut has_global = DenseBitSet::new_empty(0);
        let mut found: Vec<(u32, u32, u64)> = Vec::new();
        for (section_index, header) in object.sections.iter().enumerate() {
            if let Some(sf) = flags {
                let bits = sf[section_index].load(Ordering::Relaxed);
                if bits & SEC_EH_LSDA == 0 || bits & SEC_GLOBAL != 0 || taken_bits.is_some_and(|tb| bit_is_set(tb, base + section_index)) {
                    continue;
                }
                if object.state[section_index] != STATE_LIVE
                    || header.kind != elf::SHT_PROGBITS
                    || header.size == 0
                    || header.flags & elf::SHF_ALLOC == 0
                    || header.flags & (elf::SHF_WRITE | elf::SHF_EXECINSTR | elf::SHF_TLS | elf::SHF_GNU_RETAIN) != 0
                    || merge.is_merged(object_index as u32, section_index as u32)
                    || result.is_folded(object_index as u32, section_index as u32)
                {
                    continue;
                }
            } else {
                if object.state[section_index] != STATE_LIVE
                    || header.kind != elf::SHT_PROGBITS
                    || header.size == 0
                    || header.flags & elf::SHF_ALLOC == 0
                    || header.flags & (elf::SHF_WRITE | elf::SHF_EXECINSTR | elf::SHF_TLS | elf::SHF_GNU_RETAIN) != 0
                    || merge.is_merged(object_index as u32, section_index as u32)
                {
                    continue;
                }
                if !object.name_starts(section_index as u32, b".gcc_except_table.") {
                    continue;
                }
                if has_global.domain_size() == 0 {
                    has_global = DenseBitSet::new_empty(object.sections.len());
                    for sym_index in object.first_global..object.symbol_count() {
                        let shndx = object.symbol_shndx(sym_index);
                        if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                            has_global.insert(shndx as usize);
                        }
                    }
                }
                if has_global.contains(section_index) || result.is_folded(object_index as u32, section_index as u32) {
                    continue;
                }
            }
            let data = object.data(section_index as u32);
            let relas = object.relocations(section_index as u32);
            found.push((object_index as u32, section_index as u32, quick_lsda_sig(data, relas)));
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
    let group_weights: Vec<u64> = (0..groups.len()).map(|gi| groups.group(gi).len() as u64).collect();
    let verified: Vec<Vec<Vec<u32>>> = crate::par::map_work_steal_lpt(&group_weights, |gi| {
        let group = groups.group(gi);
        if group.len() == 2 {
            let (oa_idx, sa) = cands[group[0] as usize];
            let (ob_idx, sb) = cands[group[1] as usize];
            let oa = &linker.objects[oa_idx as usize];
            let ob = &linker.objects[ob_idx as usize];
            if oa.data(sa) == ob.data(sb)
                && relas_equal(
                    linker,
                    global_defs,
                    merge,
                    hint,
                    oa_idx,
                    oa.relocations(sa),
                    ob_idx,
                    ob.relocations(sb),
                    sec_base,
                    &[],
                    &[],
                )
            {
                return vec![vec![group[0], group[1]]];
            }
            return Vec::new();
        }
        let mut full: Vec<(u64, u32)> = Vec::with_capacity(group.len());
        for &idx in group {
            let (obj, sec) = cands[idx as usize];
            let oa = &linker.objects[obj as usize];
            let data = oa.data(sec);
            let relas = oa.relocations(sec);
            let mut hasher = FastHasher::default();
            hasher.write_usize(data.len());
            hasher.write(data);
            hasher.write_usize(relas.len());
            for chunk in relas.as_chunks::<{ elf::RELA_BYTES }>().0 {
                let rela = elf::rela_at(chunk, 0);
                hasher.write_u64(rela.offset);
                hasher.write_u32(canonical_reloc_kind(oa.machine, rela.kind));
                let (target, addend) = reloc_target(linker, global_defs, merge, hint, obj, rela, sec_base, &[], &[]);
                hash_target(&mut hasher, target);
                hasher.write_u64(addend as u64);
            }
            full.push((hasher.finish(), idx));
        }
        full.sort_unstable();
        let mut bins: Vec<Vec<u32>> = Vec::new();
        let mut i = 0usize;
        while i < full.len() {
            let h = full[i].0;
            let mut j = i + 1;
            while j < full.len() && full[j].0 == h {
                j += 1;
            }
            if j - i >= 2 {
                let base_bins = bins.len();
                for &(_, idx) in &full[i..j] {
                    let (obj, sec) = cands[idx as usize];
                    let oa = &linker.objects[obj as usize];
                    let data = oa.data(sec);
                    let relas = oa.relocations(sec);
                    let mut matched = false;
                    for bin in &mut bins[base_bins..] {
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
                                sec_base,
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
            }
            i = j;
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
                result.set_folded(sec_base, total_sections, obj, sec, rep_obj, rep_sec);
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

type ResolvedRela = (u64, u32, RelocTarget, i64);

#[allow(clippy::too_many_arguments)]
fn resolve_relas_cached(
    linker: &Linker,
    global_defs: &[GlobalDef],
    merge: &MergeTable,
    hint: &MergeHint,
    obj: u32,
    table: &[u8],
    sec_base: &[usize],
    cand_of: &[u32],
    class_of: &[u32],
) -> Vec<ResolvedRela> {
    let chunks = table.as_chunks::<{ elf::RELA_BYTES }>().0;
    let machine = linker.objects[obj as usize].machine;
    let mut out = Vec::with_capacity(chunks.len());
    for chunk in chunks {
        let rela = elf::rela_at(chunk, 0);
        let (target, addend) = reloc_target(linker, global_defs, merge, hint, obj, rela, sec_base, cand_of, class_of);
        out.push((rela.offset, canonical_reloc_kind(machine, rela.kind), target, addend));
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn relas_equal_cached(
    linker: &Linker,
    global_defs: &[GlobalDef],
    merge: &MergeTable,
    hint: &MergeHint,
    obj: u32,
    table: &[u8],
    cached: &[ResolvedRela],
    sec_base: &[usize],
    cand_of: &[u32],
    class_of: &[u32],
) -> bool {
    let chunks = table.as_chunks::<{ elf::RELA_BYTES }>().0;
    if chunks.len() != cached.len() {
        return false;
    }
    let machine = linker.objects[obj as usize].machine;
    for (chunk, &(off, kind, target, addend)) in chunks.iter().zip(cached.iter()) {
        let rela = elf::rela_at(chunk, 0);
        if rela.offset != off || canonical_reloc_kind(machine, rela.kind) != kind {
            return false;
        }
        let (t, a) = reloc_target(linker, global_defs, merge, hint, obj, rela, sec_base, cand_of, class_of);
        if t != target || a != addend {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn verify_group(
    linker: &Linker,
    global_defs: &[GlobalDef],
    merge: &MergeTable,
    hint: &MergeHint,
    candidates: &[Candidate],
    group: &[u32],
    sec_base: &[usize],
    cand_of: &[u32],
    class_of: &[u32],
) -> Vec<Vec<u32>> {
    if group.len() <= 2 {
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
                    sec_base,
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
        return bins;
    }
    struct RepCache<'a> {
        cand: Candidate,
        data: &'a [u8],
        lsda_data: &'a [u8],
        relas: Vec<ResolvedRela>,
        lsda_relas: Vec<ResolvedRela>,
    }
    let mut bins: Vec<Vec<u32>> = Vec::new();
    let mut reps: Vec<RepCache<'_>> = Vec::new();
    for &idx in group {
        let cand = candidates[idx as usize];
        let obj = &linker.objects[cand.object as usize];
        let data = obj.data(cand.section);
        let lsda_data = if cand.lsda != NONE { obj.data(cand.lsda) } else { &[] };
        let mut matched = false;
        for (bi, rep) in reps.iter().enumerate() {
            if cand.kind_tag != rep.cand.kind_tag
                || data != rep.data
                || (cand.lsda != NONE) != (rep.cand.lsda != NONE)
                || (cand.lsda != NONE && lsda_data != rep.lsda_data)
            {
                continue;
            }
            if cand.lsda != NONE
                && !relas_equal_cached(
                    linker,
                    global_defs,
                    merge,
                    hint,
                    cand.object,
                    obj.relocations(cand.lsda),
                    &rep.lsda_relas,
                    sec_base,
                    cand_of,
                    class_of,
                )
            {
                continue;
            }
            if relas_equal_cached(
                linker,
                global_defs,
                merge,
                hint,
                cand.object,
                obj.relocations(cand.section),
                &rep.relas,
                sec_base,
                cand_of,
                class_of,
            ) {
                bins[bi].push(idx);
                matched = true;
                break;
            }
        }
        if !matched {
            let relas = resolve_relas_cached(
                linker,
                global_defs,
                merge,
                hint,
                cand.object,
                obj.relocations(cand.section),
                sec_base,
                cand_of,
                class_of,
            );
            let lsda_relas = if cand.lsda != NONE {
                resolve_relas_cached(
                    linker,
                    global_defs,
                    merge,
                    hint,
                    cand.object,
                    obj.relocations(cand.lsda),
                    sec_base,
                    cand_of,
                    class_of,
                )
            } else {
                Vec::new()
            };
            reps.push(RepCache {
                cand,
                data,
                lsda_data,
                relas,
                lsda_relas,
            });
            bins.push(vec![idx]);
        }
    }
    bins
}

pub fn fold(linker: &Linker, frames: &mut [EhFrame], mode: Icf, dedup_lsdas: bool, skip_direct: bool, merge: &MergeTable) -> IcfMap {
    let mut result = IcfMap::empty();
    if mode == Icf::None && !dedup_lsdas {
        return result;
    }
    let obj_count = linker.objects.len();
    if obj_count == 0 {
        return result;
    }
    let mut sec_base = Vec::with_capacity(obj_count + 1);
    let mut total_sections = 0usize;
    for object in &linker.objects {
        sec_base.push(total_sections);
        total_sections += object.sections.len();
    }
    sec_base.push(total_sections);
    let mut raw_sec_flags = vec![0u8; total_sections];
    let sf_ptr = raw_sec_flags.as_mut_ptr() as *mut AtomicU8;
    let sf_cap = raw_sec_flags.capacity();
    std::mem::forget(raw_sec_flags);
    let sec_flags: Vec<AtomicU8> = unsafe { Vec::from_raw_parts(sf_ptr, total_sections, sf_cap) };
    let (global_defs, mut synthetic_bounds) = build_global_defs_and_flags(linker, &sec_base, &sec_flags, mode == Icf::Safe || dedup_lsdas);
    let hint = MergeHint::build(&global_defs, merge);
    if mode == Icf::None {
        fold_lsdas(
            linker,
            &global_defs,
            &hint,
            &sec_base,
            total_sections,
            None,
            None,
            skip_direct,
            merge,
            &mut result,
        );
        return result;
    }
    let sec_weights: Vec<u64> = linker.objects.iter().map(|object| object.sections.len() as u64).collect();
    let addrsig_sec: Vec<u32> = crate::par::map_work_steal_lpt(&sec_weights, |object_index| {
        let object = &linker.objects[object_index];
        let base = sec_base[object_index];
        let mut addrsig = NONE;
        for (section_index, header) in object.sections.iter().enumerate() {
            if header.kind == elf::SHT_LLVM_ADDRSIG {
                addrsig = section_index as u32;
            } else if object.state[section_index] == STATE_LIVE
                && header.flags & (elf::SHF_ALLOC | elf::SHF_WRITE | elf::SHF_EXECINSTR) == elf::SHF_ALLOC
                && object.name_starts(section_index as u32, b".gcc_except_table")
            {
                sec_flags[base + section_index].fetch_or(SEC_EH_LSDA, Ordering::Relaxed);
            }
        }
        addrsig
    });
    synthetic_bounds.sort_unstable();
    synthetic_bounds.dedup();
    let mut raw_lsda = vec![0u32; total_sections];
    let lsda_ptr = raw_lsda.as_mut_ptr() as *mut AtomicU32;
    let lsda_cap = raw_lsda.capacity();
    std::mem::forget(raw_lsda);
    let lsda_of: Vec<AtomicU32> = unsafe { Vec::from_raw_parts(lsda_ptr, total_sections, lsda_cap) };
    let frames_ref: &[EhFrame] = frames;
    let frame_weights: Vec<u64> = frames_ref.iter().map(|frame| frame.records.len() as u64).collect();
    crate::par::for_each_work_steal_lpt(&frame_weights, |fi| {
        let frame = &frames_ref[fi];
        let obj = frame.object as usize;
        let object = &linker.objects[obj];
        let table = object.relocations(frame.section);
        let base = sec_base[obj];
        let flags = &sec_flags[base..base + object.sections.len()];
        let lsdas = &lsda_of[base..base + object.sections.len()];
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
                        lsdas[sec].store(sym.shndx + 1, Ordering::Relaxed);
                    } else {
                        flags[sec].fetch_or(SEC_EXCLUDED, Ordering::Relaxed);
                    }
                } else if lsda_rela.addend == 0
                    && let Some(id) = object.global(lsda_rela.symbol)
                    && id != u32::MAX
                    && global_defs[id as usize].tag == DEF_SECTION
                    && global_defs[id as usize].object == frame.object
                    && global_defs[id as usize].value == 0
                {
                    lsdas[sec].store(global_defs[id as usize].section + 1, Ordering::Relaxed);
                } else {
                    flags[sec].fetch_or(SEC_EXCLUDED, Ordering::Relaxed);
                }
            }
        }
    });
    let need_taken = mode == Icf::Safe || dedup_lsdas;
    let only_lsda_taken = mode != Icf::Safe;
    let taken_words = total_sections.div_ceil(64).max(1);
    let taken_bits: Vec<AtomicU64> = {
        let mut raw = vec![0u64; taken_words];
        let ptr = raw.as_mut_ptr() as *mut AtomicU64;
        let cap = raw.capacity();
        std::mem::forget(raw);
        unsafe { Vec::from_raw_parts(ptr, taken_words, cap) }
    };
    let global_icf_target: Vec<u32> = if need_taken {
        const CHUNK: usize = 8192;
        let mut targets = vec![u32::MAX; global_defs.len()];
        let mut slices: Vec<(usize, &mut [u32])> = targets.chunks_mut(CHUNK).enumerate().map(|(i, s)| (i * CHUNK, s)).collect();
        crate::par::for_each_mut(&mut slices, |_, (start, out)| {
            let base_id = *start;
            for (pos, slot) in out.iter_mut().enumerate() {
                let def = global_defs[base_id + pos];
                if def.tag != DEF_SECTION {
                    continue;
                }
                let flat = sec_base[def.object as usize] + def.section as usize;
                let target_header = linker.objects[def.object as usize].sections[def.section as usize];
                let is_lsda = sec_flags[flat].load(Ordering::Relaxed) & SEC_EH_LSDA != 0;
                let relevant = if only_lsda_taken {
                    is_lsda
                } else {
                    target_header.flags & elf::SHF_EXECINSTR != 0 || is_lsda
                };
                if relevant {
                    *slot = flat as u32;
                }
            }
        });
        targets
    } else {
        Vec::new()
    };
    if need_taken {
        let scan_weights: Vec<u64> = linker.objects.iter().map(|object| object.bytes.len() as u64).collect();
        crate::par::for_each_work_steal_lpt(&scan_weights, |object_index| {
            let object = &linker.objects[object_index];
            let base = sec_base[object_index];
            let own_flags = &sec_flags[base..base + object.sections.len()];
            let first_global = object.first_global;
            let globals = object.globals.as_slice();
            let addrsig = if only_lsda_taken { NONE } else { addrsig_sec[object_index] };
            if addrsig != NONE {
                let data = object.data(addrsig);
                let sym_count = object.symbol_count();
                let mut pos = 0usize;
                while let Some(sym_index) = read_uleb128(data, &mut pos) {
                    if sym_index == 0 || sym_index >= sym_count {
                        continue;
                    }
                    if sym_index >= first_global {
                        let id = globals[(sym_index - first_global) as usize];
                        if id != u32::MAX {
                            let flat = global_icf_target[id as usize];
                            if flat != u32::MAX {
                                set_bit(&taken_bits, flat as usize);
                            }
                        }
                    } else {
                        let shndx = object.symbol_shndx(sym_index);
                        if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                            let flat = base + shndx as usize;
                            if !bit_is_set(&taken_bits, flat)
                                && (object.sections[shndx as usize].flags & elf::SHF_EXECINSTR != 0
                                    || own_flags[shndx as usize].load(Ordering::Relaxed) & SEC_EH_LSDA != 0)
                            {
                                set_bit(&taken_bits, flat);
                            }
                        }
                    }
                }
                return;
            }
            let is_x86 = object.machine == elf::EM_X86_64;
            let jump_reloc = if is_x86 { R_X86_64_PC32 } else { R_AARCH64_PREL32 };
            let symtab = object.symtab;
            let shndx_table = object.shndx;
            let has_shndx = !shndx_table.is_empty();
            let common_empty = object.common_syms.is_empty();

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
                let is_rodata = !exec
                    && header.flags & elf::SHF_WRITE == 0
                    && (object.name_starts(section_index as u32, b".rodata.") || object.name_is(section_index as u32, b".rodata"));
                for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
                    let info = elf::u64_at(chunk, 8);
                    let kind = info as u32;
                    if kind == R_X86_64_NONE || (is_x86 && kind == R_X86_64_PLT32) {
                        continue;
                    }
                    let symbol = (info >> 32) as u32;
                    if symbol == 0 {
                        continue;
                    }
                    if exec {
                        if is_x86 {
                            if kind == R_X86_64_PC32 {
                                let offset = elf::u64_at(chunk, 0);
                                if direct_branch(data, offset) {
                                    continue;
                                }
                            } else if matches!(kind, R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX) {
                                let offset = elf::u64_at(chunk, 0);
                                if indirect_got_branch(data, offset) {
                                    continue;
                                }
                            }
                        } else if matches!(kind, R_AARCH64_CALL26 | R_AARCH64_JUMP26 | R_AARCH64_CONDBR19 | R_AARCH64_TSTBR14) {
                            continue;
                        }
                    }
                    if symbol >= first_global {
                        let id = globals[(symbol - first_global) as usize];
                        if id != u32::MAX {
                            let flat = global_icf_target[id as usize];
                            if flat != u32::MAX {
                                set_bit(&taken_bits, flat as usize);
                            }
                            continue;
                        }
                    }
                    let sym_at = symbol as usize * elf::SYM_BYTES;
                    let raw = elf::u16_at(symtab, sym_at + 6) as u32;
                    let shndx = if raw == elf::SHN_XINDEX && has_shndx {
                        elf::u32_at(shndx_table, symbol as usize * 4)
                    } else if raw >= elf::RAW_LORESERVE {
                        if !common_empty && (elf::RAW_SPECIAL | raw) == elf::SHN_COMMON {
                            object.symbol_shndx(symbol)
                        } else {
                            continue;
                        }
                    } else {
                        raw
                    };
                    if shndx == elf::SHN_UNDEF || shndx >= elf::SHN_LORESERVE {
                        continue;
                    }
                    if is_rodata
                        && kind == jump_reloc
                        && symbol < first_global
                        && (symtab[sym_at + 4] & 0xf) != elf::STT_FUNC
                        && object.sections[shndx as usize].flags & elf::SHF_EXECINSTR != 0
                    {
                        continue;
                    }
                    let flat = base + shndx as usize;
                    if !bit_is_set(&taken_bits, flat) {
                        let relevant = if only_lsda_taken {
                            own_flags[shndx as usize].load(Ordering::Relaxed) & SEC_EH_LSDA != 0
                        } else {
                            object.sections[shndx as usize].flags & elf::SHF_EXECINSTR != 0
                                || own_flags[shndx as usize].load(Ordering::Relaxed) & SEC_EH_LSDA != 0
                        };
                        if relevant {
                            set_bit(&taken_bits, flat);
                        }
                    }
                }
            }
        });
    }
    let has_synthetic_bounds = !synthetic_bounds.is_empty();
    let cand_weights: Vec<u64> = linker.objects.iter().map(|object| object.bytes.len() as u64).collect();
    let per_object: Vec<Vec<(Candidate, u64)>> = crate::par::map_work_steal_lpt(&cand_weights, |object_index| {
        let object = &linker.objects[object_index];
        if skip_direct && !linker.is_member(object.file) {
            return Vec::new();
        }
        let base = sec_base[object_index];
        let flags = &sec_flags[base..base + object.sections.len()];
        let lsdas = &lsda_of[base..base + object.sections.len()];
        let has_addrsig = addrsig_sec[object_index] != NONE;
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
            if is_exec && is_write {
                continue;
            }
            let is_taken = bit_is_set(&taken_bits, base + section_index);
            let kind_tag = if is_exec {
                if mode == Icf::Safe && is_taken {
                    let name = object.section_name(section_index as u32);
                    if !is_drop_glue_name(name) && !is_panic_format_name(name) && !is_safe_text_shim_name(name) {
                        continue;
                    }
                    if has_synthetic_bounds && synthetic_bounds.binary_search(&name).is_ok() {
                        continue;
                    }
                } else if !has_synthetic_bounds && object.name_starts(section_index as u32, b".text.") {
                } else {
                    let name = object.section_name(section_index as u32);
                    if matches!(name, b".init" | b".fini" | b".eh_frame" | b".interp" | b".plt")
                        || name.starts_with(b".note")
                        || name.starts_with(b".gcc_except_table")
                        || (has_synthetic_bounds && synthetic_bounds.binary_search(&name).is_ok())
                    {
                        continue;
                    }
                }
                KIND_EXEC
            } else {
                let name = object.section_name(section_index as u32);
                if matches!(name, b".init" | b".fini" | b".eh_frame" | b".interp" | b".plt")
                    || name.starts_with(b".note")
                    || name.starts_with(b".gcc_except_table")
                    || (has_synthetic_bounds && synthetic_bounds.binary_search(&name).is_ok())
                {
                    continue;
                }
                if is_write {
                    let local_unnamed = has_addrsig && !is_taken && sec_flag & SEC_GLOBAL == 0 && name.starts_with(b".data.rel.ro.");
                    if !is_safe_relro_name(name) && !local_unnamed {
                        continue;
                    }
                    KIND_RELRO
                } else {
                    if mode == Icf::Safe {
                        let local_unnamed = has_addrsig && !is_taken && sec_flag & SEC_GLOBAL == 0;
                        let safe = header.flags & elf::SHF_MERGE != 0
                            || is_safe_rodata_name(name)
                            || local_unnamed
                            || (sec_flag & SEC_GLOBAL == 0 && is_pic_jump_table(object, section_index as u32));
                        if !safe {
                            continue;
                        }
                    }
                    KIND_RODATA
                }
            };
            let lsda_raw = lsdas[section_index].load(Ordering::Relaxed);
            let lsda = if lsda_raw == 0 { NONE } else { lsda_raw - 1 };
            let data = object.data(section_index as u32);
            let relas = object.relocations(section_index as u32);
            let (lsda_data, lsda_relas_len) = if lsda != NONE {
                (object.data(lsda), object.relocations(lsda).len())
            } else {
                (&[][..], 0)
            };
            let quick = quick_signature(object.machine, kind_tag, data, relas, lsda_data, lsda_relas_len);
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
        let mut quick_groups = shard_groups_from_hashes(quick_items);
        let surviving_count = quick_groups.items.len();
        if surviving_count >= 2 {
            let mut in_quick = vec![0u8; all_cands.len()];
            for &old_idx in &quick_groups.items {
                in_quick[old_idx as usize] = 1;
            }
            let mut candidates: Vec<Candidate> = Vec::with_capacity(surviving_count);
            let mut cand_of: Vec<u32> = vec![0u32; total_sections];
            let mut remap: Vec<u32> = vec![0u32; all_cands.len()];
            for (old_idx, &flag) in in_quick.iter().enumerate() {
                if flag != 0 {
                    let ci = candidates.len() as u32;
                    let cand = all_cands[old_idx];
                    candidates.push(cand);
                    cand_of[sec_base[cand.object as usize] + cand.section as usize] = ci + 1;
                    remap[old_idx] = ci;
                }
            }
            crate::par::for_each_mut(&mut quick_groups.items, |_, idx| {
                *idx = remap[*idx as usize];
            });
            drop(all_cands);
            drop(in_quick);
            drop(remap);
            struct FlatMulti {
                static_items: Vec<u32>,
                static_starts: Vec<u32>,
                refine_items: Vec<u32>,
                refine_starts: Vec<u32>,
            }
            enum QuickOut {
                Empty,
                StaticPair(u32, u32),
                RefinePair(u32, u32),
                Multi(FlatMulti),
            }
            let cand_count = candidates.len();
            let quick_count = quick_groups.len();
            let mut qgroup_of = vec![0u32; cand_count];
            for gi in 0..quick_count {
                for &ci in quick_groups.group(gi) {
                    qgroup_of[ci as usize] = gi as u32;
                }
            }
            let quick_weights: Vec<u64> = (0..quick_count).map(|gi| quick_groups.group(gi).len() as u64).collect();
            let per_quick: Vec<QuickOut> = crate::par::map_work_steal_lpt(&quick_weights, |gi| {
                let slice = quick_groups.group(gi);
                if slice.len() == 2 {
                    let a = slice[0];
                    let b = slice[1];
                    return match sections_compare_pair(
                        linker,
                        &global_defs,
                        merge,
                        &hint,
                        candidates[a as usize],
                        candidates[b as usize],
                        &sec_base,
                        &cand_of,
                        &qgroup_of,
                    ) {
                        PairCmp::NotEqual => QuickOut::Empty,
                        PairCmp::EqualStatic => QuickOut::StaticPair(a, b),
                        PairCmp::EqualDynamic => QuickOut::RefinePair(a, b),
                    };
                }
                let mut local: Vec<(u64, u32, bool)> = Vec::with_capacity(slice.len());
                for &ci in slice {
                    let cand = candidates[ci as usize];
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
                            let (target, addend) = reloc_target(
                                linker,
                                &global_defs,
                                merge,
                                &hint,
                                cand.object,
                                rela,
                                &sec_base,
                                &cand_of,
                                &qgroup_of,
                            );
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
                        let (target, addend) = reloc_target(
                            linker,
                            &global_defs,
                            merge,
                            &hint,
                            cand.object,
                            rela,
                            &sec_base,
                            &cand_of,
                            &qgroup_of,
                        );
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
                    local.push((h, ci, has_cand_reloc));
                }
                local.sort_unstable_by_key(|&(h, ci, _)| (h, ci));
                let mut static_items = Vec::new();
                let mut static_starts = Vec::new();
                let mut refine_items = Vec::new();
                let mut refine_starts = Vec::new();
                let mut members_scratch = Vec::new();
                let mut i = 0usize;
                while i < local.len() {
                    let h = local[i].0;
                    let mut j = i + 1;
                    let mut any_dyn = local[i].2;
                    while j < local.len() && local[j].0 == h {
                        any_dyn |= local[j].2;
                        j += 1;
                    }
                    if j - i > 1 {
                        if any_dyn {
                            if refine_starts.is_empty() {
                                refine_starts.push(0);
                            }
                            for &(_, ci, _) in &local[i..j] {
                                refine_items.push(ci);
                            }
                            refine_starts.push(refine_items.len() as u32);
                        } else {
                            members_scratch.clear();
                            members_scratch.extend(local[i..j].iter().map(|&(_, ci, _)| ci));
                            for bin in verify_group(
                                linker,
                                &global_defs,
                                merge,
                                &hint,
                                &candidates,
                                &members_scratch,
                                &sec_base,
                                &cand_of,
                                &qgroup_of,
                            ) {
                                if bin.len() > 1 {
                                    if static_starts.is_empty() {
                                        static_starts.push(0);
                                    }
                                    static_items.extend_from_slice(&bin);
                                    static_starts.push(static_items.len() as u32);
                                }
                            }
                        }
                    }
                    i = j;
                }
                if static_items.is_empty() && refine_items.is_empty() {
                    QuickOut::Empty
                } else {
                    QuickOut::Multi(FlatMulti {
                        static_items,
                        static_starts,
                        refine_items,
                        refine_starts,
                    })
                }
            });
            const SINGLETON_BIT: u32 = 0x8000_0000;
            let mut class_of: Vec<u32> = (0..cand_count as u32).map(|ci| SINGLETON_BIT | ci).collect();
            let mut final_groups: Vec<Vec<u32>> = Vec::new();
            let mut refine_groups: Vec<Vec<u32>> = Vec::new();
            let mut next_class = 0u32;
            let mut any_folded = false;
            for item in per_quick {
                match item {
                    QuickOut::Empty => {}
                    QuickOut::StaticPair(a, b) => {
                        let cid = next_class;
                        next_class += 1;
                        class_of[a as usize] = cid;
                        class_of[b as usize] = cid;
                        let rep = candidates[a as usize];
                        let other = candidates[b as usize];
                        let rep_align = linker.objects[rep.object as usize].sections[rep.section as usize].align;
                        let other_align = linker.objects[other.object as usize].sections[other.section as usize].align;
                        result.set_folded(&sec_base, total_sections, other.object, other.section, rep.object, rep.section);
                        result.raise_align(rep.object, rep.section, rep_align, other_align);
                        if other.lsda != NONE
                            && rep.lsda != NONE
                            && !bit_is_set(&taken_bits, sec_base[other.object as usize] + other.lsda as usize)
                            && sec_flags[sec_base[other.object as usize] + other.lsda as usize].load(Ordering::Relaxed)
                                & (SEC_GLOBAL | SEC_EXCLUDED)
                                == 0
                        {
                            result.set_folded(&sec_base, total_sections, other.object, other.lsda, rep.object, rep.lsda);
                        }
                        any_folded = true;
                    }
                    QuickOut::RefinePair(a, b) => {
                        refine_groups.push(vec![a, b]);
                    }
                    QuickOut::Multi(multi) => {
                        for win in multi.static_starts.windows(2) {
                            let bin = multi.static_items[win[0] as usize..win[1] as usize].to_vec();
                            let cid = next_class;
                            next_class += 1;
                            for &ci in &bin {
                                class_of[ci as usize] = cid;
                            }
                            final_groups.push(bin);
                        }
                        for win in multi.refine_starts.windows(2) {
                            refine_groups.push(multi.refine_items[win[0] as usize..win[1] as usize].to_vec());
                        }
                    }
                }
            }
            if !refine_groups.is_empty() {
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
                let edge_weights: Vec<u64> = refine_members
                    .iter()
                    .map(|&ci| {
                        let cand = candidates[ci as usize];
                        linker.objects[cand.object as usize].relocations(cand.section).len() as u64
                    })
                    .collect();
                let extracted: Vec<Vec<RefineEdge>> = crate::par::map_work_steal_lpt(&edge_weights, |slot| {
                    let cand = candidates[refine_members[slot] as usize];
                    let object = &linker.objects[cand.object as usize];
                    let mut edges = Vec::new();
                    let mut push_relas = |is_lsda: u8, table: &[u8]| {
                        for chunk in table.as_chunks::<{ elf::RELA_BYTES }>().0 {
                            let rela = elf::rela_at(chunk, 0);
                            if rela.symbol == 0 {
                                continue;
                            }
                            let target = if let Some(id) = object.global(rela.symbol)
                                && id != u32::MAX
                            {
                                let def = global_defs[id as usize];
                                if def.tag == DEF_SECTION {
                                    let cid = lookup_cand(&sec_base, &cand_of, def.object, def.section);
                                    if cid != u32::MAX { Some((cid, def.value)) } else { None }
                                } else {
                                    None
                                }
                            } else {
                                let (shndx, value) = object.symbol_shndx_value(rela.symbol);
                                if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                                    let cid = lookup_cand(&sec_base, &cand_of, cand.object, shndx);
                                    if cid != u32::MAX { Some((cid, value)) } else { None }
                                } else {
                                    None
                                }
                            };
                            if let Some((target_cid, target_offset)) = target {
                                let kind = canonical_reloc_kind(object.machine, rela.kind) as u64;
                                let mut tag =
                                    (is_lsda as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ rela.offset.wrapping_mul(0xbf58_476d_1ce4_e5b9);
                                tag = (tag.rotate_left(13) ^ kind.wrapping_mul(0x94d0_49bb_1331_11eb)).wrapping_mul(0x517c_c1b7_2722_0a95);
                                tag = (tag.rotate_left(17) ^ target_offset).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (rela.addend as u64);
                                tag ^= tag >> 30;
                                tag = tag.wrapping_mul(0xbf58_476d_1ce4_e5b9);
                                tag ^= tag >> 27;
                                edges.push(RefineEdge { tag, target: target_cid });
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
                let mut dirty_cand: Vec<u32> = vec![1; cand_count];
                let mut cur_gen = 1u32;
                let mut groups = refine_groups;
                for round in 0..REFINE_ROUNDS_MAX {
                    let prev_gen = cur_gen;
                    let class_ref = &class_of;
                    let dirty_ref = &dirty_cand;
                    let member_slot_ref = &member_slot;
                    let offsets_ref = &edge_offsets;
                    let edges_ref = &flat_edges;
                    let split_group = |gi: usize| -> Option<Vec<Vec<u32>>> {
                        let group = &groups[gi];
                        if round > 0 {
                            let mut any_dirty = false;
                            'outer: for &ci in group {
                                let slot = member_slot_ref[ci as usize] as usize;
                                let e0 = offsets_ref[slot] as usize;
                                let e1 = offsets_ref[slot + 1] as usize;
                                for edge in &edges_ref[e0..e1] {
                                    if dirty_ref[edge.target as usize] == prev_gen {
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
                    };
                    let splits: Vec<Option<Vec<Vec<u32>>>> = if groups.len() < 16 {
                        (0..groups.len()).map(split_group).collect()
                    } else {
                        let split_weights: Vec<u64> = groups.iter().map(|group| group.len() as u64).collect();
                        crate::par::map_work_steal_lpt(&split_weights, split_group)
                    };
                    cur_gen += 1;
                    let mut changed = false;
                    let mut next_groups: Vec<Vec<u32>> = Vec::with_capacity(groups.len());
                    for (group, split) in groups.into_iter().zip(splits) {
                        match split {
                            None => next_groups.push(group),
                            Some(parts) => {
                                changed = true;
                                let old_cid = class_of[group[0] as usize];
                                let mut first_multi = true;
                                for part in parts {
                                    if part.len() == 1 {
                                        let ci = part[0];
                                        class_of[ci as usize] = SINGLETON_BIT | ci;
                                        dirty_cand[ci as usize] = cur_gen;
                                    } else if first_multi {
                                        first_multi = false;
                                        for &ci in &part {
                                            class_of[ci as usize] = old_cid;
                                            dirty_cand[ci as usize] = cur_gen;
                                        }
                                        next_groups.push(part);
                                    } else {
                                        let new_cid = next_class;
                                        next_class += 1;
                                        for &ci in &part {
                                            class_of[ci as usize] = new_cid;
                                            dirty_cand[ci as usize] = cur_gen;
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
                let mut verify_round = 0usize;
                loop {
                    if groups.is_empty() {
                        break;
                    }
                    let prev_gen = cur_gen;
                    let class_ref = &class_of;
                    let dirty_ref = &dirty_cand;
                    let member_slot_ref = &member_slot;
                    let offsets_ref = &edge_offsets;
                    let edges_ref = &flat_edges;
                    let check_one = |gi: usize| -> Option<Vec<Vec<u32>>> {
                        let group = &groups[gi];
                        if verify_round > 0 {
                            let mut any_dirty = false;
                            'outer: for &ci in group {
                                let slot = member_slot_ref[ci as usize] as usize;
                                let e0 = offsets_ref[slot] as usize;
                                let e1 = offsets_ref[slot + 1] as usize;
                                for edge in &edges_ref[e0..e1] {
                                    if dirty_ref[edge.target as usize] == prev_gen {
                                        any_dirty = true;
                                        break 'outer;
                                    }
                                }
                            }
                            if !any_dirty {
                                return None;
                            }
                        }
                        Some(verify_group(
                            linker,
                            &global_defs,
                            merge,
                            &hint,
                            &candidates,
                            group,
                            &sec_base,
                            &cand_of,
                            class_ref,
                        ))
                    };
                    let checked: Vec<Option<Vec<Vec<u32>>>> = if groups.len() < 16 {
                        (0..groups.len()).map(check_one).collect()
                    } else {
                        let check_weights: Vec<u64> = groups.iter().map(|group| group.len() as u64).collect();
                        crate::par::map_work_steal_lpt(&check_weights, check_one)
                    };
                    cur_gen += 1;
                    let mut split = false;
                    let mut verified = Vec::with_capacity(groups.len());
                    for (group, res) in groups.into_iter().zip(checked) {
                        match res {
                            None => verified.push(group),
                            Some(bins) => {
                                if bins.len() > 1 {
                                    split = true;
                                    for bin in bins {
                                        if bin.len() == 1 {
                                            let ci = bin[0];
                                            class_of[ci as usize] = SINGLETON_BIT | ci;
                                            dirty_cand[ci as usize] = cur_gen;
                                        } else {
                                            let new_cid = next_class;
                                            next_class += 1;
                                            for &ci in &bin {
                                                class_of[ci as usize] = new_cid;
                                                dirty_cand[ci as usize] = cur_gen;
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
                        }
                    }
                    groups = verified;
                    verify_round += 1;
                    if !split {
                        break;
                    }
                }
                final_groups.extend(groups);
            }
            for group in final_groups {
                let rep = candidates[group[0] as usize];
                let default_align = linker.objects[rep.object as usize].sections[rep.section as usize].align;
                let mut max_align = default_align;
                for &member in &group[1..] {
                    let cand = candidates[member as usize];
                    max_align = max_align.max(linker.objects[cand.object as usize].sections[cand.section as usize].align);
                    result.set_folded(&sec_base, total_sections, cand.object, cand.section, rep.object, rep.section);
                    if cand.lsda != NONE
                        && rep.lsda != NONE
                        && !bit_is_set(&taken_bits, sec_base[cand.object as usize] + cand.lsda as usize)
                        && sec_flags[sec_base[cand.object as usize] + cand.lsda as usize].load(Ordering::Relaxed)
                            & (SEC_GLOBAL | SEC_EXCLUDED)
                            == 0
                    {
                        result.set_folded(&sec_base, total_sections, cand.object, cand.lsda, rep.object, rep.lsda);
                    }
                    any_folded = true;
                }
                result.raise_align(rep.object, rep.section, default_align, max_align);
            }
            if any_folded {
                ehframe::drop_folded(frames, &result);
            }
        }
    }
    fold_lsdas(
        linker,
        &global_defs,
        &hint,
        &sec_base,
        total_sections,
        Some(&sec_flags),
        Some(&taken_bits),
        skip_direct,
        merge,
        &mut result,
    );
    result
}
