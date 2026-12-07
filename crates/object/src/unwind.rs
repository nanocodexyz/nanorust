use crate::{
    Arch, Binding, Definition, Format, Object, ObjectError, RelocKind, Relocation, SectionId, SectionKind, Symbol, SymbolId, SymbolKind,
    Visibility,
};
use std::collections::BTreeMap;

pub const X86_64_RSP: u16 = 7;
pub const X86_64_RBP: u16 = 6;
pub const X86_64_RIP: u16 = 16;
pub const AARCH64_FP: u16 = 29;
pub const AARCH64_LR: u16 = 30;
pub const AARCH64_SP: u16 = 31;
pub const AARCH64_V0: u16 = 64;
pub const CALL_SITE_COUNT_MAX: usize = 1 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Cfi {
    DefCfa { register: u16, offset: i64 },
    DefCfaOffset(i64),
    DefCfaRegister(u16),
    Offset { register: u16, cfa_offset: i64 },
    Restore(u16),
    RememberState,
    RestoreState,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    pub function: SymbolId,
    pub size_bytes: u64,
    pub cfi: Vec<(u32, Cfi)>,
    pub personality: Option<SymbolId>,
    pub lsda: Option<SymbolId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Action {
    Cleanup,
    CatchAll,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallSite {
    pub start: u32,
    pub length: u32,
    pub landing_pad: Option<u32>,
    pub action: Action,
}

fn uleb(out: &mut Vec<u8>, mut value: u64) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        if value == 0 {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

fn sleb(out: &mut Vec<u8>, mut value: i64) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        let done = (value == 0 && byte & 0x40 == 0) || (value == -1 && byte & 0x40 != 0);
        if done {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

fn uleb_len(value: u64) -> usize {
    let bits = (64 - value.leading_zeros()).max(1) as usize;
    bits.div_ceil(7)
}

pub fn lsda_into(call_sites: &[CallSite], out: &mut Vec<u8>) {
    assert!(call_sites.len() <= CALL_SITE_COUNT_MAX);
    let mut merged: Vec<[u64; 4]> = Vec::with_capacity(call_sites.len());
    let mut catches = false;
    for site in call_sites {
        let lp = site.landing_pad.map_or(0, u64::from);
        let action = match (site.landing_pad, site.action) {
            (Some(_), Action::CatchAll) => {
                catches = true;
                1u64
            }
            _ => 0u64,
        };
        let start = u64::from(site.start);
        let end = start + u64::from(site.length);
        if let Some(prev) = merged.last_mut()
            && prev[2] == lp
            && prev[3] == action
            && start >= prev[0] + prev[1]
        {
            prev[1] = end - prev[0];
        } else {
            merged.push([start, end - start, lp, action]);
        }
    }
    let table_len: usize = merged
        .iter()
        .map(|fields| fields.iter().map(|&field| uleb_len(field)).sum::<usize>())
        .sum();
    let table = |out: &mut Vec<u8>| {
        for fields in &merged {
            for &field in fields {
                uleb(out, field);
            }
        }
    };
    let actions: &[u8] = if catches { &[0x01, 0x00] } else { &[] };
    out.push(0xff);
    if !catches {
        out.push(0xff);
        out.push(0x01);
        uleb(out, table_len as u64);
        table(out);
        return;
    }
    out.push(0x03);
    let tail = 1 + uleb_len(table_len as u64) + table_len + actions.len();
    let mut base = tail + 4;
    loop {
        let header = 2 + uleb_len(base as u64);
        let padding = (4 - (header + tail) % 4) % 4;
        let next = tail + padding + 4;
        if next == base {
            uleb(out, base as u64);
            out.push(0x01);
            uleb(out, table_len as u64);
            table(out);
            out.extend_from_slice(actions);
            out.resize(out.len() + padding, 0);
            out.extend_from_slice(&[0, 0, 0, 0]);
            return;
        }
        base = next;
    }
}

struct CieKey {
    personality: Option<SymbolId>,
    lsda: bool,
}

struct Conventions {
    data_align: i64,
    return_register: u16,
    initial: Vec<Cfi>,
    pointer_bytes: u64,
    pointer_encoding: u8,
}

fn conventions(object: &Object) -> Conventions {
    match (object.target.arch(), object.target.format()) {
        (Arch::X86_64, _) => Conventions {
            data_align: -8,
            return_register: X86_64_RIP,
            initial: vec![
                Cfi::DefCfa {
                    register: X86_64_RSP,
                    offset: 8,
                },
                Cfi::Offset {
                    register: X86_64_RIP,
                    cfa_offset: -8,
                },
            ],
            pointer_bytes: 4,
            pointer_encoding: 0x1b,
        },
        (Arch::Aarch64, Format::Elf) => Conventions {
            data_align: -4,
            return_register: AARCH64_LR,
            initial: vec![Cfi::DefCfa {
                register: AARCH64_SP,
                offset: 0,
            }],
            pointer_bytes: 4,
            pointer_encoding: 0x1b,
        },
        (Arch::Aarch64, Format::MachO) => Conventions {
            data_align: -8,
            return_register: AARCH64_LR,
            initial: vec![Cfi::DefCfa {
                register: AARCH64_SP,
                offset: 0,
            }],
            pointer_bytes: 8,
            pointer_encoding: 0x10,
        },
    }
}

fn bad_frame(object: &Object, frame: &Frame, what: &str) -> ObjectError {
    ObjectError::BadFrame {
        function: object.symbols[frame.function.index()].name.clone(),
        what: what.to_string(),
    }
}

fn factored(object: &Object, frame: &Frame, offset: i64, data_align: i64) -> Result<i64, ObjectError> {
    if offset % data_align != 0 {
        return Err(bad_frame(
            object,
            frame,
            &format!("offset {offset} is not a multiple of {}", -data_align),
        ));
    }
    Ok(offset / data_align)
}

fn encode_cfi(object: &Object, frame: &Frame, cfi: Cfi, data_align: i64, out: &mut Vec<u8>) -> Result<(), ObjectError> {
    match cfi {
        Cfi::DefCfa { register, offset } => {
            if offset >= 0 {
                out.push(0x0c);
                uleb(out, u64::from(register));
                uleb(out, offset as u64);
            } else {
                out.push(0x12);
                uleb(out, u64::from(register));
                sleb(out, factored(object, frame, offset, data_align)?);
            }
        }
        Cfi::DefCfaOffset(offset) => {
            if offset >= 0 {
                out.push(0x0e);
                uleb(out, offset as u64);
            } else {
                out.push(0x13);
                sleb(out, factored(object, frame, offset, data_align)?);
            }
        }
        Cfi::DefCfaRegister(register) => {
            out.push(0x0d);
            uleb(out, u64::from(register));
        }
        Cfi::Offset { register, cfa_offset } => {
            let scaled = factored(object, frame, cfa_offset, data_align)?;
            if scaled >= 0 && register < 64 {
                out.push(0x80 | register as u8);
                uleb(out, scaled as u64);
            } else if scaled >= 0 {
                out.push(0x05);
                uleb(out, u64::from(register));
                uleb(out, scaled as u64);
            } else {
                out.push(0x11);
                uleb(out, u64::from(register));
                sleb(out, scaled);
            }
        }
        Cfi::Restore(register) => {
            if register < 64 {
                out.push(0xc0 | register as u8);
            } else {
                out.push(0x06);
                uleb(out, u64::from(register));
            }
        }
        Cfi::RememberState => out.push(0x0a),
        Cfi::RestoreState => out.push(0x0b),
    }
    Ok(())
}

fn advance(delta: u32, out: &mut Vec<u8>) {
    if delta == 0 {
        return;
    }
    if delta < 64 {
        out.push(0x40 | delta as u8);
    } else if delta <= 0xff {
        out.push(0x02);
        out.push(delta as u8);
    } else if delta <= 0xffff {
        out.push(0x03);
        out.extend_from_slice(&(delta as u16).to_le_bytes());
    } else {
        out.push(0x04);
        out.extend_from_slice(&delta.to_le_bytes());
    }
}

fn finish_entry(entry: &mut Vec<u8>, align: usize) {
    let total = entry.len().next_multiple_of(align);
    entry.resize(total, 0);
    let length = (total - 4) as u32;
    entry[..4].copy_from_slice(&length.to_le_bytes());
}

const UNWIND_ARM64_MODE_FRAMELESS: u32 = 0x0200_0000;
const UNWIND_ARM64_MODE_DWARF: u32 = 0x0300_0000;
const UNWIND_ARM64_MODE_FRAME: u32 = 0x0400_0000;
const EH_ALIAS_NAME: &str = ".L$eh";
const FDE_RESERVE_BYTES: usize = 32;
const COMPACT_FRAMELESS_STACK_MAX_BYTES: i64 = 4095 * 16;
const COMPACT_PAIRS: [(u16, u16, u32); 9] = [
    (19, 20, 0x1),
    (21, 22, 0x2),
    (23, 24, 0x4),
    (25, 26, 0x8),
    (27, 28, 0x10),
    (AARCH64_V0 + 8, AARCH64_V0 + 9, 0x100),
    (AARCH64_V0 + 10, AARCH64_V0 + 11, 0x200),
    (AARCH64_V0 + 12, AARCH64_V0 + 13, 0x400),
    (AARCH64_V0 + 14, AARCH64_V0 + 15, 0x800),
];

fn pair_bits(saved: &BTreeMap<u16, i64>, mut next: i64) -> Option<u32> {
    let mut bits = 0;
    let mut used = 0;
    for (first, second, bit) in COMPACT_PAIRS {
        match (saved.get(&first), saved.get(&second)) {
            (Some(&a), Some(&b)) if a == next && b == next - 8 => {
                bits |= bit;
                used += 2;
                next -= 16;
            }
            (None, None) => {}
            _ => return None,
        }
    }
    if used == saved.len() { Some(bits) } else { None }
}

pub fn compact_encoding(frame: &Frame) -> u32 {
    let mut cfa_register = AARCH64_SP;
    let mut cfa_offset = 0i64;
    let mut saved: BTreeMap<u16, i64> = BTreeMap::new();
    for &(_, cfi) in &frame.cfi {
        let leaves_frame = cfa_register == AARCH64_FP && matches!(cfi, Cfi::DefCfa { .. } | Cfi::DefCfaRegister(_) | Cfi::DefCfaOffset(_));
        if leaves_frame {
            break;
        }
        match cfi {
            Cfi::DefCfa { register, offset } => {
                cfa_register = register;
                cfa_offset = offset;
            }
            Cfi::DefCfaOffset(offset) => cfa_offset = offset,
            Cfi::DefCfaRegister(register) => cfa_register = register,
            Cfi::Offset { register, cfa_offset } => {
                saved.insert(register, cfa_offset);
            }
            Cfi::Restore(_) | Cfi::RememberState | Cfi::RestoreState => break,
        }
    }
    if cfa_register == AARCH64_FP && cfa_offset == 16 && saved.remove(&AARCH64_FP) == Some(-16) && saved.remove(&AARCH64_LR) == Some(-8) {
        return pair_bits(&saved, -24).map_or(UNWIND_ARM64_MODE_DWARF, |bits| UNWIND_ARM64_MODE_FRAME | bits);
    }
    let frameless = cfa_register == AARCH64_SP
        && cfa_offset % 16 == 0
        && (0..=COMPACT_FRAMELESS_STACK_MAX_BYTES).contains(&cfa_offset)
        && !saved.contains_key(&AARCH64_FP)
        && !saved.contains_key(&AARCH64_LR);
    if frameless && let Some(bits) = pair_bits(&saved, -8) {
        return UNWIND_ARM64_MODE_FRAMELESS | (((cfa_offset / 16) as u32) << 12) | bits;
    }
    UNWIND_ARM64_MODE_DWARF
}

fn personality_pointer(object: &mut Object, personality: SymbolId, refs: &mut BTreeMap<SymbolId, SymbolId>) -> SymbolId {
    if object.target.format() == Format::MachO {
        return personality;
    }
    if let Some(&existing) = refs.get(&personality) {
        return existing;
    }
    let name = format!("DW.ref.{}", object.symbols[personality.index()].name);
    let section = object.add_section(&format!(".data.rel.ro.{name}"), SectionKind::ReadOnlyRelocated, 8);
    let offset = object.append(section, &[0; 8], 8);
    let symbol = object.add_symbol(Symbol {
        name,
        binding: Binding::Weak,
        visibility: Visibility::Hidden,
        kind: SymbolKind::Data,
        definition: Definition::Defined {
            section,
            offset_bytes: offset,
            size_bytes: 8,
        },
    });
    object.add_relocation(
        section,
        Relocation {
            offset_bytes: offset,
            symbol: personality,
            addend: 0,
            kind: RelocKind::Abs64,
        },
    );
    let group = object.add_group(symbol);
    object.set_group(section, group);
    refs.insert(personality, symbol);
    symbol
}

fn local_alias(object: &mut Object, symbol: SymbolId, aliases: &mut [Option<SymbolId>]) -> SymbolId {
    let original = &object.symbols[symbol.index()];
    if object.target.format() == Format::MachO
        || original.binding == Binding::Local
        || !matches!(original.definition, Definition::Defined { .. })
    {
        return symbol;
    }
    if let Some(alias) = aliases[symbol.index()] {
        return alias;
    }
    let definition = original.definition;
    let alias = object.add_symbol(Symbol {
        name: String::from(EH_ALIAS_NAME),
        binding: Binding::Local,
        visibility: Visibility::Default,
        kind: SymbolKind::NoType,
        definition,
    });
    aliases[symbol.index()] = Some(alias);
    alias
}

fn pointer_reloc(conventions: &Conventions) -> RelocKind {
    if conventions.pointer_bytes == 8 {
        RelocKind::Pc64
    } else {
        RelocKind::Pc32
    }
}

fn validate_frame(object: &Object, frame: &Frame) -> Result<(), ObjectError> {
    match object.symbols.get(frame.function.index()).map(|s| s.definition) {
        Some(Definition::Defined { .. }) => {}
        _ => {
            return Err(ObjectError::BadFrame {
                function: format!("symbol {}", frame.function.0),
                what: "function is not defined here".to_string(),
            });
        }
    }
    let mut last = 0u32;
    let mut depth = 0u32;
    for &(offset, cfi) in &frame.cfi {
        if offset < last || u64::from(offset) > frame.size_bytes {
            return Err(bad_frame(
                object,
                frame,
                &format!("cfi offset {offset} out of order or past the end"),
            ));
        }
        last = offset;
        match cfi {
            Cfi::RememberState => depth += 1,
            Cfi::RestoreState if depth == 0 => return Err(bad_frame(object, frame, "restore_state without remember_state")),
            Cfi::RestoreState => depth -= 1,
            _ => {}
        }
    }
    for id in [frame.personality, frame.lsda].into_iter().flatten() {
        if id.index() >= object.symbols.len() {
            return Err(bad_frame(object, frame, "personality or lsda symbol out of range"));
        }
    }
    Ok(())
}

pub(crate) fn lower_frames(source: &Object) -> Result<Object, ObjectError> {
    let mut object = source.clone();
    lower_frames_in(&mut object)?;
    Ok(object)
}

pub(crate) fn lower_frames_in(object: &mut Object) -> Result<(), ObjectError> {
    let frames = std::mem::take(&mut object.frames);
    if frames.is_empty() {
        return Ok(());
    }
    for frame in &frames {
        validate_frame(object, frame)?;
    }
    let conventions = conventions(object);
    let darwin = object.target.format() == Format::MachO;
    let mut dwarf: Vec<&Frame> = Vec::new();
    if darwin {
        let compact = object.add_section("__LD,__compact_unwind", SectionKind::Data, 8);
        for frame in &frames {
            let encoding = compact_encoding(frame);
            if encoding == UNWIND_ARM64_MODE_DWARF {
                dwarf.push(frame);
            }
            let size = u32::try_from(frame.size_bytes).map_err(|_| bad_frame(object, frame, "function larger than 4 GiB"))?;
            let mut entry = [0u8; 32];
            entry[8..12].copy_from_slice(&size.to_le_bytes());
            entry[12..16].copy_from_slice(&encoding.to_le_bytes());
            let at = object.append(compact, &entry, 8);
            let pointers = [(0, Some(frame.function)), (16, frame.personality), (24, frame.lsda)];
            for (field, symbol) in pointers {
                if let Some(symbol) = symbol {
                    object.add_relocation(
                        compact,
                        Relocation {
                            offset_bytes: at + field,
                            symbol,
                            addend: 0,
                            kind: RelocKind::Abs64,
                        },
                    );
                }
            }
        }
    } else {
        dwarf.extend(frames.iter());
    }
    if dwarf.is_empty() {
        return Ok(());
    }
    let eh_frame: SectionId = object.add_section(".eh_frame", SectionKind::EhFrame, 8);
    let section = &mut object.sections[eh_frame.index()];
    section.bytes.reserve(dwarf.len() * FDE_RESERVE_BYTES);
    section.relocations.reserve(dwarf.len() * 2);
    object.symbols.reserve(dwarf.len());
    let mut refs: BTreeMap<SymbolId, SymbolId> = BTreeMap::new();
    let mut aliases: Vec<Option<SymbolId>> = vec![None; object.symbols.len()];
    let mut cies: Vec<(CieKey, u64)> = Vec::new();
    let pointer_kind = pointer_reloc(&conventions);
    let mut entry: Vec<u8> = Vec::new();
    for frame in dwarf {
        let found = cies
            .iter()
            .find(|(key, _)| key.personality == frame.personality && key.lsda == frame.lsda.is_some())
            .map(|(_, at)| *at);
        let cie_at = match found {
            Some(at) => at,
            None => {
                let mut entry = vec![0u8; 4];
                entry.extend_from_slice(&0u32.to_le_bytes());
                entry.push(1);
                let mut augmentation = String::from("z");
                if frame.personality.is_some() {
                    augmentation.push('P');
                }
                if frame.lsda.is_some() {
                    augmentation.push('L');
                }
                augmentation.push('R');
                entry.extend_from_slice(augmentation.as_bytes());
                entry.push(0);
                uleb(&mut entry, 1);
                sleb(&mut entry, conventions.data_align);
                uleb(&mut entry, u64::from(conventions.return_register));
                let mut data = Vec::new();
                let mut personality_field = None;
                if frame.personality.is_some() {
                    data.push(0x9b);
                    personality_field = Some(data.len());
                    data.extend_from_slice(&[0; 4]);
                }
                if frame.lsda.is_some() {
                    data.push(conventions.pointer_encoding);
                }
                data.push(conventions.pointer_encoding);
                uleb(&mut entry, data.len() as u64);
                let data_start = entry.len();
                entry.extend_from_slice(&data);
                for &cfi in &conventions.initial {
                    encode_cfi(object, frame, cfi, conventions.data_align, &mut entry)?;
                }
                finish_entry(&mut entry, conventions.pointer_bytes as usize);
                let at = object.append(eh_frame, &entry, conventions.pointer_bytes);
                if let (Some(personality), Some(field)) = (frame.personality, personality_field) {
                    let target = personality_pointer(object, personality, &mut refs);
                    let kind = if darwin { RelocKind::PointerToGotPc32 } else { RelocKind::Pc32 };
                    let offset_bytes = at + (data_start + field) as u64;
                    object.add_relocation(
                        eh_frame,
                        Relocation {
                            offset_bytes,
                            symbol: target,
                            addend: 0,
                            kind,
                        },
                    );
                }
                cies.push((
                    CieKey {
                        personality: frame.personality,
                        lsda: frame.lsda.is_some(),
                    },
                    at,
                ));
                at
            }
        };
        let fde_at = crate::align_up(object.sections[eh_frame.index()].bytes.len() as u64, conventions.pointer_bytes);
        entry.clear();
        entry.resize(4, 0);
        let cie_pointer = (fde_at + 4 - cie_at) as u32;
        entry.extend_from_slice(&cie_pointer.to_le_bytes());
        let begin_field = entry.len();
        entry.resize(entry.len() + conventions.pointer_bytes as usize, 0);
        if conventions.pointer_bytes == 8 {
            entry.extend_from_slice(&frame.size_bytes.to_le_bytes());
        } else {
            let size = u32::try_from(frame.size_bytes).map_err(|_| bad_frame(object, frame, "function larger than 4 GiB"))?;
            entry.extend_from_slice(&size.to_le_bytes());
        }
        let mut lsda_field = None;
        if frame.lsda.is_some() {
            uleb(&mut entry, conventions.pointer_bytes);
            lsda_field = Some(entry.len());
            entry.resize(entry.len() + conventions.pointer_bytes as usize, 0);
        } else {
            uleb(&mut entry, 0);
        }
        let mut location = 0u32;
        for &(offset, cfi) in &frame.cfi {
            advance(offset - location, &mut entry);
            location = offset;
            encode_cfi(object, frame, cfi, conventions.data_align, &mut entry)?;
        }
        finish_entry(&mut entry, conventions.pointer_bytes as usize);
        let at = object.append(eh_frame, &entry, conventions.pointer_bytes);
        assert_eq!(at, fde_at);
        let begin = local_alias(object, frame.function, &mut aliases);
        object.add_relocation(
            eh_frame,
            Relocation {
                offset_bytes: at + begin_field as u64,
                symbol: begin,
                addend: 0,
                kind: pointer_kind,
            },
        );
        if let (Some(lsda), Some(field)) = (frame.lsda, lsda_field) {
            let lsda = local_alias(object, lsda, &mut aliases);
            object.add_relocation(
                eh_frame,
                Relocation {
                    offset_bytes: at + field as u64,
                    symbol: lsda,
                    addend: 0,
                    kind: pointer_kind,
                },
            );
        }
    }
    Ok(())
}
