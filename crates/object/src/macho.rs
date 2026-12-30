use crate::{
    Binding, Definition, Object, ObjectError, Out, RelocKind, Relocation, SectionKind, StringTable, Symbol, SymbolKind, Visibility,
    align_up,
};
use nanorust_index::DenseBitSet;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering};

pub(crate) const FNID_SECTION: &str = ".nanorust.fnid";
pub(crate) const IR_SECTION: &str = ".nanorust.ir";
pub(crate) const MACHO_META_SEGMENT: &str = "__DATA";
pub(crate) const MACHO_FNID_SECTION: &str = "__nr_fnid";
pub(crate) const MACHO_IR_SECTION: &str = "__nr_ir";

static ARM_REJECT_FNID_SECTION: AtomicBool = AtomicBool::new(false);
static ARM_FNID_NAME_MISMATCH: AtomicBool = AtomicBool::new(false);

pub(crate) fn arm_reject_fnid(armed: bool) {
    ARM_REJECT_FNID_SECTION.store(armed, Ordering::Relaxed);
}

pub(crate) fn arm_fnid_name_mismatch(armed: bool) {
    ARM_FNID_NAME_MISMATCH.store(armed, Ordering::Relaxed);
}

const MH_MAGIC_64: u32 = 0xfeed_facf;
const CPU_TYPE_ARM64: u32 = 0x0100_000c;
const MH_OBJECT: u32 = 1;
const MH_SUBSECTIONS_VIA_SYMBOLS: u32 = 0x2000;
const LC_SEGMENT_64: u32 = 0x19;
const LC_SYMTAB: u32 = 0x2;
const LC_DYSYMTAB: u32 = 0xb;
const LC_BUILD_VERSION: u32 = 0x32;
const PLATFORM_MACOS: u32 = 1;
const HEADER_SIZE_BYTES: u64 = 32;
const SEGMENT_COMMAND_SIZE_BYTES: u64 = 72;
const SECTION_HEADER_SIZE_BYTES: u64 = 80;
const BUILD_VERSION_SIZE_BYTES: u64 = 24;
const SYMTAB_COMMAND_SIZE_BYTES: u64 = 24;
const DYSYMTAB_COMMAND_SIZE_BYTES: u64 = 80;
const NLIST_SIZE_BYTES: u64 = 16;
const RELOCATION_SIZE_BYTES: u64 = 8;
const SECTION_COUNT_MAX: usize = 255;

const S_REGULAR: u32 = 0x0;
const S_ZEROFILL: u32 = 0x1;
const S_CSTRING_LITERALS: u32 = 0x2;
const S_4BYTE_LITERALS: u32 = 0x3;
const S_8BYTE_LITERALS: u32 = 0x4;
const S_LITERAL_POINTERS: u32 = 0x5;
const S_MOD_INIT_FUNC_POINTERS: u32 = 0x9;
const S_MOD_TERM_FUNC_POINTERS: u32 = 0xa;
const S_COALESCED: u32 = 0xb;
const S_INTERPOSING: u32 = 0xd;
const S_16BYTE_LITERALS: u32 = 0xe;
const S_THREAD_LOCAL_REGULAR: u32 = 0x11;
const S_THREAD_LOCAL_ZEROFILL: u32 = 0x12;
const S_THREAD_LOCAL_VARIABLES: u32 = 0x13;
const SECTION_TYPE_MASK: u32 = 0x0000_00ff;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_NO_TOC: u32 = 0x4000_0000;
const S_ATTR_STRIP_STATIC_SYMS: u32 = 0x2000_0000;
const S_ATTR_NO_DEAD_STRIP: u32 = 0x1000_0000;
const S_ATTR_LIVE_SUPPORT: u32 = 0x0800_0000;
const S_ATTR_SELF_MODIFYING_CODE: u32 = 0x0400_0000;
const S_ATTR_DEBUG: u32 = 0x0200_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;
const S_ATTR_EXT_RELOC: u32 = 0x0000_0200;
const S_ATTR_LOC_RELOC: u32 = 0x0000_0100;

const N_EXT: u8 = 0x01;
const N_ABS: u8 = 0x02;
const N_SECT: u8 = 0x0e;
const N_PEXT: u8 = 0x10;
const N_NO_DEAD_STRIP: u16 = 0x20;
const N_WEAK_REF: u16 = 0x40;
const N_WEAK_DEF: u16 = 0x80;

const ARM64_RELOC_UNSIGNED: u32 = 0;
const ARM64_RELOC_SUBTRACTOR: u32 = 1;
const ARM64_RELOC_ADDEND: u32 = 10;
const ADDEND_MIN: i64 = -(1 << 23);
const ADDEND_MAX: i64 = (1 << 23) - 1;

const TLV_BOOTSTRAP: &str = "_tlv_bootstrap";
const THREAD_VARS: &str = "__DATA,__thread_vars";

pub(crate) fn arm64_type(kind: RelocKind) -> Option<u32> {
    Some(match kind {
        RelocKind::Abs64 => 0,
        RelocKind::Pc32 | RelocKind::Pc64 => 1,
        RelocKind::A64Call26 | RelocKind::A64Jump26 => 2,
        RelocKind::A64AdrPage21 => 3,
        RelocKind::A64AddLo12
        | RelocKind::A64Ldst8Lo12
        | RelocKind::A64Ldst16Lo12
        | RelocKind::A64Ldst32Lo12
        | RelocKind::A64Ldst64Lo12
        | RelocKind::A64Ldst128Lo12 => 4,
        RelocKind::A64GotPage21 => 5,
        RelocKind::A64GotLo12 => 6,
        RelocKind::A64TlvPage21 => 8,
        RelocKind::A64TlvLo12 => 9,
        RelocKind::PointerToGotPc32 => 7,
        _ => return None,
    })
}

fn pc_relative(kind: RelocKind) -> bool {
    matches!(
        kind,
        RelocKind::A64Call26 | RelocKind::A64Jump26 | RelocKind::A64AdrPage21 | RelocKind::A64GotPage21 | RelocKind::A64TlvPage21
    )
}

fn takes_addend_record(kind: RelocKind) -> bool {
    matches!(
        kind,
        RelocKind::A64Call26
            | RelocKind::A64Jump26
            | RelocKind::A64AdrPage21
            | RelocKind::A64AddLo12
            | RelocKind::A64Ldst8Lo12
            | RelocKind::A64Ldst16Lo12
            | RelocKind::A64Ldst32Lo12
            | RelocKind::A64Ldst64Lo12
            | RelocKind::A64Ldst128Lo12
    )
}

fn parse_section_type(token: &str) -> Option<u32> {
    Some(match token {
        "regular" => S_REGULAR,
        "zerofill" => S_ZEROFILL,
        "cstring_literals" => S_CSTRING_LITERALS,
        "4byte_literals" => S_4BYTE_LITERALS,
        "8byte_literals" => S_8BYTE_LITERALS,
        "literal_pointers" => S_LITERAL_POINTERS,
        "mod_init_funcs" => S_MOD_INIT_FUNC_POINTERS,
        "mod_term_funcs" => S_MOD_TERM_FUNC_POINTERS,
        "coalesced" => S_COALESCED,
        "interposing" => S_INTERPOSING,
        "16byte_literals" => S_16BYTE_LITERALS,
        "thread_local_regular" => S_THREAD_LOCAL_REGULAR,
        "thread_local_zerofill" => S_THREAD_LOCAL_ZEROFILL,
        "thread_local_variables" => S_THREAD_LOCAL_VARIABLES,
        _ => return None,
    })
}

fn parse_section_attr(token: &str) -> Option<u32> {
    Some(match token {
        "pure_instructions" => S_ATTR_PURE_INSTRUCTIONS,
        "no_toc" => S_ATTR_NO_TOC,
        "strip_static_syms" => S_ATTR_STRIP_STATIC_SYMS,
        "no_dead_strip" => S_ATTR_NO_DEAD_STRIP,
        "live_support" => S_ATTR_LIVE_SUPPORT,
        "self_modifying_code" => S_ATTR_SELF_MODIFYING_CODE,
        "debug" => S_ATTR_DEBUG,
        "some_instructions" => S_ATTR_SOME_INSTRUCTIONS,
        "ext_reloc" => S_ATTR_EXT_RELOC,
        "loc_reloc" => S_ATTR_LOC_RELOC,
        _ => return None,
    })
}

pub(crate) fn flags_is_zero_fill(flags: u32) -> bool {
    matches!(flags & SECTION_TYPE_MASK, S_ZEROFILL | S_THREAD_LOCAL_ZEROFILL)
}

pub(crate) fn segment_section_flags(object: &Object, name: &str, kind: SectionKind) -> Result<(String, String, u32), ObjectError> {
    if name.contains(',') && !name.starts_with('.') {
        let mut parts = name.split(',');
        let segment = parts.next().unwrap_or("").trim();
        let section = parts.next().unwrap_or("").trim();
        if segment.len() > 16 || section.len() > 16 || segment.is_empty() || section.is_empty() {
            return Err(ObjectError::Unsupported {
                target: object.target,
                what: format!("Mach-O section name {name}"),
            });
        }
        let mut explicit_type: Option<u32> = None;
        let mut explicit_attrs = 0u32;
        let mut saw_extra = false;
        for part in parts {
            saw_extra = true;
            let trimmed = part.trim();
            if trimmed.is_empty() {
                return Err(ObjectError::Unsupported {
                    target: object.target,
                    what: format!("Mach-O section name {name}"),
                });
            }
            for token in trimmed.split('+') {
                let token = token.trim();
                if token.is_empty() {
                    return Err(ObjectError::Unsupported {
                        target: object.target,
                        what: format!("Mach-O section name {name}"),
                    });
                }
                if let Some(ty) = parse_section_type(token) {
                    if let Some(prev) = explicit_type
                        && prev != ty
                    {
                        return Err(ObjectError::Unsupported {
                            target: object.target,
                            what: format!("Mach-O section name {name}"),
                        });
                    }
                    explicit_type = Some(ty);
                } else if let Some(attr) = parse_section_attr(token) {
                    explicit_attrs |= attr;
                } else {
                    return Err(ObjectError::Unsupported {
                        target: object.target,
                        what: format!("Mach-O section name {name}"),
                    });
                }
            }
        }
        let flags = if !saw_extra {
            section_flags(kind, segment, section)
        } else {
            let base_type = explicit_type.unwrap_or_else(|| section_flags(kind, segment, section) & SECTION_TYPE_MASK);
            base_type | explicit_attrs
        };
        return Ok((segment.to_string(), section.to_string(), flags));
    }
    let (segment, section) = default_segment_section(object, name, kind)?;
    let flags = section_flags(kind, &segment, &section);
    Ok((segment, section, flags))
}

fn default_segment_section(object: &Object, name: &str, kind: SectionKind) -> Result<(String, String), ObjectError> {
    let (segment, section) = match kind {
        SectionKind::Text => ("__TEXT", "__text"),
        SectionKind::Data => ("__DATA", "__data"),
        SectionKind::ReadOnly => ("__TEXT", "__const"),
        SectionKind::ReadOnlyStrings => ("__TEXT", "__cstring"),
        SectionKind::ReadOnlyRelocated => ("__DATA", "__const"),
        SectionKind::ZeroFill => ("__DATA", "__bss"),
        SectionKind::TlsData => ("__DATA", "__thread_data"),
        SectionKind::TlsZeroFill => ("__DATA", "__thread_bss"),
        SectionKind::InitArray => ("__DATA", "__mod_init_func"),
        SectionKind::FiniArray => ("__DATA", "__mod_term_func"),
        SectionKind::EhFrame => ("__TEXT", "__eh_frame"),
        SectionKind::Unallocated => {
            if name == FNID_SECTION && ARM_REJECT_FNID_SECTION.load(Ordering::Relaxed) {
                return Err(ObjectError::Unsupported {
                    target: object.target,
                    what: format!("unallocated section {name}"),
                });
            }
            if let Some(rest) = name.strip_prefix(".debug_") {
                let section = format!("__debug_{rest}");
                if section.len() > 16 {
                    return Err(ObjectError::Unsupported {
                        target: object.target,
                        what: format!("Mach-O section name {section}"),
                    });
                }
                return Ok(("__DWARF".to_string(), section));
            }
            let Some(section) = custom_unallocated_section(name) else {
                return Err(ObjectError::Unsupported {
                    target: object.target,
                    what: format!("unallocated section {name}"),
                });
            };
            return Ok((MACHO_META_SEGMENT.to_string(), section));
        }
        SectionKind::Note => {
            return Err(ObjectError::Unsupported {
                target: object.target,
                what: format!("note section {name}"),
            });
        }
    };
    Ok((segment.to_string(), section.to_string()))
}

fn custom_unallocated_section(name: &str) -> Option<String> {
    if name.is_empty() {
        return None;
    }
    if name == FNID_SECTION {
        return Some(MACHO_FNID_SECTION.to_string());
    }
    if name == IR_SECTION {
        return Some(MACHO_IR_SECTION.to_string());
    }
    let candidate = if let Some(rest) = name.strip_prefix(".nanorust.") {
        if rest.is_empty() {
            return None;
        }
        format!("__nr_{rest}")
    } else {
        let trimmed = name.trim_start_matches('.');
        if trimmed.is_empty() {
            return None;
        }
        if trimmed.starts_with("__") {
            trimmed.to_string()
        } else {
            format!("__{trimmed}")
        }
    };
    let clean: String = candidate
        .bytes()
        .map(|byte| {
            if byte.is_ascii_alphanumeric() || byte == b'_' {
                byte as char
            } else {
                '_'
            }
        })
        .collect();
    if clean.len() <= 16 {
        return Some(clean);
    }
    let mut hash = 0x811c_9dc5u32;
    for &byte in name.as_bytes() {
        hash ^= u32::from(byte);
        hash = hash.wrapping_mul(0x0100_0193);
    }
    Some(format!("{}_{hash:08x}", &clean[..7]))
}

pub(crate) fn canonical_section_name(segment: &str, section: &str) -> String {
    if segment == MACHO_META_SEGMENT && section == MACHO_FNID_SECTION {
        return FNID_SECTION.to_string();
    }
    if segment == MACHO_META_SEGMENT && section == MACHO_IR_SECTION {
        return IR_SECTION.to_string();
    }
    format!("{segment},{section}")
}

pub(crate) fn read_section_name(segment: &str, section: &str) -> String {
    if segment == MACHO_META_SEGMENT && section == MACHO_FNID_SECTION && ARM_FNID_NAME_MISMATCH.load(Ordering::Relaxed) {
        return format!("{segment},{section}");
    }
    canonical_section_name(segment, section)
}

pub(crate) fn section_flags(kind: SectionKind, segment: &str, section: &str) -> u32 {
    if section == "__thread_vars" {
        return S_THREAD_LOCAL_VARIABLES;
    }
    if section == "__compact_unwind" {
        return S_REGULAR | S_ATTR_DEBUG;
    }
    match kind {
        SectionKind::Text => S_REGULAR | S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS,
        SectionKind::Data | SectionKind::ReadOnly | SectionKind::ReadOnlyRelocated | SectionKind::Note => S_REGULAR,
        SectionKind::ReadOnlyStrings => S_CSTRING_LITERALS,
        SectionKind::ZeroFill => S_ZEROFILL,
        SectionKind::TlsData => S_THREAD_LOCAL_REGULAR,
        SectionKind::TlsZeroFill => S_THREAD_LOCAL_ZEROFILL,
        SectionKind::InitArray => S_MOD_INIT_FUNC_POINTERS,
        SectionKind::FiniArray => S_MOD_TERM_FUNC_POINTERS,
        SectionKind::EhFrame => S_COALESCED | S_ATTR_NO_TOC | S_ATTR_STRIP_STATIC_SYMS | S_ATTR_LIVE_SUPPORT,
        SectionKind::Unallocated => {
            if segment == "__DWARF" {
                S_ATTR_DEBUG
            } else {
                S_REGULAR
            }
        }
    }
}

pub(crate) fn lower_thread_locals(object: &Object) -> Object {
    let mut lowered = object.clone();
    let tls: Vec<usize> = (0..object.symbols.len())
        .filter(|&i| match object.symbols[i].definition {
            Definition::Defined { section, .. } => object.sections[section.index()].kind.is_tls(),
            _ => false,
        })
        .collect();
    if tls.is_empty() {
        return lowered;
    }
    let vars = lowered.add_section(THREAD_VARS, SectionKind::Data, 8);
    let bootstrap = lowered.import(TLV_BOOTSTRAP, SymbolKind::NoType);
    let mut descriptors: std::collections::BTreeMap<(crate::SectionId, u64), u64> = std::collections::BTreeMap::new();
    for index in tls {
        let original = object.symbols[index].clone();
        let at = if let Definition::Defined { section, offset_bytes, .. } = original.definition
            && let Some(&existing) = descriptors.get(&(section, offset_bytes))
        {
            existing
        } else {
            let init = lowered.add_symbol(Symbol {
                name: format!("{}$tlv$init", original.name),
                binding: Binding::Local,
                visibility: Visibility::Default,
                kind: SymbolKind::Tls,
                definition: original.definition,
            });
            let at = lowered.append(vars, &[0; 24], 8);
            lowered.add_relocation(
                vars,
                Relocation {
                    offset_bytes: at,
                    symbol: bootstrap,
                    addend: 0,
                    kind: RelocKind::Abs64,
                },
            );
            lowered.add_relocation(
                vars,
                Relocation {
                    offset_bytes: at + 16,
                    symbol: init,
                    addend: 0,
                    kind: RelocKind::Abs64,
                },
            );
            if let Definition::Defined { section, offset_bytes, .. } = original.definition {
                descriptors.insert((section, offset_bytes), at);
            }
            at
        };
        lowered.symbols[index].definition = Definition::Defined {
            section: vars,
            offset_bytes: at,
            size_bytes: 24,
        };
    }
    lowered
}

pub(crate) struct Merged {
    pub segment: String,
    pub section: String,
    pub flags: u32,
    pub align_bytes: u64,
    pub size_bytes: u64,
    pub address: u64,
}

impl Merged {
    pub(crate) fn is_zero_fill(&self) -> bool {
        flags_is_zero_fill(self.flags)
    }
}

pub(crate) struct Layout {
    pub merged: Vec<Merged>,
    pub order: Vec<usize>,
    pub number: Vec<u8>,
    pub piece_merged: Vec<usize>,
    pub piece_offset: Vec<u64>,
    pub vm_size: u64,
    pub file_size: u64,
}

pub(crate) fn mangle(name: &str) -> String {
    match name.strip_prefix('\u{1}') {
        Some(raw) => raw.to_string(),
        None => format!("_{name}"),
    }
}

pub(crate) fn check_visibility(object: &Object) -> Result<(), ObjectError> {
    for symbol in &object.symbols {
        if symbol.visibility == Visibility::Protected {
            return Err(ObjectError::Unsupported {
                target: object.target,
                what: format!("protected visibility of {}", symbol.name),
            });
        }
    }
    Ok(())
}

struct Record {
    address: u32,
    word: u32,
}

struct Entry {
    source: Option<usize>,
    name: Vec<u8>,
    kind: u8,
    section: u8,
    desc: u16,
    value: u64,
}

fn record_word(symbol: u32, pcrel: u32, length: u32, external: u32, kind: u32) -> u32 {
    assert!(symbol < (1 << 24));
    symbol | (pcrel << 24) | (length << 25) | (external << 27) | (kind << 28)
}

pub(crate) fn layout(object: &Object) -> Result<Layout, ObjectError> {
    let mut merged: Vec<Merged> = Vec::new();
    let mut by_name: BTreeMap<(String, String), usize> = BTreeMap::new();
    let mut piece_merged = vec![0usize; object.sections.len()];
    let mut piece_offset = vec![0u64; object.sections.len()];
    for (index, section) in object.sections.iter().enumerate() {
        let (segment, name, flags) = segment_section_flags(object, &section.name, section.kind)?;
        let sec_zero_fill = flags_is_zero_fill(flags);
        if sec_zero_fill && (!section.relocations.is_empty() || section.bytes.iter().any(|&b| b != 0)) {
            return Err(ObjectError::Unsupported {
                target: object.target,
                what: format!("zerofill section {} has non-zero bytes or relocations", section.name),
            });
        }
        if section.kind.is_zero_fill() && !sec_zero_fill {
            return Err(ObjectError::Unsupported {
                target: object.target,
                what: format!("zero-fill section {} has non-zerofill Mach-O type", section.name),
            });
        }
        let key = (segment.clone(), name.clone());
        let at = match by_name.get(&key) {
            Some(&at) => {
                let target = &mut merged[at];
                if (target.flags & SECTION_TYPE_MASK) != (flags & SECTION_TYPE_MASK) {
                    return Err(ObjectError::Unsupported {
                        target: object.target,
                        what: format!("section {} conflicts with Mach-O section type", section.name),
                    });
                }
                target.flags |= flags & !SECTION_TYPE_MASK;
                at
            }
            None => {
                merged.push(Merged {
                    segment,
                    section: name,
                    flags,
                    align_bytes: 1,
                    size_bytes: 0,
                    address: 0,
                });
                by_name.insert(key, merged.len() - 1);
                merged.len() - 1
            }
        };
        let target = &mut merged[at];
        if target.is_zero_fill() != sec_zero_fill {
            return Err(ObjectError::Unsupported {
                target: object.target,
                what: format!("section {} mixes zero fill and bytes", section.name),
            });
        }
        let offset = align_up(target.size_bytes, section.align_bytes);
        target.size_bytes = offset + section.size_bytes();
        target.align_bytes = target.align_bytes.max(section.align_bytes);
        piece_merged[index] = at;
        piece_offset[index] = offset;
    }
    if merged.len() > SECTION_COUNT_MAX {
        return Err(ObjectError::TooLarge {
            what: "Mach-O sections".to_string(),
            count: merged.len() as u64,
            max: SECTION_COUNT_MAX as u64,
        });
    }
    let mut order: Vec<usize> = (0..merged.len()).filter(|&i| !merged[i].is_zero_fill()).collect();
    order.extend((0..merged.len()).filter(|&i| merged[i].is_zero_fill()));
    let mut number = vec![0u8; merged.len()];
    let mut address = 0u64;
    for (position, &at) in order.iter().enumerate() {
        number[at] = (position + 1) as u8;
        address = align_up(address, merged[at].align_bytes);
        merged[at].address = address;
        address += merged[at].size_bytes;
    }
    let file_size = order
        .iter()
        .filter(|&&at| !merged[at].is_zero_fill())
        .map(|&at| merged[at].address + merged[at].size_bytes)
        .max()
        .unwrap_or(0);

    Ok(Layout {
        merged,
        order,
        number,
        piece_merged,
        piece_offset,
        vm_size: address,
        file_size,
    })
}

pub(crate) fn write(object: &Object) -> Result<Vec<u8>, ObjectError> {
    check_visibility(object)?;
    let object = &lower_thread_locals(object);
    let Layout {
        merged,
        order,
        number,
        piece_merged,
        piece_offset,
        vm_size,
        file_size,
    } = layout(object)?;

    let mut anchored = DenseBitSet::new_empty(merged.len());
    for (index, section) in object.sections.iter().enumerate() {
        if section
            .relocations
            .iter()
            .any(|r| matches!(r.kind, RelocKind::Pc32 | RelocKind::Pc64))
        {
            anchored.insert(piece_merged[index]);
        }
    }

    let mut locals: Vec<Entry> = Vec::new();
    let mut externals: Vec<Entry> = Vec::new();
    let mut undefined: Vec<Entry> = Vec::new();
    for (count, at) in anchored.iter().enumerate() {
        let name = format!("ltmp{count}").into_bytes();
        locals.push(Entry {
            source: None,
            name,
            kind: N_SECT,
            section: number[at],
            desc: 0,
            value: merged[at].address,
        });
    }
    let mut symbol_section = vec![usize::MAX; object.symbols.len()];
    for (index, symbol) in object.symbols.iter().enumerate() {
        let external = symbol.binding != Binding::Local;
        let mut desc = 0u16;
        let mut kind = if external { N_EXT } else { 0 };
        if external && symbol.visibility == Visibility::Hidden {
            kind |= N_PEXT;
        }
        let (section, value) = match symbol.definition {
            Definition::Undefined => {
                if symbol.binding == Binding::Weak {
                    desc |= N_WEAK_REF;
                }
                (0u8, 0u64)
            }
            Definition::Absolute { value } => {
                kind |= N_ABS;
                (0, value)
            }
            Definition::Common { size_bytes, align_bytes } => {
                if !external {
                    return Err(ObjectError::Unsupported {
                        target: object.target,
                        what: format!("local common symbol {}", symbol.name),
                    });
                }
                desc |= (align_bytes.trailing_zeros() as u16) << 8;
                (0, size_bytes)
            }
            Definition::Defined { section, offset_bytes, .. } => {
                kind |= N_SECT;
                if symbol.binding == Binding::Weak {
                    desc |= N_WEAK_DEF;
                }
                if object.sections[section.index()].retain {
                    desc |= N_NO_DEAD_STRIP;
                }
                let at = piece_merged[section.index()];
                symbol_section[index] = at;
                (number[at], merged[at].address + piece_offset[section.index()] + offset_bytes)
            }
        };
        let entry = Entry {
            source: Some(index),
            name: mangle(&symbol.name).into_bytes(),
            kind,
            section,
            desc,
            value,
        };
        if !external {
            locals.push(entry);
        } else if matches!(symbol.definition, Definition::Undefined | Definition::Common { .. }) {
            undefined.push(entry);
        } else {
            externals.push(entry);
        }
    }
    externals.sort_by(|a, b| a.name.cmp(&b.name));
    undefined.sort_by(|a, b| a.name.cmp(&b.name));
    let local_count = locals.len() as u32;
    let external_count = externals.len() as u32;
    let undefined_count = undefined.len() as u32;
    let all: Vec<Entry> = locals.into_iter().chain(externals).chain(undefined).collect();
    let mut symbol_number = vec![0u32; object.symbols.len()];
    let mut atom_counts = vec![0usize; merged.len()];
    for entry in &all {
        match entry.source {
            Some(index) => {
                if symbol_section[index] != usize::MAX {
                    atom_counts[symbol_section[index]] += 1;
                }
            }
            None => {
                let at = (0..merged.len()).find(|&at| number[at] == entry.section).unwrap_or(0);
                atom_counts[at] += 1;
            }
        }
    }
    let mut atoms: Vec<Vec<(u64, u32)>> = atom_counts.into_iter().map(Vec::with_capacity).collect();
    for (position, entry) in all.iter().enumerate() {
        match entry.source {
            Some(index) => {
                symbol_number[index] = position as u32;
                if symbol_section[index] != usize::MAX {
                    atoms[symbol_section[index]].push((entry.value, position as u32));
                }
            }
            None => {
                let at = (0..merged.len()).find(|&at| number[at] == entry.section).unwrap_or(0);
                atoms[at].push((entry.value, position as u32));
            }
        }
    }
    for list in &mut atoms {
        list.sort();
    }

    let mut contents: Vec<Vec<u8>> = merged
        .iter()
        .map(|m| {
            if m.is_zero_fill() {
                Vec::new()
            } else {
                vec![0u8; m.size_bytes as usize]
            }
        })
        .collect();
    let mut record_counts = vec![0usize; merged.len()];
    for (index, section) in object.sections.iter().enumerate() {
        let at = piece_merged[index];
        for relocation in &section.relocations {
            let extra = match relocation.kind {
                RelocKind::Pc32 | RelocKind::Pc64 => 2,
                RelocKind::Abs64 => 1,
                _ => 1 + usize::from(relocation.addend != 0),
            };
            record_counts[at] += extra;
        }
    }
    let mut records: Vec<Vec<Record>> = record_counts.into_iter().map(Vec::with_capacity).collect();
    for (index, section) in object.sections.iter().enumerate() {
        let at = piece_merged[index];
        let base = piece_offset[index];
        if !merged[at].is_zero_fill() {
            contents[at][base as usize..base as usize + section.bytes.len()].copy_from_slice(&section.bytes);
        }
        for relocation in &section.relocations {
            let place = base + relocation.offset_bytes;
            let Some(kind) = arm64_type(relocation.kind) else {
                return Err(ObjectError::Unsupported {
                    target: object.target,
                    what: format!("relocation {:?}", relocation.kind),
                });
            };
            let target = symbol_number[relocation.symbol.index()];
            let address = u32::try_from(place).map_err(|_| ObjectError::TooLarge {
                what: format!("bytes in Mach-O section {}", merged[at].section),
                count: place,
                max: u64::from(u32::MAX),
            })?;
            let out_of_range = || ObjectError::RelocationAddendOutOfRange {
                section: section.name.clone(),
                offset_bytes: relocation.offset_bytes,
                addend: relocation.addend,
            };
            let start = place as usize;
            match relocation.kind {
                RelocKind::Abs64 => {
                    contents[at][start..start + 8].copy_from_slice(&relocation.addend.to_le_bytes());
                    records[at].push(Record {
                        address,
                        word: record_word(target, 0, 3, 1, ARM64_RELOC_UNSIGNED),
                    });
                }
                RelocKind::Pc32 | RelocKind::Pc64 => {
                    let here = merged[at].address + place;
                    let floor = atoms[at].partition_point(|&(value, _)| value <= here);
                    assert!(floor > 0);
                    let (anchor_address, anchor) = atoms[at][floor - 1];
                    let distance = (here - anchor_address) as i64;
                    let stored = relocation.addend.checked_sub(distance).ok_or_else(out_of_range)?;
                    let length = if relocation.kind == RelocKind::Pc64 { 3 } else { 2 };
                    if length == 3 {
                        contents[at][start..start + 8].copy_from_slice(&stored.to_le_bytes());
                    } else {
                        let narrow = i32::try_from(stored).map_err(|_| out_of_range())?;
                        contents[at][start..start + 4].copy_from_slice(&narrow.to_le_bytes());
                    }
                    records[at].push(Record {
                        address,
                        word: record_word(anchor, 0, length, 1, ARM64_RELOC_SUBTRACTOR),
                    });
                    records[at].push(Record {
                        address,
                        word: record_word(target, 0, length, 1, ARM64_RELOC_UNSIGNED),
                    });
                }
                _ => {
                    if relocation.addend != 0 {
                        if !takes_addend_record(relocation.kind) || !(ADDEND_MIN..=ADDEND_MAX).contains(&relocation.addend) {
                            return Err(out_of_range());
                        }
                        let payload = (relocation.addend as u32) & 0x00ff_ffff;
                        records[at].push(Record {
                            address,
                            word: record_word(payload, 0, 2, 0, ARM64_RELOC_ADDEND),
                        });
                    }
                    let pcrel = u32::from(pc_relative(relocation.kind));
                    records[at].push(Record {
                        address,
                        word: record_word(target, pcrel, 2, 1, kind),
                    });
                }
            }
        }
    }

    let section_count = merged.len() as u64;
    let segment_size = SEGMENT_COMMAND_SIZE_BYTES + section_count * SECTION_HEADER_SIZE_BYTES;
    let commands_size = segment_size + BUILD_VERSION_SIZE_BYTES + SYMTAB_COMMAND_SIZE_BYTES + DYSYMTAB_COMMAND_SIZE_BYTES;
    let data_start = HEADER_SIZE_BYTES + commands_size;
    let mut cursor = align_up(data_start + file_size, 8);
    let mut relocation_offset = vec![0u64; merged.len()];
    for &at in &order {
        if records[at].is_empty() {
            continue;
        }
        relocation_offset[at] = cursor;
        cursor += records[at].len() as u64 * RELOCATION_SIZE_BYTES;
    }
    let symbols_offset = align_up(cursor, 8);
    let est_str_bytes: usize = all.iter().map(|entry| entry.name.len() + 1).sum::<usize>() + 1;
    let mut strings = StringTable::with_capacity(est_str_bytes, all.len());
    let names: Vec<u32> = all.iter().map(|entry| strings.add(&entry.name)).collect();
    let mut string_bytes = strings.bytes;
    string_bytes.resize(align_up(string_bytes.len() as u64, 8) as usize, 0);
    let strings_offset = symbols_offset + all.len() as u64 * NLIST_SIZE_BYTES;
    let total = strings_offset + string_bytes.len() as u64;
    if total > u64::from(u32::MAX) {
        return Err(ObjectError::TooLarge {
            what: "bytes in a Mach-O object".to_string(),
            count: total,
            max: u64::from(u32::MAX),
        });
    }

    let mut out = Out {
        bytes: Vec::with_capacity(total as usize),
    };
    out.u32(MH_MAGIC_64);
    out.u32(CPU_TYPE_ARM64);
    out.u32(0);
    out.u32(MH_OBJECT);
    out.u32(4);
    out.u32(commands_size as u32);
    out.u32(MH_SUBSECTIONS_VIA_SYMBOLS);
    out.u32(0);

    out.u32(LC_SEGMENT_64);
    out.u32(segment_size as u32);
    out.name16("");
    out.u64(0);
    out.u64(vm_size);
    out.u64(data_start);
    out.u64(file_size);
    out.u32(7);
    out.u32(7);
    out.u32(section_count as u32);
    out.u32(0);
    for &at in &order {
        let m = &merged[at];
        out.name16(&m.section);
        out.name16(&m.segment);
        out.u64(m.address);
        out.u64(m.size_bytes);
        out.u32(if m.is_zero_fill() { 0 } else { (data_start + m.address) as u32 });
        out.u32(m.align_bytes.trailing_zeros());
        out.u32(relocation_offset[at] as u32);
        out.u32(records[at].len() as u32);
        out.u32(m.flags);
        out.u32(0);
        out.u32(0);
        out.u32(0);
    }

    out.u32(LC_BUILD_VERSION);
    out.u32(BUILD_VERSION_SIZE_BYTES as u32);
    out.u32(PLATFORM_MACOS);
    out.u32(object.darwin_min_version.encode());
    out.u32(object.darwin_sdk_version.encode());
    out.u32(0);

    out.u32(LC_SYMTAB);
    out.u32(SYMTAB_COMMAND_SIZE_BYTES as u32);
    out.u32(symbols_offset as u32);
    out.u32(all.len() as u32);
    out.u32(strings_offset as u32);
    out.u32(string_bytes.len() as u32);

    out.u32(LC_DYSYMTAB);
    out.u32(DYSYMTAB_COMMAND_SIZE_BYTES as u32);
    out.u32(0);
    out.u32(local_count);
    out.u32(local_count);
    out.u32(external_count);
    out.u32(local_count + external_count);
    out.u32(undefined_count);
    for _ in 0..12 {
        out.u32(0);
    }
    assert_eq!(out.len(), data_start);

    for &at in &order {
        if merged[at].is_zero_fill() {
            continue;
        }
        out.bytes.resize((data_start + merged[at].address) as usize, 0);
        out.bytes.extend_from_slice(&contents[at]);
    }
    for &at in &order {
        if records[at].is_empty() {
            continue;
        }
        out.bytes.resize(relocation_offset[at] as usize, 0);
        for record in &records[at] {
            out.u32(record.address);
            out.u32(record.word);
        }
    }
    out.bytes.resize(symbols_offset as usize, 0);
    for (entry, name) in all.iter().zip(&names) {
        out.u32(*name);
        out.u8(entry.kind);
        out.u8(entry.section);
        out.u16(entry.desc);
        out.u64(entry.value);
    }
    out.bytes.extend_from_slice(&string_bytes);
    assert_eq!(out.len(), total);
    Ok(out.bytes)
}
