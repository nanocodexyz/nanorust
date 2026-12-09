use crate::{Arch, Format, RelocKind, Target, elf, macho};
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReadError {
    Truncated { what: &'static str, offset_bytes: u64 },
    BadMagic,
    Unsupported { what: String },
    BadIndex { what: &'static str, index: u64 },
}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReadError::Truncated { what, offset_bytes } => write!(f, "read: {what} truncated at {offset_bytes:#x}"),
            ReadError::BadMagic => write!(f, "read: not an ELF64 or Mach-O 64 little-endian object"),
            ReadError::Unsupported { what } => write!(f, "read: unsupported {what}"),
            ReadError::BadIndex { what, index } => write!(f, "read: {what} index {index} out of range"),
        }
    }
}

impl std::error::Error for ReadError {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummarySection {
    pub name: String,
    pub attributes: String,
    pub align_bytes: u64,
    pub size_bytes: u64,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SummaryTarget {
    Named { name: String, addend: i64 },
    Section { index: usize, addend: i64 },
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SummaryReloc {
    pub section: usize,
    pub offset_bytes: u64,
    pub kind: RelocKind,
    pub target: SummaryTarget,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SummarySymbol {
    pub name: String,
    pub binding: char,
    pub visibility: char,
    pub kind: char,
    pub definition: String,
    pub size_bytes: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Summary {
    pub target: Target,
    pub sections: Vec<SummarySection>,
    pub symbols: Vec<SummarySymbol>,
    pub relocations: Vec<SummaryReloc>,
    pub groups: Vec<(String, Vec<usize>)>,
}

pub(crate) fn canonical_kind(target: Target, kind: RelocKind) -> RelocKind {
    if target.format() != Format::MachO {
        return kind;
    }
    match kind {
        RelocKind::A64Jump26 => RelocKind::A64Call26,
        RelocKind::A64Ldst8Lo12
        | RelocKind::A64Ldst16Lo12
        | RelocKind::A64Ldst32Lo12
        | RelocKind::A64Ldst64Lo12
        | RelocKind::A64Ldst128Lo12 => RelocKind::A64AddLo12,
        other => other,
    }
}

pub(crate) fn masks_bytes(kind: RelocKind) -> bool {
    matches!(kind, RelocKind::Abs64 | RelocKind::Abs32 | RelocKind::Pc32 | RelocKind::Pc64)
}

impl Summary {
    pub fn normalize(&mut self, relocation_fields: &[(usize, u64, u64)]) {
        for &(section, offset, width) in relocation_fields {
            let bytes = &mut self.sections[section].bytes;
            let end = (offset + width).min(bytes.len() as u64);
            let start = offset.min(end);
            for byte in &mut bytes[start as usize..end as usize] {
                *byte = 0;
            }
        }
        self.symbols.sort();
        self.relocations.sort();
        for group in &mut self.groups {
            group.1.sort();
        }
        self.groups.sort();
    }

    pub fn lines(&self) -> Vec<String> {
        let mut lines = Vec::new();
        lines.push(format!("target {}", self.target.name()));
        for (index, section) in self.sections.iter().enumerate() {
            let mut hex = String::with_capacity(section.bytes.len() * 2);
            for byte in &section.bytes {
                hex.push_str(&format!("{byte:02x}"));
            }
            lines.push(format!(
                "section {index} {} {} align={} size={} bytes={hex}",
                section.name, section.attributes, section.align_bytes, section.size_bytes
            ));
        }
        for symbol in &self.symbols {
            lines.push(format!(
                "symbol {} bind={} vis={} kind={} def={} size={}",
                symbol.name, symbol.binding, symbol.visibility, symbol.kind, symbol.definition, symbol.size_bytes
            ));
        }
        for relocation in &self.relocations {
            let target = match &relocation.target {
                SummaryTarget::Named { name, addend } => format!("{name}{addend:+}"),
                SummaryTarget::Section { index, addend } => format!("section{index}{addend:+}"),
            };
            lines.push(format!(
                "reloc section{}+{:#x} {:?} {target}",
                relocation.section, relocation.offset_bytes, relocation.kind
            ));
        }
        for (signature, members) in &self.groups {
            lines.push(format!("group {signature} {members:?}"));
        }
        lines
    }

    pub fn validate_macho_compact_unwind(&self) -> Result<(), String> {
        if self.target.format() != Format::MachO {
            return Ok(());
        }
        for (sec_idx, section) in self.sections.iter().enumerate() {
            if section.name != "__LD,__compact_unwind" {
                continue;
            }
            if section.size_bytes % 32 != 0 || section.bytes.len() as u64 != section.size_bytes {
                return Err(format!(
                    "__LD,__compact_unwind size {} bytes={}",
                    section.size_bytes,
                    section.bytes.len()
                ));
            }
            let entry_count = (section.size_bytes / 32) as usize;
            for entry_idx in 0..entry_count {
                let base = entry_idx * 32;
                let base_u64 = base as u64;
                let encoding = u32::from_le_bytes([
                    section.bytes[base + 12],
                    section.bytes[base + 13],
                    section.bytes[base + 14],
                    section.bytes[base + 15],
                ]);
                let mode = encoding & crate::unwind::UNWIND_ARM64_MODE_MASK;
                let has_lsda_bit = (encoding & crate::unwind::UNWIND_HAS_LSDA) != 0;
                let has_reloc = |offset: u64| {
                    self.relocations
                        .iter()
                        .any(|r| r.section == sec_idx && r.offset_bytes == offset && r.kind == RelocKind::Abs64)
                };
                let has_fn_reloc = has_reloc(base_u64);
                let has_pers_reloc = has_reloc(base_u64 + 16);
                let has_lsda_reloc = has_reloc(base_u64 + 24);
                if !has_fn_reloc {
                    return Err(format!("compact unwind entry {entry_idx} missing function relocation"));
                }
                match mode {
                    crate::unwind::UNWIND_ARM64_MODE_DWARF => {
                        if has_lsda_bit || has_pers_reloc || has_lsda_reloc {
                            return Err(format!(
                                "compact unwind entry {entry_idx} DWARF mode has unexpected LSDA/personality (encoding={encoding:#x})"
                            ));
                        }
                    }
                    crate::unwind::UNWIND_ARM64_MODE_FRAME | crate::unwind::UNWIND_ARM64_MODE_FRAMELESS => {
                        if has_lsda_bit != has_lsda_reloc {
                            return Err(format!(
                                "compact unwind entry {entry_idx} UNWIND_HAS_LSDA={has_lsda_bit} mismatches lsda reloc={has_lsda_reloc} (encoding={encoding:#x})"
                            ));
                        }
                    }
                    _ => {
                        return Err(format!(
                            "compact unwind entry {entry_idx} has unknown arm64 mode {mode:#x} (encoding={encoding:#x})"
                        ));
                    }
                }
            }
        }
        Ok(())
    }
}

struct Bytes<'a> {
    data: &'a [u8],
}

impl Bytes<'_> {
    fn slice(&self, offset: u64, size: u64, what: &'static str) -> Result<&[u8], ReadError> {
        let end = offset.checked_add(size).ok_or(ReadError::Truncated {
            what,
            offset_bytes: offset,
        })?;
        if end > self.data.len() as u64 {
            return Err(ReadError::Truncated {
                what,
                offset_bytes: offset,
            });
        }
        Ok(&self.data[offset as usize..end as usize])
    }

    fn u8(&self, offset: u64, what: &'static str) -> Result<u8, ReadError> {
        Ok(self.slice(offset, 1, what)?[0])
    }

    fn u16(&self, offset: u64, what: &'static str) -> Result<u16, ReadError> {
        let s = self.slice(offset, 2, what)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    fn u32(&self, offset: u64, what: &'static str) -> Result<u32, ReadError> {
        let s = self.slice(offset, 4, what)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    fn u64(&self, offset: u64, what: &'static str) -> Result<u64, ReadError> {
        let s = self.slice(offset, 8, what)?;
        let mut word = [0u8; 8];
        word.copy_from_slice(s);
        Ok(u64::from_le_bytes(word))
    }
}

fn c_string(table: &[u8], offset: u64) -> Result<String, ReadError> {
    if offset > table.len() as u64 {
        return Err(ReadError::BadIndex {
            what: "string",
            index: offset,
        });
    }
    let rest = &table[offset as usize..];
    let end = rest.iter().position(|&b| b == 0).unwrap_or(rest.len());
    Ok(String::from_utf8_lossy(&rest[..end]).into_owned())
}

pub fn read(data: &[u8]) -> Result<Summary, ReadError> {
    if data.len() >= 4 && data[..4] == [0x7f, b'E', b'L', b'F'] {
        return read_elf(data);
    }
    if data.len() >= 4 && data[..4] == 0xfeed_facfu32.to_le_bytes() {
        return read_macho(data);
    }
    Err(ReadError::BadMagic)
}

struct ElfSection {
    name: String,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entsize: u64,
}

struct ElfSymbol {
    name: String,
    info: u8,
    section: u32,
    value: u64,
}

fn reloc_from_type(target: Target, kind: u32) -> Option<RelocKind> {
    let mapping: fn(RelocKind) -> Option<u32> = match target.arch() {
        Arch::X86_64 => elf::x86_64_type,
        Arch::Aarch64 => elf::aarch64_type,
    };
    RelocKind::ALL.iter().copied().find(|&k| mapping(k) == Some(kind))
}

fn read_elf(data: &[u8]) -> Result<Summary, ReadError> {
    let b = Bytes { data };
    if b.u8(4, "header")? != 2 || b.u8(5, "header")? != 1 || b.u16(16, "header")? != 1 {
        return Err(ReadError::Unsupported {
            what: "ELF class, byte order or type".to_string(),
        });
    }
    let target = match b.u16(18, "header")? {
        62 => Target::X86_64Linux,
        183 => Target::Aarch64Linux,
        other => {
            return Err(ReadError::Unsupported {
                what: format!("ELF machine {other}"),
            });
        }
    };
    let shoff = b.u64(40, "header")?;
    let mut shnum = u64::from(b.u16(60, "header")?);
    let mut shstrndx = u64::from(b.u16(62, "header")?);
    if shnum == 0 {
        shnum = b.u64(shoff + 32, "section header")?;
    }
    if shstrndx == 0xffff {
        shstrndx = u64::from(b.u32(shoff + 40, "section header")?);
    }
    let mut raw = Vec::new();
    for index in 0..shnum {
        let at = shoff + index * 64;
        raw.push((
            b.u32(at, "section header")?,
            ElfSection {
                name: String::new(),
                kind: b.u32(at + 4, "section header")?,
                flags: b.u64(at + 8, "section header")?,
                offset: b.u64(at + 24, "section header")?,
                size: b.u64(at + 32, "section header")?,
                link: b.u32(at + 40, "section header")?,
                info: b.u32(at + 44, "section header")?,
                align: b.u64(at + 48, "section header")?,
                entsize: b.u64(at + 56, "section header")?,
            },
        ));
    }
    let names_header = raw.get(shstrndx as usize).ok_or(ReadError::BadIndex {
        what: "shstrtab",
        index: shstrndx,
    })?;
    let names = b.slice(names_header.1.offset, names_header.1.size, "shstrtab")?.to_vec();
    let mut sections = Vec::with_capacity(raw.len());
    for (name, mut section) in raw {
        section.name = c_string(&names, u64::from(name))?;
        sections.push(section);
    }
    let structural = |s: &ElfSection| matches!(s.kind, 0 | 2 | 3 | 4 | 17 | 18) || s.name == ".note.GNU-stack";
    let mut summary_index = vec![usize::MAX; sections.len()];
    let mut summary = Summary {
        target,
        sections: Vec::new(),
        symbols: Vec::new(),
        relocations: Vec::new(),
        groups: Vec::new(),
    };
    let mut fields = Vec::new();
    for (index, section) in sections.iter().enumerate() {
        if structural(section) {
            continue;
        }
        summary_index[index] = summary.sections.len();
        let bytes = if section.kind == 8 {
            Vec::new()
        } else {
            b.slice(section.offset, section.size, "section")?.to_vec()
        };
        summary.sections.push(SummarySection {
            name: section.name.clone(),
            attributes: format!("type={:#x} flags={:#x} entsize={}", section.kind, section.flags, section.entsize),
            align_bytes: section.align.max(1),
            size_bytes: section.size,
            bytes,
        });
    }
    let summarized = |index: u32| -> Result<usize, ReadError> {
        match summary_index.get(index as usize) {
            Some(&at) if at != usize::MAX => Ok(at),
            _ => Err(ReadError::BadIndex {
                what: "section",
                index: u64::from(index),
            }),
        }
    };
    let Some(symtab_at) = sections.iter().position(|s| s.kind == 2) else {
        summary.normalize(&fields);
        return Ok(summary);
    };
    let symtab = &sections[symtab_at];
    let strtab = sections.get(symtab.link as usize).ok_or(ReadError::BadIndex {
        what: "strtab",
        index: u64::from(symtab.link),
    })?;
    let strings = b.slice(strtab.offset, strtab.size, "strtab")?.to_vec();
    let shndx = sections.iter().find(|s| s.kind == 18 && s.link as usize == symtab_at);
    let count = symtab.size / 24;
    let mut symbols = Vec::with_capacity(count as usize);
    for index in 0..count {
        let at = symtab.offset + index * 24;
        let name = c_string(&strings, u64::from(b.u32(at, "symbol")?))?;
        let info = b.u8(at + 4, "symbol")?;
        let other = b.u8(at + 5, "symbol")?;
        let mut section = u32::from(b.u16(at + 6, "symbol")?);
        let value = b.u64(at + 8, "symbol")?;
        let size = b.u64(at + 16, "symbol")?;
        if section == 0xffff {
            let table = shndx.ok_or(ReadError::Unsupported {
                what: "SHN_XINDEX without .symtab_shndx".to_string(),
            })?;
            section = b.u32(table.offset + index * 4, "symtab_shndx")?;
        }
        let kind = info & 0xf;
        let bind = info >> 4;
        if index > 0 && kind != 3 && kind != 4 && !name.is_empty() {
            let definition = match section {
                0 => "undefined".to_string(),
                0xfff1 => format!("absolute:{value:#x}"),
                0xfff2 => format!("common:align={value}"),
                at => format!("section{}+{value:#x}", summarized(at)?),
            };
            let binding = match bind {
                0 => 'L',
                1 => 'G',
                2 => 'W',
                _ => '?',
            };
            let visibility = match other & 3 {
                0 => 'D',
                2 => 'H',
                3 => 'P',
                _ => '?',
            };
            let kind = match kind {
                0 => 'N',
                1 => 'O',
                2 => 'F',
                6 => 'T',
                _ => '?',
            };
            summary.symbols.push(SummarySymbol {
                name: name.clone(),
                binding,
                visibility,
                kind,
                definition,
                size_bytes: size,
            });
        }
        symbols.push(ElfSymbol {
            name,
            info,
            section,
            value,
        });
    }
    for section in sections.iter().filter(|s| s.kind == 4) {
        let into = summarized(section.info)?;
        for entry in 0..section.size / 24 {
            let at = section.offset + entry * 24;
            let offset = b.u64(at, "rela")?;
            let info = b.u64(at + 8, "rela")?;
            let addend = b.u64(at + 16, "rela")? as i64;
            let kind = reloc_from_type(target, info as u32).ok_or(ReadError::Unsupported {
                what: format!("relocation type {}", info as u32),
            })?;
            let symbol = symbols.get((info >> 32) as usize).ok_or(ReadError::BadIndex {
                what: "relocation symbol",
                index: info >> 32,
            })?;
            let local = symbol.info >> 4 == 0;
            let defined = symbol.section != 0 && symbol.section < 0xff00;
            let summary_target = if local && defined {
                SummaryTarget::Section {
                    index: summarized(symbol.section)?,
                    addend: addend.wrapping_add(symbol.value as i64),
                }
            } else {
                SummaryTarget::Named {
                    name: symbol.name.clone(),
                    addend,
                }
            };
            if masks_bytes(kind) {
                fields.push((into, offset, kind.width_bytes()));
            }
            summary.relocations.push(SummaryReloc {
                section: into,
                offset_bytes: offset,
                kind,
                target: summary_target,
            });
        }
    }
    for section in sections.iter().filter(|s| s.kind == 17) {
        let signature = symbols.get(section.info as usize).ok_or(ReadError::BadIndex {
            what: "group signature",
            index: u64::from(section.info),
        })?;
        let mut members = Vec::new();
        for entry in 1..section.size / 4 {
            let member = b.u32(section.offset + entry * 4, "group")?;
            if let Some(&at) = summary_index.get(member as usize)
                && at != usize::MAX
            {
                members.push(at);
            }
        }
        summary.groups.push((signature.name.clone(), members));
    }
    summary.normalize(&fields);
    Ok(summary)
}

struct MachSection {
    address: u64,
    offset: u32,
    reloff: u32,
    nreloc: u32,
}

struct MachSymbol {
    name: String,
    local: bool,
    section: u8,
    value: u64,
}

fn read_macho(data: &[u8]) -> Result<Summary, ReadError> {
    let b = Bytes { data };
    if b.u32(4, "header")? != 0x0100_000c || b.u32(12, "header")? != 1 {
        return Err(ReadError::Unsupported {
            what: "Mach-O CPU or file type".to_string(),
        });
    }
    let target = Target::Aarch64Darwin;
    let commands = b.u32(16, "header")?;
    let mut at = 32u64;
    let mut raw: Vec<MachSection> = Vec::new();
    let mut sections: Vec<SummarySection> = Vec::new();
    let mut symtab = (0u32, 0u32, 0u32, 0u32);
    for _ in 0..commands {
        let command = b.u32(at, "load command")?;
        let size = b.u32(at + 4, "load command")?;
        if command == 0x19 {
            let count = b.u32(at + 64, "segment")?;
            for index in 0..u64::from(count) {
                let s = at + 72 + index * 80;
                let sectname = c_string(b.slice(s, 16, "section")?, 0)?;
                let segname = c_string(b.slice(s + 16, 16, "section")?, 0)?;
                let address = b.u64(s + 32, "section")?;
                let size_bytes = b.u64(s + 40, "section")?;
                let offset = b.u32(s + 48, "section")?;
                let align = b.u32(s + 52, "section")?;
                let flags = b.u32(s + 64, "section")?;
                if align > 63 {
                    return Err(ReadError::Unsupported {
                        what: format!("section alignment 2^{align}"),
                    });
                }
                let zero_fill = matches!(flags & 0xff, 0x1 | 0xc | 0x12);
                let bytes = if zero_fill {
                    Vec::new()
                } else {
                    b.slice(u64::from(offset), size_bytes, "section data")?.to_vec()
                };
                raw.push(MachSection {
                    address,
                    offset,
                    reloff: b.u32(s + 56, "section")?,
                    nreloc: b.u32(s + 60, "section")?,
                });
                sections.push(SummarySection {
                    name: crate::macho::read_section_name(&segname, &sectname),
                    attributes: format!("flags={flags:#x}"),
                    align_bytes: 1u64 << align,
                    size_bytes,
                    bytes,
                });
            }
        } else if command == 0x2 {
            symtab = (
                b.u32(at + 8, "symtab")?,
                b.u32(at + 12, "symtab")?,
                b.u32(at + 16, "symtab")?,
                b.u32(at + 20, "symtab")?,
            );
        }
        at += u64::from(size);
    }
    let mut summary = Summary {
        target,
        sections,
        symbols: Vec::new(),
        relocations: Vec::new(),
        groups: Vec::new(),
    };
    let (symoff, nsyms, stroff, strsize) = symtab;
    let strings = b.slice(u64::from(stroff), u64::from(strsize), "strtab")?.to_vec();
    let mut symbols = Vec::with_capacity(nsyms as usize);
    for index in 0..u64::from(nsyms) {
        let s = u64::from(symoff) + index * 16;
        let name = c_string(&strings, u64::from(b.u32(s, "nlist")?))?;
        let kind = b.u8(s + 4, "nlist")?;
        let section = b.u8(s + 5, "nlist")?;
        let desc = b.u16(s + 6, "nlist")?;
        let value = b.u64(s + 8, "nlist")?;
        let external = kind & 0x01 != 0;
        let stab = kind & 0xe0 != 0;
        let temporary = name.starts_with("ltmp") || name.starts_with('L') || name.starts_with('l');
        if !stab && !temporary {
            let definition = match kind & 0x0e {
                0x0 if value != 0 => format!("common:align={}", 1u64 << ((desc >> 8) & 0xf)),
                0x0 => "undefined".to_string(),
                0x2 => format!("absolute:{value:#x}"),
                0xe => {
                    let owner = raw.get((section as usize).wrapping_sub(1)).ok_or(ReadError::BadIndex {
                        what: "nlist section",
                        index: u64::from(section),
                    })?;
                    format!("section{}+{:#x}", section - 1, value.wrapping_sub(owner.address))
                }
                other => {
                    return Err(ReadError::Unsupported {
                        what: format!("nlist type {other:#x}"),
                    });
                }
            };
            let weak = desc & 0xc0 != 0;
            let binding = if !external {
                'L'
            } else if weak {
                'W'
            } else {
                'G'
            };
            let visibility = if kind & 0x10 != 0 { 'H' } else { 'D' };
            let size_bytes = if kind & 0x0e == 0 && value != 0 { value } else { 0 };
            summary.symbols.push(SummarySymbol {
                name: name.clone(),
                binding,
                visibility,
                kind: '-',
                definition,
                size_bytes,
            });
        }
        symbols.push(MachSymbol {
            name,
            local: !external,
            section,
            value,
        });
    }
    let mut fields = Vec::new();
    for (index, section) in raw.iter().enumerate() {
        let mut pending_addend: i64 = 0;
        let mut pending_subtrahend: Option<u64> = None;
        for entry in 0..u64::from(section.nreloc) {
            let r = u64::from(section.reloff) + entry * 8;
            let address = u64::from(b.u32(r, "relocation")?);
            let word = b.u32(r + 4, "relocation")?;
            let symbolnum = word & 0x00ff_ffff;
            let length = (word >> 25) & 3;
            let external = (word >> 27) & 1;
            let kind = word >> 28;
            if kind == 10 {
                pending_addend = i64::from(((symbolnum << 8) as i32) >> 8);
                continue;
            }
            if external == 0 {
                return Err(ReadError::Unsupported {
                    what: "section-relative Mach-O relocation".to_string(),
                });
            }
            let symbol = symbols.get(symbolnum as usize).ok_or(ReadError::BadIndex {
                what: "relocation symbol",
                index: u64::from(symbolnum),
            })?;
            if kind == 1 {
                pending_subtrahend = Some(symbol.value);
                continue;
            }
            let field = u64::from(section.offset) + address;
            let (relocation_kind, addend) = if let Some(subtrahend) = pending_subtrahend.take() {
                let here = (section.address + address) as i64;
                if length == 3 {
                    (RelocKind::Pc64, b.u64(field, "pair addend")? as i64 + here - subtrahend as i64)
                } else {
                    (
                        RelocKind::Pc32,
                        i64::from(b.u32(field, "pair addend")? as i32) + here - subtrahend as i64,
                    )
                }
            } else if kind == 0 {
                if length != 3 {
                    return Err(ReadError::Unsupported {
                        what: "32-bit ARM64_RELOC_UNSIGNED".to_string(),
                    });
                }
                (RelocKind::Abs64, b.u64(field, "unsigned addend")? as i64)
            } else {
                let mapped = RelocKind::ALL
                    .iter()
                    .copied()
                    .find(|&k| {
                        macho::arm64_type(k) == Some(kind)
                            && canonical_kind(target, k) == k
                            && !matches!(k, RelocKind::Pc32 | RelocKind::Pc64)
                    })
                    .ok_or(ReadError::Unsupported {
                        what: format!("arm64 relocation type {kind}"),
                    })?;
                (mapped, std::mem::take(&mut pending_addend))
            };
            let summary_target = if symbol.local && symbol.section != 0 {
                let owner = raw.get(symbol.section as usize - 1).ok_or(ReadError::BadIndex {
                    what: "section",
                    index: u64::from(symbol.section),
                })?;
                SummaryTarget::Section {
                    index: symbol.section as usize - 1,
                    addend: symbol.value.wrapping_sub(owner.address) as i64 + addend,
                }
            } else {
                SummaryTarget::Named {
                    name: symbol.name.clone(),
                    addend,
                }
            };
            if masks_bytes(relocation_kind) {
                fields.push((index, address, relocation_kind.width_bytes()));
            }
            summary.relocations.push(SummaryReloc {
                section: index,
                offset_bytes: address,
                kind: relocation_kind,
                target: summary_target,
            });
        }
    }
    summary.normalize(&fields);
    Ok(summary)
}
