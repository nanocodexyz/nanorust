use crate::{Arch, Binding, Definition, Object, ObjectError, Out, RelocKind, SectionKind, StringTable, SymbolKind, Visibility, align_up};

const HEADER_SIZE_BYTES: u64 = 64;
const SECTION_HEADER_SIZE_BYTES: u64 = 64;
const SYMBOL_SIZE_BYTES: u64 = 24;
const RELA_SIZE_BYTES: u64 = 24;
const SECTION_INDEX_RESERVED_MIN: u32 = 0xff00;

const SHT_PROGBITS: u32 = 1;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_NOTE: u32 = 7;
const SHT_NOBITS: u32 = 8;
const SHT_INIT_ARRAY: u32 = 14;
const SHT_FINI_ARRAY: u32 = 15;
const SHT_GROUP: u32 = 17;
const SHT_SYMTAB_SHNDX: u32 = 18;
const SHT_X86_64_UNWIND: u32 = 0x7000_0001;

const SHF_WRITE: u64 = 0x1;
const SHF_ALLOC: u64 = 0x2;
const SHF_EXECINSTR: u64 = 0x4;
const SHF_MERGE: u64 = 0x10;
const SHF_STRINGS: u64 = 0x20;
const SHF_INFO_LINK: u64 = 0x40;
const SHF_GROUP: u64 = 0x200;
const SHF_TLS: u64 = 0x400;
const SHF_GNU_RETAIN: u64 = 0x20_0000;

const SHN_ABS: u16 = 0xfff1;
const SHN_COMMON: u16 = 0xfff2;
const SHN_XINDEX: u16 = 0xffff;

const GRP_COMDAT: u32 = 1;

const EM_X86_64: u16 = 62;
const EM_AARCH64: u16 = 183;

pub(crate) fn x86_64_type(kind: RelocKind) -> Option<u32> {
    Some(match kind {
        RelocKind::Abs64 => 1,
        RelocKind::Pc32 => 2,
        RelocKind::X86Plt32 => 4,
        RelocKind::X86GotPcRel => 9,
        RelocKind::Abs32 => 10,
        RelocKind::Abs32Signed => 11,
        RelocKind::DtpOff64 => 17,
        RelocKind::X86TlsGd => 19,
        RelocKind::X86TlsLd => 20,
        RelocKind::X86DtpOff32 => 21,
        RelocKind::X86GotTpOff => 22,
        RelocKind::X86TpOff32 => 23,
        RelocKind::Pc64 => 24,
        RelocKind::X86GotPcRelX => 41,
        RelocKind::X86RexGotPcRelX => 42,
        _ => return None,
    })
}

pub(crate) fn aarch64_type(kind: RelocKind) -> Option<u32> {
    Some(match kind {
        RelocKind::Abs64 => 257,
        RelocKind::Abs32 => 258,
        RelocKind::Pc64 => 260,
        RelocKind::Pc32 => 261,
        RelocKind::A64MovwUabsG0Nc => 264,
        RelocKind::A64MovwUabsG1Nc => 266,
        RelocKind::A64MovwUabsG2Nc => 268,
        RelocKind::A64MovwUabsG3 => 269,
        RelocKind::A64AdrPrelLo21 => 274,
        RelocKind::A64AdrPage21 => 275,
        RelocKind::A64AddLo12 => 277,
        RelocKind::A64Ldst8Lo12 => 278,
        RelocKind::A64TestBr14 => 279,
        RelocKind::A64CondBr19 => 280,
        RelocKind::A64Jump26 => 282,
        RelocKind::A64Call26 => 283,
        RelocKind::A64Ldst16Lo12 => 284,
        RelocKind::A64Ldst32Lo12 => 285,
        RelocKind::A64Ldst64Lo12 => 286,
        RelocKind::A64Ldst128Lo12 => 299,
        RelocKind::A64GotPage21 => 311,
        RelocKind::A64GotLo12 => 312,
        RelocKind::A64TlsIePage21 => 541,
        RelocKind::A64TlsIeLo12 => 542,
        RelocKind::A64TlsLeHi12 => 549,
        RelocKind::A64TlsLeLo12Nc => 551,
        RelocKind::A64TlsDescPage21 => 562,
        RelocKind::A64TlsDescLo12 => 563,
        RelocKind::A64TlsDescAddLo12 => 564,
        RelocKind::A64TlsDescCall => 569,
        RelocKind::DtpOff64 => 1029,
        _ => return None,
    })
}

struct Header {
    name: u32,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entsize: u64,
}

enum Body<'a> {
    Bytes(&'a [u8]),
    Owned(Vec<u8>),
    Shared(usize, usize),
    Empty,
}

struct Layout<'a> {
    headers: Vec<Header>,
    bodies: Vec<Body<'a>>,
}

impl<'a> Layout<'a> {
    fn push(&mut self, header: Header, body: Body<'a>) -> u32 {
        let index = self.headers.len() as u32;
        self.headers.push(header);
        self.bodies.push(body);
        index
    }
}

pub(crate) fn section_type_flags(object: &Object, kind: SectionKind) -> (u32, u64, u64) {
    match kind {
        SectionKind::Text => (SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0),
        SectionKind::Data | SectionKind::ReadOnlyRelocated => (SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0),
        SectionKind::ReadOnly => (SHT_PROGBITS, SHF_ALLOC, 0),
        SectionKind::ReadOnlyStrings => (SHT_PROGBITS, SHF_ALLOC | SHF_MERGE | SHF_STRINGS, 1),
        SectionKind::ZeroFill => (SHT_NOBITS, SHF_ALLOC | SHF_WRITE, 0),
        SectionKind::TlsData => (SHT_PROGBITS, SHF_ALLOC | SHF_WRITE | SHF_TLS, 0),
        SectionKind::TlsZeroFill => (SHT_NOBITS, SHF_ALLOC | SHF_WRITE | SHF_TLS, 0),
        SectionKind::InitArray => (SHT_INIT_ARRAY, SHF_ALLOC | SHF_WRITE, 8),
        SectionKind::FiniArray => (SHT_FINI_ARRAY, SHF_ALLOC | SHF_WRITE, 8),
        SectionKind::EhFrame => {
            let kind = if object.target.arch() == Arch::X86_64 {
                SHT_X86_64_UNWIND
            } else {
                SHT_PROGBITS
            };
            (kind, SHF_ALLOC, 0)
        }
        SectionKind::Note => (SHT_NOTE, SHF_ALLOC, 0),
        SectionKind::Unallocated => (SHT_PROGBITS, 0, 0),
    }
}

pub(crate) fn write(object: &Object) -> Result<Vec<u8>, ObjectError> {
    let reloc_type = match object.target.arch() {
        Arch::X86_64 => x86_64_type,
        Arch::Aarch64 => aarch64_type,
    };
    let machine = match object.target.arch() {
        Arch::X86_64 => EM_X86_64,
        Arch::Aarch64 => EM_AARCH64,
    };

    let mut symbol_order: Vec<usize> = Vec::with_capacity(object.symbols.len());
    symbol_order.extend((0..object.symbols.len()).filter(|&i| object.symbols[i].binding == Binding::Local));
    let first_global = symbol_order.len() as u32 + 1;
    symbol_order.extend((0..object.symbols.len()).filter(|&i| object.symbols[i].binding != Binding::Local));
    let mut symbol_index = vec![0u32; object.symbols.len()];
    for (position, &symbol) in symbol_order.iter().enumerate() {
        symbol_index[symbol] = position as u32 + 1;
    }

    let mut members: Vec<Vec<usize>> = vec![Vec::new(); object.groups.len()];
    for (index, section) in object.sections.iter().enumerate() {
        if let Some(group) = section.group {
            members[group.index()].push(index);
        }
    }
    let group_count = members.iter().filter(|m| !m.is_empty()).count() as u32;
    let mut section_index = vec![0u32; object.sections.len()];
    let mut rela_index = vec![0u32; object.sections.len()];
    let mut next = 1 + group_count;
    for (index, section) in object.sections.iter().enumerate() {
        section_index[index] = next;
        next += 1;
        if !section.relocations.is_empty() {
            rela_index[index] = next;
            next += 1;
        }
    }
    let has_stack_note = object.sections.iter().any(|s| s.name == ".note.GNU-stack");
    let stack_note_index = next;
    if !has_stack_note {
        next += 1;
    }
    let symtab_index = next;
    next += 1;
    let needs_xindex = next + 3 > SECTION_INDEX_RESERVED_MIN;
    let shndx_index = next;
    if needs_xindex {
        next += 1;
    }
    let strtab_index = next;
    let section_count = next + 1;

    let name_bytes: usize = object.sections.iter().map(|section| section.name.len() + 6).sum::<usize>()
        + object.symbols.iter().map(|symbol| symbol.name.len() + 1).sum::<usize>();
    let mut strings = StringTable::with_capacity(object.sections.len() * 3 + object.symbols.len(), name_bytes + 64);
    let relocation_count: usize = object.sections.iter().map(|section| section.relocations.len()).sum();
    let mut relas = Out {
        bytes: Vec::with_capacity(relocation_count * RELA_SIZE_BYTES as usize),
    };
    let mut section_names = vec![0u32; object.sections.len()];
    let mut layout = Layout {
        headers: Vec::with_capacity(section_count as usize),
        bodies: Vec::with_capacity(section_count as usize),
    };
    layout.push(
        Header {
            name: 0,
            kind: 0,
            flags: 0,
            offset: 0,
            size: 0,
            link: 0,
            info: 0,
            align: 0,
            entsize: 0,
        },
        Body::Empty,
    );

    let group_name = strings.add(b".group");
    for (group, list) in members.iter().enumerate() {
        if list.is_empty() {
            continue;
        }
        let mut body = Out::new();
        body.u32(GRP_COMDAT);
        for &member in list {
            body.u32(section_index[member]);
            if rela_index[member] != 0 {
                body.u32(rela_index[member]);
            }
        }
        let signature = symbol_index[object.groups[group].signature.index()];
        let header = Header {
            name: group_name,
            kind: SHT_GROUP,
            flags: 0,
            offset: 0,
            size: body.len(),
            link: symtab_index,
            info: signature,
            align: 4,
            entsize: 4,
        };
        layout.push(header, Body::Owned(body.bytes));
    }

    for (index, section) in object.sections.iter().enumerate() {
        let (kind, mut flags, entsize) = section_type_flags(object, section.kind);
        if section.group.is_some() {
            flags |= SHF_GROUP;
        }
        if section.retain {
            flags |= SHF_GNU_RETAIN;
        }
        let name = if section.relocations.is_empty() {
            strings.append(b"", section.name.as_bytes())
        } else {
            strings.append(b".rela", section.name.as_bytes()) + 5
        };
        section_names[index] = name;
        let body = if section.kind.is_zero_fill() {
            Body::Empty
        } else {
            Body::Bytes(&section.bytes)
        };
        let header = Header {
            name,
            kind,
            flags,
            offset: 0,
            size: section.size_bytes(),
            link: 0,
            info: 0,
            align: section.align_bytes,
            entsize,
        };
        let at = layout.push(header, body);
        assert_eq!(at, section_index[index]);
        if section.relocations.is_empty() {
            continue;
        }
        let rela_start = relas.bytes.len();
        let body = &mut relas;
        for relocation in &section.relocations {
            let Some(kind) = reloc_type(relocation.kind) else {
                return Err(ObjectError::Unsupported {
                    target: object.target,
                    what: format!("relocation {:?}", relocation.kind),
                });
            };
            body.u64(relocation.offset_bytes);
            body.u64((u64::from(symbol_index[relocation.symbol.index()]) << 32) | u64::from(kind));
            body.i64(relocation.addend);
        }
        let rela_name = name - 5;
        let mut rela_flags = SHF_INFO_LINK;
        if section.group.is_some() {
            rela_flags |= SHF_GROUP;
        }
        let header = Header {
            name: rela_name,
            kind: SHT_RELA,
            flags: rela_flags,
            offset: 0,
            size: (relas.bytes.len() - rela_start) as u64,
            link: symtab_index,
            info: section_index[index],
            align: 8,
            entsize: RELA_SIZE_BYTES,
        };
        let at = layout.push(header, Body::Shared(rela_start, relas.bytes.len() - rela_start));
        assert_eq!(at, rela_index[index]);
    }

    if !has_stack_note {
        let name = strings.add(b".note.GNU-stack");
        let at = layout.push(
            Header {
                name,
                kind: SHT_PROGBITS,
                flags: 0,
                offset: 0,
                size: 0,
                link: 0,
                info: 0,
                align: 1,
                entsize: 0,
            },
            Body::Empty,
        );
        assert_eq!(at, stack_note_index);
    }

    let mut symtab = Out {
        bytes: Vec::with_capacity((symbol_order.len() + 1) * SYMBOL_SIZE_BYTES as usize),
    };
    let mut shndx = Out {
        bytes: Vec::with_capacity(if needs_xindex { (symbol_order.len() + 1) * 4 } else { 0 }),
    };
    symtab.bytes.resize(SYMBOL_SIZE_BYTES as usize, 0);
    if needs_xindex {
        shndx.u32(0);
    }
    let bad_symbol_value = nanorust_sim_core::armed(nanorust_sim_core::Canary::ObjectElfSymbolValue);
    for &index in &symbol_order {
        let symbol = &object.symbols[index];
        let bind: u8 = match symbol.binding {
            Binding::Local => 0,
            Binding::Global => 1,
            Binding::Weak => 2,
        };
        let kind: u8 = match symbol.kind {
            SymbolKind::NoType => 0,
            SymbolKind::Data => 1,
            SymbolKind::Func => 2,
            SymbolKind::Tls => 6,
        };
        let other: u8 = match symbol.visibility {
            Visibility::Default => 0,
            Visibility::Hidden => 2,
            Visibility::Protected => 3,
        };
        let (section, value, size, extended) = match symbol.definition {
            Definition::Undefined => (0u16, 0u64, 0u64, 0u32),
            Definition::Absolute { value } => (SHN_ABS, value, 0, 0),
            Definition::Common { size_bytes, align_bytes } => (SHN_COMMON, align_bytes, size_bytes, 0),
            Definition::Defined {
                section,
                offset_bytes,
                size_bytes,
            } => {
                let at = section_index[section.index()];
                if at >= SECTION_INDEX_RESERVED_MIN {
                    (SHN_XINDEX, offset_bytes, size_bytes, at)
                } else {
                    (at as u16, offset_bytes, size_bytes, 0)
                }
            }
        };
        let name = match symbol.definition {
            Definition::Defined { section, .. } => {
                let own = object.sections[section.index()].name.as_bytes();
                let name = symbol.name.as_bytes();
                if own.len() > name.len() && own.ends_with(name) && own[own.len() - name.len() - 1] == b'.' {
                    section_names[section.index()] + (own.len() - name.len()) as u32
                } else if symbol.binding == Binding::Local {
                    strings.add(name)
                } else {
                    strings.append(b"", name)
                }
            }
            _ if symbol.binding == Binding::Local => strings.add(symbol.name.as_bytes()),
            _ => strings.append(b"", symbol.name.as_bytes()),
        };
        symtab.u32(name);
        symtab.u8((bind << 4) | kind);
        symtab.u8(other);
        symtab.u16(section);
        let value = if bad_symbol_value { value ^ 1 } else { value };
        symtab.u64(value);
        symtab.u64(size);
        if needs_xindex {
            shndx.u32(extended);
        }
    }
    let symtab_name = strings.add(b".symtab");
    let at = layout.push(
        Header {
            name: symtab_name,
            kind: SHT_SYMTAB,
            flags: 0,
            offset: 0,
            size: symtab.len(),
            link: strtab_index,
            info: first_global,
            align: 8,
            entsize: SYMBOL_SIZE_BYTES,
        },
        Body::Owned(symtab.bytes),
    );
    assert_eq!(at, symtab_index);
    if needs_xindex {
        let name = strings.add(b".symtab_shndx");
        let at = layout.push(
            Header {
                name,
                kind: SHT_SYMTAB_SHNDX,
                flags: 0,
                offset: 0,
                size: shndx.len(),
                link: symtab_index,
                info: 0,
                align: 4,
                entsize: 4,
            },
            Body::Owned(shndx.bytes),
        );
        assert_eq!(at, shndx_index);
    }
    let strtab_name = strings.add(b".strtab");
    let at = layout.push(
        Header {
            name: strtab_name,
            kind: SHT_STRTAB,
            flags: 0,
            offset: 0,
            size: strings.bytes.len() as u64,
            link: 0,
            info: 0,
            align: 1,
            entsize: 0,
        },
        Body::Owned(strings.bytes),
    );
    assert_eq!(at, strtab_index);
    assert_eq!(layout.headers.len() as u32, section_count);

    let mut offset = HEADER_SIZE_BYTES;
    for (header, body) in layout.headers.iter_mut().zip(&layout.bodies).skip(1) {
        offset = align_up(offset, header.align.max(1));
        header.offset = offset;
        if let Body::Bytes(_) | Body::Owned(_) | Body::Shared(..) = body {
            offset += header.size;
        }
    }
    let section_headers_offset = align_up(offset, 8);
    if section_count >= SECTION_INDEX_RESERVED_MIN {
        layout.headers[0].size = u64::from(section_count);
    }
    if strtab_index >= SECTION_INDEX_RESERVED_MIN {
        layout.headers[0].link = strtab_index;
    }

    let total = section_headers_offset + u64::from(section_count) * SECTION_HEADER_SIZE_BYTES;
    let mut out = Out {
        bytes: Vec::with_capacity(total as usize),
    };
    out.bytes
        .extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    out.u16(1);
    out.u16(machine);
    out.u32(1);
    out.u64(0);
    out.u64(0);
    out.u64(section_headers_offset);
    out.u32(0);
    out.u16(HEADER_SIZE_BYTES as u16);
    out.u16(0);
    out.u16(0);
    out.u16(SECTION_HEADER_SIZE_BYTES as u16);
    out.u16(if section_count >= SECTION_INDEX_RESERVED_MIN {
        0
    } else {
        section_count as u16
    });
    out.u16(if strtab_index >= SECTION_INDEX_RESERVED_MIN {
        SHN_XINDEX
    } else {
        strtab_index as u16
    });
    assert_eq!(out.len(), HEADER_SIZE_BYTES);
    for (header, body) in layout.headers.iter().zip(&layout.bodies).skip(1) {
        let bytes: &[u8] = match body {
            Body::Bytes(bytes) => bytes,
            Body::Owned(bytes) => bytes,
            Body::Shared(start, len) => &relas.bytes[*start..*start + *len],
            Body::Empty => continue,
        };
        assert!(out.len() <= header.offset);
        out.bytes.resize(header.offset as usize, 0);
        out.bytes.extend_from_slice(bytes);
    }
    out.bytes.resize(section_headers_offset as usize, 0);
    for header in &layout.headers {
        out.u32(header.name);
        out.u32(header.kind);
        out.u64(header.flags);
        out.u64(0);
        out.u64(header.offset);
        out.u64(header.size);
        out.u32(header.link);
        out.u32(header.info);
        out.u64(header.align);
        out.u64(header.entsize);
    }
    assert_eq!(out.len(), total);
    Ok(out.bytes)
}
