use crate::{
    Arch, Binding, Definition, Object, ObjectError, ParallelRunner, RelocKind, SectionKind, StringTable, SymbolKind, Visibility, align_up,
};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

const PARALLEL_ELF_MIN_BYTES: usize = 128 * 1024;

#[derive(Clone, Copy)]
struct SendMutPtr(*mut u8);

unsafe impl Send for SendMutPtr {}
unsafe impl Sync for SendMutPtr {}

impl SendMutPtr {
    #[inline(always)]
    fn as_ptr(self) -> *mut u8 {
        self.0
    }
}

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
const SHF_EXCLUDE: u64 = 0x8000_0000;

const SHN_ABS: u16 = 0xfff1;
const SHN_COMMON: u16 = 0xfff2;
const SHN_XINDEX: u16 = 0xffff;

const GRP_COMDAT: u32 = 1;

const EM_X86_64: u16 = 62;
const EM_AARCH64: u16 = 183;

pub(crate) fn mangle(name: &str) -> &str {
    name.strip_prefix('\u{1}').unwrap_or(name)
}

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

#[derive(Clone, Copy)]
enum BodyKind {
    Section(usize),
    Group(usize),
    Rela(usize),
    Symtab,
    Shndx,
    Strtab,
    Empty,
}

struct ElfScratch {
    symbol_order: Vec<usize>,
    symbol_index: Vec<u32>,
    symbol_names: Vec<u32>,
    group_counts: Vec<u32>,
    group_offsets: Vec<u32>,
    group_members: Vec<usize>,
    section_index: Vec<u32>,
    rela_index: Vec<u32>,
    section_names: Vec<u32>,
    headers: Vec<Header>,
    bodies: Vec<BodyKind>,
    heavy_bodies: Vec<usize>,
    light_bodies: Vec<usize>,
    strings: StringTable,
}

impl ElfScratch {
    fn new() -> Self {
        Self {
            symbol_order: Vec::new(),
            symbol_index: Vec::new(),
            symbol_names: Vec::new(),
            group_counts: Vec::new(),
            group_offsets: Vec::new(),
            group_members: Vec::new(),
            section_index: Vec::new(),
            rela_index: Vec::new(),
            section_names: Vec::new(),
            headers: Vec::new(),
            bodies: Vec::new(),
            heavy_bodies: Vec::new(),
            light_bodies: Vec::new(),
            strings: StringTable::new(),
        }
    }

    fn trim_large(&mut self) {
        if self.strings.bytes.capacity() > 4 * 1024 * 1024 {
            self.strings = StringTable::new();
        }
        if self.headers.capacity() > 16384 {
            self.headers = Vec::new();
            self.bodies = Vec::new();
            self.heavy_bodies = Vec::new();
            self.light_bodies = Vec::new();
            self.symbol_order = Vec::new();
            self.symbol_index = Vec::new();
            self.symbol_names = Vec::new();
            self.section_index = Vec::new();
            self.rela_index = Vec::new();
            self.section_names = Vec::new();
            self.group_counts = Vec::new();
            self.group_offsets = Vec::new();
            self.group_members = Vec::new();
        }
    }

    #[inline(always)]
    fn push_section(&mut self, header: Header, body: BodyKind) -> u32 {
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
    write_with_overlay_borrowed(object, &[], &[], &[], &[], 1, None)
}

pub(crate) fn write_with_overlay(
    object: &Object,
    extra_sections: &[crate::Section],
    extra_symbols: &[crate::Symbol],
    extra_groups: &[crate::Group],
) -> Result<Vec<u8>, ObjectError> {
    write_with_overlay_borrowed(object, extra_sections, extra_symbols, extra_groups, &[], 1, None)
}

pub(crate) fn write_with_overlay_borrowed(
    object: &Object,
    extra_sections: &[crate::Section],
    extra_symbols: &[crate::Symbol],
    extra_groups: &[crate::Group],
    borrowed: &[Option<&[u8]>],
    threads: usize,
    run_parallel: Option<ParallelRunner<'_>>,
) -> Result<Vec<u8>, ObjectError> {
    std::thread_local! {
        static ELF_SCRATCH: std::cell::RefCell<ElfScratch> = std::cell::RefCell::new(ElfScratch::new());
    }
    ELF_SCRATCH.with(|cell| {
        let mut s = cell.borrow_mut();
        let res = write_with_scratch(
            object,
            extra_sections,
            extra_symbols,
            extra_groups,
            borrowed,
            threads,
            run_parallel,
            &mut s,
        );
        s.trim_large();
        res
    })
}

#[allow(clippy::too_many_arguments)]
fn write_with_scratch(
    object: &Object,
    extra_sections: &[crate::Section],
    extra_symbols: &[crate::Symbol],
    extra_groups: &[crate::Group],
    borrowed: &[Option<&[u8]>],
    threads: usize,
    run_parallel: Option<ParallelRunner<'_>>,
    s: &mut ElfScratch,
) -> Result<Vec<u8>, ObjectError> {
    let base_secs = object.sections.len();
    let base_syms = object.symbols.len();
    let base_grps = object.groups.len();
    let sec_len = base_secs + extra_sections.len();
    let sym_len = base_syms + extra_symbols.len();
    let num_groups = base_grps + extra_groups.len();
    let sec_at = |i: usize| -> &crate::Section {
        if i < base_secs {
            &object.sections[i]
        } else {
            &extra_sections[i - base_secs]
        }
    };
    let rodata_compact = build_rodata_compact(object, extra_sections, extra_symbols, borrowed);
    let sec_bytes = |i: usize| -> &[u8] {
        if let Some(ref rc) = rodata_compact
            && i == rc.section_idx
        {
            return rc.bytes.as_slice();
        }
        if i < borrowed.len()
            && let Some(slice) = borrowed[i]
        {
            return slice;
        }
        sec_at(i).bytes.as_slice()
    };
    let sec_size = |i: usize| -> u64 {
        let sec = sec_at(i);
        if sec.kind.is_zero_fill() {
            sec.zero_fill_bytes
        } else {
            sec_bytes(i).len() as u64
        }
    };
    let sym_at = |i: usize| -> &crate::Symbol {
        if i < base_syms {
            &object.symbols[i]
        } else {
            &extra_symbols[i - base_syms]
        }
    };
    let grp_at = |i: usize| -> &crate::Group {
        if i < base_grps {
            &object.groups[i]
        } else {
            &extra_groups[i - base_grps]
        }
    };

    let reloc_type = match object.target.arch() {
        Arch::X86_64 => x86_64_type,
        Arch::Aarch64 => aarch64_type,
    };
    let machine = match object.target.arch() {
        Arch::X86_64 => EM_X86_64,
        Arch::Aarch64 => EM_AARCH64,
    };

    s.symbol_order.clear();
    if s.symbol_order.capacity() < sym_len {
        s.symbol_order.reserve(sym_len);
    }
    s.symbol_index.clear();
    s.symbol_index.resize(sym_len, 0);
    for i in 0..sym_len {
        if sym_at(i).binding == Binding::Local {
            s.symbol_order.push(i);
            s.symbol_index[i] = s.symbol_order.len() as u32;
        }
    }
    let first_global = s.symbol_order.len() as u32 + 1;
    for i in 0..sym_len {
        if sym_at(i).binding != Binding::Local {
            s.symbol_order.push(i);
            s.symbol_index[i] = s.symbol_order.len() as u32;
        }
    }

    let mut group_count = 0u32;
    if num_groups > 0 {
        s.group_counts.clear();
        s.group_counts.resize(num_groups, 0);
        let mut total_members = 0usize;
        for index in 0..sec_len {
            if let Some(group) = sec_at(index).group {
                s.group_counts[group.index()] += 1;
                total_members += 1;
            }
        }
        s.group_offsets.clear();
        s.group_offsets.resize(num_groups + 1, 0);
        let mut running = 0u32;
        for g in 0..num_groups {
            s.group_offsets[g] = running;
            if s.group_counts[g] > 0 {
                group_count += 1;
            }
            running += s.group_counts[g];
        }
        s.group_offsets[num_groups] = running;
        s.group_members.clear();
        s.group_members.resize(total_members, 0);
        s.group_counts.fill(0);
        for index in 0..sec_len {
            if let Some(group) = sec_at(index).group {
                let g = group.index();
                let pos = (s.group_offsets[g] + s.group_counts[g]) as usize;
                s.group_members[pos] = index;
                s.group_counts[g] += 1;
            }
        }
    }

    s.section_index.clear();
    s.section_index.resize(sec_len, 0);
    s.rela_index.clear();
    s.rela_index.resize(sec_len, 0);
    let mut next = 1 + group_count;
    let mut has_stack_note = false;
    let mut name_bytes = 64usize;
    for index in 0..sec_len {
        let section = sec_at(index);
        s.section_index[index] = next;
        next += 1;
        if section.name == ".note.GNU-stack" {
            has_stack_note = true;
        }
        name_bytes += section.name.len() + 6;
        if !section.relocations.is_empty() {
            s.rela_index[index] = next;
            next += 1;
        }
    }
    for index in 0..sym_len {
        name_bytes += mangle(&sym_at(index).name).len() + 1;
    }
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

    let est_entries = sym_len.saturating_add(32).min(sec_len.saturating_add(sym_len).saturating_add(8));
    s.strings.reset(name_bytes, est_entries);
    s.section_names.clear();
    s.section_names.resize(sec_len, 0);
    s.headers.clear();
    s.bodies.clear();
    if s.headers.capacity() < section_count as usize {
        s.headers.reserve(section_count as usize);
        s.bodies.reserve(section_count as usize);
    }
    s.push_section(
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
        BodyKind::Empty,
    );

    if group_count > 0 {
        let group_name = s.strings.add(b".group");
        for group in 0..num_groups {
            let start = s.group_offsets[group] as usize;
            let end = s.group_offsets[group + 1] as usize;
            if start == end {
                continue;
            }
            let mut words = 1usize;
            for pos in start..end {
                let member = s.group_members[pos];
                words += 1 + usize::from(s.rela_index[member] != 0);
            }
            let body_len = words * 4;
            let signature = s.symbol_index[grp_at(group).signature.index()];
            let header = Header {
                name: group_name,
                kind: SHT_GROUP,
                flags: 0,
                offset: 0,
                size: body_len as u64,
                link: symtab_index,
                info: signature,
                align: 4,
                entsize: 4,
            };
            s.push_section(header, BodyKind::Group(group));
        }
    }

    for index in 0..sec_len {
        let section = sec_at(index);
        let (kind, mut flags, entsize) = section_type_flags(object, section.kind);
        if section.group.is_some() {
            flags |= SHF_GROUP;
        }
        if section.retain {
            flags |= SHF_GNU_RETAIN;
        }
        if section.kind == SectionKind::Unallocated
            && matches!(section.name.as_str(), ".nanorust.opt.size" | ".nanorust.fnid" | ".nanorust.ir")
        {
            flags |= SHF_EXCLUDE;
        }
        let name_bytes = section.name.as_bytes();
        let unique_sec = match section.kind {
            SectionKind::Text => name_bytes.starts_with(b".text."),
            SectionKind::ReadOnly => name_bytes.starts_with(b".rodata."),
            SectionKind::ReadOnlyRelocated => name_bytes.starts_with(b".data.rel.ro."),
            SectionKind::Data => name_bytes.starts_with(b".data."),
            SectionKind::ZeroFill => name_bytes.starts_with(b".bss."),
            _ => false,
        };
        let name = if section.relocations.is_empty() {
            if unique_sec {
                s.strings.append_raw_prefixed(b"", name_bytes)
            } else {
                s.strings.add(name_bytes)
            }
        } else if unique_sec {
            s.strings.append_raw_prefixed(b".rela", name_bytes) + 5
        } else {
            s.strings.add_prefixed_with_suffix(b".rela", name_bytes) + 5
        };
        s.section_names[index] = name;
        let body = if section.kind.is_zero_fill() {
            BodyKind::Empty
        } else {
            BodyKind::Section(index)
        };
        let header = Header {
            name,
            kind,
            flags,
            offset: 0,
            size: sec_size(index),
            link: 0,
            info: 0,
            align: section.align_bytes,
            entsize,
        };
        let at = s.push_section(header, body);
        assert_eq!(at, s.section_index[index]);
        if section.relocations.is_empty() {
            continue;
        }
        let rela_len = section.relocations.len() as u64 * RELA_SIZE_BYTES;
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
            size: rela_len,
            link: symtab_index,
            info: s.section_index[index],
            align: 8,
            entsize: RELA_SIZE_BYTES,
        };
        let at = s.push_section(header, BodyKind::Rela(index));
        assert_eq!(at, s.rela_index[index]);
    }

    if !has_stack_note {
        let name = s.strings.add(b".note.GNU-stack");
        let at = s.push_section(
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
            BodyKind::Empty,
        );
        assert_eq!(at, stack_note_index);
    }

    s.symbol_names.clear();
    if s.symbol_names.capacity() < s.symbol_order.len() {
        s.symbol_names.reserve(s.symbol_order.len());
    }
    let mut eh_alias_name_off: Option<u32> = None;
    for pos in 0..s.symbol_order.len() {
        let index = s.symbol_order[pos];
        let symbol = sym_at(index);
        let sym_name = mangle(&symbol.name).as_bytes();
        let name = if sym_name == b".L__eh_alias" {
            *eh_alias_name_off.get_or_insert_with(|| s.strings.add(sym_name))
        } else {
            match symbol.definition {
                Definition::Defined { section, .. } => {
                    let own = sec_at(section.index()).name.as_bytes();
                    if own.len() > sym_name.len() && own.ends_with(sym_name) && own[own.len() - sym_name.len() - 1] == b'.' {
                        s.section_names[section.index()] + (own.len() - sym_name.len()) as u32
                    } else {
                        s.strings.add(sym_name)
                    }
                }
                _ => s.strings.add(sym_name),
            }
        };
        s.symbol_names.push(name);
    }
    let symtab_name = s.strings.add(b".symtab");
    let symtab_len = (s.symbol_order.len() as u64 + 1) * SYMBOL_SIZE_BYTES;
    let at = s.push_section(
        Header {
            name: symtab_name,
            kind: SHT_SYMTAB,
            flags: 0,
            offset: 0,
            size: symtab_len,
            link: strtab_index,
            info: first_global,
            align: 8,
            entsize: SYMBOL_SIZE_BYTES,
        },
        BodyKind::Symtab,
    );
    assert_eq!(at, symtab_index);
    if needs_xindex {
        let name = s.strings.add(b".symtab_shndx");
        let shndx_len = (s.symbol_order.len() as u64 + 1) * 4;
        let at = s.push_section(
            Header {
                name,
                kind: SHT_SYMTAB_SHNDX,
                flags: 0,
                offset: 0,
                size: shndx_len,
                link: symtab_index,
                info: 0,
                align: 4,
                entsize: 4,
            },
            BodyKind::Shndx,
        );
        assert_eq!(at, shndx_index);
    }
    let strtab_name = s.strings.add(b".strtab");
    let strtab_len = s.strings.bytes.len() as u64;
    let at = s.push_section(
        Header {
            name: strtab_name,
            kind: SHT_STRTAB,
            flags: 0,
            offset: 0,
            size: strtab_len,
            link: 0,
            info: 0,
            align: 1,
            entsize: 0,
        },
        BodyKind::Strtab,
    );
    assert_eq!(at, strtab_index);
    assert_eq!(s.headers.len() as u32, section_count);

    let mut offset = HEADER_SIZE_BYTES;
    for (header, &body) in s.headers.iter_mut().zip(&s.bodies).skip(1) {
        offset = align_up(offset, header.align.max(1));
        header.offset = offset;
        if !matches!(body, BodyKind::Empty) {
            offset += header.size;
        }
    }
    let section_headers_offset = align_up(offset, 8);
    if section_count >= SECTION_INDEX_RESERVED_MIN {
        s.headers[0].size = u64::from(section_count);
    }
    if strtab_index >= SECTION_INDEX_RESERVED_MIN {
        s.headers[0].link = strtab_index;
    }

    let total = section_headers_offset + u64::from(section_count) * SECTION_HEADER_SIZE_BYTES;
    let total_usize = total as usize;
    let mut bytes = Vec::<u8>::with_capacity(total_usize);
    let base_ptr = bytes.as_mut_ptr();
    let mut ehdr = [0u8; 64];
    ehdr[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    ehdr[16..18].copy_from_slice(&1u16.to_le_bytes());
    ehdr[18..20].copy_from_slice(&machine.to_le_bytes());
    ehdr[20..24].copy_from_slice(&1u32.to_le_bytes());
    ehdr[40..48].copy_from_slice(&section_headers_offset.to_le_bytes());
    ehdr[52..54].copy_from_slice(&(HEADER_SIZE_BYTES as u16).to_le_bytes());
    ehdr[58..60].copy_from_slice(&(SECTION_HEADER_SIZE_BYTES as u16).to_le_bytes());
    let e_shnum = if section_count >= SECTION_INDEX_RESERVED_MIN {
        0u16
    } else {
        section_count as u16
    };
    let e_shstrndx = if strtab_index >= SECTION_INDEX_RESERVED_MIN {
        SHN_XINDEX
    } else {
        strtab_index as u16
    };
    ehdr[60..62].copy_from_slice(&e_shnum.to_le_bytes());
    ehdr[62..64].copy_from_slice(&e_shstrndx.to_le_bytes());
    unsafe {
        std::ptr::copy_nonoverlapping(ehdr.as_ptr(), base_ptr, 64);
    }
    let mut prev_end = HEADER_SIZE_BYTES as usize;
    for (header, &body) in s.headers.iter().zip(&s.bodies).skip(1) {
        if matches!(body, BodyKind::Empty) {
            continue;
        }
        let off = header.offset as usize;
        assert!(prev_end <= off);
        if off > prev_end {
            unsafe {
                std::ptr::write_bytes(base_ptr.add(prev_end), 0, off - prev_end);
            }
        }
        prev_end = off + header.size as usize;
    }
    let shdr_base = section_headers_offset as usize;
    assert!(prev_end <= shdr_base);
    if shdr_base > prev_end {
        unsafe {
            std::ptr::write_bytes(base_ptr.add(prev_end), 0, shdr_base - prev_end);
        }
    }
    let bad_symbol_value = nanorust_sim_core::armed(nanorust_sim_core::Canary::ObjectElfSymbolValue);
    let bad_reloc = AtomicBool::new(false);
    let headers_slice = s.headers.as_slice();
    let bodies_slice = s.bodies.as_slice();
    let sym_order_slice = s.symbol_order.as_slice();
    let sym_index_slice = s.symbol_index.as_slice();
    let sym_names_slice = s.symbol_names.as_slice();
    let sec_index_slice = s.section_index.as_slice();
    let rela_index_slice = s.rela_index.as_slice();
    let grp_offsets_slice = s.group_offsets.as_slice();
    let grp_members_slice = s.group_members.as_slice();
    let strtab_slice = s.strings.bytes.as_slice();
    let out_ptr = SendMutPtr(base_ptr);

    let write_body = |i: usize| {
        let body = bodies_slice[i];
        if matches!(body, BodyKind::Empty) {
            return;
        }
        let header = &headers_slice[i];
        let off = header.offset as usize;
        let len = header.size as usize;
        let dst = unsafe { std::slice::from_raw_parts_mut(out_ptr.as_ptr().add(off), len) };
        match body {
            BodyKind::Section(idx) => {
                let src = sec_bytes(idx);
                if !src.is_empty() {
                    dst.copy_from_slice(src);
                }
            }
            BodyKind::Group(group) => {
                let mut pos_out = 0usize;
                dst[0..4].copy_from_slice(&GRP_COMDAT.to_le_bytes());
                pos_out += 4;
                let start = grp_offsets_slice[group] as usize;
                let end = grp_offsets_slice[group + 1] as usize;
                for &member in &grp_members_slice[start..end] {
                    dst[pos_out..pos_out + 4].copy_from_slice(&sec_index_slice[member].to_le_bytes());
                    pos_out += 4;
                    if rela_index_slice[member] != 0 {
                        dst[pos_out..pos_out + 4].copy_from_slice(&rela_index_slice[member].to_le_bytes());
                        pos_out += 4;
                    }
                }
            }
            BodyKind::Rela(idx) => {
                let relocs = &sec_at(idx).relocations;
                let remap_for = rodata_compact.as_ref();
                if machine == EM_X86_64 {
                    for (slot, relocation) in dst.as_chunks_mut::<24>().0.iter_mut().zip(relocs) {
                        let Some(kind) = x86_64_type(relocation.kind) else {
                            bad_reloc.store(true, Ordering::Relaxed);
                            return;
                        };
                        let addend = match remap_for {
                            Some(rc) if relocation.symbol.index() == rc.base_sym_idx => rc.remap(relocation.kind, relocation.addend),
                            _ => relocation.addend,
                        };
                        let info = (u64::from(sym_index_slice[relocation.symbol.index()]) << 32) | u64::from(kind);
                        slot[0..8].copy_from_slice(&relocation.offset_bytes.to_le_bytes());
                        slot[8..16].copy_from_slice(&info.to_le_bytes());
                        slot[16..24].copy_from_slice(&addend.to_le_bytes());
                    }
                } else {
                    for (slot, relocation) in dst.as_chunks_mut::<24>().0.iter_mut().zip(relocs) {
                        let Some(kind) = reloc_type(relocation.kind) else {
                            bad_reloc.store(true, Ordering::Relaxed);
                            return;
                        };
                        let addend = match remap_for {
                            Some(rc) if relocation.symbol.index() == rc.base_sym_idx => rc.remap(relocation.kind, relocation.addend),
                            _ => relocation.addend,
                        };
                        let info = (u64::from(sym_index_slice[relocation.symbol.index()]) << 32) | u64::from(kind);
                        slot[0..8].copy_from_slice(&relocation.offset_bytes.to_le_bytes());
                        slot[8..16].copy_from_slice(&info.to_le_bytes());
                        slot[16..24].copy_from_slice(&addend.to_le_bytes());
                    }
                }
            }
            BodyKind::Symtab => {
                dst[0..24].fill(0);
                for (pos, slot) in dst[24..].as_chunks_mut::<24>().0.iter_mut().enumerate() {
                    let index = sym_order_slice[pos];
                    let symbol = sym_at(index);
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
                    let (section, value, size) = match symbol.definition {
                        Definition::Undefined => (0u16, 0u64, 0u64),
                        Definition::Absolute { value } => (SHN_ABS, value, 0),
                        Definition::Common { size_bytes, align_bytes } => (SHN_COMMON, align_bytes, size_bytes),
                        Definition::Defined {
                            section,
                            offset_bytes,
                            size_bytes,
                        } => {
                            let offset_bytes = match rodata_compact.as_ref() {
                                Some(rc) if section.index() == rc.section_idx && index != rc.base_sym_idx => {
                                    rc.remap_offset(offset_bytes as u32)
                                }
                                _ => offset_bytes,
                            };
                            let at = sec_index_slice[section.index()];
                            if at >= SECTION_INDEX_RESERVED_MIN {
                                (SHN_XINDEX, offset_bytes, size_bytes)
                            } else {
                                (at as u16, offset_bytes, size_bytes)
                            }
                        }
                    };
                    let value = if bad_symbol_value { value ^ 1 } else { value };
                    slot[0..4].copy_from_slice(&sym_names_slice[pos].to_le_bytes());
                    slot[4] = (bind << 4) | kind;
                    slot[5] = other;
                    slot[6..8].copy_from_slice(&section.to_le_bytes());
                    slot[8..16].copy_from_slice(&value.to_le_bytes());
                    slot[16..24].copy_from_slice(&size.to_le_bytes());
                }
            }
            BodyKind::Shndx => {
                dst[0..4].fill(0);
                for (pos, slot) in dst[4..].as_chunks_mut::<4>().0.iter_mut().enumerate() {
                    let symbol = sym_at(sym_order_slice[pos]);
                    let extended = match symbol.definition {
                        Definition::Defined { section, .. } => {
                            let at = sec_index_slice[section.index()];
                            if at >= SECTION_INDEX_RESERVED_MIN { at } else { 0 }
                        }
                        _ => 0,
                    };
                    *slot = extended.to_le_bytes();
                }
            }
            BodyKind::Strtab => {
                dst.copy_from_slice(strtab_slice);
            }
            BodyKind::Empty => unreachable!(),
        }
    };

    let body_count = headers_slice.len();
    if threads > 1
        && total_usize >= PARALLEL_ELF_MIN_BYTES
        && body_count >= 16
        && let Some(run_par) = run_parallel
    {
        s.heavy_bodies.clear();
        s.light_bodies.clear();
        for i in 1..body_count {
            if matches!(bodies_slice[i], BodyKind::Empty) {
                continue;
            }
            if headers_slice[i].size >= 8192 {
                s.heavy_bodies.push(i);
            } else {
                s.light_bodies.push(i);
            }
        }
        if s.heavy_bodies.len() > 1 {
            s.heavy_bodies
                .sort_unstable_by(|&a, &b| headers_slice[b].size.cmp(&headers_slice[a].size).then_with(|| a.cmp(&b)));
        }
        let heavy_slice = s.heavy_bodies.as_slice();
        let light_slice = s.light_bodies.as_slice();
        let heavy_next = AtomicUsize::new(0);
        let light_next = AtomicUsize::new(0);
        let worker_fn = |_wid: usize, workers: usize| {
            loop {
                let pos = heavy_next.fetch_add(1, Ordering::Relaxed);
                if pos >= heavy_slice.len() {
                    break;
                }
                write_body(heavy_slice[pos]);
            }
            let step = (light_slice.len() / (workers * 8)).clamp(1, 32);
            loop {
                let start = light_next.fetch_add(step, Ordering::Relaxed);
                if start >= light_slice.len() {
                    break;
                }
                let end = (start + step).min(light_slice.len());
                for &idx in &light_slice[start..end] {
                    write_body(idx);
                }
            }
        };
        run_par(threads.min(heavy_slice.len() + light_slice.len()).max(1), &worker_fn);
    } else {
        for i in 1..body_count {
            write_body(i);
        }
    }
    if bad_reloc.load(Ordering::Relaxed) {
        for idx in 0..sec_len {
            for relocation in &sec_at(idx).relocations {
                if reloc_type(relocation.kind).is_none() {
                    return Err(ObjectError::Unsupported {
                        target: object.target,
                        what: format!("relocation {:?}", relocation.kind),
                    });
                }
            }
        }
    }
    let shdr_dst = unsafe { std::slice::from_raw_parts_mut(base_ptr.add(shdr_base), headers_slice.len() * 64) };
    for (slot, header) in shdr_dst.as_chunks_mut::<64>().0.iter_mut().zip(headers_slice) {
        slot[0..4].copy_from_slice(&header.name.to_le_bytes());
        slot[4..8].copy_from_slice(&header.kind.to_le_bytes());
        slot[8..16].copy_from_slice(&header.flags.to_le_bytes());
        slot[16..24].fill(0);
        slot[24..32].copy_from_slice(&header.offset.to_le_bytes());
        slot[32..40].copy_from_slice(&header.size.to_le_bytes());
        slot[40..44].copy_from_slice(&header.link.to_le_bytes());
        slot[44..48].copy_from_slice(&header.info.to_le_bytes());
        slot[48..56].copy_from_slice(&header.align.to_le_bytes());
        slot[56..64].copy_from_slice(&header.entsize.to_le_bytes());
    }
    unsafe {
        bytes.set_len(total_usize);
    }
    assert_eq!(bytes.len(), total_usize);
    Ok(bytes)
}

const RODATA_SUBSTR_TABLE_BITS: usize = 14;
const RODATA_SUBSTR_TABLE_LEN: usize = 1 << RODATA_SUBSTR_TABLE_BITS;
const RODATA_SUBSTR_MAX_INDEX_BLOB: usize = 65536;

struct RodataCompact {
    section_idx: usize,
    base_sym_idx: usize,
    bytes: Vec<u8>,
    orig_offs: Vec<u32>,
    new_offs: Vec<u32>,
}

impl RodataCompact {
    #[inline]
    fn remap_offset(&self, old_target: u32) -> u64 {
        let idx = self.orig_offs.partition_point(|&o| o <= old_target) - 1;
        let delta = old_target - self.orig_offs[idx];
        u64::from(self.new_offs[idx] + delta)
    }

    #[inline]
    fn remap(&self, kind: RelocKind, addend: i64) -> i64 {
        let bias = if kind == RelocKind::Pc32 { 4i64 } else { 0i64 };
        let old_target = (addend + bias) as u32;
        self.remap_offset(old_target) as i64 - bias
    }
}

struct RodataSubstrIndex {
    slots: Vec<[u32; 4]>,
}

impl RodataSubstrIndex {
    fn new() -> Self {
        Self {
            slots: vec![[u32::MAX; 4]; RODATA_SUBSTR_TABLE_LEN],
        }
    }

    #[inline]
    fn key(buf: &[u8], pos: usize) -> usize {
        let word = u32::from_le_bytes([buf[pos], buf[pos + 1], buf[pos + 2], buf[pos + 3]]);
        ((word.wrapping_mul(0x9e37_79b1)) >> (32 - RODATA_SUBSTR_TABLE_BITS)) as usize
    }

    #[inline]
    fn insert(&mut self, buf: &[u8], pos: usize) {
        let bucket = &mut self.slots[Self::key(buf, pos)];
        bucket[3] = bucket[2];
        bucket[2] = bucket[1];
        bucket[1] = bucket[0];
        bucket[0] = pos as u32;
    }

    fn index_span(&mut self, buf: &[u8], start: usize, end: usize) {
        if end < start + 4 {
            return;
        }
        let limit = (end - 3).min(start + RODATA_SUBSTR_MAX_INDEX_BLOB);
        for pos in start..limit {
            self.insert(buf, pos);
        }
    }

    fn find(&self, buf: &[u8], needle: &[u8], align: u16) -> Option<u32> {
        let nlen = needle.len();
        if nlen < 4 || buf.len() < nlen {
            return None;
        }
        let mask = u32::from(align.max(1) - 1);
        let bucket = &self.slots[Self::key(needle, 0)];
        for &pos in bucket {
            if pos == u32::MAX {
                break;
            }
            if (pos & mask) != 0 {
                continue;
            }
            let p = pos as usize;
            if p + nlen <= buf.len() && &buf[p..p + nlen] == needle {
                return Some(pos);
            }
        }
        None
    }
}

fn rodata_reloc_bias(arch: Arch, kind: RelocKind, sec_bytes: &[u8], off: u64) -> Option<i64> {
    match kind {
        RelocKind::Abs64
        | RelocKind::Abs32
        | RelocKind::Abs32Signed
        | RelocKind::A64AdrPage21
        | RelocKind::A64AddLo12
        | RelocKind::A64Ldst8Lo12
        | RelocKind::A64Ldst16Lo12
        | RelocKind::A64Ldst32Lo12
        | RelocKind::A64Ldst64Lo12
        | RelocKind::A64Ldst128Lo12 => Some(0),
        RelocKind::Pc32 if arch == Arch::X86_64 => {
            let o = off as usize;
            if o >= 2
                && o <= sec_bytes.len()
                && (sec_bytes[o - 1] & 0xc7) == 0x05
                && sec_bytes[o - 2] == 0x8d
                && (o < 3 || sec_bytes[o - 3] != 0x0f)
            {
                Some(4)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn build_rodata_compact(
    object: &Object,
    extra_sections: &[crate::Section],
    extra_symbols: &[crate::Symbol],
    borrowed: &[Option<&[u8]>],
) -> Option<RodataCompact> {
    let base_secs = object.sections.len();
    let base_syms = object.symbols.len();
    let sec_len = base_secs + extra_sections.len();
    let sym_len = base_syms + extra_symbols.len();
    let sec_at = |i: usize| -> &crate::Section {
        if i < base_secs {
            &object.sections[i]
        } else {
            &extra_sections[i - base_secs]
        }
    };
    let sec_bytes = |i: usize| -> &[u8] {
        if i < borrowed.len()
            && let Some(slice) = borrowed[i]
        {
            return slice;
        }
        sec_at(i).bytes.as_slice()
    };
    let sym_at = |i: usize| -> &crate::Symbol {
        if i < base_syms {
            &object.symbols[i]
        } else {
            &extra_symbols[i - base_syms]
        }
    };
    let mut rodata_idx: Option<usize> = None;
    for (i, sec) in object.sections.iter().enumerate().take(base_secs) {
        if sec.kind == SectionKind::ReadOnly
            && sec.name == ".rodata"
            && sec.relocations.is_empty()
            && sec.rodata_pieces_valid
            && sec.rodata_pieces.len() >= 2
            && borrowed.get(i).and_then(|x| *x).is_none()
        {
            rodata_idx = Some(i);
            break;
        }
    }
    let section_idx = rodata_idx?;
    let rodata = &object.sections[section_idx];
    let pieces = &rodata.rodata_pieces;
    let raw = rodata.bytes.as_slice();
    let mut prev_end = 0usize;
    for &(off, len, align) in pieces {
        if len == 0 || align == 0 || !align.is_power_of_two() {
            return None;
        }
        let start = off as usize;
        let end = start.checked_add(len as usize)?;
        if start < prev_end || end > raw.len() {
            return None;
        }
        prev_end = end;
    }
    if prev_end != raw.len() {
        return None;
    }
    let orig_offs: Vec<u32> = pieces.iter().map(|&(o, _, _)| o).collect();
    let mut base_sym: Option<usize> = None;
    let mut pinned = vec![false; pieces.len()];
    for i in 0..sym_len {
        let sym = sym_at(i);
        if let Definition::Defined {
            section,
            offset_bytes,
            size_bytes,
        } = sym.definition
            && section.index() == section_idx
        {
            if sym.binding == Binding::Local && offset_bytes == 0 && size_bytes == 0 && sym.name == ".L__rodata" {
                if base_sym.is_some() {
                    return None;
                }
                base_sym = Some(i);
                continue;
            }
            let off_u32 = u32::try_from(offset_bytes).ok()?;
            let end = offset_bytes.checked_add(size_bytes)?;
            let pidx = orig_offs.partition_point(|&o| o <= off_u32);
            if pidx == 0 {
                return None;
            }
            let (poff, plen, _) = pieces[pidx - 1];
            if off_u32 < poff || end > u64::from(poff) + u64::from(plen) {
                return None;
            }
            pinned[pidx - 1] = true;
        }
    }
    let base_sym_idx = base_sym?;
    let arch = object.target.arch();
    for sidx in 0..sec_len {
        let sec = sec_at(sidx);
        if sec.relocations.is_empty() {
            continue;
        }
        let sb = sec_bytes(sidx);
        for reloc in &sec.relocations {
            if reloc.symbol.index() != base_sym_idx {
                continue;
            }
            let bias = rodata_reloc_bias(arch, reloc.kind, sb, reloc.offset_bytes)?;
            let target = reloc.addend.checked_add(bias)?;
            if target < 0 || (target as usize) >= raw.len() {
                return None;
            }
            let t = target as u32;
            let pidx = orig_offs.partition_point(|&o| o <= t);
            if pidx == 0 {
                return None;
            }
            let (poff, plen, _) = pieces[pidx - 1];
            if t < poff || (t - poff) >= plen {
                return None;
            }
        }
    }
    let mut order: Vec<usize> = (0..pieces.len()).collect();
    order.sort_unstable_by(|&a, &b| {
        let pa = pieces[a];
        let pb = pieces[b];
        pb.2.cmp(&pa.2).then_with(|| pb.1.cmp(&pa.1)).then_with(|| pa.0.cmp(&pb.0))
    });
    let mut new_bytes = Vec::with_capacity(raw.len());
    let mut new_offs = vec![0u32; pieces.len()];
    let mut index = RodataSubstrIndex::new();
    let mut folded = false;
    for idx in order {
        let (off, len, align) = pieces[idx];
        let slice = &raw[off as usize..off as usize + len as usize];
        let found = if pinned[idx] {
            None
        } else if slice.len() >= 4 {
            index.find(&new_bytes, slice, align)
        } else {
            let mask = usize::from(align.max(1) - 1);
            let limit = new_bytes.len().saturating_sub(slice.len() - 1).min(4096);
            let mut hit = None;
            let mut p = 0usize;
            while p < limit {
                if (p & mask) == 0 && &new_bytes[p..p + slice.len()] == slice {
                    hit = Some(p as u32);
                    break;
                }
                p += 1;
            }
            hit
        };
        if let Some(pos) = found {
            new_offs[idx] = pos;
            folded = true;
        } else {
            let aligned = align_up(new_bytes.len() as u64, u64::from(align)) as usize;
            if aligned > new_bytes.len() {
                new_bytes.resize(aligned, 0);
            }
            let pos = new_bytes.len();
            new_bytes.extend_from_slice(slice);
            new_offs[idx] = pos as u32;
            if slice.len() >= 4 {
                index.index_span(&new_bytes, pos, new_bytes.len());
            }
        }
    }
    if !folded || new_bytes.len() >= raw.len() {
        return None;
    }
    Some(RodataCompact {
        section_idx,
        base_sym_idx,
        bytes: new_bytes,
        orig_offs,
        new_offs,
    })
}
