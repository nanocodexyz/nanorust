pub const EHDR_BYTES: usize = 64;
pub const SHDR_BYTES: usize = 64;
pub const PHDR_BYTES: usize = 56;
pub const SYM_BYTES: usize = 24;
pub const RELA_BYTES: usize = 24;

pub const ET_REL: u16 = 1;
pub const ET_EXEC: u16 = 2;
pub const ET_DYN: u16 = 3;
pub const EM_X86_64: u16 = 62;

pub const SHT_PROGBITS: u32 = 1;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_STRTAB: u32 = 3;
pub const SHT_RELA: u32 = 4;
pub const SHT_DYNAMIC: u32 = 6;
pub const SHT_NOTE: u32 = 7;
pub const SHT_NOBITS: u32 = 8;
pub const SHT_REL: u32 = 9;
pub const SHT_DYNSYM: u32 = 11;
pub const SHT_INIT_ARRAY: u32 = 14;
pub const SHT_FINI_ARRAY: u32 = 15;
pub const SHT_PREINIT_ARRAY: u32 = 16;
pub const SHT_GROUP: u32 = 17;
pub const SHT_SYMTAB_SHNDX: u32 = 18;
pub const SHT_LLVM_ADDRSIG: u32 = 0x6fff_4c03;
pub const SHT_GNU_HASH: u32 = 0x6fff_fff6;
pub const SHT_GNU_VERDEF: u32 = 0x6fff_fffd;
pub const SHT_GNU_VERNEED: u32 = 0x6fff_fffe;
pub const SHT_GNU_VERSYM: u32 = 0x6fff_ffff;

pub const SHF_WRITE: u64 = 0x1;
pub const SHF_ALLOC: u64 = 0x2;
pub const SHF_EXECINSTR: u64 = 0x4;
pub const SHF_MERGE: u64 = 0x10;
pub const SHF_STRINGS: u64 = 0x20;
pub const SHF_TLS: u64 = 0x400;
pub const SHF_GNU_RETAIN: u64 = 0x20_0000;

pub const SHN_UNDEF: u32 = 0;
pub const SHN_LORESERVE: u32 = 0xffff_ff00;
pub const SHN_ABS: u32 = 0xffff_fff1;
pub const SHN_COMMON: u32 = 0xffff_fff2;
pub const SHN_XINDEX: u32 = 0xffff;
pub const RAW_LORESERVE: u32 = 0xff00;
pub const RAW_SPECIAL: u32 = 0xffff_0000;

pub const STB_LOCAL: u8 = 0;
pub const STB_GLOBAL: u8 = 1;
pub const STB_WEAK: u8 = 2;

pub const STT_NOTYPE: u8 = 0;
pub const STT_OBJECT: u8 = 1;
pub const STT_FUNC: u8 = 2;
pub const STT_SECTION: u8 = 3;
pub const STT_TLS: u8 = 6;
pub const STT_GNU_IFUNC: u8 = 10;

pub const STV_DEFAULT: u8 = 0;
pub const STV_INTERNAL: u8 = 1;
pub const STV_HIDDEN: u8 = 2;
pub const STV_PROTECTED: u8 = 3;

pub const GRP_COMDAT: u32 = 1;
pub const VERSYM_HIDDEN: u16 = 0x8000;
pub const VERSYM_INDEX: u16 = 0x7fff;
pub const VERSION_BASE: u16 = 1;

pub const DT_NULL: u64 = 0;
pub const DT_NEEDED: u64 = 1;
pub const DT_STRTAB: u64 = 5;
pub const DT_SYMTAB: u64 = 6;
pub const DT_RELA: u64 = 7;
pub const DT_RELASZ: u64 = 8;
pub const DT_RELAENT: u64 = 9;
pub const DT_STRSZ: u64 = 10;
pub const DT_SYMENT: u64 = 11;
pub const DT_INIT: u64 = 12;
pub const DT_FINI: u64 = 13;
pub const DT_SONAME: u64 = 14;
pub const DT_DEBUG: u64 = 21;
pub const DT_INIT_ARRAY: u64 = 25;
pub const DT_FINI_ARRAY: u64 = 26;
pub const DT_INIT_ARRAYSZ: u64 = 27;
pub const DT_FINI_ARRAYSZ: u64 = 28;
pub const DT_RUNPATH: u64 = 29;
pub const DT_FLAGS: u64 = 30;
pub const DT_PREINIT_ARRAY: u64 = 32;
pub const DT_PREINIT_ARRAYSZ: u64 = 33;
pub const DT_GNU_HASH: u64 = 0x6fff_fef5;
pub const DT_RELACOUNT: u64 = 0x6fff_fff9;
pub const DT_FLAGS_1: u64 = 0x6fff_fffb;
pub const DT_VERSYM: u64 = 0x6fff_fff0;
pub const DT_VERNEED: u64 = 0x6fff_fffe;
pub const DT_VERNEEDNUM: u64 = 0x6fff_ffff;
pub const DF_SYMBOLIC: u64 = 0x2;
pub const DF_BIND_NOW: u64 = 0x8;
pub const DF_1_NOW: u64 = 0x1;
pub const DF_1_PIE: u64 = 0x0800_0000;

pub const PT_LOAD: u32 = 1;
pub const PT_DYNAMIC: u32 = 2;
pub const PT_INTERP: u32 = 3;
pub const PT_NOTE: u32 = 4;
pub const PT_PHDR: u32 = 6;
pub const PT_TLS: u32 = 7;
pub const PT_GNU_EH_FRAME: u32 = 0x6474_e550;
pub const PT_GNU_STACK: u32 = 0x6474_e551;
pub const PT_GNU_RELRO: u32 = 0x6474_e552;
pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;

#[inline]
pub fn u16_at(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([bytes[at], bytes[at + 1]])
}

#[inline]
pub fn u32_at(bytes: &[u8], at: usize) -> u32 {
    let mut word = [0u8; 4];
    word.copy_from_slice(&bytes[at..at + 4]);
    u32::from_le_bytes(word)
}

#[inline]
pub fn u64_at(bytes: &[u8], at: usize) -> u64 {
    let mut word = [0u8; 8];
    word.copy_from_slice(&bytes[at..at + 8]);
    u64::from_le_bytes(word)
}

#[inline]
pub fn put_u16(bytes: &mut [u8], at: usize, value: u16) {
    bytes[at..at + 2].copy_from_slice(&value.to_le_bytes());
}

#[inline]
pub fn put_u32(bytes: &mut [u8], at: usize, value: u32) {
    bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

#[inline]
pub fn put_u64(bytes: &mut [u8], at: usize, value: u64) {
    bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

#[inline]
pub fn find_nul(bytes: &[u8]) -> Option<usize> {
    const LO: u64 = 0x0101_0101_0101_0101;
    const HI: u64 = 0x8080_8080_8080_8080;
    let (chunks, tail) = bytes.as_chunks::<8>();
    for (idx, chunk) in chunks.iter().enumerate() {
        let word = u64::from_le_bytes(*chunk);
        let mask = word.wrapping_sub(LO) & !word & HI;
        if mask != 0 {
            return Some(idx * 8 + (mask.trailing_zeros() >> 3) as usize);
        }
    }
    let base = chunks.len() * 8;
    for (i, &b) in tail.iter().enumerate() {
        if b == 0 {
            return Some(base + i);
        }
    }
    None
}

#[inline]
pub fn find_byte(bytes: &[u8], needle: u8) -> Option<usize> {
    const LO: u64 = 0x0101_0101_0101_0101;
    const HI: u64 = 0x8080_8080_8080_8080;
    let splat = u64::from_ne_bytes([needle; 8]);
    let (chunks, tail) = bytes.as_chunks::<8>();
    for (idx, chunk) in chunks.iter().enumerate() {
        let word = u64::from_le_bytes(*chunk) ^ splat;
        let mask = word.wrapping_sub(LO) & !word & HI;
        if mask != 0 {
            return Some(idx * 8 + (mask.trailing_zeros() >> 3) as usize);
        }
    }
    let base = chunks.len() * 8;
    for (i, &b) in tail.iter().enumerate() {
        if b == needle {
            return Some(base + i);
        }
    }
    None
}

#[inline]
pub fn cstr(table: &[u8], at: usize) -> Option<&[u8]> {
    let rest = table.get(at..)?;
    let end = find_nul(rest)?;
    Some(&rest[..end])
}

#[inline]
pub fn align_up(value: u64, align: u64) -> u64 {
    assert!(align.is_power_of_two());
    (value + align - 1) & !(align - 1)
}

#[derive(Clone, Copy, Debug)]
pub struct Section {
    pub name: u32,
    pub kind: u32,
    pub flags: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
    pub info: u32,
    pub align: u64,
    pub entsize: u64,
    pub relocations: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct Sym {
    pub name: u32,
    pub info: u8,
    pub other: u8,
    pub shndx: u32,
    pub value: u64,
    pub size: u64,
}

impl Sym {
    pub fn binding(&self) -> u8 {
        self.info >> 4
    }

    pub fn kind(&self) -> u8 {
        self.info & 0xf
    }

    pub fn visibility(&self) -> u8 {
        self.other & 0x3
    }

    pub fn weak(&self) -> bool {
        self.binding() == STB_WEAK
    }

    pub fn regular(&self) -> bool {
        self.shndx != SHN_UNDEF && self.shndx < SHN_LORESERVE
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Rela {
    pub offset: u64,
    pub symbol: u32,
    pub kind: u32,
    pub addend: i64,
}

#[inline]
pub fn rela_at(table: &[u8], index: usize) -> Rela {
    let at = index * RELA_BYTES;
    let info = u64_at(table, at + 8);
    Rela {
        offset: u64_at(table, at),
        symbol: (info >> 32) as u32,
        kind: info as u32,
        addend: u64_at(table, at + 16) as i64,
    }
}

#[inline]
pub fn sym_at(table: &[u8], shndx_table: &[u8], index: usize) -> Sym {
    let at = index * SYM_BYTES;
    let raw = u16_at(table, at + 6) as u32;
    let shndx = if raw == SHN_XINDEX && !shndx_table.is_empty() {
        u32_at(shndx_table, index * 4)
    } else if raw >= RAW_LORESERVE {
        RAW_SPECIAL | raw
    } else {
        raw
    };
    Sym {
        name: u32_at(table, at),
        info: table[at + 4],
        other: table[at + 5],
        shndx,
        value: u64_at(table, at + 8),
        size: u64_at(table, at + 16),
    }
}

pub struct Header {
    pub kind: u16,
    pub machine: u16,
    pub sections: Vec<Section>,
    pub shstrndx: u32,
}

pub fn is_elf(bytes: &[u8]) -> bool {
    bytes.len() >= 4 && bytes[..4] == *b"\x7fELF"
}

pub fn kind(bytes: &[u8]) -> Option<u16> {
    if bytes.len() < EHDR_BYTES || !is_elf(bytes) {
        return None;
    }
    Some(u16_at(bytes, 16))
}

pub fn header(bytes: &[u8]) -> Result<Header, &'static str> {
    if bytes.len() < EHDR_BYTES || !is_elf(bytes) {
        return Err("truncated ELF header");
    }
    if bytes[4] != 2 || bytes[5] != 1 {
        return Err("not a little-endian ELF64 file");
    }
    let kind = u16_at(bytes, 16);
    let machine = u16_at(bytes, 18);
    let section_offset = u64_at(bytes, 40);
    let mut count = u16_at(bytes, 60) as u64;
    let mut shstrndx = u16_at(bytes, 62) as u32;
    if section_offset == 0 {
        return Ok(Header {
            kind,
            machine,
            sections: Vec::new(),
            shstrndx: 0,
        });
    }
    if section_offset
        .checked_add(SHDR_BYTES as u64)
        .is_none_or(|end| end > bytes.len() as u64)
    {
        return Err("section header table out of bounds");
    }
    let first = section_offset as usize;
    if count == 0 {
        count = u64_at(bytes, first + 32);
    }
    if shstrndx == SHN_XINDEX {
        shstrndx = u32_at(bytes, first + 40);
    }
    let table_bytes = count.checked_mul(SHDR_BYTES as u64).ok_or("section count overflows")?;
    if section_offset.checked_add(table_bytes).is_none_or(|end| end > bytes.len() as u64) {
        return Err("section header table out of bounds");
    }
    let mut sections = Vec::with_capacity(count as usize);
    let table = &bytes[first..first + table_bytes as usize];
    let file_len = bytes.len() as u64;
    for raw in table.as_chunks::<{ SHDR_BYTES }>().0 {
        let section = Section {
            name: u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]),
            kind: u32::from_le_bytes([raw[4], raw[5], raw[6], raw[7]]),
            flags: u64::from_le_bytes([raw[8], raw[9], raw[10], raw[11], raw[12], raw[13], raw[14], raw[15]]),
            offset: u64::from_le_bytes([raw[24], raw[25], raw[26], raw[27], raw[28], raw[29], raw[30], raw[31]]),
            size: u64::from_le_bytes([raw[32], raw[33], raw[34], raw[35], raw[36], raw[37], raw[38], raw[39]]),
            link: u32::from_le_bytes([raw[40], raw[41], raw[42], raw[43]]),
            info: u32::from_le_bytes([raw[44], raw[45], raw[46], raw[47]]),
            align: u64::from_le_bytes([raw[48], raw[49], raw[50], raw[51], raw[52], raw[53], raw[54], raw[55]]).max(1),
            entsize: u64::from_le_bytes([raw[56], raw[57], raw[58], raw[59], raw[60], raw[61], raw[62], raw[63]]),
            relocations: 0,
        };
        if section.kind != SHT_NOBITS && section.offset.checked_add(section.size).is_none_or(|end| end > file_len) {
            return Err("section data out of bounds");
        }
        if !section.align.is_power_of_two() {
            return Err("section alignment is not a power of two");
        }
        sections.push(section);
    }
    if shstrndx as usize >= sections.len() && !sections.is_empty() {
        return Err("section name table index out of range");
    }
    Ok(Header {
        kind,
        machine,
        sections,
        shstrndx,
    })
}

pub fn section_data<'a>(bytes: &'a [u8], section: &Section) -> &'a [u8] {
    if section.kind == SHT_NOBITS {
        return &[];
    }
    &bytes[section.offset as usize..(section.offset + section.size) as usize]
}
