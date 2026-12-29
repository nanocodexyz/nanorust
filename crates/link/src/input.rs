use crate::elf::{self, Section, Sym};

pub const STATE_IGNORED: u8 = 0;
pub const STATE_DEAD: u8 = 1;
pub const STATE_LIVE: u8 = 2;
pub const STATE_DISCARDED: u8 = 3;
pub const STATE_EH_FRAME: u8 = 4;

pub struct Object<'a> {
    pub file: u32,
    pub bytes: &'a [u8],
    pub machine: u16,
    pub sections: Vec<Section>,
    pub state: Vec<u8>,
    pub shstrtab: &'a [u8],
    pub symtab: &'a [u8],
    pub strtab: &'a [u8],
    pub shndx: &'a [u8],
    pub first_global: u32,
    pub globals: Vec<u32>,
    pub common_syms: Vec<(u32, u32)>,
}

impl<'a> Object<'a> {
    pub fn parse(file: u32, bytes: &'a [u8]) -> Result<Object<'a>, &'static str> {
        let header = elf::header(bytes)?;
        if header.kind != elf::ET_REL {
            return Err("not a relocatable object");
        }
        let mut sections = header.sections;
        let shstrtab = match sections.get(header.shstrndx as usize) {
            Some(section) => elf::section_data(bytes, section),
            None => &[],
        };
        let mut symtab: &[u8] = &[];
        let mut strtab: &[u8] = &[];
        let mut shndx: &[u8] = &[];
        let mut first_global = 0;
        let count = sections.len();
        for index in 0..count {
            let section = sections[index];
            match section.kind {
                elf::SHT_SYMTAB => {
                    if section.size % elf::SYM_BYTES as u64 != 0 {
                        return Err("symbol table size is not a multiple of 24");
                    }
                    let strings = sections
                        .get(section.link as usize)
                        .ok_or("symbol string table index out of range")?;
                    symtab = elf::section_data(bytes, &section);
                    strtab = elf::section_data(bytes, strings);
                    first_global = section.info;
                }
                elf::SHT_SYMTAB_SHNDX => shndx = elf::section_data(bytes, &section),
                elf::SHT_RELA => {
                    if section.size % elf::RELA_BYTES as u64 != 0 {
                        return Err("relocation table size is not a multiple of 24");
                    }
                    let target = section.info as usize;
                    if target >= count {
                        return Err("relocation target section out of range");
                    }
                    sections[target].relocations = index as u32;
                }
                elf::SHT_REL => return Err("REL relocations"),
                _ => {}
            }
        }
        let symbol_count = symtab.len() / elf::SYM_BYTES;
        if first_global as usize > symbol_count {
            return Err("first global symbol index out of range");
        }
        if !shndx.is_empty() && shndx.len() < symbol_count * 4 {
            return Err("extended section index table too short");
        }
        let str_limit = strtab.len().max(1);
        if shndx.is_empty() {
            for (index, raw_sym) in symtab.as_chunks::<{ elf::SYM_BYTES }>().0.iter().enumerate() {
                let _ = index;
                let name = u32::from_le_bytes([raw_sym[0], raw_sym[1], raw_sym[2], raw_sym[3]]) as usize;
                if name >= str_limit {
                    return Err("symbol name out of range");
                }
                let raw_sh = u16::from_le_bytes([raw_sym[6], raw_sym[7]]) as u32;
                if raw_sh != elf::SHN_UNDEF && raw_sh < elf::RAW_LORESERVE && raw_sh as usize >= count {
                    return Err("symbol section index out of range");
                }
            }
        } else {
            for (index, raw_sym) in symtab.as_chunks::<{ elf::SYM_BYTES }>().0.iter().enumerate() {
                let name = u32::from_le_bytes([raw_sym[0], raw_sym[1], raw_sym[2], raw_sym[3]]) as usize;
                if name >= str_limit {
                    return Err("symbol name out of range");
                }
                let raw_sh = u16::from_le_bytes([raw_sym[6], raw_sym[7]]) as u32;
                let resolved = if raw_sh == elf::SHN_XINDEX {
                    elf::u32_at(shndx, index * 4)
                } else if raw_sh >= elf::RAW_LORESERVE {
                    elf::RAW_SPECIAL | raw_sh
                } else {
                    raw_sh
                };
                if resolved != elf::SHN_UNDEF && resolved < elf::SHN_LORESERVE && resolved as usize >= count {
                    return Err("symbol section index out of range");
                }
            }
        }
        let state = vec![STATE_IGNORED; count];
        Ok(Object {
            file,
            bytes,
            machine: header.machine,
            sections,
            state,
            shstrtab,
            symtab,
            strtab,
            shndx,
            first_global,
            globals: Vec::new(),
            common_syms: Vec::new(),
        })
    }

    pub fn symbol_count(&self) -> u32 {
        (self.symtab.len() / elf::SYM_BYTES) as u32
    }

    pub fn symbol(&self, index: u32) -> Sym {
        assert!(index < self.symbol_count());
        elf::sym_at(self.symtab, self.shndx, index as usize)
    }

    pub fn symbol_shndx(&self, index: u32) -> u32 {
        for &(sym, sec) in &self.common_syms {
            if sym == index {
                return sec;
            }
        }
        let idx = index as usize;
        let raw = elf::u16_at(self.symtab, idx * elf::SYM_BYTES + 6) as u32;
        if raw == elf::SHN_XINDEX && !self.shndx.is_empty() {
            elf::u32_at(self.shndx, idx * 4)
        } else if raw >= elf::RAW_LORESERVE {
            elf::RAW_SPECIAL | raw
        } else {
            raw
        }
    }

    pub fn symbol_shndx_value(&self, index: u32) -> (u32, u64) {
        for &(sym, sec) in &self.common_syms {
            if sym == index {
                return (sec, 0);
            }
        }
        let idx = index as usize;
        let at = idx * elf::SYM_BYTES;
        let raw = elf::u16_at(self.symtab, at + 6) as u32;
        let shndx = if raw == elf::SHN_XINDEX && !self.shndx.is_empty() {
            elf::u32_at(self.shndx, idx * 4)
        } else if raw >= elf::RAW_LORESERVE {
            elf::RAW_SPECIAL | raw
        } else {
            raw
        };
        (shndx, elf::u64_at(self.symtab, at + 8))
    }

    pub fn symbol_name(&self, sym: &Sym) -> &'a [u8] {
        elf::cstr(self.strtab, sym.name as usize).unwrap_or(b"")
    }

    pub fn group_signature(&self, index: u32) -> &'a [u8] {
        let sym = self.symbol(index);
        if sym.kind() == elf::STT_SECTION && sym.regular() {
            self.section_name(sym.shndx)
        } else {
            self.symbol_name(&sym)
        }
    }

    pub fn section_name(&self, index: u32) -> &'a [u8] {
        elf::cstr(self.shstrtab, self.sections[index as usize].name as usize).unwrap_or(b"")
    }

    pub fn name_starts(&self, index: u32, prefix: &[u8]) -> bool {
        let at = self.sections[index as usize].name as usize;
        self.shstrtab.get(at..at + prefix.len()) == Some(prefix)
    }

    pub fn name_is(&self, index: u32, name: &[u8]) -> bool {
        let at = self.sections[index as usize].name as usize;
        self.name_starts(index, name) && self.shstrtab.get(at + name.len()) == Some(&0)
    }

    pub fn data(&self, index: u32) -> &'a [u8] {
        elf::section_data(self.bytes, &self.sections[index as usize])
    }

    pub fn relocations(&self, index: u32) -> &'a [u8] {
        let table = self.sections[index as usize].relocations;
        if table == 0 {
            return &[];
        }
        elf::section_data(self.bytes, &self.sections[table as usize])
    }

    pub fn global(&self, symbol: u32) -> Option<u32> {
        if symbol < self.first_global {
            return None;
        }
        self.globals.get((symbol - self.first_global) as usize).copied()
    }
}

pub struct Shared<'a> {
    pub path: String,
    pub soname: &'a [u8],
    pub dynsym: &'a [u8],
    pub dynstr: &'a [u8],
    pub versym: &'a [u8],
    pub versions: Vec<&'a [u8]>,
    pub needed: bool,
}

impl<'a> Shared<'a> {
    pub fn parse(path: &str, bytes: &'a [u8], as_needed: bool) -> Result<Shared<'a>, &'static str> {
        let header = elf::header(bytes)?;
        if header.kind != elf::ET_DYN {
            return Err("not a shared object");
        }
        let sections = header.sections;
        let mut dynsym: &[u8] = &[];
        let mut dynstr: &[u8] = &[];
        let mut versym: &[u8] = &[];
        let mut versions: Vec<&[u8]> = Vec::new();
        let mut soname: &[u8] = &[];
        let mut dynamic: &[u8] = &[];
        for section in &sections {
            match section.kind {
                elf::SHT_DYNSYM => {
                    if section.size % elf::SYM_BYTES as u64 != 0 {
                        return Err("dynamic symbol table size is not a multiple of 24");
                    }
                    let strings = sections
                        .get(section.link as usize)
                        .ok_or("dynamic string table index out of range")?;
                    dynsym = elf::section_data(bytes, section);
                    dynstr = elf::section_data(bytes, strings);
                }
                elf::SHT_GNU_VERSYM => versym = elf::section_data(bytes, section),
                elf::SHT_DYNAMIC => dynamic = elf::section_data(bytes, section),
                elf::SHT_GNU_VERDEF => {
                    let strings = sections
                        .get(section.link as usize)
                        .ok_or("version string table index out of range")?;
                    versions = verdefs(elf::section_data(bytes, section), elf::section_data(bytes, strings), section.info)?;
                }
                _ => {}
            }
        }
        let mut at = 0;
        while at + 16 <= dynamic.len() {
            let tag = elf::u64_at(dynamic, at);
            if tag == elf::DT_NULL {
                break;
            }
            if tag == elf::DT_SONAME {
                soname = elf::cstr(dynstr, elf::u64_at(dynamic, at + 8) as usize).ok_or("soname out of range")?;
            }
            at += 16;
        }
        let count = dynsym.len() / elf::SYM_BYTES;
        if !versym.is_empty() && versym.len() < count * 2 {
            return Err("version symbol table too short");
        }
        Ok(Shared {
            path: path.to_string(),
            soname,
            dynsym,
            dynstr,
            versym,
            versions,
            needed: !as_needed,
        })
    }

    pub fn symbol_count(&self) -> u32 {
        (self.dynsym.len() / elf::SYM_BYTES) as u32
    }

    pub fn symbol(&self, index: u32) -> Sym {
        assert!(index < self.symbol_count());
        elf::sym_at(self.dynsym, &[], index as usize)
    }

    pub fn version(&self, index: u32) -> u16 {
        if self.versym.is_empty() {
            return elf::VERSION_BASE;
        }
        elf::u16_at(self.versym, index as usize * 2)
    }

    pub fn version_name(&self, version: u16) -> &'a [u8] {
        self.versions.get((version & elf::VERSYM_INDEX) as usize).copied().unwrap_or(b"")
    }
}

const VERDEF_COUNT_MAX: u32 = 1 << 16;

fn verdefs<'a>(table: &'a [u8], strings: &'a [u8], count: u32) -> Result<Vec<&'a [u8]>, &'static str> {
    if count > VERDEF_COUNT_MAX {
        return Err("too many version definitions");
    }
    let mut names: Vec<&[u8]> = Vec::new();
    let mut at = 0usize;
    for _ in 0..count {
        if at + 20 > table.len() {
            return Err("version definition out of bounds");
        }
        let index = elf::u16_at(table, at + 4) as usize;
        let aux = elf::u32_at(table, at + 12) as usize;
        let next = elf::u32_at(table, at + 16) as usize;
        if at + aux + 8 > table.len() {
            return Err("version definition name out of bounds");
        }
        let name = elf::cstr(strings, elf::u32_at(table, at + aux) as usize).ok_or("version name out of range")?;
        if names.len() <= index {
            names.resize(index + 1, b"");
        }
        names[index] = name;
        if next == 0 {
            break;
        }
        at += next;
    }
    Ok(names)
}
