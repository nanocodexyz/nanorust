use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use nanorust_ir::{Signature, Type};

use crate::archive;
use crate::eh::RegisteredEhFrames;
use crate::mem::{ARENA_BYTES_DEFAULT, Arena};
use crate::runtime::{TlsDesc, builtin_symbol, cleanup_tls_for_engine, dlsym_default};
use crate::trampoline::{CallFrame, PLT_STUB_BYTES, build_invoke_trampoline, write_plt_stub};
use crate::{JitError, check_call_signature, pack_call_frame, unpack_call_frame};

pub(crate) const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ET_REL: u16 = 1;
const EM_X86_64: u16 = 62;

const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
pub(crate) const SHT_NOBITS: u32 = 8;
const SHT_SYMTAB_SHNDX: u32 = 18;

pub(crate) const SHF_WRITE: u64 = 0x1;
pub(crate) const SHF_ALLOC: u64 = 0x2;
pub(crate) const SHF_EXECINSTR: u64 = 0x4;
pub(crate) const SHF_TLS: u64 = 0x400;

pub(crate) const SHN_UNDEF: u32 = 0;
pub(crate) const SHN_ABS: u32 = 0xfff1;
pub(crate) const SHN_COMMON: u32 = 0xfff2;
const SHN_XINDEX: u32 = 0xffff;
const SHN_LORESERVE: u32 = 0xff00;

pub(crate) const STB_LOCAL: u8 = 0;
pub(crate) const STB_GLOBAL: u8 = 1;
pub(crate) const STB_WEAK: u8 = 2;

pub(crate) const STT_FUNC: u8 = 2;
pub(crate) const STT_SECTION: u8 = 3;
pub(crate) const STT_FILE: u8 = 4;

const R_X86_64_NONE: u32 = 0;
const R_X86_64_64: u32 = 1;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_PLT32: u32 = 4;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11;
const R_X86_64_TLSGD: u32 = 19;
const R_X86_64_PC64: u32 = 24;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;

static NEXT_ELF_TLS_ID: AtomicU64 = AtomicU64::new(1 << 48);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ElfSymbolInfo {
    pub addr: usize,
    pub size: u64,
    pub is_func: bool,
    pub is_global: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ElfStats {
    pub objects_loaded: usize,
    pub sections_loaded: usize,
    pub symbols_defined: usize,
    pub relocs_applied: usize,
    pub got_entries: usize,
    pub plt_entries: usize,
    pub code_bytes: usize,
    pub data_bytes: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PermGroup {
    Rx,
    Ro,
    Rw,
    Tls,
}

pub(crate) struct ParsedSection {
    pub kind: u32,
    pub flags: u64,
    pub offset: usize,
    pub size: usize,
    pub link: u32,
    pub info: u32,
    pub align: usize,
    pub entsize: usize,
    pub group: Option<PermGroup>,
    pub is_eh_frame: bool,
}

pub(crate) struct ParsedSymbol {
    pub name: String,
    pub bind: u8,
    pub kind: u8,
    pub shndx: u32,
    pub value: u64,
    pub size: u64,
}

pub(crate) struct ParsedRela {
    pub target_section: usize,
    pub offset: usize,
    pub sym_idx: usize,
    pub r_type: u32,
    pub addend: i64,
}

pub(crate) struct ParsedObject {
    pub sections: Vec<ParsedSection>,
    pub symbols: Vec<ParsedSymbol>,
    pub relas: Vec<ParsedRela>,
}

fn elf_err(msg: impl Into<String>) -> JitError {
    JitError::ElfInvalid { reason: msg.into() }
}

fn read_u8(data: &[u8], off: usize) -> Result<u8, JitError> {
    data.get(off).copied().ok_or_else(|| elf_err("truncated ELF"))
}

fn read_u16(data: &[u8], off: usize) -> Result<u16, JitError> {
    let slice = data.get(off..off + 2).ok_or_else(|| elf_err("truncated ELF u16"))?;
    Ok(u16::from_le_bytes(slice.try_into().expect("u16")))
}

fn read_u32(data: &[u8], off: usize) -> Result<u32, JitError> {
    let slice = data.get(off..off + 4).ok_or_else(|| elf_err("truncated ELF u32"))?;
    Ok(u32::from_le_bytes(slice.try_into().expect("u32")))
}

fn read_u64(data: &[u8], off: usize) -> Result<u64, JitError> {
    let slice = data.get(off..off + 8).ok_or_else(|| elf_err("truncated ELF u64"))?;
    Ok(u64::from_le_bytes(slice.try_into().expect("u64")))
}

fn read_cstr(table: &[u8], off: usize) -> Result<String, JitError> {
    if off >= table.len() {
        return Err(elf_err("string table offset out of bounds"));
    }
    let tail = &table[off..];
    let end = tail.iter().position(|&b| b == 0).ok_or_else(|| elf_err("unterminated string"))?;
    String::from_utf8(tail[..end].to_vec()).map_err(|_| elf_err("non-utf8 symbol name"))
}

pub(crate) fn parse_elf(data: &[u8]) -> Result<ParsedObject, JitError> {
    if data.len() < 64 || data[0..4] != ELF_MAGIC {
        return Err(elf_err("bad ELF magic"));
    }
    if read_u8(data, 4)? != ELFCLASS64 || read_u8(data, 5)? != ELFDATA2LSB {
        return Err(elf_err("expected ELF64 little-endian"));
    }
    if read_u16(data, 16)? != ET_REL {
        return Err(elf_err("expected relocatable ELF ET_REL"));
    }
    if read_u16(data, 18)? != EM_X86_64 {
        return Err(elf_err("expected EM_X86_64 ELF"));
    }
    let shoff = read_u64(data, 40)? as usize;
    let shentsize = read_u16(data, 58)? as usize;
    if shentsize < 64 {
        return Err(elf_err("invalid section header size"));
    }
    let mut shnum = read_u16(data, 60)? as usize;
    if shnum == 0 && shoff != 0 {
        shnum = read_u64(data, shoff + 32)? as usize;
    }
    let mut shstrndx = u32::from(read_u16(data, 62)?);
    if shstrndx == SHN_XINDEX && shoff != 0 {
        shstrndx = read_u32(data, shoff + 40)?;
    }
    let mut raw_name_offs = Vec::with_capacity(shnum);
    let mut sections = Vec::with_capacity(shnum);
    for idx in 0..shnum {
        let at = shoff + idx * shentsize;
        let name_off = read_u32(data, at)? as usize;
        let kind = read_u32(data, at + 4)?;
        let flags = read_u64(data, at + 8)?;
        let offset = read_u64(data, at + 24)? as usize;
        let size = read_u64(data, at + 32)? as usize;
        let link = read_u32(data, at + 40)?;
        let info = read_u32(data, at + 44)?;
        let align = (read_u64(data, at + 48)? as usize).max(1);
        let entsize = read_u64(data, at + 56)? as usize;
        let group = if flags & SHF_ALLOC != 0 {
            if flags & SHF_TLS != 0 {
                Some(PermGroup::Tls)
            } else if flags & SHF_EXECINSTR != 0 {
                Some(PermGroup::Rx)
            } else if flags & SHF_WRITE != 0 {
                Some(PermGroup::Rw)
            } else {
                Some(PermGroup::Ro)
            }
        } else {
            None
        };
        if kind != SHT_NOBITS && group.is_some() && offset.checked_add(size).is_none_or(|end| end > data.len()) {
            return Err(elf_err("section bytes out of bounds"));
        }
        raw_name_offs.push(name_off);
        sections.push(ParsedSection {
            kind,
            flags,
            offset,
            size,
            link,
            info,
            align,
            entsize,
            group,
            is_eh_frame: false,
        });
    }
    if let Some(shstr) = sections.get(shstrndx as usize)
        && let Some(end) = shstr.offset.checked_add(shstr.size)
        && let Some(table) = data.get(shstr.offset..end)
    {
        for (sec, &name_off) in sections.iter_mut().zip(&raw_name_offs) {
            if let Ok(name) = read_cstr(table, name_off) {
                sec.is_eh_frame = name == ".eh_frame";
            }
        }
    }
    let mut symbols = Vec::new();
    if let Some(symtab_idx) = sections.iter().position(|s| s.kind == SHT_SYMTAB) {
        let symtab = &sections[symtab_idx];
        let strtab = sections
            .get(symtab.link as usize)
            .ok_or_else(|| elf_err("missing strtab for symtab"))?;
        let str_end = strtab.offset.checked_add(strtab.size).ok_or_else(|| elf_err("strtab overflow"))?;
        let strings = data.get(strtab.offset..str_end).ok_or_else(|| elf_err("strtab out of bounds"))?;
        let shndx_sec = sections
            .iter()
            .find(|s| s.kind == SHT_SYMTAB_SHNDX && s.link as usize == symtab_idx);
        let count = symtab.size / 24;
        symbols.reserve(count);
        for idx in 0..count {
            let at = symtab.offset + idx * 24;
            let name_off = read_u32(data, at)? as usize;
            let info = read_u8(data, at + 4)?;
            let mut shndx = u32::from(read_u16(data, at + 6)?);
            let value = read_u64(data, at + 8)?;
            let size = read_u64(data, at + 16)?;
            if shndx == SHN_XINDEX {
                let table = shndx_sec.ok_or_else(|| elf_err("SHN_XINDEX without SHT_SYMTAB_SHNDX"))?;
                shndx = read_u32(data, table.offset + idx * 4)?;
            }
            let name = if name_off == 0 {
                String::new()
            } else {
                read_cstr(strings, name_off)?
            };
            symbols.push(ParsedSymbol {
                name,
                bind: info >> 4,
                kind: info & 0xf,
                shndx,
                value,
                size,
            });
        }
    }
    let mut relas = Vec::new();
    for sec in &sections {
        if sec.kind != SHT_RELA {
            continue;
        }
        let target_section = sec.info as usize;
        if sections.get(target_section).and_then(|s| s.group).is_none() {
            continue;
        }
        let count = sec.size / 24;
        for entry in 0..count {
            let at = sec.offset + entry * 24;
            let offset = read_u64(data, at)? as usize;
            let r_info = read_u64(data, at + 8)?;
            let addend = read_u64(data, at + 16)? as i64;
            let sym_idx = (r_info >> 32) as usize;
            let r_type = (r_info & 0xffff_ffff) as u32;
            relas.push(ParsedRela {
                target_section,
                offset,
                sym_idx,
                r_type,
                addend,
            });
        }
    }
    Ok(ParsedObject { sections, symbols, relas })
}

fn align_up(value: usize, align: usize) -> usize {
    let a = align.max(1);
    let mask = a - 1;
    if a.is_power_of_two() {
        (value + mask) & !mask
    } else {
        value.next_multiple_of(a)
    }
}

pub(crate) struct LoadUnit<'a> {
    pub bytes: &'a [u8],
    pub parsed: &'a ParsedObject,
    pub keep: Option<&'a [bool]>,
}

impl LoadUnit<'_> {
    fn live_sections(&self) -> Vec<bool> {
        self.parsed
            .sections
            .iter()
            .enumerate()
            .map(|(idx, sec)| {
                sec.group.is_some() && (sec.is_eh_frame || self.keep.is_none_or(|keep| keep.get(idx).copied().unwrap_or(false)))
            })
            .collect()
    }
}

fn symbol_live(sym: &ParsedSymbol, live: &[bool]) -> bool {
    if sym.shndx == SHN_UNDEF || sym.shndx >= SHN_LORESERVE {
        return true;
    }
    live.get(sym.shndx as usize).copied().unwrap_or(false)
}

fn write_dead_frame_pointer(r_type: u32, place: usize) {
    match r_type {
        R_X86_64_32 | R_X86_64_32S => unsafe { std::ptr::write_bytes(place as *mut u8, 0, 4) },
        R_X86_64_PC32 | R_X86_64_PLT32 => {
            let val = (place as u32).wrapping_neg();
            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4) };
        }
        R_X86_64_PC64 => {
            let val = (place as u64).wrapping_neg();
            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 8) };
        }
        _ => unsafe { std::ptr::write_bytes(place as *mut u8, 0, 8) },
    }
}

pub struct ElfModule {
    _eh_frames: RegisteredEhFrames,
    _arena: Arena,
    invoke_fn: extern "C" fn(*mut CallFrame),
    symbols: BTreeMap<String, ElfSymbolInfo>,
    stats: ElfStats,
    tls_engine_id: Option<u64>,
}

unsafe impl Send for ElfModule {}
unsafe impl Sync for ElfModule {}

impl ElfModule {
    pub fn load(bytes: &[u8]) -> Result<ElfModule, JitError> {
        let empty = BTreeMap::new();
        Self::load_objects(&[bytes], &empty)
    }

    pub fn load_with_symbols(bytes: &[u8], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
        Self::load_objects(&[bytes], custom_symbols)
    }

    pub fn load_file(path: &Path) -> Result<ElfModule, JitError> {
        let bytes = std::fs::read(path).map_err(|err| elf_err(format!("read {}: {err}", path.display())))?;
        Self::load(&bytes)
    }

    pub fn load_archives_and_objects(
        objects: &[&[u8]],
        archives: &[&[u8]],
        entry_roots: &[&str],
        custom_symbols: &BTreeMap<String, usize>,
    ) -> Result<ElfModule, JitError> {
        let mut archive_members: Vec<&[u8]> = Vec::new();
        for archive_bytes in archives {
            let members = archive::parse_archive(archive_bytes)?;
            for member in members {
                if member.bytes.len() >= 4 && member.bytes[0..4] == ELF_MAGIC {
                    archive_members.push(member.bytes);
                }
            }
        }
        let mut parsed_members = Vec::with_capacity(archive_members.len());
        let mut provider: BTreeMap<String, usize> = BTreeMap::new();
        for (idx, bytes) in archive_members.iter().enumerate() {
            let obj = parse_elf(bytes)?;
            for sym in &obj.symbols {
                if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && sym.shndx != SHN_UNDEF && !sym.name.is_empty() {
                    provider.entry(sym.name.clone()).or_insert(idx);
                }
            }
            parsed_members.push(obj);
        }
        let mut selected: Vec<&[u8]> = objects.to_vec();
        let mut defined: BTreeSet<String> = BTreeSet::new();
        let mut worklist: VecDeque<String> = VecDeque::new();
        for &root in entry_roots {
            worklist.push_back(root.to_string());
        }
        for obj_bytes in objects {
            let obj = parse_elf(obj_bytes)?;
            for sym in &obj.symbols {
                if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && !sym.name.is_empty() {
                    if sym.shndx != SHN_UNDEF {
                        defined.insert(sym.name.clone());
                    } else {
                        worklist.push_back(sym.name.clone());
                    }
                }
            }
        }
        let mut pulled: BTreeSet<usize> = BTreeSet::new();
        while let Some(sym_name) = worklist.pop_front() {
            if defined.contains(&sym_name) || custom_symbols.contains_key(&sym_name) {
                continue;
            }
            if let Some(&member_idx) = provider.get(&sym_name)
                && pulled.insert(member_idx)
            {
                selected.push(archive_members[member_idx]);
                for sym in &parsed_members[member_idx].symbols {
                    if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && !sym.name.is_empty() {
                        if sym.shndx != SHN_UNDEF {
                            defined.insert(sym.name.clone());
                        } else {
                            worklist.push_back(sym.name.clone());
                        }
                    }
                }
            }
        }
        Self::load_objects(&selected, custom_symbols)
    }

    pub fn load_objects(objects: &[&[u8]], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
        let mut parsed = Vec::with_capacity(objects.len());
        for obj_bytes in objects {
            parsed.push(parse_elf(obj_bytes)?);
        }
        let units: Vec<LoadUnit<'_>> = objects
            .iter()
            .zip(&parsed)
            .map(|(bytes, parsed)| LoadUnit { bytes, parsed, keep: None })
            .collect();
        Self::load_units(&units, custom_symbols)
    }

    pub(crate) fn load_units(units: &[LoadUnit<'_>], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
        if units.is_empty() {
            return Err(elf_err("no ELF objects provided"));
        }
        let parsed: Vec<&ParsedObject> = units.iter().map(|unit| unit.parsed).collect();
        let objects: Vec<&[u8]> = units.iter().map(|unit| unit.bytes).collect();
        let live: Vec<Vec<bool>> = units.iter().map(LoadUnit::live_sections).collect();
        let mut arena = Arena::reserve(ARENA_BYTES_DEFAULT)?;
        let invoke_code = build_invoke_trampoline();
        let mut rx_size = align_up(invoke_code.len(), 16);
        let mut ro_size = 0usize;
        let mut rw_size = 0usize;
        let mut total_relas = 0usize;
        let mut has_tls = false;
        let mut section_offsets: Vec<Vec<usize>> = Vec::with_capacity(parsed.len());
        let mut sections_loaded = 0usize;
        for obj in &parsed {
            total_relas += obj.relas.len();
            let obj_idx = section_offsets.len();
            let mut offsets = vec![usize::MAX; obj.sections.len()];
            for (sec_idx, sec) in obj.sections.iter().enumerate() {
                let Some(group) = sec.group else { continue };
                if !live[obj_idx][sec_idx] {
                    continue;
                }
                sections_loaded += 1;
                match group {
                    PermGroup::Rx => {
                        rx_size = align_up(rx_size, sec.align);
                        offsets[sec_idx] = rx_size;
                        rx_size += sec.size.max(1);
                    }
                    PermGroup::Ro => {
                        ro_size = align_up(ro_size, sec.align);
                        offsets[sec_idx] = ro_size;
                        let extra = if sec.is_eh_frame { 4 } else { 0 };
                        ro_size += sec.size.max(1) + extra;
                    }
                    PermGroup::Rw => {
                        rw_size = align_up(rw_size, sec.align);
                        offsets[sec_idx] = rw_size;
                        rw_size += sec.size.max(1);
                    }
                    PermGroup::Tls => {
                        has_tls = true;
                        rw_size = align_up(rw_size, sec.align);
                        offsets[sec_idx] = rw_size;
                        rw_size += sec.size.max(1);
                    }
                }
            }
            section_offsets.push(offsets);
        }
        let mut strong_defined: BTreeSet<String> = BTreeSet::new();
        for (obj_idx, obj) in parsed.iter().enumerate() {
            for sym in &obj.symbols {
                if !symbol_live(sym, &live[obj_idx]) {
                    continue;
                }
                if sym.bind == STB_GLOBAL && sym.shndx != SHN_UNDEF && sym.shndx != SHN_COMMON && !sym.name.is_empty() {
                    strong_defined.insert(sym.name.clone());
                }
            }
        }
        let mut common_specs: BTreeMap<String, (usize, u64)> = BTreeMap::new();
        for obj in &parsed {
            for sym in &obj.symbols {
                if sym.shndx == SHN_COMMON && !sym.name.is_empty() && !strong_defined.contains(&sym.name) {
                    let align = (sym.value as usize).max(1);
                    common_specs
                        .entry(sym.name.clone())
                        .and_modify(|(a, s)| {
                            *a = (*a).max(align);
                            *s = (*s).max(sym.size);
                        })
                        .or_insert((align, sym.size));
                }
            }
        }
        let mut common_offsets: BTreeMap<String, (usize, u64)> = BTreeMap::new();
        for (name, (align, size)) in common_specs {
            rw_size = align_up(rw_size, align);
            let off = rw_size;
            rw_size += (size as usize).max(1);
            common_offsets.insert(name, (off, size));
        }
        let tls_desc_cap = if has_tls { total_relas.max(1) } else { 0 };
        let tls_desc_off = align_up(rw_size, std::mem::align_of::<TlsDesc>());
        rw_size = tls_desc_off + tls_desc_cap * std::mem::size_of::<TlsDesc>();
        let (rx_ptr, rx_aligned) = arena.alloc_rw(rx_size.max(1))?;
        let ro_region = if ro_size > 0 { Some(arena.alloc_rw(ro_size)?) } else { None };
        let rw_region = if rw_size > 0 { Some(arena.alloc_rw(rw_size)?) } else { None };
        let got_cap = total_relas.max(1);
        let (got_ptr, _) = arena.alloc_rw(got_cap * 8)?;
        let (plt_ptr, plt_aligned) = arena.alloc_rw(got_cap * PLT_STUB_BYTES)?;
        unsafe {
            std::ptr::copy_nonoverlapping(invoke_code.as_ptr(), rx_ptr, invoke_code.len());
        }
        let invoke_fn: extern "C" fn(*mut CallFrame) = unsafe { std::mem::transmute(rx_ptr as usize) };
        let mut section_addrs: Vec<Vec<usize>> = Vec::with_capacity(parsed.len());
        let mut eh_sections: Vec<(usize, usize)> = Vec::new();
        let mut code_bytes = 0usize;
        let mut data_bytes = 0usize;
        for (obj_idx, (obj, raw)) in parsed.iter().zip(objects.iter()).enumerate() {
            let mut addrs = vec![0usize; obj.sections.len()];
            for (sec_idx, sec) in obj.sections.iter().enumerate() {
                let Some(group) = sec.group else { continue };
                if !live[obj_idx][sec_idx] {
                    continue;
                }
                let off = section_offsets[obj_idx][sec_idx];
                let dst = match group {
                    PermGroup::Rx => {
                        code_bytes += sec.size;
                        unsafe { rx_ptr.add(off) }
                    }
                    PermGroup::Ro => {
                        data_bytes += sec.size;
                        let ptr = unsafe { ro_region.expect("ro region").0.add(off) };
                        if sec.is_eh_frame && sec.size >= 4 {
                            eh_sections.push((ptr as usize, sec.size + 4));
                        }
                        ptr
                    }
                    PermGroup::Rw | PermGroup::Tls => {
                        data_bytes += sec.size;
                        unsafe { rw_region.expect("rw region").0.add(off) }
                    }
                };
                if sec.kind != SHT_NOBITS && sec.size > 0 {
                    unsafe {
                        std::ptr::copy_nonoverlapping(raw.as_ptr().add(sec.offset), dst, sec.size);
                    }
                }
                if sec.is_eh_frame && sec.size >= 4 {
                    unsafe {
                        std::ptr::write_bytes(dst.add(sec.size), 0, 4);
                    }
                }
                addrs[sec_idx] = dst as usize;
            }
            section_addrs.push(addrs);
        }
        let rw_base = rw_region.map_or(0, |(ptr, _)| ptr as usize);
        let mut global_symbols: BTreeMap<String, ElfSymbolInfo> = BTreeMap::new();
        for (name, &(off, size)) in &common_offsets {
            global_symbols.insert(
                name.clone(),
                ElfSymbolInfo {
                    addr: rw_base + off,
                    size,
                    is_func: false,
                    is_global: true,
                },
            );
        }
        for bind_pass in [STB_GLOBAL, STB_WEAK] {
            for (obj_idx, obj) in parsed.iter().enumerate() {
                for sym in &obj.symbols {
                    if sym.bind != bind_pass || sym.shndx == SHN_UNDEF || sym.shndx == SHN_COMMON || sym.name.is_empty() {
                        continue;
                    }
                    if !symbol_live(sym, &live[obj_idx]) {
                        continue;
                    }
                    if bind_pass == STB_WEAK && global_symbols.contains_key(&sym.name) {
                        continue;
                    }
                    let addr = if sym.shndx == SHN_ABS {
                        sym.value as usize
                    } else {
                        let base = *section_addrs[obj_idx]
                            .get(sym.shndx as usize)
                            .ok_or_else(|| elf_err("symbol section index out of bounds"))?;
                        base.wrapping_add(sym.value as usize)
                    };
                    global_symbols.insert(
                        sym.name.clone(),
                        ElfSymbolInfo {
                            addr,
                            size: sym.size,
                            is_func: sym.kind == STT_FUNC,
                            is_global: true,
                        },
                    );
                }
            }
        }
        let mut all_symbols = global_symbols.clone();
        for (obj_idx, obj) in parsed.iter().enumerate() {
            for sym in &obj.symbols {
                if sym.bind != STB_LOCAL || sym.shndx == SHN_UNDEF || sym.name.is_empty() {
                    continue;
                }
                if sym.kind == STT_SECTION || sym.kind == STT_FILE || all_symbols.contains_key(&sym.name) {
                    continue;
                }
                let addr = if sym.shndx == SHN_ABS {
                    sym.value as usize
                } else {
                    let base = section_addrs[obj_idx].get(sym.shndx as usize).copied().unwrap_or(0);
                    if base == 0 {
                        continue;
                    }
                    base.wrapping_add(sym.value as usize)
                };
                all_symbols.insert(
                    sym.name.clone(),
                    ElfSymbolInfo {
                        addr,
                        size: sym.size,
                        is_func: sym.kind == STT_FUNC,
                        is_global: false,
                    },
                );
            }
        }
        let tls_engine_id = has_tls.then(|| NEXT_ELF_TLS_ID.fetch_add(1, Ordering::Relaxed));
        let mut got_map: BTreeMap<usize, usize> = BTreeMap::new();
        let mut plt_map: BTreeMap<usize, usize> = BTreeMap::new();
        let mut tls_map: BTreeMap<(usize, usize), usize> = BTreeMap::new();
        let mut got_used = 0usize;
        let mut plt_used = 0usize;
        let mut tls_used = 0usize;
        let mut relocs_applied = 0usize;

        let mut get_got = |target_addr: usize| -> usize {
            if let Some(&slot) = got_map.get(&target_addr) {
                return slot;
            }
            let slot_ptr = unsafe { (got_ptr as *mut usize).add(got_used) };
            unsafe { slot_ptr.write(target_addr) };
            got_used += 1;
            let slot_addr = slot_ptr as usize;
            got_map.insert(target_addr, slot_addr);
            slot_addr
        };
        let mut get_plt = |target_addr: usize, get_got_fn: &mut dyn FnMut(usize) -> usize| -> usize {
            if let Some(&stub) = plt_map.get(&target_addr) {
                return stub;
            }
            let got_slot = get_got_fn(target_addr);
            let stub_ptr = unsafe { plt_ptr.add(plt_used * PLT_STUB_BYTES) };
            let stub_addr = stub_ptr as usize;
            let buf = unsafe { std::slice::from_raw_parts_mut(stub_ptr, PLT_STUB_BYTES) };
            write_plt_stub(buf, stub_addr, got_slot);
            plt_used += 1;
            plt_map.insert(target_addr, stub_addr);
            stub_addr
        };

        for (obj_idx, obj) in parsed.iter().enumerate() {
            for rela in &obj.relas {
                if rela.r_type == R_X86_64_NONE || !live[obj_idx][rela.target_section] {
                    continue;
                }
                let target_base = section_addrs[obj_idx][rela.target_section];
                let target_sec = &obj.sections[rela.target_section];
                if rela.offset >= target_sec.size {
                    return Err(elf_err("relocation offset out of section bounds"));
                }
                let place = target_base + rela.offset;
                let sym = obj
                    .symbols
                    .get(rela.sym_idx)
                    .ok_or_else(|| elf_err("relocation symbol index out of bounds"))?;
                if target_sec.is_eh_frame && !symbol_live(sym, &live[obj_idx]) {
                    write_dead_frame_pointer(rela.r_type, place);
                    relocs_applied += 1;
                    continue;
                }
                let (sym_addr, is_external, tls_len) =
                    resolve_elf_symbol(sym, &section_addrs[obj_idx], &obj.sections, &global_symbols, custom_symbols)?;
                match rela.r_type {
                    R_X86_64_64 => {
                        let val = (sym_addr as i64).wrapping_add(rela.addend) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 8);
                        }
                    }
                    R_X86_64_PC64 => {
                        let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 8);
                        }
                    }
                    R_X86_64_32 => {
                        let full = (sym_addr as i64).wrapping_add(rela.addend);
                        let val = u32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta: full,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4);
                        }
                    }
                    R_X86_64_32S => {
                        let full = (sym_addr as i64).wrapping_add(rela.addend);
                        let val = i32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta: full,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4);
                        }
                    }
                    R_X86_64_PC32 => {
                        let raw_delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        let val = if let Ok(v) = i32::try_from(raw_delta) {
                            v
                        } else if is_external && target_sec.flags & SHF_EXECINSTR != 0 {
                            let stub = get_plt(sym_addr, &mut get_got);
                            let d = (stub as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                            i32::try_from(d).map_err(|_| JitError::RelocOutOfRange {
                                offset: rela.offset as u32,
                                delta: d,
                            })?
                        } else {
                            return Err(JitError::RelocOutOfRange {
                                offset: rela.offset as u32,
                                delta: raw_delta,
                            });
                        };
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4);
                        }
                    }
                    R_X86_64_PLT32 => {
                        let target = if !is_external {
                            let d = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                            if i32::try_from(d).is_ok() {
                                sym_addr
                            } else {
                                get_plt(sym_addr, &mut get_got)
                            }
                        } else {
                            get_plt(sym_addr, &mut get_got)
                        };
                        let delta = (target as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4);
                        }
                    }
                    R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                        let slot_addr = get_got(sym_addr);
                        let delta = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4);
                        }
                    }
                    R_X86_64_TLSGD => {
                        let eng_id = tls_engine_id.ok_or_else(|| elf_err("TLSGD without TLS section"))?;
                        let desc_addr = if let Some(&existing) = tls_map.get(&(sym_addr, tls_len)) {
                            existing
                        } else {
                            let desc_ptr = unsafe { ((rw_base + tls_desc_off) as *mut TlsDesc).add(tls_used) };
                            let data_id = tls_used as u32;
                            tls_used += 1;
                            unsafe {
                                desc_ptr.write(TlsDesc {
                                    engine_id: eng_id,
                                    data_id,
                                    init_len: tls_len as u32,
                                    init_ptr: sym_addr as *const u8,
                                });
                            }
                            let addr = desc_ptr as usize;
                            tls_map.insert((sym_addr, tls_len), addr);
                            addr
                        };
                        let delta = (desc_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4);
                        }
                    }
                    other => {
                        return Err(elf_err(format!("unsupported x86_64 ELF relocation type {other}")));
                    }
                }
                relocs_applied += 1;
            }
        }
        if let Some((ro_ptr, ro_aligned)) = ro_region {
            arena.seal_ro(ro_ptr, ro_aligned)?;
        }
        arena.seal_rx(rx_ptr, rx_aligned)?;
        arena.seal_rx(plt_ptr, plt_aligned)?;
        let eh_frames = RegisteredEhFrames::register_sections(&eh_sections);
        let stats = ElfStats {
            objects_loaded: units.len(),
            sections_loaded,
            symbols_defined: all_symbols.len(),
            relocs_applied,
            got_entries: got_used,
            plt_entries: plt_used,
            code_bytes,
            data_bytes,
        };
        Ok(ElfModule {
            _eh_frames: eh_frames,
            _arena: arena,
            invoke_fn,
            symbols: all_symbols,
            stats,
            tls_engine_id,
        })
    }

    pub fn symbol_addr(&self, name: &str) -> Option<usize> {
        self.symbols.get(name).map(|info| info.addr)
    }

    pub fn symbols(&self) -> &BTreeMap<String, ElfSymbolInfo> {
        &self.symbols
    }

    pub fn symbol_map(&self) -> BTreeMap<String, usize> {
        self.symbols.iter().map(|(k, v)| (k.clone(), v.addr)).collect()
    }

    pub fn eh_frame_count(&self) -> usize {
        self._eh_frames.count()
    }

    pub fn stats(&self) -> ElfStats {
        self.stats
    }

    pub fn call_void(&self, name: &str) -> Result<(), JitError> {
        let sig = Signature::new(&[], &[]);
        self.call_with_sig(name, &sig, &[])?;
        Ok(())
    }

    pub fn call_i64(&self, name: &str, args: &[i64]) -> Result<i64, JitError> {
        let params: Vec<Type> = vec![Type::I64; args.len()];
        let sig = Signature::new(&params, &[Type::I64]);
        let raw_args: Vec<u128> = args.iter().map(|&v| u128::from(v as u64)).collect();
        let out = self.call_with_sig(name, &sig, &raw_args)?;
        Ok(out[0] as u64 as i64)
    }

    pub fn call_with_sig(&self, name: &str, sig: &Signature, args: &[u128]) -> Result<Vec<u128>, JitError> {
        let addr = self
            .symbol_addr(name)
            .ok_or_else(|| JitError::UnresolvedSymbol { name: name.to_string() })?;
        check_call_signature(sig)?;
        if args.len() != sig.params.len() {
            return Err(JitError::ArgCountMismatch {
                expected: sig.params.len(),
                got: args.len(),
            });
        }
        let mut frame = CallFrame {
            target: addr,
            gprs: [0; 6],
            xmms: [0; 8],
            stack_ptr: std::ptr::null(),
            stack_words: 0,
            ret_gprs: [0; 2],
            ret_xmms: [0; 2],
        };
        let stack = pack_call_frame(sig, args, &mut frame);
        if !stack.is_empty() {
            frame.stack_ptr = stack.as_ptr();
            frame.stack_words = stack.len();
        }
        (self.invoke_fn)(&mut frame);
        Ok(unpack_call_frame(sig, &frame))
    }
}

impl Drop for ElfModule {
    fn drop(&mut self) {
        if let Some(id) = self.tls_engine_id {
            cleanup_tls_for_engine(id);
        }
    }
}

fn resolve_elf_symbol(
    sym: &ParsedSymbol,
    section_addrs: &[usize],
    sections: &[ParsedSection],
    global_symbols: &BTreeMap<String, ElfSymbolInfo>,
    custom_symbols: &BTreeMap<String, usize>,
) -> Result<(usize, bool, usize), JitError> {
    if sym.shndx == SHN_UNDEF {
        if let Some(info) = global_symbols.get(&sym.name) {
            return Ok((info.addr, false, info.size as usize));
        }
        if let Some(&addr) = custom_symbols.get(&sym.name) {
            return Ok((addr, true, 0));
        }
        if let Some(addr) = builtin_symbol(&sym.name) {
            return Ok((addr, true, 0));
        }
        if let Some(addr) = dlsym_default(&sym.name) {
            return Ok((addr, true, 0));
        }
        if sym.bind == STB_WEAK {
            return Ok((0, true, 0));
        }
        return Err(JitError::UnresolvedSymbol { name: sym.name.clone() });
    }
    if sym.shndx == SHN_ABS {
        return Ok((sym.value as usize, true, sym.size as usize));
    }
    if sym.shndx == SHN_COMMON {
        let info = global_symbols
            .get(&sym.name)
            .ok_or_else(|| JitError::UnresolvedSymbol { name: sym.name.clone() })?;
        return Ok((info.addr, false, info.size as usize));
    }
    let idx = sym.shndx as usize;
    let base = *section_addrs
        .get(idx)
        .ok_or_else(|| elf_err("symbol section index out of bounds"))?;
    let tls_len = if sym.size > 0 {
        sym.size as usize
    } else {
        sections.get(idx).map_or(0, |s| s.size)
    };
    Ok((base.wrapping_add(sym.value as usize), false, tls_len))
}
