use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::CString;
use std::path::Path;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use nanorust_ir::{Signature, Type};

use crate::archive;
use crate::eh::RegisteredEhFrames;
use crate::mem::{ARENA_BYTES_DEFAULT, Arena, NearAllocation};
use crate::runtime::{SharedLib, TlsDesc, builtin_symbol, cleanup_tls_for_engine, current_thread_pointer, dlsym_default};
use crate::trampoline::{CallFrame, PLT_STUB_BYTES, build_invoke_trampoline, write_plt_stub};
use crate::{JitError, check_call_signature, pack_call_frame, unpack_call_frame};

pub(crate) const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ET_REL: u16 = 1;
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;

const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
pub(crate) const SHT_NOBITS: u32 = 8;
const SHT_INIT_ARRAY: u32 = 14;
const SHT_FINI_ARRAY: u32 = 15;
const SHT_PREINIT_ARRAY: u32 = 16;
const SHT_GROUP: u32 = 17;
const SHT_SYMTAB_SHNDX: u32 = 18;
const GRP_COMDAT: u32 = 1;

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
pub(crate) const STT_TLS: u8 = 6;

const R_X86_64_NONE: u32 = 0;
const R_X86_64_64: u32 = 1;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_PLT32: u32 = 4;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11;
const R_X86_64_DTPOFF64: u32 = 17;
const R_X86_64_TPOFF64: u32 = 18;
const R_X86_64_TLSGD: u32 = 19;
const R_X86_64_TLSLD: u32 = 20;
const R_X86_64_DTPOFF32: u32 = 21;
const R_X86_64_GOTTPOFF: u32 = 22;
const R_X86_64_TPOFF32: u32 = 23;
const R_X86_64_PC64: u32 = 24;
const R_X86_64_SIZE32: u32 = 32;
const R_X86_64_SIZE64: u32 = 33;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;

static NEXT_ELF_TLS_ID: AtomicU64 = AtomicU64::new(1 << 48);

pub fn is_relocatable_object(data: &[u8]) -> bool {
    data.len() >= 20 && data[0..4] == ELF_MAGIC && data[4] == ELFCLASS64 && data[5] == ELFDATA2LSB && read_u16(data, 16) == Ok(ET_REL)
}

pub fn is_shared_object(data: &[u8]) -> bool {
    data.len() >= 20 && data[0..4] == ELF_MAGIC && data[4] == ELFCLASS64 && data[5] == ELFDATA2LSB && read_u16(data, 16) == Ok(ET_DYN)
}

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
    pub comdat_discarded: usize,
    pub init_fns_run: usize,
    pub fini_fns_registered: usize,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct PatchReport {
    pub patched_symbols: Vec<String>,
    pub sections_loaded: usize,
    pub code_bytes: usize,
    pub relocs_applied: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PermGroup {
    Rx,
    Ro,
    Rw,
    Tls,
}

pub(crate) struct ParsedGroup<'a> {
    pub signature: &'a str,
    pub is_comdat: bool,
    pub members: Vec<usize>,
}

pub(crate) struct ParsedSection<'a> {
    pub name: &'a str,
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
    pub is_init_array: bool,
    pub is_fini_array: bool,
    pub priority: u32,
}

pub(crate) struct ParsedSymbol<'a> {
    pub name: &'a str,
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

pub(crate) struct ParsedObject<'a> {
    pub sections: Vec<ParsedSection<'a>>,
    pub symbols: Vec<ParsedSymbol<'a>>,
    pub relas: Vec<ParsedRela>,
    pub groups: Vec<ParsedGroup<'a>>,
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

fn read_cstr(table: &[u8], off: usize) -> Result<&str, JitError> {
    if off >= table.len() {
        return Err(elf_err("string table offset out of bounds"));
    }
    let tail = &table[off..];
    let end = tail.iter().position(|&b| b == 0).ok_or_else(|| elf_err("unterminated string"))?;
    std::str::from_utf8(&tail[..end]).map_err(|_| elf_err("non-utf8 symbol name"))
}

fn parse_array_priority(name: &str, prefix: &str) -> u32 {
    if let Some(rest) = name.strip_prefix(prefix)
        && let Some(digits) = rest.strip_prefix('.')
        && let Ok(prio) = digits.parse::<u32>()
    {
        return prio;
    }
    u32::MAX
}

pub(crate) fn parse_elf(data: &[u8]) -> Result<ParsedObject<'_>, JitError> {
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
            name: "",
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
            is_init_array: kind == SHT_INIT_ARRAY || kind == SHT_PREINIT_ARRAY,
            is_fini_array: kind == SHT_FINI_ARRAY,
            priority: u32::MAX,
        });
    }
    if let Some(shstr) = sections.get(shstrndx as usize)
        && let Some(end) = shstr.offset.checked_add(shstr.size)
        && let Some(table) = data.get(shstr.offset..end)
    {
        for (sec, &name_off) in sections.iter_mut().zip(&raw_name_offs) {
            if let Ok(name) = read_cstr(table, name_off) {
                sec.is_eh_frame = name == ".eh_frame";
                if name == ".init_array" || name.starts_with(".init_array.") || name == ".preinit_array" {
                    sec.is_init_array = true;
                    sec.priority = parse_array_priority(name, ".init_array");
                } else if name == ".fini_array" || name.starts_with(".fini_array.") {
                    sec.is_fini_array = true;
                    sec.priority = parse_array_priority(name, ".fini_array");
                }
                sec.name = name;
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
            let name = if name_off == 0 { "" } else { read_cstr(strings, name_off)? };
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
    let mut groups = Vec::new();
    for sec in &sections {
        if sec.kind != SHT_GROUP || sec.size < 4 {
            continue;
        }
        if sec.offset.checked_add(sec.size).is_none_or(|end| end > data.len()) {
            return Err(elf_err("group section out of bounds"));
        }
        let flags = read_u32(data, sec.offset)?;
        let signature = symbols.get(sec.info as usize).map_or("", |s| s.name);
        let word_count = sec.size / 4;
        let mut members = Vec::with_capacity(word_count.saturating_sub(1));
        for w in 1..word_count {
            members.push(read_u32(data, sec.offset + w * 4)? as usize);
        }
        groups.push(ParsedGroup {
            signature,
            is_comdat: (flags & GRP_COMDAT) != 0,
            members,
        });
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
    Ok(ParsedObject {
        sections,
        symbols,
        relas,
        groups,
    })
}

pub(crate) fn comdat_discarded<'a>(parsed: &[&ParsedObject<'a>]) -> (Vec<Vec<bool>>, usize) {
    let mut seen: BTreeSet<&'a str> = BTreeSet::new();
    let mut discarded: Vec<Vec<bool>> = parsed.iter().map(|obj| vec![false; obj.sections.len()]).collect();
    let mut discarded_count = 0usize;
    for (obj_idx, obj) in parsed.iter().enumerate() {
        for group in &obj.groups {
            if !group.is_comdat || group.signature.is_empty() {
                continue;
            }
            if !seen.insert(group.signature) {
                for &member in &group.members {
                    if let Some(slot) = discarded[obj_idx].get_mut(member)
                        && !*slot
                    {
                        *slot = true;
                        discarded_count += 1;
                    }
                }
            }
        }
    }
    (discarded, discarded_count)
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
    pub parsed: &'a ParsedObject<'a>,
    pub keep: Option<&'a [bool]>,
}

impl LoadUnit<'_> {
    fn live_sections(&self, discarded: &[bool]) -> Vec<bool> {
        self.parsed
            .sections
            .iter()
            .enumerate()
            .map(|(idx, sec)| {
                !discarded.get(idx).copied().unwrap_or(false)
                    && sec.group.is_some()
                    && (sec.is_eh_frame || self.keep.is_none_or(|keep| keep.get(idx).copied().unwrap_or(false)))
            })
            .collect()
    }
}

fn symbol_live(sym: &ParsedSymbol<'_>, live: &[bool]) -> bool {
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

struct PatchTable {
    slot_base: *mut usize,
    stub_base: usize,
    slots: BTreeMap<String, usize>,
    used: usize,
    cap: usize,
}

unsafe impl Send for PatchTable {}
unsafe impl Sync for PatchTable {}

impl PatchTable {
    fn new(arena: &mut Arena, cap: usize) -> Result<PatchTable, JitError> {
        let cap = cap.max(64);
        let (slot_ptr, _) = arena.alloc_rw(cap * std::mem::size_of::<usize>())?;
        let (stub_ptr, stub_aligned) = arena.alloc_rw(cap * PLT_STUB_BYTES)?;
        let slot_base = slot_ptr as *mut usize;
        let stub_base = stub_ptr as usize;
        let stub_slice = unsafe { std::slice::from_raw_parts_mut(stub_ptr, cap * PLT_STUB_BYTES) };
        for idx in 0..cap {
            let slot_addr = unsafe { slot_base.add(idx) } as usize;
            let stub_addr = stub_base + idx * PLT_STUB_BYTES;
            write_plt_stub(
                &mut stub_slice[idx * PLT_STUB_BYTES..(idx + 1) * PLT_STUB_BYTES],
                stub_addr,
                slot_addr,
            );
        }
        arena.seal_rx(stub_ptr, stub_aligned)?;
        Ok(PatchTable {
            slot_base,
            stub_base,
            slots: BTreeMap::new(),
            used: 0,
            cap,
        })
    }

    fn alloc_or_update(&mut self, name: &str, target_addr: usize) -> Result<usize, JitError> {
        if let Some(&idx) = self.slots.get(name) {
            let slot_ptr = unsafe { self.slot_base.add(idx) };
            let atomic = unsafe { AtomicUsize::from_ptr(slot_ptr) };
            atomic.store(target_addr, Ordering::Release);
            return Ok(self.stub_base + idx * PLT_STUB_BYTES);
        }
        if self.used >= self.cap {
            return Err(elf_err("patch table capacity exhausted"));
        }
        let idx = self.used;
        self.used += 1;
        let slot_ptr = unsafe { self.slot_base.add(idx) };
        let atomic = unsafe { AtomicUsize::from_ptr(slot_ptr) };
        atomic.store(target_addr, Ordering::Release);
        self.slots.insert(name.to_string(), idx);
        Ok(self.stub_base + idx * PLT_STUB_BYTES)
    }
}

fn read_array_ptrs(addr: usize, size: usize) -> Vec<usize> {
    let count = size / std::mem::size_of::<usize>();
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let ptr = unsafe { (addr as *const usize).add(idx).read_unaligned() };
        if ptr != 0 && ptr != usize::MAX {
            out.push(ptr);
        }
    }
    out
}

pub struct ElfModule {
    fini_fns: Vec<usize>,
    eh_frames: Vec<RegisteredEhFrames>,
    _near_tls: Vec<NearAllocation>,
    arena: Arena,
    shared_libs: Vec<SharedLib>,
    custom_symbols: BTreeMap<String, usize>,
    patch_table: Option<PatchTable>,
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
        Self::load_with_libs(objects, archives, &[], entry_roots, custom_symbols)
    }

    pub fn load_with_libs<'a>(
        objects: &[&'a [u8]],
        archives: &[&'a [u8]],
        shared_lib_paths: &[&Path],
        entry_roots: &[&'a str],
        custom_symbols: &BTreeMap<String, usize>,
    ) -> Result<ElfModule, JitError> {
        let mut parsed_archives = Vec::with_capacity(archives.len());
        for &archive_bytes in archives {
            let mut ar = archive::parse_archive_indexed(archive_bytes)?;
            if !ar.indexed {
                let mut syms: Vec<(&'a [u8], usize)> = Vec::new();
                for (idx, member) in ar.members.iter().enumerate() {
                    if !is_relocatable_object(member.bytes) {
                        continue;
                    }
                    let obj = parse_elf(member.bytes)?;
                    for sym in &obj.symbols {
                        if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && sym.shndx != SHN_UNDEF && !sym.name.is_empty() {
                            syms.push((sym.name.as_bytes(), idx));
                        }
                    }
                }
                for (key, idx) in syms {
                    ar.insert_symbol(key, idx);
                }
            }
            parsed_archives.push(ar);
        }
        let mut selected_bytes: Vec<&'a [u8]> = Vec::with_capacity(objects.len());
        let mut selected_parsed: Vec<ParsedObject<'a>> = Vec::with_capacity(objects.len());
        let mut defined: BTreeSet<&'a str> = BTreeSet::new();
        let mut worklist: VecDeque<&'a str> = VecDeque::new();
        for &root in entry_roots {
            worklist.push_back(root);
        }
        for &obj_bytes in objects {
            let obj = parse_elf(obj_bytes)?;
            for sym in &obj.symbols {
                if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && !sym.name.is_empty() {
                    if sym.shndx != SHN_UNDEF {
                        defined.insert(sym.name);
                    } else {
                        worklist.push_back(sym.name);
                    }
                }
            }
            selected_bytes.push(obj_bytes);
            selected_parsed.push(obj);
        }
        let mut pulled: Vec<Vec<bool>> = parsed_archives.iter().map(|ar| vec![false; ar.members.len()]).collect();
        while let Some(sym_name) = worklist.pop_front() {
            if defined.contains(sym_name) || custom_symbols.contains_key(sym_name) {
                continue;
            }
            for (ar_idx, ar) in parsed_archives.iter_mut().enumerate() {
                if let Some(member_idx) = ar.lookup(sym_name) {
                    if !pulled[ar_idx][member_idx] {
                        pulled[ar_idx][member_idx] = true;
                        let member_bytes = ar.members[member_idx].bytes;
                        if !is_relocatable_object(member_bytes) {
                            break;
                        }
                        let obj = parse_elf(member_bytes)?;
                        for sym in &obj.symbols {
                            if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && !sym.name.is_empty() {
                                if sym.shndx != SHN_UNDEF {
                                    defined.insert(sym.name);
                                } else {
                                    worklist.push_back(sym.name);
                                }
                            }
                        }
                        selected_bytes.push(member_bytes);
                        selected_parsed.push(obj);
                    }
                    break;
                }
            }
        }
        let units: Vec<LoadUnit<'_>> = selected_bytes
            .iter()
            .zip(&selected_parsed)
            .map(|(bytes, parsed)| LoadUnit { bytes, parsed, keep: None })
            .collect();
        Self::load_units_ext(&units, shared_lib_paths, custom_symbols, false)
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
        Self::load_units_ext(&units, &[], custom_symbols, false)
    }

    pub fn load_patchable(objects: &[&[u8]], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
        let mut parsed = Vec::with_capacity(objects.len());
        for obj_bytes in objects {
            parsed.push(parse_elf(obj_bytes)?);
        }
        let units: Vec<LoadUnit<'_>> = objects
            .iter()
            .zip(&parsed)
            .map(|(bytes, parsed)| LoadUnit { bytes, parsed, keep: None })
            .collect();
        Self::load_units_ext(&units, &[], custom_symbols, true)
    }

    pub(crate) fn load_units_ext<'a>(
        units: &[LoadUnit<'a>],
        shared_lib_paths: &[&Path],
        custom_symbols: &BTreeMap<String, usize>,
        patchable: bool,
    ) -> Result<ElfModule, JitError> {
        if units.is_empty() {
            return Err(elf_err("no ELF objects provided"));
        }
        let mut shared_libs = Vec::with_capacity(shared_lib_paths.len());
        for path in shared_lib_paths {
            let s = path.to_str().ok_or_else(|| elf_err("non-utf8 shared library path"))?;
            shared_libs.push(SharedLib::open(s).map_err(elf_err)?);
        }
        let parsed: Vec<&ParsedObject<'a>> = units.iter().map(|unit| unit.parsed).collect();
        let objects: Vec<&[u8]> = units.iter().map(|unit| unit.bytes).collect();
        let (discarded, comdat_discarded_count) = comdat_discarded(&parsed);
        let live: Vec<Vec<bool>> = units.iter().zip(&discarded).map(|(unit, disc)| unit.live_sections(disc)).collect();
        let mut arena = Arena::reserve(ARENA_BYTES_DEFAULT)?;
        let invoke_code = build_invoke_trampoline();
        let mut rx_size = align_up(invoke_code.len(), 16);
        let mut ro_size = 0usize;
        let mut rw_size = 0usize;
        let mut tls_size = 0usize;
        let mut got_need = 0usize;
        let mut plt_need = 0usize;
        let mut tls_desc_need = 0usize;
        let mut has_tls = false;
        let mut has_tpoff32 = false;
        let mut has_common = false;
        let mut section_offsets: Vec<Vec<usize>> = Vec::with_capacity(parsed.len());
        let mut sections_loaded = 0usize;
        for (obj_idx, obj) in parsed.iter().enumerate() {
            if !has_common {
                for sym in &obj.symbols {
                    if sym.shndx == SHN_COMMON && !sym.name.is_empty() {
                        has_common = true;
                        break;
                    }
                }
            }
            for rela in &obj.relas {
                if !live[obj_idx][rela.target_section] {
                    continue;
                }
                match rela.r_type {
                    R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => got_need += 1,
                    R_X86_64_PLT32 | R_X86_64_PC32 => {
                        plt_need += 1;
                        got_need += 1;
                    }
                    R_X86_64_TLSGD | R_X86_64_TLSLD => {
                        has_tls = true;
                        tls_desc_need += 1;
                    }
                    R_X86_64_TPOFF32 => {
                        has_tls = true;
                        has_tpoff32 = true;
                    }
                    R_X86_64_GOTTPOFF => {
                        has_tls = true;
                        got_need += 1;
                    }
                    R_X86_64_TPOFF64 | R_X86_64_DTPOFF32 | R_X86_64_DTPOFF64 => {
                        has_tls = true;
                    }
                    _ => {}
                }
            }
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
                        tls_size = align_up(tls_size, sec.align);
                        offsets[sec_idx] = tls_size;
                        tls_size += sec.size.max(1);
                    }
                }
            }
            section_offsets.push(offsets);
        }
        let mut common_offsets: BTreeMap<&'a str, (usize, u64)> = BTreeMap::new();
        if has_common {
            let mut strong_defined: BTreeSet<&'a str> = BTreeSet::new();
            for (obj_idx, obj) in parsed.iter().enumerate() {
                for sym in &obj.symbols {
                    if !symbol_live(sym, &live[obj_idx]) {
                        continue;
                    }
                    if sym.bind == STB_GLOBAL && sym.shndx != SHN_UNDEF && sym.shndx != SHN_COMMON && !sym.name.is_empty() {
                        strong_defined.insert(sym.name);
                    }
                }
            }
            let mut common_specs: BTreeMap<&'a str, (usize, u64)> = BTreeMap::new();
            for obj in &parsed {
                for sym in &obj.symbols {
                    if sym.shndx == SHN_COMMON && !sym.name.is_empty() && !strong_defined.contains(sym.name) {
                        let align = (sym.value as usize).max(1);
                        common_specs
                            .entry(sym.name)
                            .and_modify(|(a, s)| {
                                *a = (*a).max(align);
                                *s = (*s).max(sym.size);
                            })
                            .or_insert((align, sym.size));
                    }
                }
            }
            for (name, (align, size)) in common_specs {
                rw_size = align_up(rw_size, align);
                let off = rw_size;
                rw_size += (size as usize).max(1);
                common_offsets.insert(name, (off, size));
            }
        }
        let tls_desc_cap = if has_tls { tls_desc_need.max(2) } else { 0 };
        let tls_desc_off = align_up(rw_size, std::mem::align_of::<TlsDesc>());
        rw_size = tls_desc_off + tls_desc_cap * std::mem::size_of::<TlsDesc>();
        let got_cap = got_need.max(2);
        let got_off = align_up(rw_size, 8);
        rw_size = got_off + got_cap * 8;
        let plt_cap = plt_need.max(1);
        let plt_off = align_up(rx_size, 16);
        let rx_total = plt_off + plt_cap * PLT_STUB_BYTES;
        let (rx_ptr, rx_aligned) = arena.alloc_rw(rx_total.max(1))?;
        let plt_ptr = unsafe { rx_ptr.add(plt_off) };
        let ro_region = if ro_size > 0 { Some(arena.alloc_rw(ro_size)?) } else { None };
        let (rw_ptr, _) = arena.alloc_rw(rw_size.max(1))?;
        let got_ptr = unsafe { rw_ptr.add(got_off) };
        let tp = current_thread_pointer();
        let mut near_tls: Vec<NearAllocation> = Vec::new();
        let tls_base: usize = if tls_size > 0 {
            if has_tpoff32 {
                let alloc = NearAllocation::alloc_near(tp, tls_size)?;
                let base = alloc.as_addr();
                near_tls.push(alloc);
                base
            } else {
                let (ptr, _) = arena.alloc_rw(tls_size)?;
                ptr as usize
            }
        } else {
            0
        };
        unsafe {
            std::ptr::copy_nonoverlapping(invoke_code.as_ptr(), rx_ptr, invoke_code.len());
        }
        let invoke_fn: extern "C" fn(*mut CallFrame) = unsafe { std::mem::transmute(rx_ptr as usize) };
        let mut section_addrs: Vec<Vec<usize>> = Vec::with_capacity(parsed.len());
        let mut eh_sections: Vec<(usize, usize)> = Vec::new();
        let mut init_arrays: Vec<(u32, usize, usize, usize, usize)> = Vec::new();
        let mut fini_arrays: Vec<(u32, usize, usize, usize, usize)> = Vec::new();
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
                    PermGroup::Rw => {
                        data_bytes += sec.size;
                        unsafe { rw_ptr.add(off) }
                    }
                    PermGroup::Tls => {
                        data_bytes += sec.size;
                        unsafe { (tls_base as *mut u8).add(off) }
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
                if sec.is_init_array && sec.size > 0 {
                    init_arrays.push((sec.priority, obj_idx, sec_idx, dst as usize, sec.size));
                }
                if sec.is_fini_array && sec.size > 0 {
                    fini_arrays.push((sec.priority, obj_idx, sec_idx, dst as usize, sec.size));
                }
            }
            section_addrs.push(addrs);
        }
        let rw_base = rw_ptr as usize;
        let mut global_symbols: BTreeMap<&'a str, ElfSymbolInfo> = BTreeMap::new();
        for (&name, &(off, size)) in &common_offsets {
            global_symbols.insert(
                name,
                ElfSymbolInfo {
                    addr: rw_base + off,
                    size,
                    is_func: false,
                    is_global: true,
                },
            );
        }
        let mut global_func_count = 0usize;
        for bind_pass in [STB_GLOBAL, STB_WEAK] {
            for (obj_idx, obj) in parsed.iter().enumerate() {
                for sym in &obj.symbols {
                    if sym.bind != bind_pass || sym.shndx == SHN_UNDEF || sym.shndx == SHN_COMMON || sym.name.is_empty() {
                        continue;
                    }
                    if !symbol_live(sym, &live[obj_idx]) {
                        continue;
                    }
                    if bind_pass == STB_WEAK && global_symbols.contains_key(sym.name) {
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
                    if sym.kind == STT_FUNC {
                        global_func_count += 1;
                    }
                    global_symbols.insert(
                        sym.name,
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
        let mut patch_table = if patchable {
            Some(PatchTable::new(&mut arena, (global_func_count * 2 + 128).max(256))?)
        } else {
            None
        };
        let mut sec_to_stub: Vec<Vec<usize>> = if patchable {
            parsed.iter().map(|obj| vec![0usize; obj.sections.len()]).collect()
        } else {
            Vec::new()
        };
        if let Some(pt) = &mut patch_table {
            for (&name, info) in &mut global_symbols {
                if info.is_func {
                    let stub_addr = pt.alloc_or_update(name, info.addr)?;
                    info.addr = stub_addr;
                }
            }
            for (obj_idx, obj) in parsed.iter().enumerate() {
                for sym in &obj.symbols {
                    if matches!(sym.bind, STB_GLOBAL | STB_WEAK)
                        && sym.kind == STT_FUNC
                        && sym.value == 0
                        && sym.shndx != SHN_UNDEF
                        && sym.shndx < SHN_LORESERVE
                        && symbol_live(sym, &live[obj_idx])
                        && let Some(info) = global_symbols.get(sym.name)
                    {
                        sec_to_stub[obj_idx][sym.shndx as usize] = info.addr;
                    }
                }
            }
        }
        let mut ext_cache: BTreeMap<&'a str, usize> = BTreeMap::new();
        let tls_engine_id = has_tls.then(|| NEXT_ELF_TLS_ID.fetch_add(1, Ordering::Relaxed));
        let mut got_map: BTreeMap<usize, usize> = BTreeMap::new();
        let mut tpoff_got_map: BTreeMap<i64, usize> = BTreeMap::new();
        let mut plt_map: BTreeMap<usize, usize> = BTreeMap::new();
        let mut tls_map: BTreeMap<(usize, usize, bool), usize> = BTreeMap::new();
        let mut tls_ld_desc: Option<usize> = None;
        let mut got_used = 0usize;
        let mut plt_used = 0usize;
        let mut tls_used = 0usize;
        let mut relocs_applied = 0usize;
        let got_base_addr = got_ptr as usize;

        let mut alloc_got_word = |word: usize| -> usize {
            let slot_ptr = unsafe { (got_ptr as *mut usize).add(got_used) };
            unsafe { slot_ptr.write(word) };
            got_used += 1;
            slot_ptr as usize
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
                let (mut sym_addr, is_external, tls_len) = if sym.name == "_GLOBAL_OFFSET_TABLE_" {
                    (got_base_addr, false, 0)
                } else {
                    resolve_elf_symbol(
                        sym,
                        &section_addrs[obj_idx],
                        &obj.sections,
                        |name| global_symbols.get(name).copied(),
                        custom_symbols,
                        &shared_libs,
                        &mut ext_cache,
                    )?
                };
                if patchable
                    && !target_sec.is_eh_frame
                    && sym.kind == STT_SECTION
                    && sym.shndx < SHN_LORESERVE
                    && matches!(rela.r_type, R_X86_64_PLT32 | R_X86_64_PC32)
                {
                    let stub = sec_to_stub[obj_idx].get(sym.shndx as usize).copied().unwrap_or(0);
                    if stub != 0 {
                        sym_addr = stub;
                    }
                }
                let mut get_got = |target_addr: usize| -> usize {
                    if let Some(&slot) = got_map.get(&target_addr) {
                        return slot;
                    }
                    let slot = alloc_got_word(target_addr);
                    got_map.insert(target_addr, slot);
                    slot
                };
                let mut get_plt = |target_addr: usize| -> usize {
                    if let Some(&stub) = plt_map.get(&target_addr) {
                        return stub;
                    }
                    let got_slot = get_got(target_addr);
                    let stub_ptr = unsafe { plt_ptr.add(plt_used * PLT_STUB_BYTES) };
                    let stub_addr = stub_ptr as usize;
                    let buf = unsafe { std::slice::from_raw_parts_mut(stub_ptr, PLT_STUB_BYTES) };
                    write_plt_stub(buf, stub_addr, got_slot);
                    plt_used += 1;
                    plt_map.insert(target_addr, stub_addr);
                    stub_addr
                };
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
                    R_X86_64_SIZE32 => {
                        let full = (sym.size as i64).wrapping_add(rela.addend);
                        let val = u32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta: full,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4);
                        }
                    }
                    R_X86_64_SIZE64 => {
                        let val = (sym.size as i64).wrapping_add(rela.addend) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 8);
                        }
                    }
                    R_X86_64_PC32 => {
                        let raw_delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        let val = if let Ok(v) = i32::try_from(raw_delta) {
                            v
                        } else if is_external && target_sec.flags & SHF_EXECINSTR != 0 {
                            let stub = get_plt(sym_addr);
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
                            if i32::try_from(d).is_ok() { sym_addr } else { get_plt(sym_addr) }
                        } else {
                            get_plt(sym_addr)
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
                        let eng_id = tls_engine_id.ok_or_else(|| elf_err("TLSGD without TLS engine"))?;
                        let desc_addr = if let Some(&existing) = tls_map.get(&(sym_addr, tls_len, is_external)) {
                            existing
                        } else {
                            let desc_ptr = unsafe { ((rw_base + tls_desc_off) as *mut TlsDesc).add(tls_used) };
                            let data_id = tls_used as u32;
                            tls_used += 1;
                            let desc = if is_external {
                                let tpoff = (sym_addr as isize).wrapping_sub(tp as isize);
                                TlsDesc {
                                    engine_id: 0,
                                    data_id: 0,
                                    init_len: 0,
                                    init_ptr: tpoff as usize as *const u8,
                                }
                            } else {
                                TlsDesc {
                                    engine_id: eng_id,
                                    data_id,
                                    init_len: tls_len as u32,
                                    init_ptr: sym_addr as *const u8,
                                }
                            };
                            unsafe { desc_ptr.write(desc) };
                            let addr = desc_ptr as usize;
                            tls_map.insert((sym_addr, tls_len, is_external), addr);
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
                    R_X86_64_TLSLD => {
                        let eng_id = tls_engine_id.ok_or_else(|| elf_err("TLSLD without TLS engine"))?;
                        let desc_addr = if let Some(existing) = tls_ld_desc {
                            existing
                        } else {
                            let desc_ptr = unsafe { ((rw_base + tls_desc_off) as *mut TlsDesc).add(tls_used) };
                            tls_used += 1;
                            unsafe {
                                desc_ptr.write(TlsDesc {
                                    engine_id: eng_id,
                                    data_id: u32::MAX,
                                    init_len: tls_size.max(1) as u32,
                                    init_ptr: tls_base as *const u8,
                                });
                            }
                            let addr = desc_ptr as usize;
                            tls_ld_desc = Some(addr);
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
                    R_X86_64_DTPOFF32 => {
                        let sym_off = (sym_addr.wrapping_sub(tls_base) as i64).wrapping_add(rela.addend);
                        let val = i32::try_from(sym_off).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta: sym_off,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4);
                        }
                    }
                    R_X86_64_DTPOFF64 => {
                        let val = (sym_addr.wrapping_sub(tls_base) as i64).wrapping_add(rela.addend) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 8);
                        }
                    }
                    R_X86_64_GOTTPOFF => {
                        let tpoff = (sym_addr as i64).wrapping_sub(tp as i64);
                        let slot_addr = if let Some(&slot) = tpoff_got_map.get(&tpoff) {
                            slot
                        } else {
                            let slot = alloc_got_word(tpoff as usize);
                            tpoff_got_map.insert(tpoff, slot);
                            slot
                        };
                        let delta = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4);
                        }
                    }
                    R_X86_64_TPOFF32 => {
                        let delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(tp as i64);
                        let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4);
                        }
                    }
                    R_X86_64_TPOFF64 => {
                        let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(tp as i64) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 8);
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
        let eh_frames = vec![RegisteredEhFrames::register_sections(&eh_sections)];
        let mut all_symbols: BTreeMap<String, ElfSymbolInfo> = BTreeMap::new();
        for (&name, &info) in &global_symbols {
            all_symbols.insert(name.to_string(), info);
        }
        for (obj_idx, obj) in parsed.iter().enumerate() {
            for sym in &obj.symbols {
                if sym.bind != STB_LOCAL || sym.shndx == SHN_UNDEF || sym.name.is_empty() {
                    continue;
                }
                if sym.kind == STT_SECTION || sym.kind == STT_FILE || global_symbols.contains_key(sym.name) {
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
                all_symbols.entry(sym.name.to_string()).or_insert(ElfSymbolInfo {
                    addr,
                    size: sym.size,
                    is_func: sym.kind == STT_FUNC,
                    is_global: false,
                });
            }
        }

        init_arrays.sort_unstable_by_key(|&(prio, obj_idx, sec_idx, _, _)| (prio, obj_idx, sec_idx));
        let mut init_fns_run = 0usize;
        for &(_, _, _, addr, size) in &init_arrays {
            for ptr in read_array_ptrs(addr, size) {
                let func: extern "C" fn() = unsafe { std::mem::transmute(ptr) };
                func();
                init_fns_run += 1;
            }
        }
        fini_arrays.sort_unstable_by_key(|&(prio, obj_idx, sec_idx, _, _)| (prio, obj_idx, sec_idx));
        let mut fini_fns = Vec::new();
        for &(_, _, _, addr, size) in &fini_arrays {
            fini_fns.extend(read_array_ptrs(addr, size));
        }

        let stats = ElfStats {
            objects_loaded: units.len(),
            sections_loaded,
            symbols_defined: all_symbols.len(),
            relocs_applied,
            got_entries: got_used,
            plt_entries: plt_used,
            code_bytes,
            data_bytes,
            comdat_discarded: comdat_discarded_count,
            init_fns_run,
            fini_fns_registered: fini_fns.len(),
        };
        Ok(ElfModule {
            fini_fns,
            eh_frames,
            _near_tls: near_tls,
            arena,
            shared_libs,
            custom_symbols: custom_symbols.clone(),
            patch_table,
            invoke_fn,
            symbols: all_symbols,
            stats,
            tls_engine_id,
        })
    }

    pub fn patch_object(&mut self, obj_bytes: &[u8], changed_symbols: Option<&BTreeSet<String>>) -> Result<PatchReport, JitError> {
        if self.patch_table.is_none() {
            return Err(elf_err("ElfModule was not loaded in patchable mode"));
        }
        let parsed = parse_elf(obj_bytes)?;
        let mut keep = vec![false; parsed.sections.len()];
        let mut target_global_funcs: Vec<(&str, usize, u64, u64)> = Vec::new();
        if let Some(filter) = changed_symbols {
            let mut worklist: VecDeque<usize> = VecDeque::new();
            let mut global_func_secs: BTreeSet<usize> = BTreeSet::new();
            for sym in &parsed.symbols {
                if matches!(sym.bind, STB_GLOBAL | STB_WEAK)
                    && sym.kind == STT_FUNC
                    && sym.shndx != SHN_UNDEF
                    && sym.shndx < SHN_LORESERVE
                    && !sym.name.is_empty()
                {
                    let sec_idx = sym.shndx as usize;
                    global_func_secs.insert(sec_idx);
                    if filter.contains(sym.name) {
                        if !keep[sec_idx] {
                            keep[sec_idx] = true;
                            worklist.push_back(sec_idx);
                        }
                        target_global_funcs.push((sym.name, sec_idx, sym.value, sym.size));
                    }
                }
            }
            let mut relas_by_sec: Vec<Vec<usize>> = vec![Vec::new(); parsed.sections.len()];
            for (r_idx, rela) in parsed.relas.iter().enumerate() {
                if rela.target_section < relas_by_sec.len() {
                    relas_by_sec[rela.target_section].push(r_idx);
                }
            }
            while let Some(sec_idx) = worklist.pop_front() {
                for &r_idx in &relas_by_sec[sec_idx] {
                    let rela = &parsed.relas[r_idx];
                    let Some(sym) = parsed.symbols.get(rela.sym_idx) else {
                        continue;
                    };
                    if sym.shndx == SHN_UNDEF || sym.shndx >= SHN_LORESERVE {
                        continue;
                    }
                    let dst = sym.shndx as usize;
                    if dst >= parsed.sections.len() || parsed.sections[dst].group.is_none() {
                        continue;
                    }
                    if global_func_secs.contains(&dst) && !keep[dst] {
                        continue;
                    }
                    if !keep[dst] {
                        keep[dst] = true;
                        worklist.push_back(dst);
                    }
                }
            }
            for (idx, sec) in parsed.sections.iter().enumerate() {
                if sec.is_eh_frame && sec.group.is_some() {
                    keep[idx] = true;
                }
            }
        } else {
            for (idx, sec) in parsed.sections.iter().enumerate() {
                if sec.group.is_some() {
                    keep[idx] = true;
                }
            }
            for sym in &parsed.symbols {
                if matches!(sym.bind, STB_GLOBAL | STB_WEAK)
                    && sym.kind == STT_FUNC
                    && sym.shndx != SHN_UNDEF
                    && sym.shndx < SHN_LORESERVE
                    && !sym.name.is_empty()
                {
                    target_global_funcs.push((sym.name, sym.shndx as usize, sym.value, sym.size));
                }
            }
        }
        if target_global_funcs.is_empty() {
            return Ok(PatchReport::default());
        }
        let mut rx_size = 0usize;
        let mut ro_size = 0usize;
        let mut rw_size = 0usize;
        let mut offsets = vec![usize::MAX; parsed.sections.len()];
        let mut sections_loaded = 0usize;
        let mut got_need = 0usize;
        let mut plt_need = 0usize;
        for rela in &parsed.relas {
            if keep.get(rela.target_section).copied().unwrap_or(false) {
                match rela.r_type {
                    R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX | R_X86_64_GOTTPOFF => got_need += 1,
                    R_X86_64_PLT32 | R_X86_64_PC32 => {
                        plt_need += 1;
                        got_need += 1;
                    }
                    _ => {}
                }
            }
        }
        for (sec_idx, sec) in parsed.sections.iter().enumerate() {
            if !keep[sec_idx] {
                continue;
            }
            let Some(group) = sec.group else { continue };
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
                PermGroup::Rw | PermGroup::Tls => {
                    rw_size = align_up(rw_size, sec.align);
                    offsets[sec_idx] = rw_size;
                    rw_size += sec.size.max(1);
                }
            }
        }
        let plt_cap = plt_need.max(1);
        let plt_off = align_up(rx_size, 16);
        let rx_total = plt_off + plt_cap * PLT_STUB_BYTES;
        let (rx_ptr, rx_aligned) = self.arena.alloc_rw(rx_total.max(1))?;
        let plt_ptr = unsafe { rx_ptr.add(plt_off) };
        let ro_region = if ro_size > 0 { Some(self.arena.alloc_rw(ro_size)?) } else { None };
        let got_cap = got_need.max(2);
        let got_off = align_up(rw_size, 8);
        let rw_total = got_off + got_cap * 8;
        let (rw_ptr, _) = self.arena.alloc_rw(rw_total.max(1))?;
        let got_ptr = unsafe { rw_ptr.add(got_off) };
        let mut section_addrs = vec![0usize; parsed.sections.len()];
        let mut eh_sections = Vec::new();
        let mut code_bytes = 0usize;
        for (sec_idx, sec) in parsed.sections.iter().enumerate() {
            if !keep[sec_idx] {
                continue;
            }
            let Some(group) = sec.group else { continue };
            let off = offsets[sec_idx];
            let dst = match group {
                PermGroup::Rx => {
                    code_bytes += sec.size;
                    unsafe { rx_ptr.add(off) }
                }
                PermGroup::Ro => {
                    let ptr = unsafe { ro_region.expect("ro").0.add(off) };
                    if sec.is_eh_frame && sec.size >= 4 {
                        eh_sections.push((ptr as usize, sec.size + 4));
                    }
                    ptr
                }
                PermGroup::Rw | PermGroup::Tls => unsafe { rw_ptr.add(off) },
            };
            if sec.kind != SHT_NOBITS && sec.size > 0 {
                unsafe {
                    std::ptr::copy_nonoverlapping(obj_bytes.as_ptr().add(sec.offset), dst, sec.size);
                }
            }
            if sec.is_eh_frame && sec.size >= 4 {
                unsafe {
                    std::ptr::write_bytes(dst.add(sec.size), 0, 4);
                }
            }
            section_addrs[sec_idx] = dst as usize;
        }
        let mut overlay: BTreeMap<&str, ElfSymbolInfo> = BTreeMap::new();
        let mut patched_names = Vec::with_capacity(target_global_funcs.len());
        let mut new_stubs: Vec<(String, usize, u64)> = Vec::new();
        {
            let pt = self.patch_table.as_mut().expect("patch table");
            for &(name, sec_idx, value, size) in &target_global_funcs {
                let new_addr = section_addrs[sec_idx].wrapping_add(value as usize);
                let stub_addr = pt.alloc_or_update(name, new_addr)?;
                overlay.insert(
                    name,
                    ElfSymbolInfo {
                        addr: stub_addr,
                        size,
                        is_func: true,
                        is_global: true,
                    },
                );
                new_stubs.push((name.to_string(), stub_addr, size));
                patched_names.push(name.to_string());
            }
        }
        let mut ext_cache: BTreeMap<&str, usize> = BTreeMap::new();
        let tp = current_thread_pointer();
        let mut got_map: BTreeMap<usize, usize> = BTreeMap::new();
        let mut tpoff_got_map: BTreeMap<i64, usize> = BTreeMap::new();
        let mut plt_map: BTreeMap<usize, usize> = BTreeMap::new();
        let mut got_used = 0usize;
        let mut plt_used = 0usize;
        let mut relocs_applied = 0usize;
        let got_base_addr = got_ptr as usize;
        let mut alloc_got_word = |word: usize| -> usize {
            let slot_ptr = unsafe { (got_ptr as *mut usize).add(got_used) };
            unsafe { slot_ptr.write(word) };
            got_used += 1;
            slot_ptr as usize
        };
        for rela in &parsed.relas {
            if rela.r_type == R_X86_64_NONE || !keep.get(rela.target_section).copied().unwrap_or(false) {
                continue;
            }
            let target_base = section_addrs[rela.target_section];
            let target_sec = &parsed.sections[rela.target_section];
            let place = target_base + rela.offset;
            let sym = parsed
                .symbols
                .get(rela.sym_idx)
                .ok_or_else(|| elf_err("relocation symbol index out of bounds"))?;
            if target_sec.is_eh_frame && !symbol_live(sym, &keep) {
                write_dead_frame_pointer(rela.r_type, place);
                relocs_applied += 1;
                continue;
            }
            let (sym_addr, is_external, _) = if sym.name == "_GLOBAL_OFFSET_TABLE_" {
                (got_base_addr, false, 0)
            } else {
                resolve_elf_symbol(
                    sym,
                    &section_addrs,
                    &parsed.sections,
                    |name| overlay.get(name).or_else(|| self.symbols.get(name)).copied(),
                    &self.custom_symbols,
                    &self.shared_libs,
                    &mut ext_cache,
                )?
            };
            let mut get_got = |target_addr: usize| -> usize {
                if let Some(&slot) = got_map.get(&target_addr) {
                    return slot;
                }
                let slot = alloc_got_word(target_addr);
                got_map.insert(target_addr, slot);
                slot
            };
            let mut get_plt = |target_addr: usize| -> usize {
                if let Some(&stub) = plt_map.get(&target_addr) {
                    return stub;
                }
                let got_slot = get_got(target_addr);
                let stub_ptr = unsafe { plt_ptr.add(plt_used * PLT_STUB_BYTES) };
                let stub_addr = stub_ptr as usize;
                let buf = unsafe { std::slice::from_raw_parts_mut(stub_ptr, PLT_STUB_BYTES) };
                write_plt_stub(buf, stub_addr, got_slot);
                plt_used += 1;
                plt_map.insert(target_addr, stub_addr);
                stub_addr
            };
            match rela.r_type {
                R_X86_64_64 => {
                    let val = (sym_addr as i64).wrapping_add(rela.addend) as u64;
                    unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 8) };
                }
                R_X86_64_PC64 => {
                    let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                    unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 8) };
                }
                R_X86_64_32 => {
                    let full = (sym_addr as i64).wrapping_add(rela.addend);
                    let val = u32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                        offset: rela.offset as u32,
                        delta: full,
                    })?;
                    unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4) };
                }
                R_X86_64_32S => {
                    let full = (sym_addr as i64).wrapping_add(rela.addend);
                    let val = i32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                        offset: rela.offset as u32,
                        delta: full,
                    })?;
                    unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4) };
                }
                R_X86_64_PC32 => {
                    let raw_delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                    let val = if let Ok(v) = i32::try_from(raw_delta) {
                        v
                    } else if is_external && target_sec.flags & SHF_EXECINSTR != 0 {
                        let stub = get_plt(sym_addr);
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
                    unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4) };
                }
                R_X86_64_PLT32 => {
                    let target = if !is_external {
                        let d = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        if i32::try_from(d).is_ok() { sym_addr } else { get_plt(sym_addr) }
                    } else {
                        get_plt(sym_addr)
                    };
                    let delta = (target as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                    let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                        offset: rela.offset as u32,
                        delta,
                    })?;
                    unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4) };
                }
                R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                    let slot_addr = get_got(sym_addr);
                    let delta = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                    let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                        offset: rela.offset as u32,
                        delta,
                    })?;
                    unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4) };
                }
                R_X86_64_GOTTPOFF => {
                    let tpoff = (sym_addr as i64).wrapping_sub(tp as i64);
                    let slot_addr = if let Some(&slot) = tpoff_got_map.get(&tpoff) {
                        slot
                    } else {
                        let slot = alloc_got_word(tpoff as usize);
                        tpoff_got_map.insert(tpoff, slot);
                        slot
                    };
                    let delta = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                    let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                        offset: rela.offset as u32,
                        delta,
                    })?;
                    unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4) };
                }
                R_X86_64_TPOFF32 => {
                    let delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(tp as i64);
                    let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                        offset: rela.offset as u32,
                        delta,
                    })?;
                    unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 4) };
                }
                R_X86_64_TPOFF64 => {
                    let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(tp as i64) as u64;
                    unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), place as *mut u8, 8) };
                }
                other => {
                    return Err(elf_err(format!("unsupported patch x86_64 ELF relocation type {other}")));
                }
            }
            relocs_applied += 1;
        }
        if let Some((ro_ptr, ro_aligned)) = ro_region {
            self.arena.seal_ro(ro_ptr, ro_aligned)?;
        }
        self.arena.seal_rx(rx_ptr, rx_aligned)?;
        if !eh_sections.is_empty() {
            self.eh_frames.push(RegisteredEhFrames::register_sections(&eh_sections));
        }
        for (name, stub_addr, size) in new_stubs {
            self.symbols.insert(
                name,
                ElfSymbolInfo {
                    addr: stub_addr,
                    size,
                    is_func: true,
                    is_global: true,
                },
            );
        }
        patched_names.sort();
        patched_names.dedup();
        self.stats.sections_loaded += sections_loaded;
        self.stats.code_bytes += code_bytes;
        self.stats.relocs_applied += relocs_applied;
        self.stats.got_entries += got_used;
        self.stats.plt_entries += plt_used;
        Ok(PatchReport {
            patched_symbols: patched_names,
            sections_loaded,
            code_bytes,
            relocs_applied,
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
        self.eh_frames.iter().map(RegisteredEhFrames::count).sum()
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

    pub fn call_main(&self, entry: &str, args: &[&str]) -> Result<i32, JitError> {
        let addr = self
            .symbol_addr(entry)
            .ok_or_else(|| JitError::UnresolvedSymbol { name: entry.to_string() })?;
        let mut c_args = Vec::with_capacity(args.len());
        for arg in args {
            c_args.push(CString::new(*arg).map_err(|_| elf_err("interior nul in argv"))?);
        }
        let mut ptrs: Vec<*const i8> = c_args.iter().map(|s| s.as_ptr()).collect();
        ptrs.push(std::ptr::null());
        let main_fn: extern "C" fn(i32, *const *const i8) -> i32 = unsafe { std::mem::transmute(addr) };
        Ok(main_fn(c_args.len() as i32, ptrs.as_ptr()))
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
        for &ptr in self.fini_fns.iter().rev() {
            if ptr != 0 && ptr != usize::MAX {
                let func: extern "C" fn() = unsafe { std::mem::transmute(ptr) };
                func();
            }
        }
        if let Some(id) = self.tls_engine_id {
            cleanup_tls_for_engine(id);
        }
    }
}

fn resolve_elf_symbol<'a>(
    sym: &ParsedSymbol<'a>,
    section_addrs: &[usize],
    sections: &[ParsedSection<'a>],
    lookup_global: impl Fn(&str) -> Option<ElfSymbolInfo>,
    custom_symbols: &BTreeMap<String, usize>,
    shared_libs: &[SharedLib],
    ext_cache: &mut BTreeMap<&'a str, usize>,
) -> Result<(usize, bool, usize), JitError> {
    if sym.shndx == SHN_UNDEF {
        if let Some(info) = lookup_global(sym.name) {
            return Ok((info.addr, false, info.size as usize));
        }
        if let Some(&addr) = ext_cache.get(sym.name) {
            return Ok((addr, true, 0));
        }
        if let Some(&addr) = custom_symbols.get(sym.name) {
            ext_cache.insert(sym.name, addr);
            return Ok((addr, true, 0));
        }
        if let Some(addr) = builtin_symbol(sym.name) {
            ext_cache.insert(sym.name, addr);
            return Ok((addr, true, 0));
        }
        for lib in shared_libs {
            if let Some(addr) = lib.dlsym(sym.name) {
                ext_cache.insert(sym.name, addr);
                return Ok((addr, true, 0));
            }
        }
        if let Some(addr) = dlsym_default(sym.name) {
            ext_cache.insert(sym.name, addr);
            return Ok((addr, true, 0));
        }
        if sym.bind == STB_WEAK {
            return Ok((0, true, 0));
        }
        return Err(JitError::UnresolvedSymbol {
            name: sym.name.to_string(),
        });
    }
    if sym.bind != STB_LOCAL
        && !sym.name.is_empty()
        && sym.kind != STT_TLS
        && let Some(info) = lookup_global(sym.name)
    {
        return Ok((info.addr, false, info.size as usize));
    }
    if sym.shndx == SHN_ABS {
        return Ok((sym.value as usize, true, sym.size as usize));
    }
    if sym.shndx == SHN_COMMON {
        let info = lookup_global(sym.name).ok_or_else(|| JitError::UnresolvedSymbol {
            name: sym.name.to_string(),
        })?;
        return Ok((info.addr, false, info.size as usize));
    }
    let idx = sym.shndx as usize;
    let base = *section_addrs
        .get(idx)
        .ok_or_else(|| elf_err("symbol section index out of bounds"))?;
    if base == 0
        && !sym.name.is_empty()
        && let Some(info) = lookup_global(sym.name)
    {
        return Ok((info.addr, false, info.size as usize));
    }
    let tls_len = if sym.size > 0 {
        sym.size as usize
    } else {
        sections.get(idx).map_or(0, |s| s.size)
    };
    Ok((base.wrapping_add(sym.value as usize), false, tls_len))
}
