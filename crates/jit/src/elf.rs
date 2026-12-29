use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::CString;
use std::path::Path;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use nanorust_index::GrowableBitSet;
use nanorust_ir::{Signature, Type};

use crate::archive;
use crate::eh::RegisteredEhFrames;
use crate::mem::{ARENA_BYTES_DEFAULT, Arena, NearAllocation, page_bytes};
use crate::runtime::{
    SharedLib, TLS_KIND_EXTERNAL_DLSYM, TLS_KIND_EXTERNAL_TPOFF, TLS_KIND_LOCAL, TlsDesc, builtin_symbol, cleanup_tls_for_engine,
    dlsym_default, dlsym_default_handle,
};
use crate::table::{IntMap, OwnedSymTable, StrMap, StrSet, read_cstr_ascii_fast};
use crate::trampoline::{CallFrame, PLT_STUB_BYTES, cached_invoke_trampoline, write_plt_stub};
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
const R_X86_64_GOT32: u32 = 3;
const R_X86_64_PLT32: u32 = 4;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11;
const R_X86_64_16: u32 = 12;
const R_X86_64_PC16: u32 = 13;
const R_X86_64_8: u32 = 14;
const R_X86_64_PC8: u32 = 15;
const R_X86_64_DTPOFF64: u32 = 17;
const R_X86_64_TPOFF64: u32 = 18;
const R_X86_64_TLSGD: u32 = 19;
const R_X86_64_TLSLD: u32 = 20;
const R_X86_64_DTPOFF32: u32 = 21;
const R_X86_64_GOTTPOFF: u32 = 22;
const R_X86_64_TPOFF32: u32 = 23;
const R_X86_64_PC64: u32 = 24;
const R_X86_64_GOTOFF64: u32 = 25;
const R_X86_64_GOTPC32: u32 = 26;
const R_X86_64_GOT64: u32 = 27;
const R_X86_64_GOTPCREL64: u32 = 28;
const R_X86_64_GOTPC64: u32 = 29;
const R_X86_64_SIZE32: u32 = 32;
const R_X86_64_SIZE64: u32 = 33;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;

static NEXT_ELF_TLS_ID: AtomicU64 = AtomicU64::new(1 << 48);

#[derive(Clone, Copy)]
pub(crate) struct CompactSym {
    pub name_off: u32,
    pub name_len: u32,
    pub bind: u8,
    pub kind: u8,
    pub shndx: u32,
    pub value: u64,
    pub size: u64,
}

pub(crate) struct CompactGroup {
    pub sig_off: u32,
    pub sig_len: u32,
    pub is_comdat: bool,
    pub members: Vec<usize>,
}

pub(crate) enum ParsedRef<'a> {
    Owned(&'a ParsedObject<'a>),
    Compact {
        strtab: &'a [u8],
        sections: &'a [ParsedSection],
        symbols: &'a [CompactSym],
        first_global: usize,
        rela_for_sec: &'a [u32],
        extra_rela_secs: &'a [(u32, u32)],
        rela_secs: &'a [u32],
        groups: &'a [CompactGroup],
        sec_syms_off: &'a [u32],
        sec_syms_idx: &'a [u32],
        sec_local_off: &'a [u32],
        sec_local_idx: &'a [u32],
        has_common: bool,
        has_abs: bool,
        eh_frame_sec: Option<u32>,
    },
}

impl<'a> ParsedRef<'a> {
    #[inline]
    fn sections(&self) -> &'a [ParsedSection] {
        match self {
            ParsedRef::Owned(obj) => &obj.sections,
            ParsedRef::Compact { sections, .. } => sections,
        }
    }

    #[inline]
    fn symbols_len(&self) -> usize {
        match self {
            ParsedRef::Owned(obj) => obj.symbols.len(),
            ParsedRef::Compact { symbols, .. } => symbols.len(),
        }
    }

    #[inline]
    fn first_global(&self) -> usize {
        match self {
            ParsedRef::Owned(obj) => obj.first_global,
            ParsedRef::Compact { first_global, .. } => *first_global,
        }
    }

    #[inline]
    fn has_common(&self) -> bool {
        match self {
            ParsedRef::Owned(obj) => obj.has_common,
            ParsedRef::Compact { has_common, .. } => *has_common,
        }
    }

    #[inline]
    fn has_abs(&self) -> bool {
        match self {
            ParsedRef::Owned(obj) => obj.has_abs,
            ParsedRef::Compact { has_abs, .. } => *has_abs,
        }
    }

    #[inline]
    fn eh_frame_sec(&self) -> Option<u32> {
        match self {
            ParsedRef::Owned(obj) => obj.eh_frame_sec,
            ParsedRef::Compact { eh_frame_sec, .. } => *eh_frame_sec,
        }
    }

    #[inline]
    fn has_groups(&self) -> bool {
        match self {
            ParsedRef::Owned(obj) => !obj.groups.is_empty(),
            ParsedRef::Compact { groups, .. } => !groups.is_empty(),
        }
    }

    #[inline]
    fn sym_at(&self, idx: usize) -> Option<ParsedSymbol<'a>> {
        match self {
            ParsedRef::Owned(obj) => obj.symbols.get(idx).copied(),
            ParsedRef::Compact { strtab, symbols, .. } => {
                let s = symbols.get(idx)?;
                let name = if s.name_len == 0 {
                    ""
                } else {
                    let start = s.name_off as usize;
                    let end = start + s.name_len as usize;
                    unsafe { std::str::from_utf8_unchecked(strtab.get_unchecked(start..end)) }
                };
                Some(ParsedSymbol {
                    name,
                    name_off: s.name_off,
                    bind: s.bind,
                    kind: s.kind,
                    shndx: s.shndx,
                    value: s.value,
                    size: s.size,
                })
            }
        }
    }

    #[inline]
    fn sym_name_of(&self, sym: &ParsedSymbol<'a>) -> &'a str {
        if !sym.name.is_empty() || sym.name_off == 0 {
            return sym.name;
        }
        let strtab = match self {
            ParsedRef::Owned(obj) => obj.strtab,
            ParsedRef::Compact { strtab, .. } => strtab,
        };
        read_cstr(strtab, sym.name_off as usize).unwrap_or("")
    }

    #[inline]
    fn rela_secs(&self) -> &'a [u32] {
        match self {
            ParsedRef::Owned(obj) => &obj.rela_secs,
            ParsedRef::Compact { rela_secs, .. } => rela_secs,
        }
    }

    #[inline]
    fn for_each_comdat_group(&self, mut f: impl FnMut(&'a str, &[usize])) {
        match self {
            ParsedRef::Owned(obj) => {
                for g in &obj.groups {
                    if g.is_comdat && !g.signature.is_empty() {
                        f(g.signature, &g.members);
                    }
                }
            }
            ParsedRef::Compact { strtab, groups, .. } => {
                for g in *groups {
                    if g.is_comdat && g.sig_len > 0 {
                        let start = g.sig_off as usize;
                        let end = start + g.sig_len as usize;
                        let sig = strtab.get(start..end).and_then(|b| std::str::from_utf8(b).ok()).unwrap_or("");
                        if !sig.is_empty() {
                            f(sig, &g.members);
                        }
                    }
                }
            }
        }
    }

    #[inline]
    fn for_each_rela_in_sec<E>(&self, data: &[u8], rela_sec_idx: usize, f: impl FnMut(ParsedRela) -> Result<(), E>) -> Result<(), E> {
        let sec = &self.sections()[rela_sec_idx];
        for_each_rela_in_slice(data, sec, f)
    }

    #[inline]
    fn for_each_section_rela<E>(&self, data: &[u8], target_sec: usize, mut f: impl FnMut(ParsedRela) -> Result<(), E>) -> Result<(), E> {
        let (sections, rela_for_sec, extra_rela_secs) = match self {
            ParsedRef::Owned(obj) => (&obj.sections[..], &obj.rela_for_sec[..], &obj.extra_rela_secs[..]),
            ParsedRef::Compact {
                sections,
                rela_for_sec,
                extra_rela_secs,
                ..
            } => (*sections, *rela_for_sec, *extra_rela_secs),
        };
        let first = rela_for_sec.get(target_sec).copied().unwrap_or(u32::MAX);
        if first == u32::MAX {
            return Ok(());
        }
        for_each_rela_in_slice(data, &sections[first as usize], &mut f)?;
        if !extra_rela_secs.is_empty() {
            let target_u32 = target_sec as u32;
            for &(t, r) in extra_rela_secs {
                if t == target_u32 {
                    for_each_rela_in_slice(data, &sections[r as usize], &mut f)?;
                }
            }
        }
        Ok(())
    }

    #[inline]
    fn sec_global_syms(&self, sec: usize) -> Option<&'a [u32]> {
        match self {
            ParsedRef::Owned(_) => None,
            ParsedRef::Compact {
                sec_syms_off,
                sec_syms_idx,
                ..
            } => {
                let s = *sec_syms_off.get(sec)? as usize;
                let e = *sec_syms_off.get(sec + 1)? as usize;
                Some(&sec_syms_idx[s..e])
            }
        }
    }

    #[inline]
    fn sec_local_syms(&self, sec: usize) -> Option<&'a [u32]> {
        match self {
            ParsedRef::Owned(_) => None,
            ParsedRef::Compact {
                sec_local_off,
                sec_local_idx,
                ..
            } => {
                let s = *sec_local_off.get(sec)? as usize;
                let e = *sec_local_off.get(sec + 1)? as usize;
                Some(&sec_local_idx[s..e])
            }
        }
    }
}

struct FilteredEhEntry {
    obj_idx: usize,
    sec_idx: usize,
    bytes_start: usize,
    bytes_len: usize,
    relas_start: usize,
    relas_end: usize,
    ro_off: usize,
}

struct LoadScratch {
    unit_sec_base: Vec<usize>,
    live_gen: Vec<u32>,
    cur_live_gen: u32,
    section_offsets: Vec<usize>,
    section_addrs: Vec<usize>,
    sym_cache: Vec<(usize, usize, u8)>,
    sym_gen: Vec<u32>,
    cur_sym_gen: u32,
    eh_sections: Vec<(usize, usize)>,
    init_arrays: Vec<(u32, usize, usize, usize, usize)>,
    fini_arrays: Vec<(u32, usize, usize, usize, usize)>,
    got_map: IntMap<usize>,
    tpoff_got_map: IntMap<usize>,
    plt_map: IntMap<usize>,
    sparse_live: Vec<u32>,
    sparse_live_span: Vec<(usize, usize)>,
    sec_to_stub: Vec<usize>,
    sec_stub_gen: Vec<u32>,
    eh_relas: Vec<ParsedRela>,
    live_fdes: Vec<(usize, usize, usize, usize, usize)>,
    needed_cies: Vec<usize>,
    cie_spans: Vec<(usize, usize, usize, usize)>,
    cie_new_off: Vec<(usize, usize)>,
    filtered_eh_bytes: Vec<u8>,
    filtered_eh_relas: Vec<(usize, ParsedRela)>,
    filtered_eh_entries: Vec<FilteredEhEntry>,
}

impl LoadScratch {
    fn new() -> Self {
        Self {
            unit_sec_base: Vec::new(),
            live_gen: Vec::new(),
            cur_live_gen: 0,
            section_offsets: Vec::new(),
            section_addrs: Vec::new(),
            sym_cache: Vec::new(),
            sym_gen: Vec::new(),
            cur_sym_gen: 0,
            eh_sections: Vec::new(),
            init_arrays: Vec::new(),
            fini_arrays: Vec::new(),
            got_map: IntMap::new(),
            tpoff_got_map: IntMap::new(),
            plt_map: IntMap::new(),
            sparse_live: Vec::new(),
            sparse_live_span: Vec::new(),
            sec_to_stub: Vec::new(),
            sec_stub_gen: Vec::new(),
            eh_relas: Vec::new(),
            live_fdes: Vec::new(),
            needed_cies: Vec::new(),
            cie_spans: Vec::new(),
            cie_new_off: Vec::new(),
            filtered_eh_bytes: Vec::new(),
            filtered_eh_relas: Vec::new(),
            filtered_eh_entries: Vec::new(),
        }
    }

    fn reset(&mut self) {
        self.unit_sec_base.clear();
        self.eh_sections.clear();
        self.init_arrays.clear();
        self.fini_arrays.clear();
        self.got_map.clear();
        self.tpoff_got_map.clear();
        self.plt_map.clear();
        self.sparse_live.clear();
        self.sparse_live_span.clear();
        self.filtered_eh_bytes.clear();
        self.filtered_eh_relas.clear();
        self.filtered_eh_entries.clear();
    }

    fn next_live_gen(&mut self, total_secs: usize) -> u32 {
        if self.live_gen.len() < total_secs {
            self.live_gen.resize(total_secs, 0);
        }
        if self.section_offsets.len() < total_secs {
            self.section_offsets.resize(total_secs, usize::MAX);
        }
        if self.section_addrs.len() < total_secs {
            self.section_addrs.resize(total_secs, 0);
        }
        if self.sec_to_stub.len() < total_secs {
            self.sec_to_stub.resize(total_secs, 0);
            self.sec_stub_gen.resize(total_secs, 0);
        }
        self.cur_live_gen = self.cur_live_gen.wrapping_add(1);
        if self.cur_live_gen == 0 {
            self.live_gen.fill(0);
            self.sec_stub_gen.fill(0);
            self.cur_live_gen = 1;
        }
        self.cur_live_gen
    }

    fn next_sym_gen(&mut self, sym_len: usize) -> u32 {
        if self.sym_gen.len() < sym_len {
            self.sym_gen.resize(sym_len, 0);
            self.sym_cache.resize(sym_len, (0, 0, 0));
        }
        self.cur_sym_gen = self.cur_sym_gen.wrapping_add(1);
        if self.cur_sym_gen == 0 {
            self.sym_gen.fill(0);
            self.cur_sym_gen = 1;
        }
        self.cur_sym_gen
    }
}

thread_local! {
    static LOAD_SCRATCH: Cell<Option<LoadScratch>> = const { Cell::new(None) };
}

struct LoadScratchGuard(Option<LoadScratch>);

impl LoadScratchGuard {
    fn take() -> Self {
        let mut s = LOAD_SCRATCH.with(|cell| cell.take()).unwrap_or_else(LoadScratch::new);
        s.reset();
        Self(Some(s))
    }

    fn get_mut(&mut self) -> &mut LoadScratch {
        self.0.as_mut().expect("scratch")
    }
}

impl Drop for LoadScratchGuard {
    fn drop(&mut self) {
        if let Some(s) = self.0.take() {
            let _ = LOAD_SCRATCH.try_with(|cell| cell.set(Some(s)));
        }
    }
}

struct PatchScratch {
    sections: Vec<ParsedSection>,
    rela_for_sec: Vec<u32>,
    extra_rela_secs: Vec<(u32, u32)>,
    keep_gen: Vec<u32>,
    global_func_gen: Vec<u32>,
    cur_gen: u32,
    worklist: Vec<usize>,
    filtered_eh_secs: Vec<usize>,
    offsets: Vec<usize>,
    section_addrs: Vec<usize>,
    section_write_addrs: Vec<usize>,
    eh_sections: Vec<(usize, usize)>,
    got_map: IntMap<usize>,
    tpoff_got_map: IntMap<usize>,
    plt_map: IntMap<usize>,
    eh_relas: Vec<ParsedRela>,
    live_fdes: Vec<(usize, usize, usize, usize, usize)>,
    needed_cies: Vec<usize>,
    cie_spans: Vec<(usize, usize, usize, usize)>,
    out_bytes: Vec<u8>,
    out_relas: Vec<(usize, ParsedRela)>,
    cie_new_off: Vec<(usize, usize)>,
}

impl PatchScratch {
    fn new() -> Self {
        Self {
            sections: Vec::with_capacity(256),
            rela_for_sec: Vec::with_capacity(256),
            extra_rela_secs: Vec::new(),
            keep_gen: Vec::with_capacity(256),
            global_func_gen: Vec::with_capacity(256),
            cur_gen: 0,
            worklist: Vec::with_capacity(32),
            filtered_eh_secs: Vec::with_capacity(4),
            offsets: Vec::with_capacity(256),
            section_addrs: Vec::with_capacity(256),
            section_write_addrs: Vec::with_capacity(256),
            eh_sections: Vec::with_capacity(4),
            got_map: IntMap::new(),
            tpoff_got_map: IntMap::new(),
            plt_map: IntMap::new(),
            eh_relas: Vec::with_capacity(64),
            live_fdes: Vec::with_capacity(16),
            needed_cies: Vec::with_capacity(4),
            cie_spans: Vec::with_capacity(4),
            out_bytes: Vec::with_capacity(256),
            out_relas: Vec::with_capacity(32),
            cie_new_off: Vec::with_capacity(4),
        }
    }

    fn begin(&mut self, shnum: usize) -> u32 {
        self.sections.clear();
        self.rela_for_sec.clear();
        self.rela_for_sec.resize(shnum, u32::MAX);
        self.extra_rela_secs.clear();
        self.worklist.clear();
        self.filtered_eh_secs.clear();
        self.eh_sections.clear();
        self.got_map.clear();
        self.tpoff_got_map.clear();
        self.plt_map.clear();
        if self.keep_gen.len() < shnum {
            self.keep_gen.resize(shnum, 0);
            self.global_func_gen.resize(shnum, 0);
            self.offsets.resize(shnum, usize::MAX);
            self.section_addrs.resize(shnum, 0);
            self.section_write_addrs.resize(shnum, 0);
        }
        self.cur_gen = self.cur_gen.wrapping_add(1);
        if self.cur_gen == 0 {
            self.keep_gen.fill(0);
            self.global_func_gen.fill(0);
            self.cur_gen = 1;
        }
        self.cur_gen
    }
}

thread_local! {
    static PATCH_SCRATCH: Cell<Option<PatchScratch>> = const { Cell::new(None) };
}

struct PatchScratchGuard(Option<PatchScratch>);

impl PatchScratchGuard {
    fn take() -> Self {
        let s = PATCH_SCRATCH.with(|cell| cell.take()).unwrap_or_else(PatchScratch::new);
        Self(Some(s))
    }

    fn get_mut(&mut self) -> &mut PatchScratch {
        self.0.as_mut().expect("patch scratch")
    }
}

impl Drop for PatchScratchGuard {
    fn drop(&mut self) {
        if let Some(s) = self.0.take() {
            let _ = PATCH_SCRATCH.try_with(|cell| cell.set(Some(s)));
        }
    }
}

struct RawSymTable<'a> {
    data: &'a [u8],
    sym_bytes: &'a [u8],
    sym_count: usize,
    first_global: usize,
    strtab: &'a [u8],
    shndx_off: Option<usize>,
}

impl<'a> RawSymTable<'a> {
    #[inline]
    fn read_sym(&self, idx: usize) -> Result<ParsedSymbol<'a>, JitError> {
        if idx >= self.sym_count {
            return Err(elf_err("relocation symbol index out of bounds"));
        }
        let base = idx * 24;
        let chunk = &self.sym_bytes[base..base + 24];
        let name_off = u32::from_le_bytes(chunk[0..4].try_into().expect("u32"));
        let info = chunk[4];
        let bind = info >> 4;
        let kind = info & 0xf;
        let mut shndx = u32::from(u16::from_le_bytes(chunk[6..8].try_into().expect("u16")));
        let value = u64::from_le_bytes(chunk[8..16].try_into().expect("u64"));
        let size = u64::from_le_bytes(chunk[16..24].try_into().expect("u64"));
        if shndx == SHN_XINDEX {
            let off = self.shndx_off.ok_or_else(|| elf_err("SHN_XINDEX without SHT_SYMTAB_SHNDX"))?;
            shndx = read_u32(self.data, off + idx * 4)?;
        }
        let name = if name_off == 0 || (bind == STB_LOCAL && kind != STT_FUNC) {
            ""
        } else {
            read_cstr(self.strtab, name_off as usize)?
        };
        Ok(ParsedSymbol {
            name,
            name_off,
            bind,
            kind,
            shndx,
            value,
            size,
        })
    }

    #[inline]
    fn sym_shndx(&self, idx: usize) -> Option<u32> {
        if idx >= self.sym_count {
            return None;
        }
        let base = idx * 24;
        let mut shndx = u32::from(u16::from_le_bytes(self.sym_bytes[base + 6..base + 8].try_into().expect("u16")));
        if shndx == SHN_XINDEX {
            let off = self.shndx_off?;
            shndx = read_u32(self.data, off + idx * 4).ok()?;
        }
        Some(shndx)
    }
}

fn for_each_patch_sec_rela<E>(
    sections: &[ParsedSection],
    rela_for_sec: &[u32],
    extra_rela_secs: &[(u32, u32)],
    raw: &[u8],
    target_sec: usize,
    mut f: impl FnMut(ParsedRela) -> Result<(), E>,
) -> Result<(), E> {
    let primary = rela_for_sec.get(target_sec).copied().unwrap_or(u32::MAX);
    if primary == u32::MAX {
        return Ok(());
    }
    let sec = &sections[primary as usize];
    for chunk in raw[sec.offset..sec.offset + sec.size].as_chunks::<24>().0 {
        let offset = u64::from_le_bytes(chunk[0..8].try_into().expect("u64")) as usize;
        let info = u64::from_le_bytes(chunk[8..16].try_into().expect("u64"));
        let addend = i64::from_le_bytes(chunk[16..24].try_into().expect("i64"));
        f(ParsedRela {
            offset,
            sym_idx: (info >> 32) as usize,
            r_type: (info & 0xffff_ffff) as u32,
            addend,
        })?;
    }
    if !extra_rela_secs.is_empty() {
        for &(t, r) in extra_rela_secs {
            if t as usize == target_sec {
                let sec = &sections[r as usize];
                for chunk in raw[sec.offset..sec.offset + sec.size].as_chunks::<24>().0 {
                    let offset = u64::from_le_bytes(chunk[0..8].try_into().expect("u64")) as usize;
                    let info = u64::from_le_bytes(chunk[8..16].try_into().expect("u64"));
                    let addend = i64::from_le_bytes(chunk[16..24].try_into().expect("i64"));
                    f(ParsedRela {
                        offset,
                        sym_idx: (info >> 32) as usize,
                        r_type: (info & 0xffff_ffff) as u32,
                        addend,
                    })?;
                }
            }
        }
    }
    Ok(())
}

fn parse_elf_for_patch<'a>(data: &'a [u8], scratch: &mut PatchScratch) -> Result<(u32, RawSymTable<'a>, Option<u32>), JitError> {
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
    let sh_total = shnum
        .checked_mul(shentsize)
        .and_then(|bytes| shoff.checked_add(bytes))
        .ok_or_else(|| elf_err("ELF section header table overflow"))?;
    let sh_table = data
        .get(shoff..sh_total)
        .ok_or_else(|| elf_err("truncated ELF section header table"))?;
    let shstr_table: Option<&[u8]> = if (shstrndx as usize) < shnum {
        let sh = &sh_table[(shstrndx as usize) * shentsize..(shstrndx as usize + 1) * shentsize];
        let off = u64::from_le_bytes(sh[24..32].try_into().expect("u64")) as usize;
        let sz = u64::from_le_bytes(sh[32..40].try_into().expect("u64")) as usize;
        off.checked_add(sz).and_then(|end| data.get(off..end))
    } else {
        None
    };
    let pgen = scratch.begin(shnum);
    let mut symtab_idx: Option<usize> = None;
    let mut shndx_idx: Option<usize> = None;
    let mut eh_frame_sec: Option<u32> = None;
    for (idx, sh) in sh_table.chunks_exact(shentsize).enumerate() {
        let name_off = u32::from_le_bytes(sh[0..4].try_into().expect("u32"));
        let kind = u32::from_le_bytes(sh[4..8].try_into().expect("u32"));
        let flags = u64::from_le_bytes(sh[8..16].try_into().expect("u64"));
        let offset = u64::from_le_bytes(sh[24..32].try_into().expect("u64")) as usize;
        let size = u64::from_le_bytes(sh[32..40].try_into().expect("u64")) as usize;
        let link = u32::from_le_bytes(sh[40..44].try_into().expect("u32"));
        let info = u32::from_le_bytes(sh[44..48].try_into().expect("u32"));
        let align = (u64::from_le_bytes(sh[48..56].try_into().expect("u64")) as usize).max(1);
        let entsize = u64::from_le_bytes(sh[56..64].try_into().expect("u64")) as usize;
        if kind == SHT_SYMTAB && symtab_idx.is_none() {
            symtab_idx = Some(idx);
        } else if kind == SHT_SYMTAB_SHNDX {
            shndx_idx = Some(idx);
        } else if kind == SHT_RELA {
            let target_section = info as usize;
            if target_section < shnum {
                if offset.checked_add(size).is_none_or(|end| end > data.len()) {
                    return Err(elf_err("rela section out of bounds"));
                }
                if scratch.rela_for_sec[target_section] == u32::MAX {
                    scratch.rela_for_sec[target_section] = idx as u32;
                } else {
                    scratch.extra_rela_secs.push((target_section as u32, idx as u32));
                }
            }
        }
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
        let mut is_eh_frame = false;
        if group == Some(PermGroup::Ro)
            && let Some(table) = shstr_table
        {
            let noff = name_off as usize;
            if table.get(noff..noff + 10) == Some(b".eh_frame\0") {
                is_eh_frame = true;
                if eh_frame_sec.is_none() {
                    eh_frame_sec = Some(idx as u32);
                }
            }
        }
        scratch.sections.push(ParsedSection {
            name_off,
            kind,
            flags,
            offset,
            size,
            link,
            info,
            align,
            entsize,
            group,
            is_eh_frame,
            is_init_array: false,
            is_fini_array: false,
            priority: u32::MAX,
        });
    }
    let raw_syms = if let Some(st_idx) = symtab_idx {
        let symtab = scratch.sections[st_idx];
        let strtab_sec = scratch
            .sections
            .get(symtab.link as usize)
            .ok_or_else(|| elf_err("missing strtab for symtab"))?;
        let str_end = strtab_sec
            .offset
            .checked_add(strtab_sec.size)
            .ok_or_else(|| elf_err("strtab overflow"))?;
        let strtab = data
            .get(strtab_sec.offset..str_end)
            .ok_or_else(|| elf_err("strtab out of bounds"))?;
        let count = symtab.size / 24;
        let sym_end = symtab.offset.checked_add(count * 24).ok_or_else(|| elf_err("symtab overflow"))?;
        let sym_bytes = data.get(symtab.offset..sym_end).ok_or_else(|| elf_err("truncated ELF symtab"))?;
        let shndx_off = shndx_idx.and_then(|i| {
            let s = scratch.sections[i];
            (s.link as usize == st_idx).then_some(s.offset)
        });
        RawSymTable {
            data,
            sym_bytes,
            sym_count: count,
            first_global: (symtab.info as usize).min(count),
            strtab,
            shndx_off,
        }
    } else {
        RawSymTable {
            data,
            sym_bytes: &[],
            sym_count: 0,
            first_global: 0,
            strtab: &[],
            shndx_off: None,
        }
    };
    Ok((pgen, raw_syms, eh_frame_sec))
}

pub fn is_relocatable_object(data: &[u8]) -> bool {
    data.len() >= 20 && data[0..4] == ELF_MAGIC && data[4] == ELFCLASS64 && data[5] == ELFDATA2LSB && read_u16(data, 16) == Ok(ET_REL)
}

pub fn defined_global_symbols(bytes: &[u8]) -> Result<Vec<String>, JitError> {
    let obj = parse_elf(bytes)?;
    let mut out = Vec::new();
    for sym in &obj.symbols {
        if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && sym.shndx != SHN_UNDEF && !sym.name.is_empty() {
            out.push(sym.name.to_string());
        }
    }
    Ok(out)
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

#[derive(Clone, Copy)]
pub(crate) struct ParsedSection {
    pub name_off: u32,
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

#[derive(Clone, Copy)]
pub(crate) struct ParsedSymbol<'a> {
    pub name: &'a str,
    pub name_off: u32,
    pub bind: u8,
    pub kind: u8,
    pub shndx: u32,
    pub value: u64,
    pub size: u64,
}

#[derive(Clone, Copy)]
pub(crate) struct ParsedRela {
    pub offset: usize,
    pub sym_idx: usize,
    pub r_type: u32,
    pub addend: i64,
}

pub(crate) struct ParsedObject<'a> {
    pub sections: Vec<ParsedSection>,
    pub symbols: Vec<ParsedSymbol<'a>>,
    pub first_global: usize,
    pub shstrtab: &'a [u8],
    pub strtab: &'a [u8],
    pub rela_for_sec: Vec<u32>,
    pub extra_rela_secs: Vec<(u32, u32)>,
    pub rela_secs: Vec<u32>,
    pub groups: Vec<ParsedGroup<'a>>,
    pub has_common: bool,
    pub has_abs: bool,
    pub eh_frame_sec: Option<u32>,
}

impl<'a> ParsedObject<'a> {
    #[inline]
    pub(crate) fn section_name(&self, sec_idx: usize) -> &'a str {
        let off = self.sections[sec_idx].name_off as usize;
        if off == 0 {
            return "";
        }
        read_cstr(self.shstrtab, off).unwrap_or("")
    }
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

#[inline]
fn read_cstr(table: &[u8], off: usize) -> Result<&str, JitError> {
    if off == 0 && !table.is_empty() && table[0] == 0 {
        return Ok("");
    }
    if off >= table.len() {
        return Err(elf_err("string table offset out of bounds"));
    }
    match read_cstr_ascii_fast(&table[off..]) {
        Some(Ok(s)) => Ok(s),
        Some(Err(())) => Err(elf_err("non-utf8 symbol name")),
        None => Err(elf_err("unterminated string")),
    }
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
    let sh_total = shnum
        .checked_mul(shentsize)
        .and_then(|bytes| shoff.checked_add(bytes))
        .ok_or_else(|| elf_err("ELF section header table overflow"))?;
    let sh_table = data
        .get(shoff..sh_total)
        .ok_or_else(|| elf_err("truncated ELF section header table"))?;
    let mut sections = Vec::with_capacity(shnum);
    for sh in sh_table.chunks_exact(shentsize) {
        let name_off = u32::from_le_bytes(sh[0..4].try_into().expect("u32")) as usize;
        let kind = u32::from_le_bytes(sh[4..8].try_into().expect("u32"));
        let flags = u64::from_le_bytes(sh[8..16].try_into().expect("u64"));
        let offset = u64::from_le_bytes(sh[24..32].try_into().expect("u64")) as usize;
        let size = u64::from_le_bytes(sh[32..40].try_into().expect("u64")) as usize;
        let link = u32::from_le_bytes(sh[40..44].try_into().expect("u32"));
        let info = u32::from_le_bytes(sh[44..48].try_into().expect("u32"));
        let align = (u64::from_le_bytes(sh[48..56].try_into().expect("u64")) as usize).max(1);
        let entsize = u64::from_le_bytes(sh[56..64].try_into().expect("u64")) as usize;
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
        sections.push(ParsedSection {
            name_off: name_off as u32,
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
    let shstrtab: &[u8] = if let Some(shstr) = sections.get(shstrndx as usize)
        && let Some(end) = shstr.offset.checked_add(shstr.size)
        && let Some(table) = data.get(shstr.offset..end)
    {
        for sec in &mut sections {
            if sec.kind == SHT_RELA || sec.kind == 0 {
                continue;
            }
            let off = sec.name_off as usize;
            let Some(tail) = table.get(off..) else { continue };
            if tail.len() >= 2
                && tail[0] == b'.'
                && matches!(tail[1], b'e' | b'i' | b'p' | b'f')
                && let Ok(name) = read_cstr(table, off)
            {
                sec.is_eh_frame = name == ".eh_frame";
                if name == ".init_array" || name.starts_with(".init_array.") || name == ".preinit_array" {
                    sec.is_init_array = true;
                    sec.priority = parse_array_priority(name, ".init_array");
                } else if name == ".fini_array" || name.starts_with(".fini_array.") {
                    sec.is_fini_array = true;
                    sec.priority = parse_array_priority(name, ".fini_array");
                }
            }
        }
        table
    } else {
        &[]
    };
    let mut symbols = Vec::new();
    let mut first_global = 0usize;
    let mut strtab_slice: &[u8] = &[];
    let mut has_common = false;
    let mut has_abs = false;
    if let Some(symtab_idx) = sections.iter().position(|s| s.kind == SHT_SYMTAB) {
        let symtab = &sections[symtab_idx];
        first_global = symtab.info as usize;
        let strtab = sections
            .get(symtab.link as usize)
            .ok_or_else(|| elf_err("missing strtab for symtab"))?;
        let str_end = strtab.offset.checked_add(strtab.size).ok_or_else(|| elf_err("strtab overflow"))?;
        let strings = data.get(strtab.offset..str_end).ok_or_else(|| elf_err("strtab out of bounds"))?;
        strtab_slice = strings;
        let shndx_sec = sections
            .iter()
            .find(|s| s.kind == SHT_SYMTAB_SHNDX && s.link as usize == symtab_idx);
        let count = symtab.size / 24;
        let sym_end = symtab.offset.checked_add(count * 24).ok_or_else(|| elf_err("symtab overflow"))?;
        let sym_bytes = data.get(symtab.offset..sym_end).ok_or_else(|| elf_err("truncated ELF symtab"))?;
        symbols.reserve(count);
        for (idx, chunk) in sym_bytes.as_chunks::<24>().0.iter().enumerate() {
            let name_off = u32::from_le_bytes(chunk[0..4].try_into().expect("u32"));
            let info = chunk[4];
            let bind = info >> 4;
            let kind = info & 0xf;
            let mut shndx = u32::from(u16::from_le_bytes(chunk[6..8].try_into().expect("u16")));
            let value = u64::from_le_bytes(chunk[8..16].try_into().expect("u64"));
            let size = u64::from_le_bytes(chunk[16..24].try_into().expect("u64"));
            if shndx == SHN_XINDEX {
                let table = shndx_sec.ok_or_else(|| elf_err("SHN_XINDEX without SHT_SYMTAB_SHNDX"))?;
                shndx = read_u32(data, table.offset + idx * 4)?;
            } else if shndx == SHN_COMMON {
                has_common = true;
            } else if shndx == SHN_ABS {
                has_abs = true;
            }
            let name = if name_off == 0 || (bind == STB_LOCAL && kind != STT_FUNC) {
                ""
            } else {
                read_cstr(strings, name_off as usize)?
            };
            symbols.push(ParsedSymbol {
                name,
                name_off,
                bind,
                kind,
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
        let signature = symbols.get(sec.info as usize).map_or("", |s| {
            if !s.name.is_empty() || s.name_off == 0 {
                s.name
            } else {
                read_cstr(strtab_slice, s.name_off as usize).unwrap_or("")
            }
        });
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
    let mut rela_for_sec = vec![u32::MAX; sections.len()];
    let mut extra_rela_secs = Vec::new();
    let mut rela_secs = Vec::new();
    let mut eh_frame_sec = None;
    for (sec_idx, sec) in sections.iter().enumerate() {
        if sec.is_eh_frame && eh_frame_sec.is_none() {
            eh_frame_sec = Some(sec_idx as u32);
        }
        if sec.kind != SHT_RELA {
            continue;
        }
        let target_section = sec.info as usize;
        if sections.get(target_section).and_then(|s| s.group).is_none() {
            continue;
        }
        if sec.offset.checked_add(sec.size).is_none_or(|end| end > data.len()) {
            return Err(elf_err("rela section out of bounds"));
        }
        rela_secs.push(sec_idx as u32);
        if rela_for_sec[target_section] == u32::MAX {
            rela_for_sec[target_section] = sec_idx as u32;
        } else {
            extra_rela_secs.push((target_section as u32, sec_idx as u32));
        }
    }
    first_global = first_global.min(symbols.len());
    if first_global > 0 && symbols[..first_global].iter().any(|s| s.bind != STB_LOCAL) {
        first_global = 0;
    }
    Ok(ParsedObject {
        sections,
        symbols,
        first_global,
        shstrtab,
        strtab: strtab_slice,
        rela_for_sec,
        extra_rela_secs,
        rela_secs,
        groups,
        has_common,
        has_abs,
        eh_frame_sec,
    })
}

struct SingleParseScratch {
    sections: Vec<ParsedSection>,
    symbols: Vec<CompactSym>,
    rela_for_sec: Vec<u32>,
    extra_rela_secs: Vec<(u32, u32)>,
    rela_secs: Vec<u32>,
    groups: Vec<CompactGroup>,
}

impl SingleParseScratch {
    fn new() -> Self {
        Self {
            sections: Vec::new(),
            symbols: Vec::new(),
            rela_for_sec: Vec::new(),
            extra_rela_secs: Vec::new(),
            rela_secs: Vec::new(),
            groups: Vec::new(),
        }
    }
}

thread_local! {
    static SINGLE_PARSE_SCRATCH: std::cell::RefCell<SingleParseScratch> = std::cell::RefCell::new(SingleParseScratch::new());
}

fn load_single_object_compact(data: &[u8], custom_symbols: &BTreeMap<String, usize>, patchable: bool) -> Result<ElfModule, JitError> {
    SINGLE_PARSE_SCRATCH.with(|cell| {
        let Ok(mut scratch) = cell.try_borrow_mut() else {
            let parsed = parse_elf(data)?;
            let unit = [LoadUnit {
                bytes: data,
                parsed: ParsedRef::Owned(&parsed),
                live_secs: None,
            }];
            return ElfModule::load_units_ext(&unit, &[], custom_symbols, patchable);
        };
        let meta = parse_elf_compact_into(data, &mut scratch)?;
        let unit = [LoadUnit {
            bytes: data,
            parsed: ParsedRef::Compact {
                sections: &scratch.sections,
                symbols: &scratch.symbols,
                first_global: meta.first_global,
                strtab: meta.strtab,
                rela_for_sec: &scratch.rela_for_sec,
                extra_rela_secs: &scratch.extra_rela_secs,
                rela_secs: &scratch.rela_secs,
                groups: &scratch.groups,
                sec_syms_off: &[],
                sec_syms_idx: &[],
                sec_local_off: &[],
                sec_local_idx: &[],
                has_common: meta.has_common,
                has_abs: meta.has_abs,
                eh_frame_sec: meta.eh_frame_sec,
            },
            live_secs: None,
        }];
        ElfModule::load_units_ext(&unit, &[], custom_symbols, patchable)
    })
}

struct CompactParseMeta<'a> {
    first_global: usize,
    strtab: &'a [u8],
    has_common: bool,
    has_abs: bool,
    eh_frame_sec: Option<u32>,
}

fn parse_elf_compact_into<'a>(data: &'a [u8], scratch: &mut SingleParseScratch) -> Result<CompactParseMeta<'a>, JitError> {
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
    let sh_total = shnum
        .checked_mul(shentsize)
        .and_then(|bytes| shoff.checked_add(bytes))
        .ok_or_else(|| elf_err("ELF section header table overflow"))?;
    let sh_table = data
        .get(shoff..sh_total)
        .ok_or_else(|| elf_err("truncated ELF section header table"))?;
    let shstrtab = if (shstrndx as usize) < shnum {
        let sh = &sh_table[(shstrndx as usize) * shentsize..(shstrndx as usize + 1) * shentsize];
        let off = u64::from_le_bytes(sh[24..32].try_into().expect("u64")) as usize;
        let sz = u64::from_le_bytes(sh[32..40].try_into().expect("u64")) as usize;
        let end = off.checked_add(sz).ok_or_else(|| elf_err("shstrtab overflow"))?;
        data.get(off..end).ok_or_else(|| elf_err("shstrtab out of bounds"))?
    } else {
        &[]
    };
    scratch.sections.clear();
    scratch.sections.reserve(shnum);
    scratch.symbols.clear();
    scratch.rela_for_sec.clear();
    scratch.rela_for_sec.resize(shnum, u32::MAX);
    scratch.extra_rela_secs.clear();
    scratch.rela_secs.clear();
    scratch.groups.clear();
    let mut symtab_idx = None;
    let mut shndx_idx = None;
    let mut has_groups = false;
    let mut eh_frame_sec = None;
    for idx in 0..shnum {
        let sh = &sh_table[idx * shentsize..(idx + 1) * shentsize];
        let name_off = u32::from_le_bytes(sh[0..4].try_into().expect("u32"));
        let kind = u32::from_le_bytes(sh[4..8].try_into().expect("u32"));
        let flags = u64::from_le_bytes(sh[8..16].try_into().expect("u64"));
        let offset = u64::from_le_bytes(sh[24..32].try_into().expect("u64")) as usize;
        let size = u64::from_le_bytes(sh[32..40].try_into().expect("u64")) as usize;
        let link = u32::from_le_bytes(sh[40..44].try_into().expect("u32"));
        let info = u32::from_le_bytes(sh[44..48].try_into().expect("u32"));
        let align = u64::from_le_bytes(sh[48..56].try_into().expect("u64")) as usize;
        let entsize = u64::from_le_bytes(sh[56..64].try_into().expect("u64")) as usize;
        if kind == SHT_SYMTAB {
            symtab_idx = Some(idx);
        } else if kind == SHT_SYMTAB_SHNDX {
            shndx_idx = Some(idx);
        } else if kind == SHT_GROUP {
            has_groups = true;
        }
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
        let mut is_eh_frame = false;
        let mut is_init_array = kind == SHT_INIT_ARRAY || kind == SHT_PREINIT_ARRAY;
        let mut is_fini_array = kind == SHT_FINI_ARRAY;
        let mut priority = u32::MAX;
        if group.is_some() {
            let tail = shstrtab.get(name_off as usize..).unwrap_or(&[]);
            if !tail.is_empty() && tail[0] == b'.' && matches!(tail.get(1), Some(b'e' | b'i' | b'p' | b'f')) {
                let sec_name = read_cstr(shstrtab, name_off as usize).unwrap_or("");
                if sec_name == ".eh_frame" {
                    is_eh_frame = true;
                    if eh_frame_sec.is_none() {
                        eh_frame_sec = Some(idx as u32);
                    }
                } else if sec_name == ".init_array" || sec_name.starts_with(".init_array.") {
                    is_init_array = true;
                    if let Some(p) = sec_name.strip_prefix(".init_array.") {
                        priority = p.parse::<u32>().unwrap_or(u32::MAX);
                    }
                } else if sec_name == ".preinit_array" || sec_name.starts_with(".preinit_array.") {
                    is_init_array = true;
                    priority = 0;
                } else if sec_name == ".fini_array" || sec_name.starts_with(".fini_array.") {
                    is_fini_array = true;
                    if let Some(p) = sec_name.strip_prefix(".fini_array.") {
                        priority = p.parse::<u32>().unwrap_or(u32::MAX);
                    }
                }
            }
        }
        scratch.sections.push(ParsedSection {
            name_off,
            kind,
            flags,
            offset,
            size,
            link,
            info,
            align,
            entsize,
            group,
            is_eh_frame,
            is_init_array,
            is_fini_array,
            priority,
        });
    }
    let mut strtab_slice: &'a [u8] = &[];
    let mut first_global = 0usize;
    let mut has_common = false;
    let mut has_abs = false;
    if let Some(st_idx) = symtab_idx {
        let symtab = scratch.sections[st_idx];
        first_global = symtab.info as usize;
        let strtab_sec = scratch
            .sections
            .get(symtab.link as usize)
            .ok_or_else(|| elf_err("missing strtab for symtab"))?;
        let str_end = strtab_sec
            .offset
            .checked_add(strtab_sec.size)
            .ok_or_else(|| elf_err("strtab overflow"))?;
        strtab_slice = data
            .get(strtab_sec.offset..str_end)
            .ok_or_else(|| elf_err("strtab out of bounds"))?;
        let shndx_off = shndx_idx.and_then(|i| {
            let s = scratch.sections[i];
            (s.link as usize == st_idx).then_some(s.offset)
        });
        let count = symtab.size / 24;
        let sym_end = symtab.offset.checked_add(count * 24).ok_or_else(|| elf_err("symtab overflow"))?;
        let sym_bytes = data.get(symtab.offset..sym_end).ok_or_else(|| elf_err("truncated ELF symtab"))?;
        scratch.symbols.reserve(count);
        let mut bad_first_global = false;
        for (i, chunk) in sym_bytes.as_chunks::<24>().0.iter().enumerate() {
            let st_name = u32::from_le_bytes(chunk[0..4].try_into().expect("u32"));
            let st_info = chunk[4];
            let raw_shndx = u16::from_le_bytes(chunk[6..8].try_into().expect("u16"));
            let value = u64::from_le_bytes(chunk[8..16].try_into().expect("u64"));
            let size = u64::from_le_bytes(chunk[16..24].try_into().expect("u64"));
            let shndx = if u32::from(raw_shndx) == SHN_XINDEX {
                let base = shndx_off.ok_or_else(|| elf_err("SHN_XINDEX without SHT_SYMTAB_SHNDX"))?;
                read_u32(data, base + i * 4)?
            } else {
                u32::from(raw_shndx)
            };
            if shndx == SHN_COMMON {
                has_common = true;
            } else if shndx == SHN_ABS {
                has_abs = true;
            }
            let bind = st_info >> 4;
            let kind = st_info & 0x0f;
            if i < first_global && bind != STB_LOCAL {
                bad_first_global = true;
            }
            let name_len = if st_name == 0 || (bind == STB_LOCAL && kind != STT_FUNC) {
                0
            } else {
                let s = read_cstr(strtab_slice, st_name as usize).unwrap_or("");
                s.len() as u32
            };
            scratch.symbols.push(CompactSym {
                name_off: st_name,
                name_len,
                bind,
                kind,
                shndx,
                value,
                size,
            });
        }
        first_global = if bad_first_global { 0 } else { first_global.min(count) };
    }
    if has_groups {
        for sec in &scratch.sections {
            if sec.kind != SHT_GROUP || sec.size < 4 {
                continue;
            }
            if sec.offset.checked_add(sec.size).is_none_or(|end| end > data.len()) {
                return Err(elf_err("group section out of bounds"));
            }
            let flags = read_u32(data, sec.offset)?;
            let (sig_off, sig_len) = scratch.symbols.get(sec.info as usize).map_or((0, 0), |s| {
                if s.name_len > 0 || s.name_off == 0 {
                    (s.name_off, s.name_len)
                } else {
                    let n = read_cstr(strtab_slice, s.name_off as usize).unwrap_or("");
                    (s.name_off, n.len() as u32)
                }
            });
            let word_count = sec.size / 4;
            let mut members = Vec::with_capacity(word_count.saturating_sub(1));
            for w in 1..word_count {
                members.push(read_u32(data, sec.offset + w * 4)? as usize);
            }
            scratch.groups.push(CompactGroup {
                sig_off,
                sig_len,
                is_comdat: (flags & GRP_COMDAT) != 0,
                members,
            });
        }
    }
    for (sec_idx, sec) in scratch.sections.iter().enumerate() {
        if sec.kind != SHT_RELA {
            continue;
        }
        let target_section = sec.info as usize;
        if scratch.sections.get(target_section).and_then(|s| s.group).is_none() {
            continue;
        }
        if sec.offset.checked_add(sec.size).is_none_or(|end| end > data.len()) {
            return Err(elf_err("rela section out of bounds"));
        }
        scratch.rela_secs.push(sec_idx as u32);
        if scratch.rela_for_sec[target_section] == u32::MAX {
            scratch.rela_for_sec[target_section] = sec_idx as u32;
        } else {
            scratch.extra_rela_secs.push((target_section as u32, sec_idx as u32));
        }
    }
    Ok(CompactParseMeta {
        first_global,
        strtab: strtab_slice,
        has_common,
        has_abs,
        eh_frame_sec,
    })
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

#[inline]
fn for_each_rela_in_slice<E>(data: &[u8], sec: &ParsedSection, mut f: impl FnMut(ParsedRela) -> Result<(), E>) -> Result<(), E> {
    let count = sec.size / 24;
    let slice = &data[sec.offset..sec.offset + count * 24];
    for chunk in slice.as_chunks::<24>().0 {
        let offset = u64::from_le_bytes(chunk[0..8].try_into().expect("u64")) as usize;
        let info = u64::from_le_bytes(chunk[8..16].try_into().expect("u64"));
        let addend = i64::from_le_bytes(chunk[16..24].try_into().expect("i64"));
        f(ParsedRela {
            offset,
            sym_idx: (info >> 32) as usize,
            r_type: (info & 0xffff_ffff) as u32,
            addend,
        })?;
    }
    Ok(())
}

pub(crate) struct LoadUnit<'a> {
    pub bytes: &'a [u8],
    pub parsed: ParsedRef<'a>,
    pub live_secs: Option<&'a [u32]>,
}

#[inline]
fn symbol_live_gen(sym: &ParsedSymbol<'_>, live_gen: &[u32], cur_gen: u32) -> bool {
    if sym.shndx == SHN_UNDEF || sym.shndx >= SHN_LORESERVE {
        return true;
    }
    live_gen.get(sym.shndx as usize).copied().unwrap_or(0) == cur_gen
}

fn write_dead_frame_pointer(r_type: u32, write_place: usize) {
    match r_type {
        R_X86_64_32 | R_X86_64_32S | R_X86_64_PC32 | R_X86_64_PLT32 => unsafe {
            std::ptr::write_bytes(write_place as *mut u8, 0, 4);
        },
        _ => unsafe {
            std::ptr::write_bytes(write_place as *mut u8, 0, 8);
        },
    }
}

struct PatchTable {
    slot_base: *mut usize,
    stub_base: usize,
    slots: OwnedSymTable<usize>,
    used: usize,
    cap: usize,
}

unsafe impl Send for PatchTable {}
unsafe impl Sync for PatchTable {}

impl PatchTable {
    fn new(arena: &mut Arena, cap: usize) -> Result<PatchTable, JitError> {
        let cap = cap.max(64);
        let slot_ptr = arena.alloc_rw_bump(cap * std::mem::size_of::<usize>(), 8)?;
        let slot_base = slot_ptr as *mut usize;
        let stub_base: usize = arena.emit_code(cap * PLT_STUB_BYTES, 16, |stub_slice, base| {
            for idx in 0..cap {
                let slot_addr = unsafe { slot_base.add(idx) } as usize;
                let stub_addr = base + idx * PLT_STUB_BYTES;
                write_plt_stub(
                    &mut stub_slice[idx * PLT_STUB_BYTES..(idx + 1) * PLT_STUB_BYTES],
                    stub_addr,
                    slot_addr,
                );
            }
            Ok::<(), JitError>(())
        })?;
        Ok(PatchTable {
            slot_base,
            stub_base,
            slots: OwnedSymTable::with_capacity(cap, cap * 24),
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
        self.slots.insert(name, idx);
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
    foreign_std_eh: Option<crate::eh::ForeignStdEh>,
    custom_symbols: BTreeMap<String, usize>,
    patch_table: Option<PatchTable>,
    invoke_fn: extern "C" fn(*mut CallFrame),
    sym_table: OwnedSymTable<ElfSymbolInfo>,
    symbols_compat: OnceLock<BTreeMap<String, ElfSymbolInfo>>,
    stats: ElfStats,
    tls_engine_id: Option<u64>,
    tls_range: Option<(usize, usize)>,
    _tls_ext_names: Vec<CString>,
    requires_main_thread: bool,
}

unsafe impl Send for ElfModule {}
unsafe impl Sync for ElfModule {}

impl ElfModule {
    pub fn requires_main_thread(&self) -> bool {
        self.requires_main_thread
    }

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
        let mut defined: StrSet<'a> = StrSet::new();
        let mut worklist: Vec<&'a str> = Vec::with_capacity(64);
        for &root in entry_roots {
            worklist.push(root);
        }
        for &obj_bytes in objects {
            let obj = parse_elf(obj_bytes)?;
            for sym in &obj.symbols[obj.first_global..] {
                if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && !sym.name.is_empty() {
                    if sym.shndx != SHN_UNDEF {
                        defined.insert(sym.name);
                    } else {
                        worklist.push(sym.name);
                    }
                }
            }
            selected_bytes.push(obj_bytes);
            selected_parsed.push(obj);
        }
        let mut pulled: Vec<GrowableBitSet<usize>> = parsed_archives
            .iter()
            .map(|ar| GrowableBitSet::with_capacity(ar.members.len()))
            .collect();
        let mut w_head = 0usize;
        while w_head < worklist.len() {
            let sym_name = worklist[w_head];
            w_head += 1;
            if defined.contains(sym_name) || custom_symbols.contains_key(sym_name) {
                continue;
            }
            for (ar_idx, ar) in parsed_archives.iter_mut().enumerate() {
                if let Some(member_idx) = ar.lookup(sym_name) {
                    if pulled[ar_idx].insert(member_idx) {
                        let member_bytes = ar.members[member_idx].bytes;
                        if !is_relocatable_object(member_bytes) {
                            break;
                        }
                        let obj = parse_elf(member_bytes)?;
                        for sym in &obj.symbols[obj.first_global..] {
                            if matches!(sym.bind, STB_GLOBAL | STB_WEAK) && !sym.name.is_empty() {
                                if sym.shndx != SHN_UNDEF {
                                    defined.insert(sym.name);
                                } else {
                                    worklist.push(sym.name);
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
            .map(|(bytes, parsed)| LoadUnit {
                bytes,
                parsed: ParsedRef::Owned(parsed),
                live_secs: None,
            })
            .collect();
        Self::load_units_ext(&units, shared_lib_paths, custom_symbols, false)
    }

    pub fn load_objects(objects: &[&[u8]], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
        if objects.len() == 1 {
            return load_single_object_compact(objects[0], custom_symbols, false);
        }
        let mut parsed = Vec::with_capacity(objects.len());
        for obj_bytes in objects {
            parsed.push(parse_elf(obj_bytes)?);
        }
        let units: Vec<LoadUnit<'_>> = objects
            .iter()
            .zip(&parsed)
            .map(|(bytes, parsed)| LoadUnit {
                bytes,
                parsed: ParsedRef::Owned(parsed),
                live_secs: None,
            })
            .collect();
        Self::load_units_ext(&units, &[], custom_symbols, false)
    }

    pub fn load_patchable(objects: &[&[u8]], custom_symbols: &BTreeMap<String, usize>) -> Result<ElfModule, JitError> {
        if objects.len() == 1 {
            return load_single_object_compact(objects[0], custom_symbols, true);
        }
        let mut parsed = Vec::with_capacity(objects.len());
        for obj_bytes in objects {
            parsed.push(parse_elf(obj_bytes)?);
        }
        let units: Vec<LoadUnit<'_>> = objects
            .iter()
            .zip(&parsed)
            .map(|(bytes, parsed)| LoadUnit {
                bytes,
                parsed: ParsedRef::Owned(parsed),
                live_secs: None,
            })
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
        let mut foreign_std_eh = None;
        for path in shared_lib_paths {
            let s = path.to_str().ok_or_else(|| elf_err("non-utf8 shared library path"))?;
            let lib = SharedLib::open(s).map_err(elf_err)?;
            if foreign_std_eh.is_none() {
                foreign_std_eh = crate::eh::discover_foreign_std_eh(path, &lib);
            }
            shared_libs.push(lib);
        }
        let mut scratch_guard = LoadScratchGuard::take();
        let scratch = scratch_guard.get_mut();
        let mut total_secs = 0usize;
        for unit in units {
            scratch.unit_sec_base.push(total_secs);
            total_secs += unit.parsed.sections().len();
        }
        let live_gen = scratch.next_live_gen(total_secs);
        for (obj_idx, unit) in units.iter().enumerate() {
            let base = scratch.unit_sec_base[obj_idx];
            let secs = unit.parsed.sections();
            if let Some(live_list) = unit.live_secs {
                let span_start = scratch.sparse_live.len();
                for &sec_u32 in live_list {
                    let i = sec_u32 as usize;
                    if i < secs.len() && secs[i].group.is_some() && scratch.live_gen[base + i] != live_gen {
                        scratch.live_gen[base + i] = live_gen;
                        scratch.sparse_live.push(sec_u32);
                    }
                }
                if let Some(eh) = unit.parsed.eh_frame_sec() {
                    let i = eh as usize;
                    if i < secs.len() && secs[i].group.is_some() && scratch.live_gen[base + i] != live_gen {
                        scratch.live_gen[base + i] = live_gen;
                        scratch.sparse_live.push(eh);
                    }
                }
                scratch.sparse_live_span.push((span_start, scratch.sparse_live.len()));
            } else {
                for (i, sec) in secs.iter().enumerate() {
                    if sec.group.is_some() {
                        scratch.live_gen[base + i] = live_gen;
                    }
                }
                scratch.sparse_live_span.push((usize::MAX, 0));
            }
        }
        let mut comdat_discarded_count = 0usize;
        if units.len() > 1 && units.iter().any(|u| u.parsed.has_groups()) {
            let mut seen: StrSet<'a> = StrSet::new();
            for (obj_idx, unit) in units.iter().enumerate() {
                let base = scratch.unit_sec_base[obj_idx];
                let n = unit.parsed.sections().len();
                let all_live = unit.live_secs.is_none();
                unit.parsed.for_each_comdat_group(|sig, members| {
                    let any_live = all_live || members.iter().any(|&m| m < n && scratch.live_gen[base + m] == live_gen);
                    if !any_live {
                        return;
                    }
                    if !seen.insert(sig) {
                        for &member in members {
                            if member < n && scratch.live_gen[base + member] == live_gen {
                                scratch.live_gen[base + member] = 0;
                                comdat_discarded_count += 1;
                            }
                        }
                    }
                });
            }
        }
        for (obj_idx, unit) in units.iter().enumerate() {
            let obj = &unit.parsed;
            let Some(eh_u32) = obj.eh_frame_sec() else { continue };
            let eh_idx = eh_u32 as usize;
            let base = scratch.unit_sec_base[obj_idx];
            let secs = obj.sections();
            if eh_idx >= secs.len() || scratch.live_gen[base + eh_idx] != live_gen {
                continue;
            }
            let eh_sec = &secs[eh_idx];
            let data = unit.bytes.get(eh_sec.offset..eh_sec.offset + eh_sec.size).unwrap_or(&[]);
            if data.len() < 4 {
                scratch.live_gen[base + eh_idx] = 0;
                continue;
            }
            let mut has_ext64 = false;
            let mut pos = 0usize;
            while pos + 4 <= data.len() {
                let len = u32::from_le_bytes(data[pos..pos + 4].try_into().expect("u32")) as usize;
                if len == 0 {
                    break;
                }
                if len == 0xffff_ffff || pos + 4 + len > data.len() {
                    has_ext64 = true;
                    break;
                }
                pos += 4 + len;
            }
            if has_ext64 {
                continue;
            }
            let LoadScratch {
                live_gen: flat_live,
                eh_relas,
                live_fdes,
                needed_cies,
                cie_spans,
                cie_new_off,
                filtered_eh_bytes,
                filtered_eh_relas,
                filtered_eh_entries,
                ..
            } = scratch;
            let n = secs.len();
            let obj_live = &flat_live[base..base + n];
            eh_relas.clear();
            let _ = obj.for_each_section_rela(unit.bytes, eh_idx, |r| {
                if r.r_type != R_X86_64_NONE {
                    eh_relas.push(r);
                }
                Ok::<(), JitError>(())
            });
            if eh_relas.len() > 1 && !eh_relas.is_sorted_by_key(|r| r.offset) {
                eh_relas.sort_unstable_by_key(|r| r.offset);
            }
            live_fdes.clear();
            needed_cies.clear();
            cie_spans.clear();
            let mut rela_cursor = 0usize;
            let mut scan = 0usize;
            while scan + 8 <= data.len() {
                let len = u32::from_le_bytes(data[scan..scan + 4].try_into().expect("u32")) as usize;
                if len == 0 {
                    break;
                }
                let end = scan + 4 + len;
                if end > data.len() {
                    break;
                }
                let cie_id = u32::from_le_bytes(data[scan + 4..scan + 8].try_into().expect("u32")) as usize;
                while rela_cursor < eh_relas.len() && eh_relas[rela_cursor].offset < scan {
                    rela_cursor += 1;
                }
                let r_start = rela_cursor;
                while rela_cursor < eh_relas.len() && eh_relas[rela_cursor].offset < end {
                    rela_cursor += 1;
                }
                let r_end = rela_cursor;
                if cie_id == 0 {
                    cie_spans.push((scan, end, r_start, r_end));
                } else {
                    let cie_pos = (scan + 4).wrapping_sub(cie_id);
                    let pc_live = eh_relas[r_start..r_end]
                        .iter()
                        .find(|r| r.offset == scan + 8)
                        .and_then(|r| obj.sym_at(r.sym_idx))
                        .is_some_and(|sym| {
                            sym.shndx != SHN_UNDEF
                                && (sym.shndx >= SHN_LORESERVE || obj_live.get(sym.shndx as usize).copied().unwrap_or(0) == live_gen)
                        });
                    if pc_live {
                        live_fdes.push((scan, end, cie_pos, r_start, r_end));
                        if !needed_cies.contains(&cie_pos) {
                            needed_cies.push(cie_pos);
                        }
                    }
                }
                scan = end;
            }
            flat_live[base + eh_idx] = 0;
            if live_fdes.is_empty() {
                continue;
            }
            let bytes_start = filtered_eh_bytes.len();
            let relas_start = filtered_eh_relas.len();
            cie_new_off.clear();
            for &(cie_pos, cie_end, r_start, r_end) in cie_spans.iter() {
                if needed_cies.contains(&cie_pos) {
                    let new_off = filtered_eh_bytes.len() - bytes_start;
                    cie_new_off.push((cie_pos, new_off));
                    filtered_eh_bytes.extend_from_slice(&data[cie_pos..cie_end]);
                    for &r in &eh_relas[r_start..r_end] {
                        filtered_eh_relas.push((new_off + (r.offset - cie_pos), r));
                    }
                }
            }
            for &(fde_pos, fde_end, cie_pos, r_start, r_end) in live_fdes.iter() {
                let Some(&(_, new_cie)) = cie_new_off.iter().find(|&&(old, _)| old == cie_pos) else {
                    continue;
                };
                let new_fde = filtered_eh_bytes.len() - bytes_start;
                filtered_eh_bytes.extend_from_slice(&data[fde_pos..fde_end]);
                let new_cie_id = ((new_fde + 4) - new_cie) as u32;
                let dst = bytes_start + new_fde + 4;
                filtered_eh_bytes[dst..dst + 4].copy_from_slice(&new_cie_id.to_le_bytes());
                for &r in &eh_relas[r_start..r_end] {
                    filtered_eh_relas.push((new_fde + (r.offset - fde_pos), r));
                }
            }
            filtered_eh_bytes.extend_from_slice(&0u32.to_le_bytes());
            let bytes_len = filtered_eh_bytes.len() - bytes_start;
            let relas_end = filtered_eh_relas.len();
            filtered_eh_entries.push(FilteredEhEntry {
                obj_idx,
                sec_idx: eh_idx,
                bytes_start,
                bytes_len,
                relas_start,
                relas_end,
                ro_off: 0,
            });
        }
        let invoke_code = cached_invoke_trampoline();
        let mut rx_size = align_up(invoke_code.len(), 16);
        let mut ro_size = 0usize;
        let mut rw_size = 0usize;
        let mut tls_size = 0usize;
        let mut got_need = 0usize;
        let mut plt_need = 0usize;
        let mut tls_desc_need = 0usize;
        let mut has_tls = false;
        let mut has_tpoff32 = false;
        let has_common = units.iter().any(|u| u.parsed.has_common());
        let mut sections_loaded = 0usize;
        for (obj_idx, unit) in units.iter().enumerate() {
            let base = scratch.unit_sec_base[obj_idx];
            let obj = &unit.parsed;
            let raw = unit.bytes;
            let secs = obj.sections();
            let (sp_start, sp_end) = scratch.sparse_live_span[obj_idx];
            let mut count_rela = |rela: ParsedRela| -> Result<(), JitError> {
                match rela.r_type {
                    R_X86_64_GOTPCREL
                    | R_X86_64_GOTPCRELX
                    | R_X86_64_REX_GOTPCRELX
                    | R_X86_64_GOTPCREL64
                    | R_X86_64_GOT32
                    | R_X86_64_GOT64 => got_need += 1,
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
                Ok(())
            };
            if sp_start != usize::MAX {
                for sp_i in sp_start..sp_end {
                    let sec_idx = scratch.sparse_live[sp_i] as usize;
                    if scratch.live_gen[base + sec_idx] != live_gen {
                        continue;
                    }
                    let _ = obj.for_each_section_rela(raw, sec_idx, &mut count_rela);
                }
                drop(count_rela);
                for sp_i in sp_start..sp_end {
                    let sec_idx = scratch.sparse_live[sp_i] as usize;
                    if scratch.live_gen[base + sec_idx] != live_gen {
                        continue;
                    }
                    let sec = &secs[sec_idx];
                    let Some(group) = sec.group else { continue };
                    sections_loaded += 1;
                    match group {
                        PermGroup::Rx => {
                            rx_size = align_up(rx_size, sec.align);
                            scratch.section_offsets[base + sec_idx] = rx_size;
                            rx_size += sec.size.max(1);
                        }
                        PermGroup::Ro => {
                            ro_size = align_up(ro_size, sec.align);
                            scratch.section_offsets[base + sec_idx] = ro_size;
                            let extra = if sec.is_eh_frame { 4 } else { 0 };
                            ro_size += sec.size.max(1) + extra;
                        }
                        PermGroup::Rw => {
                            rw_size = align_up(rw_size, sec.align);
                            scratch.section_offsets[base + sec_idx] = rw_size;
                            rw_size += sec.size.max(1);
                        }
                        PermGroup::Tls => {
                            has_tls = true;
                            tls_size = align_up(tls_size, sec.align);
                            scratch.section_offsets[base + sec_idx] = tls_size;
                            tls_size += sec.size.max(1);
                        }
                    }
                }
            } else {
                for &rela_sec_idx in obj.rela_secs() {
                    let target_sec = secs[rela_sec_idx as usize].info as usize;
                    if scratch.live_gen[base + target_sec] != live_gen {
                        continue;
                    }
                    let _ = obj.for_each_rela_in_sec(raw, rela_sec_idx as usize, &mut count_rela);
                }
                drop(count_rela);
                for (sec_idx, sec) in secs.iter().enumerate() {
                    let Some(group) = sec.group else { continue };
                    if scratch.live_gen[base + sec_idx] != live_gen {
                        continue;
                    }
                    sections_loaded += 1;
                    match group {
                        PermGroup::Rx => {
                            rx_size = align_up(rx_size, sec.align);
                            scratch.section_offsets[base + sec_idx] = rx_size;
                            rx_size += sec.size.max(1);
                        }
                        PermGroup::Ro => {
                            ro_size = align_up(ro_size, sec.align);
                            scratch.section_offsets[base + sec_idx] = ro_size;
                            let extra = if sec.is_eh_frame { 4 } else { 0 };
                            ro_size += sec.size.max(1) + extra;
                        }
                        PermGroup::Rw => {
                            rw_size = align_up(rw_size, sec.align);
                            scratch.section_offsets[base + sec_idx] = rw_size;
                            rw_size += sec.size.max(1);
                        }
                        PermGroup::Tls => {
                            has_tls = true;
                            tls_size = align_up(tls_size, sec.align);
                            scratch.section_offsets[base + sec_idx] = tls_size;
                            tls_size += sec.size.max(1);
                        }
                    }
                }
            }
        }
        for entry in &mut scratch.filtered_eh_entries {
            for &(_, rela) in &scratch.filtered_eh_relas[entry.relas_start..entry.relas_end] {
                match rela.r_type {
                    R_X86_64_GOTPCREL
                    | R_X86_64_GOTPCRELX
                    | R_X86_64_REX_GOTPCRELX
                    | R_X86_64_GOTPCREL64
                    | R_X86_64_GOT32
                    | R_X86_64_GOT64 => got_need += 1,
                    R_X86_64_PLT32 | R_X86_64_PC32 => {
                        plt_need += 1;
                        got_need += 1;
                    }
                    _ => {}
                }
            }
            ro_size = align_up(ro_size, 8);
            entry.ro_off = ro_size;
            ro_size += entry.bytes_len;
            sections_loaded += 1;
        }
        let mut common_offsets: BTreeMap<&'a str, (usize, u64)> = BTreeMap::new();
        if has_common {
            let mut strong_defined: BTreeSet<&'a str> = BTreeSet::new();
            for (obj_idx, unit) in units.iter().enumerate() {
                let obj = &unit.parsed;
                let base = scratch.unit_sec_base[obj_idx];
                let live_slice = &scratch.live_gen[base..base + obj.sections().len()];
                for sym_idx in obj.first_global()..obj.symbols_len() {
                    let Some(sym) = obj.sym_at(sym_idx) else { continue };
                    if !symbol_live_gen(&sym, live_slice, live_gen) {
                        continue;
                    }
                    if sym.bind == STB_GLOBAL && sym.shndx != SHN_UNDEF && sym.shndx != SHN_COMMON && !sym.name.is_empty() {
                        strong_defined.insert(sym.name);
                    }
                }
            }
            let mut common_specs: BTreeMap<&'a str, (usize, u64)> = BTreeMap::new();
            for unit in units {
                let obj = &unit.parsed;
                if !obj.has_common() {
                    continue;
                }
                for sym_idx in 0..obj.symbols_len() {
                    let Some(sym) = obj.sym_at(sym_idx) else { continue };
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
        let dual_mode = false;
        let (mut arena, rx_ptr, rx_aligned, ro_region, rw_ptr, rw_delta) = if dual_mode {
            let rx_part = align_up(rx_total.max(1), 16);
            let ro_part = align_up(ro_size, 16);
            let got_part = align_up(rw_size.max(1), 16);
            let (arena, slab_rw, slab_rx) = Arena::from_dual_slab(rx_part + ro_part + got_part)?;
            let ro_reg = if ro_size > 0 {
                Some((unsafe { slab_rw.add(rx_part) }, ro_part))
            } else {
                None
            };
            let rw_p = unsafe { slab_rw.add(rx_part + ro_part) };
            let delta = (slab_rw as usize).wrapping_sub(slab_rx);
            (arena, slab_rw, rx_part, ro_reg, rw_p, delta)
        } else {
            let mut arena = if patchable {
                Arena::reserve(ARENA_BYTES_DEFAULT)?
            } else {
                let page = page_bytes();
                let rx_pages = rx_total.max(1).next_multiple_of(page);
                let ro_pages = if ro_size > 0 { ro_size.next_multiple_of(page) } else { 0 };
                let rw_pages = rw_size.max(1).next_multiple_of(page);
                let tls_pages = if tls_size > 0 && !has_tpoff32 {
                    tls_size.next_multiple_of(page)
                } else {
                    0
                };
                Arena::reserve_rw(rx_pages + ro_pages + rw_pages + tls_pages)?
            };
            let (rx_p, rx_al) = arena.alloc_rw(rx_total.max(1))?;
            let ro_reg = if ro_size > 0 { Some(arena.alloc_rw(ro_size)?) } else { None };
            let (rw_p, _) = arena.alloc_rw(rw_size.max(1))?;
            (arena, rx_p, rx_al, ro_reg, rw_p, 0usize)
        };
        let plt_ptr = unsafe { rx_ptr.add(plt_off) };
        let got_ptr = unsafe { rw_ptr.add(got_off) };
        let tp = nanorust_sys::thread_pointer();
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
        let invoke_fn: extern "C" fn(*mut CallFrame) = unsafe { std::mem::transmute((rx_ptr as usize).wrapping_sub(rw_delta)) };
        let mut code_bytes = 0usize;
        let mut data_bytes = 0usize;
        for (obj_idx, unit) in units.iter().enumerate() {
            let base = scratch.unit_sec_base[obj_idx];
            let secs = unit.parsed.sections();
            let raw = unit.bytes;
            let (sp_start, sp_end) = scratch.sparse_live_span[obj_idx];
            let mut copy_sec = |sec_idx: usize| {
                if scratch.live_gen[base + sec_idx] != live_gen {
                    return;
                }
                let sec = &secs[sec_idx];
                let Some(group) = sec.group else { return };
                let off = scratch.section_offsets[base + sec_idx];
                let dst = match group {
                    PermGroup::Rx => {
                        code_bytes += sec.size;
                        unsafe { rx_ptr.add(off) }
                    }
                    PermGroup::Ro => {
                        data_bytes += sec.size;
                        let ptr = unsafe { ro_region.expect("ro region").0.add(off) };
                        if sec.is_eh_frame && sec.size >= 4 {
                            scratch.eh_sections.push(((ptr as usize).wrapping_sub(rw_delta), sec.size + 4));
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
                if sec.size > 0 {
                    if sec.kind != SHT_NOBITS {
                        unsafe {
                            std::ptr::copy_nonoverlapping(raw.as_ptr().add(sec.offset), dst, sec.size);
                        }
                    } else {
                        unsafe {
                            std::ptr::write_bytes(dst, 0, sec.size);
                        }
                    }
                }
                if sec.is_eh_frame && sec.size >= 4 {
                    unsafe {
                        std::ptr::write_bytes(dst.add(sec.size), 0, 4);
                    }
                }
                let exec_addr = if matches!(group, PermGroup::Rw | PermGroup::Tls) {
                    dst as usize
                } else {
                    (dst as usize).wrapping_sub(rw_delta)
                };
                scratch.section_addrs[base + sec_idx] = exec_addr;
                if sec.is_init_array && sec.size > 0 {
                    scratch.init_arrays.push((sec.priority, obj_idx, sec_idx, exec_addr, sec.size));
                }
                if sec.is_fini_array && sec.size > 0 {
                    scratch.fini_arrays.push((sec.priority, obj_idx, sec_idx, exec_addr, sec.size));
                }
            };
            if sp_start != usize::MAX {
                let mut sp_i = sp_start;
                while sp_i < sp_end {
                    copy_sec(scratch.sparse_live[sp_i] as usize);
                    sp_i += 1;
                }
            } else {
                for sec_idx in 0..secs.len() {
                    copy_sec(sec_idx);
                }
            }
        }
        if !scratch.filtered_eh_entries.is_empty() {
            let ro_base = ro_region.expect("ro region").0;
            for entry in &scratch.filtered_eh_entries {
                let dst = unsafe { ro_base.add(entry.ro_off) };
                let src = &scratch.filtered_eh_bytes[entry.bytes_start..entry.bytes_start + entry.bytes_len];
                unsafe {
                    std::ptr::copy_nonoverlapping(src.as_ptr(), dst, src.len());
                }
                data_bytes += src.len();
                scratch.eh_sections.push(((dst as usize).wrapping_sub(rw_delta), src.len()));
            }
        }
        let rw_base = rw_ptr as usize;
        let sym_cap_hint: usize = units
            .iter()
            .enumerate()
            .map(|(obj_idx, unit)| {
                let (sp_start, sp_end) = scratch.sparse_live_span[obj_idx];
                if sp_start != usize::MAX {
                    (sp_end - sp_start).saturating_mul(2)
                } else {
                    unit.parsed.symbols_len() / 2
                }
            })
            .sum();
        let mut global_symbols: StrMap<'a, (ElfSymbolInfo, u8)> = StrMap::with_capacity(sym_cap_hint + 16);
        for (&name, &(off, size)) in &common_offsets {
            if size > 0 {
                unsafe {
                    std::ptr::write_bytes(rw_ptr.add(off), 0, size as usize);
                }
            }
            global_symbols.insert(
                name,
                (
                    ElfSymbolInfo {
                        addr: rw_base + off,
                        size,
                        is_func: false,
                        is_global: true,
                    },
                    0,
                ),
            );
        }
        let mut global_func_count = 0usize;
        for (obj_idx, unit) in units.iter().enumerate() {
            let obj = &unit.parsed;
            let base = scratch.unit_sec_base[obj_idx];
            let n = obj.sections().len();
            let live_slice = &scratch.live_gen[base..base + n];
            let sec_addrs = &scratch.section_addrs[base..base + n];
            let (sp_start, sp_end) = scratch.sparse_live_span[obj_idx];
            let mut register_sym = |sym: ParsedSymbol<'a>| -> Result<(), JitError> {
                if (sym.bind != STB_GLOBAL && sym.bind != STB_WEAK)
                    || sym.shndx == SHN_UNDEF
                    || sym.shndx == SHN_COMMON
                    || sym.name.is_empty()
                {
                    return Ok(());
                }
                if !symbol_live_gen(&sym, live_slice, live_gen) {
                    return Ok(());
                }
                let rank = if sym.bind == STB_GLOBAL { 2u8 } else { 1u8 };
                let existing = global_symbols.get(sym.name).map(|&(_, r)| r);
                if let Some(existing_rank) = existing
                    && (existing_rank >= 2 || (existing_rank == 1 && rank == 1))
                {
                    return Ok(());
                }
                let addr = if sym.shndx == SHN_ABS {
                    sym.value as usize
                } else {
                    let sbase = *sec_addrs
                        .get(sym.shndx as usize)
                        .ok_or_else(|| elf_err("symbol section index out of bounds"))?;
                    sbase.wrapping_add(sym.value as usize)
                };
                if sym.kind == STT_FUNC && existing.is_none_or(|r| r == 0) {
                    global_func_count += 1;
                }
                global_symbols.insert(
                    sym.name,
                    (
                        ElfSymbolInfo {
                            addr,
                            size: sym.size,
                            is_func: sym.kind == STT_FUNC,
                            is_global: true,
                        },
                        rank,
                    ),
                );
                Ok(())
            };
            if sp_start != usize::MAX && obj.sec_global_syms(0).is_some() {
                for &sec_u32 in &scratch.sparse_live[sp_start..sp_end] {
                    let sec_idx = sec_u32 as usize;
                    if live_slice[sec_idx] != live_gen {
                        continue;
                    }
                    if let Some(syms) = obj.sec_global_syms(sec_idx) {
                        for &sym_idx in syms {
                            if let Some(sym) = obj.sym_at(sym_idx as usize) {
                                register_sym(sym)?;
                            }
                        }
                    }
                }
                if obj.has_abs() {
                    for sym_idx in obj.first_global()..obj.symbols_len() {
                        if let Some(sym) = obj.sym_at(sym_idx)
                            && sym.shndx == SHN_ABS
                        {
                            register_sym(sym)?;
                        }
                    }
                }
            } else {
                for sym_idx in obj.first_global()..obj.symbols_len() {
                    if let Some(sym) = obj.sym_at(sym_idx) {
                        register_sym(sym)?;
                    }
                }
            }
        }
        let mut patch_table = if patchable {
            let pt = PatchTable::new(&mut arena, (global_func_count * 2 + 128).max(256))?;
            arena.prewarm_patch_slab()?;
            Some(pt)
        } else {
            None
        };
        if let Some(pt) = &mut patch_table {
            let mut patched_globals: Vec<(&'a str, ElfSymbolInfo, u8)> = Vec::with_capacity(global_func_count);
            for (name, &(info, rank)) in global_symbols.iter() {
                if info.is_func {
                    let stub_addr = pt.alloc_or_update(name, info.addr)?;
                    let mut updated = info;
                    updated.addr = stub_addr;
                    patched_globals.push((name, updated, rank));
                }
            }
            for (name, updated, rank) in patched_globals {
                global_symbols.insert(name, (updated, rank));
            }
            for (obj_idx, unit) in units.iter().enumerate() {
                let obj = &unit.parsed;
                let base = scratch.unit_sec_base[obj_idx];
                let n = obj.sections().len();
                let (sp_start, sp_end) = scratch.sparse_live_span[obj_idx];
                let mut map_stub = |sym: ParsedSymbol<'a>| {
                    if matches!(sym.bind, STB_GLOBAL | STB_WEAK)
                        && sym.kind == STT_FUNC
                        && sym.value == 0
                        && sym.shndx != SHN_UNDEF
                        && sym.shndx < SHN_LORESERVE
                        && symbol_live_gen(&sym, &scratch.live_gen[base..base + n], live_gen)
                        && let Some(&(info, _)) = global_symbols.get(sym.name)
                    {
                        let flat = base + sym.shndx as usize;
                        scratch.sec_to_stub[flat] = info.addr;
                        scratch.sec_stub_gen[flat] = live_gen;
                    }
                };
                if sp_start != usize::MAX && obj.sec_global_syms(0).is_some() {
                    for &sec_u32 in &scratch.sparse_live[sp_start..sp_end] {
                        let sec_idx = sec_u32 as usize;
                        if let Some(syms) = obj.sec_global_syms(sec_idx) {
                            for &sym_idx in syms {
                                if let Some(sym) = obj.sym_at(sym_idx as usize) {
                                    map_stub(sym);
                                }
                            }
                        }
                    }
                } else {
                    for sym_idx in obj.first_global()..obj.symbols_len() {
                        if let Some(sym) = obj.sym_at(sym_idx) {
                            map_stub(sym);
                        }
                    }
                }
            }
        }
        let mut ext_cache: StrMap<'a, usize> = StrMap::new();
        let tls_engine_id = has_tls.then(|| NEXT_ELF_TLS_ID.fetch_add(1, Ordering::Relaxed));
        let mut tls_map: BTreeMap<(usize, usize, bool), usize> = BTreeMap::new();
        let mut tls_ext_names: Vec<CString> = Vec::new();
        let mut tls_ld_desc: Option<usize> = None;
        let mut got_used = 0usize;
        let mut plt_used = 0usize;
        let mut tls_used = 0usize;
        let mut relocs_applied = 0usize;
        let mut uses_local_tpoff = false;
        let got_base_addr = got_ptr as usize;

        let mut alloc_got_word = |word: usize| -> usize {
            let slot_ptr = unsafe { (got_ptr as *mut usize).add(got_used) };
            unsafe { slot_ptr.write(word) };
            got_used += 1;
            slot_ptr as usize
        };

        for (obj_idx, unit) in units.iter().enumerate() {
            let obj = &unit.parsed;
            let raw = unit.bytes;
            let base = scratch.unit_sec_base[obj_idx];
            let secs = obj.sections();
            let n = secs.len();
            let cur_sym_gen = scratch.next_sym_gen(obj.symbols_len());
            let (sp_start, sp_end) = scratch.sparse_live_span[obj_idx];
            let LoadScratch {
                live_gen: flat_live,
                section_addrs: flat_addrs,
                sym_cache,
                sym_gen,
                got_map,
                tpoff_got_map,
                plt_map,
                sparse_live,
                sec_to_stub: flat_stubs,
                sec_stub_gen: flat_stub_gen,
                ..
            } = scratch;
            let obj_live = &flat_live[base..base + n];
            let obj_addrs = &flat_addrs[base..base + n];
            let obj_stubs = &flat_stubs[base..base + n];
            let obj_stub_gen = &flat_stub_gen[base..base + n];
            let mut apply_target_rela = |target_section: usize, rela: ParsedRela| -> Result<(), JitError> {
                let target_base = obj_addrs[target_section];
                let target_sec = &secs[target_section];
                if rela.r_type == R_X86_64_NONE {
                    return Ok(());
                }
                if rela.offset >= target_sec.size {
                    return Err(elf_err("relocation offset out of section bounds"));
                }
                let place = target_base + rela.offset;
                let write_place = if matches!(target_sec.group, Some(PermGroup::Rw | PermGroup::Tls)) {
                    place
                } else {
                    place.wrapping_add(rw_delta)
                };
                let sym = obj
                    .sym_at(rela.sym_idx)
                    .ok_or_else(|| elf_err("relocation symbol index out of bounds"))?;
                if target_sec.is_eh_frame
                    && !symbol_live_gen(&sym, obj_live, live_gen)
                    && !(sym.bind != STB_LOCAL && !sym.name.is_empty() && global_symbols.get(sym.name).is_some())
                {
                    write_dead_frame_pointer(rela.r_type, write_place);
                    relocs_applied += 1;
                    return Ok(());
                }
                let (mut sym_addr, is_external, tls_len) = if sym_gen[rela.sym_idx] == cur_sym_gen {
                    let cached = sym_cache[rela.sym_idx];
                    (cached.0, cached.2 == 2, cached.1)
                } else {
                    let resolved = if sym.name == "_GLOBAL_OFFSET_TABLE_" {
                        (got_base_addr, false, 0)
                    } else {
                        resolve_elf_symbol(
                            &sym,
                            obj_addrs,
                            secs,
                            |name| global_symbols.get(name).map(|&(info, _)| info),
                            custom_symbols,
                            &shared_libs,
                            &mut ext_cache,
                        )?
                    };
                    sym_gen[rela.sym_idx] = cur_sym_gen;
                    sym_cache[rela.sym_idx] = (resolved.0, resolved.2, if resolved.1 { 2 } else { 1 });
                    resolved
                };
                if patchable
                    && !target_sec.is_eh_frame
                    && sym.kind == STT_SECTION
                    && sym.shndx < SHN_LORESERVE
                    && matches!(rela.r_type, R_X86_64_PLT32 | R_X86_64_PC32)
                {
                    let sidx = sym.shndx as usize;
                    if sidx < n && obj_stub_gen[sidx] == live_gen {
                        let stub = obj_stubs[sidx];
                        if stub != 0 {
                            sym_addr = stub;
                        }
                    }
                }
                let mut get_got = |target_addr: usize| -> usize {
                    if let Some(&slot) = got_map.get(target_addr as u64) {
                        return slot;
                    }
                    let slot = alloc_got_word(target_addr);
                    got_map.insert(target_addr as u64, slot);
                    slot
                };
                let mut get_plt = |target_addr: usize| -> usize {
                    if let Some(&stub) = plt_map.get(target_addr as u64) {
                        return stub;
                    }
                    let got_slot = get_got(target_addr);
                    let stub_ptr = unsafe { plt_ptr.add(plt_used * PLT_STUB_BYTES) };
                    let stub_addr = (stub_ptr as usize).wrapping_sub(rw_delta);
                    let buf = unsafe { std::slice::from_raw_parts_mut(stub_ptr, PLT_STUB_BYTES) };
                    write_plt_stub(buf, stub_addr, got_slot);
                    plt_used += 1;
                    plt_map.insert(target_addr as u64, stub_addr);
                    stub_addr
                };
                match rela.r_type {
                    R_X86_64_64 => {
                        let val = (sym_addr as i64).wrapping_add(rela.addend) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 8);
                        }
                    }
                    R_X86_64_PC64 => {
                        let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 8);
                        }
                    }
                    R_X86_64_32 => {
                        let full = (sym_addr as i64).wrapping_add(rela.addend);
                        let val = u32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta: full,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
                        }
                    }
                    R_X86_64_32S => {
                        let full = (sym_addr as i64).wrapping_add(rela.addend);
                        let val = i32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta: full,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
                        }
                    }
                    R_X86_64_SIZE32 => {
                        let full = (sym.size as i64).wrapping_add(rela.addend);
                        let val = u32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta: full,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
                        }
                    }
                    R_X86_64_SIZE64 => {
                        let val = (sym.size as i64).wrapping_add(rela.addend) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 8);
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
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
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
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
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
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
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
                                let ext_handle = shared_libs
                                    .iter()
                                    .find_map(|lib| lib.dlsym(sym.name).map(|_| lib.handle()))
                                    .or_else(|| dlsym_default_handle(sym.name).map(|(_, handle)| handle));
                                if let Some(handle) = ext_handle
                                    && let Ok(c_name) = CString::new(sym.name)
                                {
                                    let name_ptr = c_name.as_ptr() as *const u8;
                                    tls_ext_names.push(c_name);
                                    TlsDesc {
                                        engine_id: eng_id,
                                        data_id,
                                        kind: TLS_KIND_EXTERNAL_DLSYM,
                                        init_len: 0,
                                        init_ptr: name_ptr,
                                        handle: handle.cast(),
                                    }
                                } else {
                                    let tpoff = (sym_addr as isize).wrapping_sub(tp as isize);
                                    TlsDesc {
                                        engine_id: 0,
                                        data_id: 0,
                                        kind: TLS_KIND_EXTERNAL_TPOFF,
                                        init_len: 0,
                                        init_ptr: tpoff as usize as *const u8,
                                        handle: std::ptr::null_mut(),
                                    }
                                }
                            } else {
                                TlsDesc {
                                    engine_id: eng_id,
                                    data_id,
                                    kind: TLS_KIND_LOCAL,
                                    init_len: tls_len as u32,
                                    init_ptr: sym_addr as *const u8,
                                    handle: std::ptr::null_mut(),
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
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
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
                                    kind: TLS_KIND_LOCAL,
                                    init_len: tls_size.max(1) as u32,
                                    init_ptr: tls_base as *const u8,
                                    handle: std::ptr::null_mut(),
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
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
                        }
                    }
                    R_X86_64_DTPOFF32 => {
                        let sym_off = (sym_addr.wrapping_sub(tls_base) as i64).wrapping_add(rela.addend);
                        let val = i32::try_from(sym_off).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta: sym_off,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
                        }
                    }
                    R_X86_64_DTPOFF64 => {
                        let val = (sym_addr.wrapping_sub(tls_base) as i64).wrapping_add(rela.addend) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 8);
                        }
                    }
                    R_X86_64_16 => {
                        let full = (sym_addr as i64).wrapping_add(rela.addend);
                        let val = u16::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta: full,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 2);
                        }
                    }
                    R_X86_64_PC16 => {
                        let delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        let val = i16::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 2);
                        }
                    }
                    R_X86_64_8 => {
                        let full = (sym_addr as i64).wrapping_add(rela.addend);
                        let val = u8::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta: full,
                        })?;
                        unsafe { *(write_place as *mut u8) = val };
                    }
                    R_X86_64_PC8 => {
                        let delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        let val = i8::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe { *(write_place as *mut u8) = val as u8 };
                    }
                    R_X86_64_GOTPCREL64 => {
                        let slot_addr = get_got(sym_addr);
                        let val = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 8);
                        }
                    }
                    R_X86_64_GOT32 => {
                        let slot_addr = get_got(sym_addr);
                        let delta = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(got_base_addr as i64);
                        let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
                        }
                    }
                    R_X86_64_GOT64 => {
                        let slot_addr = get_got(sym_addr);
                        let val = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(got_base_addr as i64) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 8);
                        }
                    }
                    R_X86_64_GOTOFF64 => {
                        let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(got_base_addr as i64) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 8);
                        }
                    }
                    R_X86_64_GOTPC32 => {
                        let delta = (got_base_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
                        }
                    }
                    R_X86_64_GOTPC64 => {
                        let val = (got_base_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 8);
                        }
                    }
                    R_X86_64_GOTTPOFF => {
                        if (tls_size > 0 && sym_addr >= tls_base && sym_addr <= tls_base.saturating_add(tls_size))
                            || (is_external && shared_libs.iter().any(|lib| lib.dlsym(sym.name).is_some()))
                        {
                            uses_local_tpoff = true;
                        }
                        let tpoff = (sym_addr as i64).wrapping_sub(tp as i64);
                        let slot_addr = if let Some(&slot) = tpoff_got_map.get(tpoff as u64) {
                            slot
                        } else {
                            let slot = alloc_got_word(tpoff as usize);
                            tpoff_got_map.insert(tpoff as u64, slot);
                            slot
                        };
                        let delta = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                        let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
                        }
                    }
                    R_X86_64_TPOFF32 => {
                        if (tls_size > 0 && sym_addr >= tls_base && sym_addr <= tls_base.saturating_add(tls_size))
                            || (is_external && shared_libs.iter().any(|lib| lib.dlsym(sym.name).is_some()))
                        {
                            uses_local_tpoff = true;
                        }
                        let delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(tp as i64);
                        let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                            offset: rela.offset as u32,
                            delta,
                        })?;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 4);
                        }
                    }
                    R_X86_64_TPOFF64 => {
                        if (tls_size > 0 && sym_addr >= tls_base && sym_addr <= tls_base.saturating_add(tls_size))
                            || (is_external && shared_libs.iter().any(|lib| lib.dlsym(sym.name).is_some()))
                        {
                            uses_local_tpoff = true;
                        }
                        let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(tp as i64) as u64;
                        unsafe {
                            std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_place as *mut u8, 8);
                        }
                    }
                    other => {
                        if crate::strict_mode() {
                            panic!(
                                "NANORUST_JIT_STRICT: unsupported x86_64 ELF relocation r_type={other} in object #{obj_idx} section #{target_section} at offset {:#x} (symbol `{}`)",
                                rela.offset, sym.name
                            );
                        }
                        return Err(elf_err(format!("unsupported x86_64 ELF relocation type {other}")));
                    }
                }
                relocs_applied += 1;
                Ok(())
            };
            if sp_start != usize::MAX {
                for &sec_u32 in &sparse_live[sp_start..sp_end] {
                    let target_section = sec_u32 as usize;
                    if obj_live[target_section] != live_gen {
                        continue;
                    }
                    obj.for_each_section_rela(raw, target_section, |rela| apply_target_rela(target_section, rela))?;
                }
            } else {
                for &rela_sec_idx in obj.rela_secs() {
                    let target_section = secs[rela_sec_idx as usize].info as usize;
                    if obj_live[target_section] != live_gen {
                        continue;
                    }
                    obj.for_each_rela_in_sec(raw, rela_sec_idx as usize, |rela| apply_target_rela(target_section, rela))?;
                }
            }
        }
        if !scratch.filtered_eh_entries.is_empty() {
            let ro_base = ro_region.expect("ro region").0;
            let LoadScratch {
                unit_sec_base,
                live_gen: flat_live,
                section_addrs: flat_addrs,
                got_map,
                filtered_eh_relas,
                filtered_eh_entries,
                ..
            } = scratch;
            for entry in filtered_eh_entries.iter() {
                let unit = &units[entry.obj_idx];
                let obj = &unit.parsed;
                let secs = obj.sections();
                let base = unit_sec_base[entry.obj_idx];
                let n = secs.len();
                let obj_live = &flat_live[base..base + n];
                let obj_addrs = &flat_addrs[base..base + n];
                let write_base = unsafe { ro_base.add(entry.ro_off) } as usize;
                let exec_base = write_base.wrapping_sub(rw_delta);
                for &(new_off, rela) in &filtered_eh_relas[entry.relas_start..entry.relas_end] {
                    let place = exec_base + new_off;
                    let write_ptr = (write_base + new_off) as *mut u8;
                    let sym = obj
                        .sym_at(rela.sym_idx)
                        .ok_or_else(|| elf_err("relocation symbol index out of bounds"))?;
                    let (sym_addr, _, _) = if sym.shndx != SHN_UNDEF
                        && sym.shndx < SHN_LORESERVE
                        && obj_live.get(sym.shndx as usize).copied().unwrap_or(0) == live_gen
                    {
                        let sbase = *obj_addrs
                            .get(sym.shndx as usize)
                            .ok_or_else(|| elf_err("symbol section index out of bounds"))?;
                        (sbase.wrapping_add(sym.value as usize), false, 0)
                    } else {
                        resolve_elf_symbol(
                            &sym,
                            obj_addrs,
                            secs,
                            |name| global_symbols.get(name).map(|&(info, _)| info),
                            custom_symbols,
                            &shared_libs,
                            &mut ext_cache,
                        )?
                    };
                    match rela.r_type {
                        R_X86_64_PC32 | R_X86_64_PLT32 => {
                            let delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                            let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                                offset: new_off as u32,
                                delta,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_PC64 => {
                            let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64) as u64;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 8) };
                        }
                        R_X86_64_64 => {
                            let val = (sym_addr as i64).wrapping_add(rela.addend) as u64;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 8) };
                        }
                        R_X86_64_32 => {
                            let full = (sym_addr as i64).wrapping_add(rela.addend);
                            let val = u32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                                offset: new_off as u32,
                                delta: full,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_32S => {
                            let full = (sym_addr as i64).wrapping_add(rela.addend);
                            let val = i32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                                offset: new_off as u32,
                                delta: full,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                            let slot_addr = if let Some(&slot) = got_map.get(sym_addr as u64) {
                                slot
                            } else {
                                let slot = alloc_got_word(sym_addr);
                                got_map.insert(sym_addr as u64, slot);
                                slot
                            };
                            let delta = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                            let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                                offset: new_off as u32,
                                delta,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        other => {
                            return Err(elf_err(format!(
                                "unsupported filtered .eh_frame relocation type {other} in section #{}",
                                entry.sec_idx
                            )));
                        }
                    }
                    relocs_applied += 1;
                }
            }
        }
        if !dual_mode {
            if let Some((ro_ptr, ro_aligned)) = ro_region {
                arena.seal_ro(ro_ptr, ro_aligned)?;
            }
            arena.seal_rx(rx_ptr, rx_aligned)?;
        }
        let eh_frames = if scratch.eh_sections.is_empty() {
            Vec::new()
        } else {
            vec![RegisteredEhFrames::register_sections(&scratch.eh_sections)]
        };
        let mut sym_table: OwnedSymTable<ElfSymbolInfo> =
            OwnedSymTable::with_capacity(global_symbols.len() + 32, global_symbols.len() * 24 + 512);
        for (name, &(info, _)) in global_symbols.iter() {
            sym_table.insert(name, info);
        }
        for (obj_idx, unit) in units.iter().enumerate() {
            let obj = &unit.parsed;
            let obj_base = scratch.unit_sec_base[obj_idx];
            let n = obj.sections().len();
            let obj_live = &scratch.live_gen[obj_base..obj_base + n];
            let obj_addrs = &scratch.section_addrs[obj_base..obj_base + n];
            let (sp_start, sp_end) = scratch.sparse_live_span[obj_idx];
            let mut insert_local = |sym: ParsedSymbol<'a>| {
                if sym.bind != STB_LOCAL || sym.shndx == SHN_UNDEF || sym.name_off == 0 {
                    return;
                }
                if sym.kind == STT_SECTION || sym.kind == STT_FILE {
                    return;
                }
                let name = obj.sym_name_of(&sym);
                if name.is_empty() || global_symbols.get(name).is_some() {
                    return;
                }
                let addr = if sym.shndx == SHN_ABS {
                    sym.value as usize
                } else {
                    let sidx = sym.shndx as usize;
                    if obj_live.get(sidx).copied().unwrap_or(0) != live_gen {
                        return;
                    }
                    let base = obj_addrs.get(sidx).copied().unwrap_or(0);
                    if base == 0 {
                        return;
                    }
                    base.wrapping_add(sym.value as usize)
                };
                if !sym_table.contains_key(name) {
                    sym_table.insert(
                        name,
                        ElfSymbolInfo {
                            addr,
                            size: sym.size,
                            is_func: sym.kind == STT_FUNC,
                            is_global: false,
                        },
                    );
                }
            };
            if sp_start != usize::MAX && obj.sec_local_syms(0).is_some() {
                for &sec_u32 in &scratch.sparse_live[sp_start..sp_end] {
                    let sec_idx = sec_u32 as usize;
                    if obj_live[sec_idx] != live_gen {
                        continue;
                    }
                    if let Some(syms) = obj.sec_local_syms(sec_idx) {
                        for &sym_idx in syms {
                            if let Some(sym) = obj.sym_at(sym_idx as usize) {
                                insert_local(sym);
                            }
                        }
                    }
                }
            } else {
                let local_end = if obj.first_global() > 0 {
                    obj.first_global()
                } else {
                    obj.symbols_len()
                };
                for sym_idx in 0..local_end {
                    if let Some(sym) = obj.sym_at(sym_idx) {
                        insert_local(sym);
                    }
                }
            }
        }

        scratch
            .init_arrays
            .sort_unstable_by_key(|&(prio, obj_idx, sec_idx, _, _)| (prio, obj_idx, sec_idx));
        let mut init_fns_run = 0usize;
        for &(_, _, _, addr, size) in scratch.init_arrays.iter() {
            for ptr in read_array_ptrs(addr, size) {
                let func: extern "C" fn() = unsafe { std::mem::transmute(ptr) };
                func();
                init_fns_run += 1;
            }
        }
        scratch
            .fini_arrays
            .sort_unstable_by_key(|&(prio, obj_idx, sec_idx, _, _)| (prio, obj_idx, sec_idx));
        let mut fini_fns = Vec::new();
        for &(_, _, _, addr, size) in scratch.fini_arrays.iter() {
            fini_fns.extend(read_array_ptrs(addr, size));
        }

        let stats = ElfStats {
            objects_loaded: units.len(),
            sections_loaded,
            symbols_defined: sym_table.len(),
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
            foreign_std_eh,
            custom_symbols: custom_symbols.clone(),
            patch_table,
            invoke_fn,
            sym_table,
            symbols_compat: OnceLock::new(),
            stats,
            tls_engine_id,
            tls_range: (tls_size > 0).then_some((tls_base, tls_base.saturating_add(tls_size))),
            _tls_ext_names: tls_ext_names,
            requires_main_thread: uses_local_tpoff,
        })
    }

    pub fn patch_object(&mut self, obj_bytes: &[u8], changed_symbols: Option<&BTreeSet<String>>) -> Result<PatchReport, JitError> {
        if self.patch_table.is_none() {
            return Err(elf_err("ElfModule was not loaded in patchable mode"));
        }
        let mut scratch_guard = PatchScratchGuard::take();
        let scratch = scratch_guard.get_mut();
        let (pgen, raw_syms, eh_frame_sec) = parse_elf_for_patch(obj_bytes, scratch)?;
        let sec_count = scratch.sections.len();
        let mut target_global_funcs: Vec<(&str, usize, u64, u64)> = Vec::new();
        if let Some(filter) = changed_symbols {
            let single_target: Option<&[u8]> = if filter.len() == 1 {
                filter.iter().next().map(String::as_bytes)
            } else {
                None
            };
            for idx in raw_syms.first_global..raw_syms.sym_count {
                let base = idx * 24;
                let chunk = &raw_syms.sym_bytes[base..base + 24];
                let info = chunk[4];
                let bind = info >> 4;
                if !matches!(bind, STB_GLOBAL | STB_WEAK) || (info & 0xf) != STT_FUNC {
                    continue;
                }
                let name_off = u32::from_le_bytes(chunk[0..4].try_into().expect("u32")) as usize;
                if name_off == 0 {
                    continue;
                }
                let Some(shndx) = raw_syms.sym_shndx(idx) else { continue };
                if shndx == SHN_UNDEF || shndx >= SHN_LORESERVE {
                    continue;
                }
                let sec_idx = shndx as usize;
                if sec_idx >= sec_count {
                    continue;
                }
                scratch.global_func_gen[sec_idx] = pgen;
                let matched_name = if let Some(target_bytes) = single_target {
                    let end = name_off + target_bytes.len();
                    if raw_syms.strtab.get(name_off..end) == Some(target_bytes) && raw_syms.strtab.get(end) == Some(&0) {
                        unsafe { Some(std::str::from_utf8_unchecked(&raw_syms.strtab[name_off..end])) }
                    } else {
                        None
                    }
                } else {
                    let name = read_cstr(raw_syms.strtab, name_off)?;
                    (!name.is_empty() && filter.contains(name)).then_some(name)
                };
                if let Some(name) = matched_name {
                    if scratch.keep_gen[sec_idx] != pgen {
                        scratch.keep_gen[sec_idx] = pgen;
                        scratch.worklist.push(sec_idx);
                    }
                    let value = u64::from_le_bytes(chunk[8..16].try_into().expect("u64"));
                    let size = u64::from_le_bytes(chunk[16..24].try_into().expect("u64"));
                    target_global_funcs.push((name, sec_idx, value, size));
                }
            }
            if target_global_funcs.is_empty() {
                return Ok(PatchReport::default());
            }
            let mut w_head = 0usize;
            while w_head < scratch.worklist.len() {
                let sec_idx = scratch.worklist[w_head];
                w_head += 1;
                let PatchScratch {
                    sections,
                    rela_for_sec,
                    extra_rela_secs,
                    keep_gen,
                    global_func_gen,
                    worklist,
                    ..
                } = scratch;
                let _: Result<(), JitError> =
                    for_each_patch_sec_rela(sections, rela_for_sec, extra_rela_secs, obj_bytes, sec_idx, |rela| {
                        let Some(shndx) = raw_syms.sym_shndx(rela.sym_idx) else {
                            return Ok(());
                        };
                        if shndx == SHN_UNDEF || shndx >= SHN_LORESERVE {
                            return Ok(());
                        }
                        let dst = shndx as usize;
                        if dst >= sec_count || sections[dst].group.is_none() {
                            return Ok(());
                        }
                        if global_func_gen[dst] == pgen && keep_gen[dst] != pgen {
                            return Ok(());
                        }
                        if keep_gen[dst] != pgen {
                            keep_gen[dst] = pgen;
                            worklist.push(dst);
                        }
                        Ok(())
                    });
            }
            if let Some(eh_u32) = eh_frame_sec {
                let idx = eh_u32 as usize;
                let sec = &scratch.sections[idx];
                if sec.group.is_some() {
                    let mut has_ext64 = false;
                    let data = obj_bytes.get(sec.offset..sec.offset + sec.size).unwrap_or(&[]);
                    let mut pos = 0usize;
                    while pos + 4 <= data.len() {
                        let len = u32::from_le_bytes(data[pos..pos + 4].try_into().expect("u32")) as usize;
                        if len == 0 {
                            break;
                        }
                        if len == 0xffff_ffff || pos + 4 + len > data.len() {
                            has_ext64 = true;
                            break;
                        }
                        pos += 4 + len;
                    }
                    if has_ext64 {
                        if scratch.keep_gen[idx] != pgen {
                            scratch.keep_gen[idx] = pgen;
                            scratch.worklist.push(idx);
                        }
                    } else {
                        scratch.filtered_eh_secs.push(idx);
                    }
                }
            }
            scratch.worklist.sort_unstable();
            let sections_ref = &scratch.sections;
            scratch.worklist.retain(|&i| sections_ref[i].group.is_some());
        } else {
            for idx in 0..sec_count {
                if scratch.sections[idx].group.is_some() {
                    scratch.keep_gen[idx] = pgen;
                    scratch.worklist.push(idx);
                }
            }
            for idx in raw_syms.first_global..raw_syms.sym_count {
                let base = idx * 24;
                let chunk = &raw_syms.sym_bytes[base..base + 24];
                let info = chunk[4];
                let bind = info >> 4;
                if !matches!(bind, STB_GLOBAL | STB_WEAK) || (info & 0xf) != STT_FUNC {
                    continue;
                }
                let name_off = u32::from_le_bytes(chunk[0..4].try_into().expect("u32")) as usize;
                if name_off == 0 {
                    continue;
                }
                let Some(shndx) = raw_syms.sym_shndx(idx) else { continue };
                if shndx == SHN_UNDEF || shndx >= SHN_LORESERVE {
                    continue;
                }
                let name = read_cstr(raw_syms.strtab, name_off)?;
                if !name.is_empty() {
                    let value = u64::from_le_bytes(chunk[8..16].try_into().expect("u64"));
                    let size = u64::from_le_bytes(chunk[16..24].try_into().expect("u64"));
                    target_global_funcs.push((name, shndx as usize, value, size));
                }
            }
            if target_global_funcs.is_empty() {
                return Ok(PatchReport::default());
            }
        }
        let mut rx_size = 0usize;
        let mut ro_size = 0usize;
        let mut rw_size = 0usize;
        let mut sections_loaded = 0usize;
        let mut got_need = 0usize;
        let mut plt_need = 0usize;
        for &sec_idx in &scratch.worklist {
            let _: Result<(), JitError> = for_each_patch_sec_rela(
                &scratch.sections,
                &scratch.rela_for_sec,
                &scratch.extra_rela_secs,
                obj_bytes,
                sec_idx,
                |rela| {
                    match rela.r_type {
                        R_X86_64_GOTPCREL
                        | R_X86_64_GOTPCRELX
                        | R_X86_64_REX_GOTPCRELX
                        | R_X86_64_GOTPCREL64
                        | R_X86_64_GOT32
                        | R_X86_64_GOT64
                        | R_X86_64_GOTTPOFF => got_need += 1,
                        R_X86_64_PLT32 | R_X86_64_PC32 => {
                            plt_need += 1;
                            got_need += 1;
                        }
                        _ => {}
                    }
                    Ok(())
                },
            );
        }
        for i in 0..scratch.worklist.len() {
            let sec_idx = scratch.worklist[i];
            let sec = scratch.sections[sec_idx];
            let Some(group) = sec.group else { continue };
            sections_loaded += 1;
            match group {
                PermGroup::Rx => {
                    rx_size = align_up(rx_size, sec.align);
                    scratch.offsets[sec_idx] = rx_size;
                    rx_size += sec.size.max(1);
                }
                PermGroup::Ro => {
                    ro_size = align_up(ro_size, sec.align);
                    scratch.offsets[sec_idx] = ro_size;
                    let extra = if sec.is_eh_frame { 4 } else { 0 };
                    ro_size += sec.size.max(1) + extra;
                }
                PermGroup::Rw | PermGroup::Tls => {
                    rw_size = align_up(rw_size, sec.align);
                    scratch.offsets[sec_idx] = rw_size;
                    rw_size += sec.size.max(1);
                }
            }
        }
        let plt_cap = plt_need.max(1);
        let plt_off = align_up(rx_size, 16);
        let rx_total = plt_off + plt_cap * PLT_STUB_BYTES;
        let rx_res = self.arena.reserve_code(rx_total.max(1), 16)?;
        let rx_rw_ptr = rx_res.rw_ptr;
        let rx_addr = rx_res.rx_addr;
        let plt_rw_ptr = unsafe { rx_rw_ptr.add(plt_off) };
        let plt_rx_addr = rx_addr + plt_off;
        let ro_ptr = if ro_size > 0 {
            Some(self.arena.alloc_rw_bump(ro_size, 16)?)
        } else {
            None
        };
        let got_cap = got_need.max(2);
        let got_off = align_up(rw_size, 8);
        let rw_total = got_off + got_cap * 8;
        let rw_ptr = self.arena.alloc_rw_bump(rw_total.max(1), 16)?;
        let got_ptr = unsafe { rw_ptr.add(got_off) };
        let mut code_bytes = 0usize;
        for i in 0..scratch.worklist.len() {
            let sec_idx = scratch.worklist[i];
            let sec = scratch.sections[sec_idx];
            let Some(group) = sec.group else { continue };
            let off = scratch.offsets[sec_idx];
            let (dst_write, dst_exec) = match group {
                PermGroup::Rx => {
                    code_bytes += sec.size;
                    (unsafe { rx_rw_ptr.add(off) }, rx_addr + off)
                }
                PermGroup::Ro => {
                    let ptr = unsafe { ro_ptr.expect("ro").add(off) };
                    if sec.is_eh_frame && sec.size >= 4 {
                        scratch.eh_sections.push((ptr as usize, sec.size + 4));
                    }
                    (ptr, ptr as usize)
                }
                PermGroup::Rw | PermGroup::Tls => {
                    let ptr = unsafe { rw_ptr.add(off) };
                    (ptr, ptr as usize)
                }
            };
            if sec.kind != SHT_NOBITS && sec.size > 0 {
                unsafe {
                    std::ptr::copy_nonoverlapping(obj_bytes.as_ptr().add(sec.offset), dst_write, sec.size);
                }
            }
            if sec.is_eh_frame && sec.size >= 4 {
                unsafe {
                    std::ptr::write_bytes(dst_write.add(sec.size), 0, 4);
                }
            }
            scratch.section_addrs[sec_idx] = dst_exec;
            scratch.section_write_addrs[sec_idx] = dst_write as usize;
        }
        let use_overlay_map = target_global_funcs.len() > 8;
        let mut overlay_map: StrMap<'_, ElfSymbolInfo> = if use_overlay_map {
            StrMap::with_capacity(target_global_funcs.len())
        } else {
            StrMap::new()
        };
        let mut patched_names = Vec::with_capacity(target_global_funcs.len());
        let mut new_stubs: Vec<(&str, usize, u64)> = Vec::with_capacity(target_global_funcs.len());
        {
            let pt = self.patch_table.as_mut().expect("patch table");
            for &(name, sec_idx, value, size) in &target_global_funcs {
                let new_addr = scratch.section_addrs[sec_idx].wrapping_add(value as usize);
                let stub_addr = pt.alloc_or_update(name, new_addr)?;
                if use_overlay_map {
                    overlay_map.insert(
                        name,
                        ElfSymbolInfo {
                            addr: stub_addr,
                            size,
                            is_func: true,
                            is_global: true,
                        },
                    );
                }
                new_stubs.push((name, stub_addr, size));
                patched_names.push(name.to_string());
            }
        }
        let lookup_sym = |name: &str| -> Option<ElfSymbolInfo> {
            if use_overlay_map {
                overlay_map.get(name).or_else(|| self.sym_table.get(name)).copied()
            } else {
                for &(n, addr, size) in &new_stubs {
                    if n == name {
                        return Some(ElfSymbolInfo {
                            addr,
                            size,
                            is_func: true,
                            is_global: true,
                        });
                    }
                }
                self.sym_table.get(name).copied()
            }
        };
        let mut ext_cache: StrMap<'_, usize> = StrMap::new();
        let tp = nanorust_sys::thread_pointer();
        let tls_range = self.tls_range;
        let mut patch_uses_local_tpoff = false;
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
        {
            let PatchScratch {
                sections,
                rela_for_sec,
                extra_rela_secs,
                keep_gen,
                worklist,
                section_addrs,
                section_write_addrs,
                got_map,
                tpoff_got_map,
                plt_map,
                ..
            } = scratch;
            for &target_section in worklist.iter() {
                let target_base = section_addrs[target_section];
                let write_base = section_write_addrs[target_section];
                let target_sec = &sections[target_section];
                for_each_patch_sec_rela(sections, rela_for_sec, extra_rela_secs, obj_bytes, target_section, |rela| {
                    if rela.r_type == R_X86_64_NONE {
                        return Ok(());
                    }
                    let place = target_base + rela.offset;
                    let write_ptr = (write_base + rela.offset) as *mut u8;
                    let sym = raw_syms.read_sym(rela.sym_idx)?;
                    if target_sec.is_eh_frame
                        && !symbol_live_gen(&sym, &keep_gen[..sec_count], pgen)
                        && !(sym.bind != STB_LOCAL && !sym.name.is_empty() && lookup_sym(sym.name).is_some())
                    {
                        write_dead_frame_pointer(rela.r_type, write_ptr as usize);
                        relocs_applied += 1;
                        return Ok(());
                    }
                    let (sym_addr, is_external, _) = if sym.name == "_GLOBAL_OFFSET_TABLE_" {
                        (got_base_addr, false, 0)
                    } else {
                        resolve_elf_symbol(
                            &sym,
                            &section_addrs[..sec_count],
                            sections,
                            lookup_sym,
                            &self.custom_symbols,
                            &self.shared_libs,
                            &mut ext_cache,
                        )?
                    };
                    let mut get_got = |target_addr: usize| -> usize {
                        if let Some(&slot) = got_map.get(target_addr as u64) {
                            return slot;
                        }
                        let slot = alloc_got_word(target_addr);
                        got_map.insert(target_addr as u64, slot);
                        slot
                    };
                    let mut get_plt = |target_addr: usize| -> usize {
                        if let Some(&stub) = plt_map.get(target_addr as u64) {
                            return stub;
                        }
                        let got_slot = get_got(target_addr);
                        let stub_rw = unsafe { plt_rw_ptr.add(plt_used * PLT_STUB_BYTES) };
                        let stub_addr = plt_rx_addr + plt_used * PLT_STUB_BYTES;
                        let buf = unsafe { std::slice::from_raw_parts_mut(stub_rw, PLT_STUB_BYTES) };
                        write_plt_stub(buf, stub_addr, got_slot);
                        plt_used += 1;
                        plt_map.insert(target_addr as u64, stub_addr);
                        stub_addr
                    };
                    match rela.r_type {
                        R_X86_64_64 => {
                            let val = (sym_addr as i64).wrapping_add(rela.addend) as u64;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 8) };
                        }
                        R_X86_64_PC64 => {
                            let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 8) };
                        }
                        R_X86_64_32 => {
                            let full = (sym_addr as i64).wrapping_add(rela.addend);
                            let val = u32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                                offset: rela.offset as u32,
                                delta: full,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_32S => {
                            let full = (sym_addr as i64).wrapping_add(rela.addend);
                            let val = i32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                                offset: rela.offset as u32,
                                delta: full,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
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
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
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
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                            let slot_addr = get_got(sym_addr);
                            let delta = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                            let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                                offset: rela.offset as u32,
                                delta,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_GOTTPOFF => {
                            if (tls_range.is_some_and(|(tls_lo, tls_hi)| sym_addr >= tls_lo && sym_addr <= tls_hi))
                                || (is_external && self.shared_libs.iter().any(|lib| lib.dlsym(sym.name).is_some()))
                            {
                                patch_uses_local_tpoff = true;
                            }
                            let tpoff = (sym_addr as i64).wrapping_sub(tp as i64);
                            let slot_addr = if let Some(&slot) = tpoff_got_map.get(tpoff as u64) {
                                slot
                            } else {
                                let slot = alloc_got_word(tpoff as usize);
                                tpoff_got_map.insert(tpoff as u64, slot);
                                slot
                            };
                            let delta = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                            let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                                offset: rela.offset as u32,
                                delta,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_TPOFF32 => {
                            if (tls_range.is_some_and(|(tls_lo, tls_hi)| sym_addr >= tls_lo && sym_addr <= tls_hi))
                                || (is_external && self.shared_libs.iter().any(|lib| lib.dlsym(sym.name).is_some()))
                            {
                                patch_uses_local_tpoff = true;
                            }
                            let delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(tp as i64);
                            let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                                offset: rela.offset as u32,
                                delta,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_TPOFF64 => {
                            if (tls_range.is_some_and(|(tls_lo, tls_hi)| sym_addr >= tls_lo && sym_addr <= tls_hi))
                                || (is_external && self.shared_libs.iter().any(|lib| lib.dlsym(sym.name).is_some()))
                            {
                                patch_uses_local_tpoff = true;
                            }
                            let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(tp as i64) as u64;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 8) };
                        }
                        other => {
                            if crate::strict_mode() {
                                panic!(
                                    "NANORUST_JIT_STRICT: unsupported patch x86_64 ELF relocation r_type={other} in section #{target_section} at offset {:#x} (symbol `{}`)",
                                    rela.offset, sym.name
                                );
                            }
                            return Err(elf_err(format!("unsupported patch x86_64 ELF relocation type {other}")));
                        }
                    }
                    relocs_applied += 1;
                    Ok(())
                })?;
            }
        }
        if patch_uses_local_tpoff {
            self.requires_main_thread = true;
        }
        {
            let PatchScratch {
                sections,
                rela_for_sec,
                extra_rela_secs,
                keep_gen,
                filtered_eh_secs,
                section_addrs,
                eh_sections,
                got_map,
                eh_relas,
                live_fdes,
                needed_cies,
                cie_spans,
                out_bytes,
                out_relas,
                cie_new_off,
                ..
            } = scratch;
            for &eh_idx in filtered_eh_secs.iter() {
                let sec = &sections[eh_idx];
                let data = obj_bytes.get(sec.offset..sec.offset + sec.size).unwrap_or(&[]);
                if data.len() < 4 {
                    continue;
                }
                eh_relas.clear();
                let _ = for_each_patch_sec_rela(sections, rela_for_sec, extra_rela_secs, obj_bytes, eh_idx, |r| {
                    if r.r_type != R_X86_64_NONE {
                        eh_relas.push(r);
                    }
                    Ok::<(), JitError>(())
                });
                if eh_relas.len() > 1 && !eh_relas.is_sorted_by_key(|r| r.offset) {
                    eh_relas.sort_unstable_by_key(|r| r.offset);
                }
                live_fdes.clear();
                needed_cies.clear();
                cie_spans.clear();
                let mut rela_cursor = 0usize;
                let mut pos = 0usize;
                while pos + 8 <= data.len() {
                    let len = u32::from_le_bytes(data[pos..pos + 4].try_into().expect("u32")) as usize;
                    if len == 0 {
                        break;
                    }
                    let end = pos + 4 + len;
                    if end > data.len() {
                        break;
                    }
                    while rela_cursor < eh_relas.len() && eh_relas[rela_cursor].offset < pos {
                        rela_cursor += 1;
                    }
                    let r_start = rela_cursor;
                    while rela_cursor < eh_relas.len() && eh_relas[rela_cursor].offset < end {
                        rela_cursor += 1;
                    }
                    let r_end = rela_cursor;
                    let cie_id = u32::from_le_bytes(data[pos + 4..pos + 8].try_into().expect("u32")) as usize;
                    if cie_id == 0 {
                        cie_spans.push((pos, end, r_start, r_end));
                    } else if let Some(cie_pos) = (pos + 4).checked_sub(cie_id) {
                        let pc_live = eh_relas[r_start..r_end].iter().any(|r| {
                            if r.offset != pos + 8 {
                                return false;
                            }
                            match raw_syms.sym_shndx(r.sym_idx) {
                                Some(shndx) if shndx != SHN_UNDEF && shndx < SHN_LORESERVE => {
                                    (shndx as usize) < sec_count && keep_gen[shndx as usize] == pgen
                                }
                                Some(_) => true,
                                None => false,
                            }
                        });
                        if pc_live {
                            live_fdes.push((pos, end, cie_pos, r_start, r_end));
                            if !needed_cies.contains(&cie_pos) {
                                needed_cies.push(cie_pos);
                            }
                        }
                    }
                    pos = end;
                }
                if live_fdes.is_empty() {
                    continue;
                }
                out_bytes.clear();
                out_relas.clear();
                cie_new_off.clear();
                for &cie_pos in needed_cies.iter() {
                    if let Some(&(_, cie_end, r_start, r_end)) = cie_spans.iter().find(|&&(s, _, _, _)| s == cie_pos) {
                        let new_off = out_bytes.len();
                        cie_new_off.push((cie_pos, new_off));
                        out_bytes.extend_from_slice(&data[cie_pos..cie_end]);
                        for &r in &eh_relas[r_start..r_end] {
                            out_relas.push((new_off + (r.offset - cie_pos), r));
                        }
                    }
                }
                for &(fde_pos, fde_end, cie_pos, r_start, r_end) in live_fdes.iter() {
                    let Some(&(_, new_cie)) = cie_new_off.iter().find(|&&(old, _)| old == cie_pos) else {
                        continue;
                    };
                    let new_fde = out_bytes.len();
                    out_bytes.extend_from_slice(&data[fde_pos..fde_end]);
                    let new_cie_id = ((new_fde + 4) - new_cie) as u32;
                    out_bytes[new_fde + 4..new_fde + 8].copy_from_slice(&new_cie_id.to_le_bytes());
                    for &r in &eh_relas[r_start..r_end] {
                        out_relas.push((new_fde + (r.offset - fde_pos), r));
                    }
                }
                out_bytes.extend_from_slice(&0u32.to_le_bytes());
                let eh_dst = self.arena.alloc_rw_bump(out_bytes.len(), 8)?;
                unsafe {
                    std::ptr::copy_nonoverlapping(out_bytes.as_ptr(), eh_dst, out_bytes.len());
                }
                let eh_base = eh_dst as usize;
                for &(new_off, rela) in out_relas.iter() {
                    let place = eh_base + new_off;
                    let write_ptr = place as *mut u8;
                    let sym = raw_syms.read_sym(rela.sym_idx)?;
                    let (sym_addr, _, _) = if sym.shndx != SHN_UNDEF
                        && sym.shndx < SHN_LORESERVE
                        && keep_gen.get(sym.shndx as usize).copied().unwrap_or(0) == pgen
                    {
                        let sbase = *section_addrs
                            .get(sym.shndx as usize)
                            .ok_or_else(|| elf_err("symbol section index out of bounds"))?;
                        (sbase.wrapping_add(sym.value as usize), false, 0)
                    } else {
                        resolve_elf_symbol(
                            &sym,
                            &section_addrs[..sec_count],
                            sections,
                            lookup_sym,
                            &self.custom_symbols,
                            &self.shared_libs,
                            &mut ext_cache,
                        )?
                    };
                    match rela.r_type {
                        R_X86_64_PC32 => {
                            let delta = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                            let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                                offset: new_off as u32,
                                delta,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_PC64 => {
                            let val = (sym_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64) as u64;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 8) };
                        }
                        R_X86_64_64 => {
                            let val = (sym_addr as i64).wrapping_add(rela.addend) as u64;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 8) };
                        }
                        R_X86_64_32 => {
                            let full = (sym_addr as i64).wrapping_add(rela.addend);
                            let val = u32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                                offset: new_off as u32,
                                delta: full,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_32S => {
                            let full = (sym_addr as i64).wrapping_add(rela.addend);
                            let val = i32::try_from(full).map_err(|_| JitError::RelocOutOfRange {
                                offset: new_off as u32,
                                delta: full,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                            let slot_addr = if let Some(&slot) = got_map.get(sym_addr as u64) {
                                slot
                            } else {
                                let slot = alloc_got_word(sym_addr);
                                got_map.insert(sym_addr as u64, slot);
                                slot
                            };
                            let delta = (slot_addr as i64).wrapping_add(rela.addend).wrapping_sub(place as i64);
                            let val = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
                                offset: new_off as u32,
                                delta,
                            })?;
                            unsafe { std::ptr::copy_nonoverlapping(val.to_le_bytes().as_ptr(), write_ptr, 4) };
                        }
                        other => {
                            if crate::strict_mode() {
                                panic!(
                                    "NANORUST_JIT_STRICT: unsupported filtered .eh_frame ELF relocation r_type={other} at offset {:#x}",
                                    new_off
                                );
                            }
                            return Err(elf_err(format!("unsupported filtered eh_frame reloc {other}")));
                        }
                    }
                    relocs_applied += 1;
                }
                eh_sections.push((eh_base, out_bytes.len()));
            }
        }
        self.arena.commit_code(rx_res)?;
        if !scratch.eh_sections.is_empty() {
            self.eh_frames.push(RegisteredEhFrames::register_sections(&scratch.eh_sections));
        }
        self.symbols_compat.take();
        for (name, stub_addr, size) in new_stubs {
            self.sym_table.insert(
                name,
                ElfSymbolInfo {
                    addr: stub_addr,
                    size,
                    is_func: true,
                    is_global: true,
                },
            );
        }
        if patched_names.len() > 1 {
            patched_names.sort();
            patched_names.dedup();
        }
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
        self.sym_table.get(name).map(|info| info.addr)
    }

    pub fn symbols(&self) -> &BTreeMap<String, ElfSymbolInfo> {
        self.symbols_compat.get_or_init(|| {
            let mut out = BTreeMap::new();
            for (k, &v) in self.sym_table.iter() {
                out.insert(k.to_string(), v);
            }
            out
        })
    }

    pub fn symbol_map(&self) -> BTreeMap<String, usize> {
        self.sym_table.iter().map(|(k, v)| (k.to_string(), v.addr)).collect()
    }

    pub fn eh_frame_count(&self) -> usize {
        self.eh_frames.iter().map(RegisteredEhFrames::count).sum()
    }

    pub fn foreign_std_eh(&self) -> Option<crate::eh::ForeignStdEh> {
        self.foreign_std_eh
    }

    pub fn stats(&self) -> ElfStats {
        self.stats
    }

    pub fn call_void(&self, name: &str) -> Result<(), JitError> {
        let addr = self
            .symbol_addr(name)
            .ok_or_else(|| JitError::UnresolvedSymbol { name: name.to_string() })?;
        let func: extern "C" fn() = unsafe { std::mem::transmute(addr) };
        func();
        Ok(())
    }

    pub fn call_rust_test(&self, name: &str) -> Result<Result<(), String>, JitError> {
        let addr = self
            .symbol_addr(name)
            .ok_or_else(|| JitError::UnresolvedSymbol { name: name.to_string() })?;
        let func: fn() -> Result<(), String> = unsafe { std::mem::transmute(addr) };
        Ok(func())
    }

    pub fn call_i64(&self, name: &str, args: &[i64]) -> Result<i64, JitError> {
        let addr = self
            .symbol_addr(name)
            .ok_or_else(|| JitError::UnresolvedSymbol { name: name.to_string() })?;
        match args.len() {
            0 => {
                let func: extern "C" fn() -> i64 = unsafe { std::mem::transmute(addr) };
                return Ok(func());
            }
            1 => {
                let func: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(addr) };
                return Ok(func(args[0]));
            }
            2 => {
                let func: extern "C" fn(i64, i64) -> i64 = unsafe { std::mem::transmute(addr) };
                return Ok(func(args[0], args[1]));
            }
            3 => {
                let func: extern "C" fn(i64, i64, i64) -> i64 = unsafe { std::mem::transmute(addr) };
                return Ok(func(args[0], args[1], args[2]));
            }
            4 => {
                let func: extern "C" fn(i64, i64, i64, i64) -> i64 = unsafe { std::mem::transmute(addr) };
                return Ok(func(args[0], args[1], args[2], args[3]));
            }
            5 => {
                let func: extern "C" fn(i64, i64, i64, i64, i64) -> i64 = unsafe { std::mem::transmute(addr) };
                return Ok(func(args[0], args[1], args[2], args[3], args[4]));
            }
            6 => {
                let func: extern "C" fn(i64, i64, i64, i64, i64, i64) -> i64 = unsafe { std::mem::transmute(addr) };
                return Ok(func(args[0], args[1], args[2], args[3], args[4], args[5]));
            }
            _ => {}
        }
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
    sections: &[ParsedSection],
    lookup_global: impl Fn(&str) -> Option<ElfSymbolInfo>,
    custom_symbols: &BTreeMap<String, usize>,
    shared_libs: &[SharedLib],
    ext_cache: &mut StrMap<'a, usize>,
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
        if sym.name != "rust_eh_personality"
            && let Some(addr) = builtin_symbol(sym.name)
        {
            ext_cache.insert(sym.name, addr);
            return Ok((addr, true, 0));
        }
        for lib in shared_libs {
            if let Some(addr) = lib.dlsym(sym.name) {
                ext_cache.insert(sym.name, addr);
                return Ok((addr, true, 0));
            }
        }
        if sym.name == "rust_eh_personality"
            && let Some(addr) = builtin_symbol(sym.name)
        {
            ext_cache.insert(sym.name, addr);
            return Ok((addr, true, 0));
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
    if !sym.name.is_empty()
        && sym.kind != STT_TLS
        && (sym.bind != STB_LOCAL || sym.kind == STT_FUNC)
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
