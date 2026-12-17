use crate::ehframe::{EhFrame, NONE};
use crate::elf::{self, align_up, put_u16, put_u32, put_u64};
use crate::icf::{self, IcfMap};
use crate::input::STATE_LIVE;
use crate::merge::MergeTable;
use crate::resolve::{EXPORT, Linker, STRONG_REF, State};
use crate::{FastMap, LinkError, state};
use std::sync::atomic::{AtomicU32, Ordering};

pub const R_X86_64_NONE: u32 = 0;
pub const R_X86_64_64: u32 = 1;
pub const R_X86_64_PC32: u32 = 2;
pub const R_X86_64_PLT32: u32 = 4;
pub const R_X86_64_GLOB_DAT: u32 = 6;
pub const R_X86_64_RELATIVE: u32 = 8;
pub const R_X86_64_GOTPCREL: u32 = 9;
pub const R_X86_64_32: u32 = 10;
pub const R_X86_64_32S: u32 = 11;
pub const R_X86_64_DTPMOD64: u32 = 16;
pub const R_X86_64_DTPOFF64: u32 = 17;
pub const R_X86_64_TPOFF64: u32 = 18;
pub const R_X86_64_TLSGD: u32 = 19;
pub const R_X86_64_TLSLD: u32 = 20;
pub const R_X86_64_DTPOFF32: u32 = 21;
pub const R_X86_64_GOTTPOFF: u32 = 22;
pub const R_X86_64_TPOFF32: u32 = 23;
pub const R_X86_64_PC64: u32 = 24;
pub const R_X86_64_GOTOFF64: u32 = 25;
pub const R_X86_64_GOTPC32: u32 = 26;
pub const R_X86_64_GOTPC64: u32 = 29;
pub const R_X86_64_GOTPCRELX: u32 = 41;
pub const R_X86_64_REX_GOTPCRELX: u32 = 42;

const PAGE_BYTES: u64 = 4096;
const PLT_ENTRY_BYTES: u64 = 16;
const GOT_ENTRY_BYTES: u64 = 8;
const BUILD_ID_BYTES: usize = 20;
const NOTE_HEADER_BYTES: usize = 16;
const NT_GNU_BUILD_ID: u32 = 3;
const EH_FRAME_HDR_HEADER_BYTES: u64 = 12;
const GK_ZERO: u8 = 0;
const GK_SECTION: u8 = 1;
const GK_SYNTHETIC: u8 = 2;
const GK_SHARED: u8 = 3;
const GK_ABSOLUTE: u8 = 4;
const GK_DISCARDED: u8 = 5;
const DYNAMIC_ENTRY_BYTES: u64 = 16;
const VERNEED_ENTRY_BYTES: u64 = 16;
const GNU_HASH_SHIFT: u32 = 26;
const TLS_MODULE_EXECUTABLE: u64 = 1;
const DEFAULT_INTERPRETER: &str = "/lib64/ld-linux-x86-64.so.2";
const UNDEFINED_REPORTED_MAX: usize = 64;
const SHF_EXCLUDE_ALLOC_MASK: u64 = elf::SHF_WRITE | elf::SHF_ALLOC | elf::SHF_EXECINSTR | elf::SHF_TLS;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Target {
    Section { object: u32, section: u32, offset: u64 },
    Absolute(u64),
    Shared(u32),
    Synthetic(u32),
    Zero,
    Undefined(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum GotKey {
    Address(Target),
    TlsGd(Target),
    TlsLd,
    TpOff(Target),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Synthetic {
    None,
    Interp,
    BuildId,
    Dynsym,
    Dynstr,
    GnuHash,
    Versym,
    Verneed,
    RelaDyn,
    Plt,
    Got,
    Dynamic,
    EhFrame,
    EhFrameHdr,
    Merge,
    GrowText,
    GrowRodata,
    GrowData,
}

struct Out<'a> {
    name: &'a [u8],
    kind: u32,
    flags: u64,
    align: u64,
    entsize: u64,
    synthetic: Synthetic,
    members: Vec<(u32, u32)>,
    size: u64,
    address: u64,
    class: u8,
    rank: u8,
}

type VerneedFile = (u32, Vec<(u32, u32, u16)>);

struct SectionGroup<'a> {
    name: &'a [u8],
    kind: u32,
    flags: u64,
    align: u64,
    sections: Vec<u32>,
}

#[derive(Default)]
struct SymbolTable {
    present: bool,
    offset: u64,
    count: u64,
    locals: u64,
    strings_offset: u64,
    strings_bytes: u64,
    strings_pool: Vec<u8>,
    units: Vec<SymbolUnit>,
    per_unit: Vec<u64>,
    listed: Vec<Vec<u32>>,
    name_offsets: Vec<u32>,
    name_bases: Vec<usize>,
}

#[derive(Default, Clone, Copy)]
struct SymbolUnit {
    object: u32,
    start: u32,
    end: u32,
    globals: bool,
}

type SymtabPlan = (Vec<SymbolUnit>, Vec<u64>, Vec<Vec<u32>>, Vec<u8>, Vec<u32>, Vec<usize>);

const SYMTAB_UNIT_SYMBOLS: u32 = 1 << 14;

struct Dyn {
    offset: u64,
    info: u64,
    addend: i64,
}

struct Segment {
    kind: u32,
    flags: u32,
    offset: u64,
    address: u64,
    file_bytes: u64,
    memory_bytes: u64,
    align: u64,
}

pub struct Image<'l, 'a> {
    linker: &'l Linker<'a>,
    frames: &'l mut [EhFrame],
    got_slot: FastMap<GotKey, u32>,
    got_keys: Vec<GotKey>,
    got_slots: u32,
    got_dynamic: u64,
    section_dynamic: u64,
    plt: Vec<u32>,
    plt_index: FastMap<u32, u32>,
    imports: Vec<u32>,
    dynsym_index: FastMap<u32, u32>,
    exports: Vec<u32>,
    export_hashes: Vec<u32>,
    outputs: Vec<Out<'a>>,
    sec_base: Vec<usize>,
    addresses: Vec<u64>,
    out_index: Vec<u32>,
    section_slots: Vec<Vec<u64>>,
    dynstr: Vec<u8>,
    dynstr_map: FastMap<Vec<u8>, u32>,
    needed: Vec<u32>,
    runpath: Option<u32>,
    soname: Option<u32>,
    versym: Vec<u16>,
    verneed: Vec<VerneedFile>,
    dynamic_tags: Vec<u64>,
    gnu_hash_buckets: u32,
    gnu_hash_mask_words: u32,
    eh_fdes: u64,
    eh_bytes: u64,
    tls_start: u64,
    tls_bytes: u64,
    tls_align: u64,
    segments: Vec<Segment>,
    phdr_count: u64,
    file_bytes: u64,
    image_end: u64,
    text_end: u64,
    data_end: u64,
    shstrtab: Vec<u8>,
    shstrtab_offset: u64,
    symtab: SymbolTable,
    growth: Growth,
    command_line: Vec<bool>,
    section_headers_offset: u64,
    synthetic_values: FastMap<u32, u64>,
    got_addr: u64,
    plt_addr: u64,
    tp_base_addr: u64,
    global_values: Vec<u64>,
    global_kinds: Vec<u8>,
    global_dynsym: Vec<u32>,
    global_got_addr: Vec<u32>,
    global_got_tlsgd: Vec<u32>,
    global_got_tpoff: Vec<u32>,
    tls_ld_slot: u32,
    relax_tls_ld: bool,
    merge: MergeTable,
    merge_addr: u64,
    merge_out_index: u32,
    icf: IcfMap,
    relative_skew: i64,
    base_vaddr: u64,
}

#[inline]
fn output_name_of<'a>(object: &crate::input::Object<'a>, section: u32, kind: u32, flags: u64) -> &'a [u8] {
    if flags & elf::SHF_TLS != 0 {
        return if kind == elf::SHT_NOBITS { b".tbss" } else { b".tdata" };
    }
    let at = object.sections[section as usize].name as usize;
    let tail = object.shstrtab.get(at..).unwrap_or(b"");
    if tail.len() >= 2 && tail[0] == b'.' {
        match tail[1] {
            b't' if tail.starts_with(b".text") && matches!(tail.get(5), Some(0 | b'.')) => return b".text",
            b'r' if tail.starts_with(b".rodata") && matches!(tail.get(7), Some(0 | b'.')) => return b".rodata",
            b'd' => {
                if tail.starts_with(b".data.rel.ro") && matches!(tail.get(12), Some(0 | b'.')) {
                    return b".data.rel.ro";
                }
                if tail.starts_with(b".data") && matches!(tail.get(5), Some(0 | b'.')) {
                    return b".data";
                }
                if tail.starts_with(b".dtors") && matches!(tail.get(6), Some(0 | b'.')) {
                    return b".dtors";
                }
            }
            b'b' => {
                if tail.starts_with(b".bss.rel.ro") && matches!(tail.get(11), Some(0 | b'.')) {
                    return b".bss.rel.ro";
                }
                if tail.starts_with(b".bss") && matches!(tail.get(4), Some(0 | b'.')) {
                    return b".bss";
                }
            }
            b'g' if tail.starts_with(b".gcc_except_table") && matches!(tail.get(17), Some(0 | b'.')) => {
                return b".gcc_except_table";
            }
            b'i' if tail.starts_with(b".init_array") && matches!(tail.get(11), Some(0 | b'.')) => {
                return b".init_array";
            }
            b'f' if tail.starts_with(b".fini_array") && matches!(tail.get(11), Some(0 | b'.')) => {
                return b".fini_array";
            }
            b'p' if tail.starts_with(b".preinit_array") && matches!(tail.get(14), Some(0 | b'.')) => {
                return b".preinit_array";
            }
            b'c' if tail.starts_with(b".ctors") && matches!(tail.get(6), Some(0 | b'.')) => {
                return b".ctors";
            }
            b'l' => {
                if tail.starts_with(b".ldata") && matches!(tail.get(6), Some(0 | b'.')) {
                    return b".ldata";
                }
                if tail.starts_with(b".lrodata") && matches!(tail.get(8), Some(0 | b'.')) {
                    return b".lrodata";
                }
                if tail.starts_with(b".lbss") && matches!(tail.get(5), Some(0 | b'.')) {
                    return b".lbss";
                }
            }
            _ => {}
        }
    }
    object.section_name(section)
}

fn relro(name: &[u8], kind: u32, flags: u64) -> bool {
    flags & elf::SHF_TLS != 0
        || matches!(kind, elf::SHT_INIT_ARRAY | elf::SHT_FINI_ARRAY | elf::SHT_PREINIT_ARRAY)
        || matches!(
            name,
            b".init_array"
                | b".fini_array"
                | b".preinit_array"
                | b".data.rel.ro"
                | b".bss.rel.ro"
                | b".dynamic"
                | b".got"
                | b".ctors"
                | b".dtors"
                | b".jcr"
        )
}

const NON_ALLOC_CLASS: u8 = 4;

fn class_rank(name: &[u8], kind: u32, flags: u64) -> (u8, u8) {
    if flags & elf::SHF_ALLOC == 0 {
        return (NON_ALLOC_CLASS, 0);
    }
    if flags & elf::SHF_EXECINSTR != 0 {
        let rank = match name {
            b".init" => 0,
            b".plt" => 1,
            b".text" => 2,
            b".fini" => 4,
            b".nanorust.text" => 5,
            _ => 3,
        };
        return (1, rank);
    }
    if flags & elf::SHF_WRITE == 0 {
        let rank = match name {
            b".interp" => 0,
            _ if kind == elf::SHT_NOTE => 1,
            b".dynsym" => 2,
            b".gnu.version" => 3,
            b".gnu.version_r" => 4,
            b".gnu.hash" => 5,
            b".dynstr" => 6,
            b".rela.dyn" => 7,
            b".rodata" => 8,
            b".eh_frame_hdr" => 10,
            b".eh_frame" => 11,
            b".gcc_except_table" => 12,
            b".nanorust.rodata" => 13,
            _ => 9,
        };
        return (0, rank);
    }
    if relro(name, kind, flags) {
        let rank = match name {
            b".tdata" => 0,
            b".tbss" => 1,
            b".preinit_array" => 2,
            b".init_array" => 3,
            b".fini_array" => 4,
            b".data.rel.ro" => 5,
            b".dynamic" => 7,
            b".got" => 8,
            _ => 6,
        };
        return (2, rank);
    }
    let rank = match name {
        b".data" => 0,
        b".nanorust.data" => 2,
        b".bss" => 3,
        _ if kind == elf::SHT_NOBITS => 4,
        _ => 1,
    };
    (3, rank)
}

fn init_priority(name: &[u8]) -> u32 {
    for prefix in [&b".init_array."[..], b".fini_array.", b".preinit_array."] {
        if let Some(digits) = name.strip_prefix(prefix) {
            return std::str::from_utf8(digits)
                .ok()
                .and_then(|text| text.parse().ok())
                .unwrap_or(u32::MAX - 1);
        }
    }
    u32::MAX
}

fn gnu_hash(name: &[u8]) -> u32 {
    name.iter()
        .fold(5381u32, |hash, &byte| hash.wrapping_mul(33).wrapping_add(byte as u32))
}

fn elf_hash(name: &[u8]) -> u32 {
    let mut hash = 0u32;
    for &byte in name {
        hash = (hash << 4).wrapping_add(byte as u32);
        let high = hash & 0xf000_0000;
        if high != 0 {
            hash ^= high >> 24;
        }
        hash &= !high;
    }
    hash
}

fn fits_i32(value: i64) -> bool {
    value >= i32::MIN as i64 && value <= i32::MAX as i64
}

impl<'l, 'a> Image<'l, 'a> {
    pub fn new(linker: &'l Linker<'a>, frames: &'l mut [EhFrame]) -> Image<'l, 'a> {
        Image {
            linker,
            frames,
            got_slot: FastMap::default(),
            got_keys: Vec::new(),
            got_slots: 0,
            got_dynamic: 0,
            section_dynamic: 0,
            plt: Vec::new(),
            plt_index: FastMap::default(),
            imports: Vec::new(),
            dynsym_index: FastMap::default(),
            exports: Vec::new(),
            export_hashes: Vec::new(),
            outputs: Vec::new(),
            sec_base: Vec::new(),
            addresses: Vec::new(),
            out_index: Vec::new(),
            section_slots: Vec::new(),
            dynstr: vec![0],
            dynstr_map: FastMap::default(),
            needed: Vec::new(),
            runpath: None,
            soname: None,
            versym: Vec::new(),
            verneed: Vec::new(),
            dynamic_tags: Vec::new(),
            gnu_hash_buckets: 1,
            gnu_hash_mask_words: 1,
            eh_fdes: 0,
            eh_bytes: 0,
            tls_start: 0,
            tls_bytes: 0,
            tls_align: 1,
            segments: Vec::new(),
            phdr_count: 0,
            file_bytes: 0,
            image_end: 0,
            text_end: 0,
            data_end: 0,
            shstrtab: vec![0],
            shstrtab_offset: 0,
            symtab: SymbolTable::default(),
            growth: Growth::default(),
            command_line: Vec::new(),
            section_headers_offset: 0,
            synthetic_values: FastMap::default(),
            got_addr: 0,
            plt_addr: 0,
            tp_base_addr: 0,
            global_values: Vec::new(),
            global_kinds: Vec::new(),
            global_dynsym: Vec::new(),
            global_got_addr: Vec::new(),
            global_got_tlsgd: Vec::new(),
            global_got_tpoff: Vec::new(),
            tls_ld_slot: u32::MAX,
            relax_tls_ld: false,
            merge: MergeTable::default(),
            merge_addr: 0,
            merge_out_index: u32::MAX,
            icf: IcfMap::default(),
            relative_skew: if nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkRelativeAddend) {
                8
            } else {
                0
            },
            base_vaddr: if !linker.options.pie && !linker.options.shared {
                0x40_0000
            } else {
                0
            },
        }
    }

    #[inline]
    fn is_non_pie(&self) -> bool {
        self.base_vaddr != 0
    }

    #[inline]
    fn file_off(&self, vaddr: u64) -> u64 {
        vaddr - self.base_vaddr
    }

    fn direct_has_size_marker(&self) -> bool {
        for object in &self.linker.objects {
            if self.linker.is_member(object.file) {
                continue;
            }
            for index in 1..object.sections.len() {
                if object.sections[index].flags & elf::SHF_ALLOC == 0 && object.name_is(index as u32, b".nanorust.opt.size") {
                    return true;
                }
            }
        }
        false
    }

    pub fn build(
        mut self,
        output: &mut dyn crate::OutputFile,
        mark: &mut dyn FnMut(&'static str),
        fingerprint: u64,
    ) -> Result<(u64, Vec<u8>), LinkError> {
        let size_opt = self.direct_has_size_marker();
        let incremental = !self.is_non_pie()
            && output.wants_incremental()
            && !self.linker.options.strip_all
            && self.linker.options.optimize == 0
            && !size_opt
            && self.linker.options.icf == crate::args::Icf::None;
        let (icf_mode, dedup_lsdas, skip_direct) = if incremental && self.linker.options.gc_sections && !self.linker.options.icf_explicit {
            (crate::args::Icf::Safe, true, true)
        } else if (size_opt || (!incremental && self.linker.options.icf == crate::args::Icf::None))
            && self.linker.options.gc_sections
            && !self.linker.options.icf_explicit
        {
            (crate::args::Icf::Safe, true, false)
        } else {
            (self.linker.options.icf, !incremental && self.linker.options.gc_sections, false)
        };
        self.merge = MergeTable::build(self.linker, incremental);
        mark("merge");
        self.icf = icf::fold(self.linker, self.frames, icf_mode, dedup_lsdas, skip_direct, &self.merge);
        mark("icf");
        self.scan()?;
        mark("scan");
        self.dynamic_symbols();
        self.layout(incremental, mark)?;
        self.prepare_reloc_tables();
        mark("layout");
        let bytes = self.file_bytes;
        let (relative_total, parts, mut state) = if !self.is_non_pie()
            && let Some(sink) = output
                .create_stream(&self.linker.options.output, bytes)
                .map_err(LinkError::Output)?
        {
            mark("allocate");
            if incremental && crate::par::threads() > 1 {
                let builder = self.state_serial(fingerprint);
                mark("state_prep");
                let image: &Image = &self;
                let (written, state) = std::thread::scope(|scope| {
                    let handle = scope.spawn(move || builder.finish());
                    let written = image.write_stream(sink, mark);
                    (written, handle.join().expect("the state thread finishes"))
                });
                let (relative_total, parts) = written?;
                (relative_total, parts, state)
            } else {
                let (relative_total, parts) = self.write_stream(sink, mark)?;
                let state = if incremental {
                    self.state_serial(fingerprint).finish()
                } else {
                    Vec::new()
                };
                (relative_total, parts, state)
            }
        } else {
            let out = output.buffer(&self.linker.options.output, bytes).map_err(LinkError::Output)?;
            assert_eq!(out.len() as u64, bytes);
            mark("allocate");
            if incremental && crate::par::threads() > 1 {
                let builder = self.state_serial(fingerprint);
                mark("state_prep");
                let image: &Image = &self;
                let (written, state) = std::thread::scope(|scope| {
                    let handle = scope.spawn(move || builder.finish());
                    let written = image.write(out, mark);
                    (written, handle.join().expect("the state thread finishes"))
                });
                let (relative_total, parts) = written?;
                (relative_total, parts, state)
            } else {
                let (relative_total, parts) = self.write(out, mark)?;
                let state = if incremental {
                    self.state_serial(fingerprint).finish()
                } else {
                    Vec::new()
                };
                (relative_total, parts, state)
            }
        };
        if incremental {
            state::set_relative_total(&mut state, relative_total);
            state::set_digests(&mut state, &parts);
            mark("state");
        }
        Ok((bytes, state))
    }

    fn prepare_reloc_tables(&mut self) {
        let count = self.linker.symbols.len();
        const SYM_CHUNK: usize = 16384;
        let mut values = vec![0u64; count];
        let mut kinds = vec![GK_ZERO; count];
        let image: &Image = self;
        let mut pairs: Vec<(usize, &mut [u64], &mut [u8])> = values
            .chunks_mut(SYM_CHUNK)
            .zip(kinds.chunks_mut(SYM_CHUNK))
            .enumerate()
            .map(|(chunk_index, (v, k))| (chunk_index * SYM_CHUNK, v, k))
            .collect();
        crate::par::for_each_mut(&mut pairs, |_, (start, local_values, local_kinds)| {
            let base_id = *start;
            for pos in 0..local_values.len() {
                let id = (base_id + pos) as u32;
                match image.global_target(id) {
                    Target::Section { object, section, offset } => {
                        if image.merge.is_merged(object, section) {
                            if let Some(addr) = image.merge.resolve(object, section, offset, image.merge_addr) {
                                local_values[pos] = addr;
                                local_kinds[pos] = GK_SECTION;
                            } else {
                                local_kinds[pos] = GK_DISCARDED;
                            }
                        } else {
                            let base = image.sec_addr(object, section);
                            if base == u64::MAX {
                                local_kinds[pos] = GK_DISCARDED;
                            } else {
                                local_values[pos] = base.wrapping_add(offset);
                                local_kinds[pos] = GK_SECTION;
                            }
                        }
                    }
                    Target::Synthetic(sym_id) => {
                        local_values[pos] = image.synthetic_values.get(&sym_id).copied().unwrap_or(0);
                        local_kinds[pos] = GK_SYNTHETIC;
                    }
                    Target::Shared(sym_id) => {
                        local_values[pos] = image
                            .plt_index
                            .get(&sym_id)
                            .map_or(0, |&slot| image.plt_addr + slot as u64 * PLT_ENTRY_BYTES);
                        local_kinds[pos] = GK_SHARED;
                    }
                    Target::Absolute(value) => {
                        local_values[pos] = value;
                        local_kinds[pos] = GK_ABSOLUTE;
                    }
                    Target::Undefined(_) | Target::Zero => {
                        local_kinds[pos] = GK_ZERO;
                    }
                }
            }
        });
        let mut dynsym = vec![0u32; count];
        for (&id, &index) in &self.dynsym_index {
            dynsym[id as usize] = index;
        }
        let mut got_addr: Vec<u32> = Vec::new();
        let mut got_tlsgd: Vec<u32> = Vec::new();
        let mut got_tpoff: Vec<u32> = Vec::new();
        if !self.got_slot.is_empty() {
            for &key in &self.got_keys {
                let slot = self.got_slot[&key];
                match key {
                    GotKey::Address(Target::Shared(id) | Target::Synthetic(id)) => {
                        if got_addr.is_empty() {
                            got_addr = vec![0u32; count];
                        }
                        got_addr[id as usize] = slot + 1;
                    }
                    GotKey::TlsGd(Target::Shared(id) | Target::Synthetic(id)) => {
                        if got_tlsgd.is_empty() {
                            got_tlsgd = vec![0u32; count];
                        }
                        got_tlsgd[id as usize] = slot + 1;
                    }
                    GotKey::TpOff(Target::Shared(id) | Target::Synthetic(id)) => {
                        if got_tpoff.is_empty() {
                            got_tpoff = vec![0u32; count];
                        }
                        got_tpoff[id as usize] = slot + 1;
                    }
                    _ => {}
                }
            }
        }
        self.tls_ld_slot = self.got_slot.get(&GotKey::TlsLd).copied().unwrap_or(u32::MAX);
        self.global_values = values;
        self.global_kinds = kinds;
        self.global_dynsym = dynsym;
        self.global_got_addr = got_addr;
        self.global_got_tlsgd = got_tlsgd;
        self.global_got_tpoff = got_tpoff;
    }

    fn global_target(&self, id: u32) -> Target {
        let symbol = &self.linker.symbols[id as usize];
        match symbol.state {
            State::Defined { object, index } => {
                let (shndx, value) = self.linker.objects[object as usize].symbol_shndx_value(index);
                if shndx == elf::SHN_ABS {
                    Target::Absolute(value)
                } else if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                    Target::Section {
                        object,
                        section: shndx,
                        offset: value,
                    }
                } else {
                    Target::Zero
                }
            }
            State::Shared { .. } => Target::Shared(id),
            State::Synthetic => Target::Synthetic(id),
            State::Undefined => {
                if self.linker.options.shared && !self.linker.options.no_undefined {
                    Target::Shared(id)
                } else {
                    Target::Undefined(id)
                }
            }
        }
    }

    fn target(&self, object: u32, index: u32) -> Target {
        let file = &self.linker.objects[object as usize];
        if let Some(id) = file.global(index)
            && id != u32::MAX
        {
            let target = self.global_target(id);
            if matches!(target, Target::Undefined(_)) && file.symbol(index).weak() {
                return Target::Zero;
            }
            return target;
        }
        if index == 0 {
            return Target::Zero;
        }
        let sym = file.symbol(index);
        if sym.shndx == elf::SHN_ABS {
            Target::Absolute(sym.value)
        } else if sym.regular() {
            Target::Section {
                object,
                section: sym.shndx,
                offset: sym.value,
            }
        } else {
            Target::Zero
        }
    }

    fn import(&mut self, id: u32) {
        if !self.dynsym_index.contains_key(&id) {
            self.imports.push(id);
            self.dynsym_index.insert(id, self.imports.len() as u32);
        }
    }

    fn got(&mut self, key: GotKey) {
        if self.got_slot.contains_key(&key) {
            return;
        }
        self.got_slot.insert(key, self.got_slots);
        self.got_keys.push(key);
        let (slots, dynamic) = match key {
            GotKey::Address(Target::Section { .. } | Target::Synthetic(_)) => (1, u64::from(!self.is_non_pie())),
            GotKey::Address(Target::Shared(_)) => (1, 1),
            GotKey::Address(_) => (1, 0),
            GotKey::TlsGd(Target::Shared(_)) => (2, 2),
            GotKey::TlsGd(_) | GotKey::TlsLd => (2, self.linker.options.shared as u64),
            GotKey::TpOff(Target::Shared(_)) => (1, 1),
            GotKey::TpOff(_) => (1, self.linker.options.shared as u64),
        };
        self.got_slots += slots;
        self.got_dynamic += dynamic;
        if let GotKey::Address(Target::Shared(id)) | GotKey::TlsGd(Target::Shared(id)) | GotKey::TpOff(Target::Shared(id)) = key {
            self.import(id);
        }
    }

    fn symbol_label(&self, object: u32, index: u32) -> String {
        let file = &self.linker.objects[object as usize];
        let sym = file.symbol(index);
        let name = if sym.kind() == elf::STT_SECTION && sym.regular() {
            file.section_name(sym.shndx)
        } else {
            file.symbol_name(&sym)
        };
        format!("{} in {}", String::from_utf8_lossy(name), self.linker.name(file.file))
    }

    fn shared_kind(&self, id: u32) -> u8 {
        match self.linker.symbols[id as usize].state {
            State::Shared { file, index } => self.linker.shared[file as usize].symbol(index).kind(),
            _ => elf::STT_NOTYPE,
        }
    }

    fn note_undefined(&self, object: u32, id: u32, out: &mut ScanOut) {
        if out.undefined.len() < UNDEFINED_REPORTED_MAX {
            let name = String::from_utf8_lossy(self.linker.symbols[id as usize].name).into_owned();
            if !out.undefined.iter().any(|(seen, _)| *seen == name) {
                let from = self.linker.name(self.linker.objects[object as usize].file);
                out.undefined.push((name, from));
            }
        }
    }

    fn scan_rela(
        &self,
        object: u32,
        rela: elf::Rela,
        data: &[u8],
        writable: bool,
        global_targets: &[Target],
        out: &mut ScanOut,
    ) -> Result<(), LinkError> {
        if rela.kind == R_X86_64_NONE {
            return Ok(());
        }
        let file = &self.linker.objects[object as usize];
        let target = if rela.symbol < file.first_global {
            match rela.kind {
                R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_PC64 | R_X86_64_DTPOFF32 | R_X86_64_DTPOFF64 | R_X86_64_GOTOFF64
                | R_X86_64_GOTPC32 | R_X86_64_GOTPC64 => return Ok(()),
                R_X86_64_TPOFF32 if !self.linker.options.shared => return Ok(()),
                R_X86_64_64 => {
                    if !self.is_non_pie() && rela.symbol != 0 {
                        let shndx = file.symbol_shndx(rela.symbol);
                        if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                            if !writable {
                                return Err(LinkError::Unsupported(format!(
                                    "text relocation R_X86_64_64 against {}",
                                    self.symbol_label(object, rela.symbol)
                                )));
                            }
                            out.dynamic += 1;
                        }
                    }
                    return Ok(());
                }
                R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX if rela.symbol != 0 => {
                    let shndx = file.symbol_shndx(rela.symbol);
                    let local = shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE;
                    if relaxation(rela.kind, data, rela.offset, local) != Relaxation::None {
                        return Ok(());
                    }
                }
                _ => {}
            }
            self.target(object, rela.symbol)
        } else if let Some(id) = file.global(rela.symbol)
            && id != u32::MAX
        {
            let target = match global_targets[id as usize] {
                Target::Undefined(_) if file.symbol(rela.symbol).weak() => Target::Zero,
                other => other,
            };
            match target {
                Target::Section { .. } | Target::Synthetic(_) => match rela.kind {
                    R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_PC64 | R_X86_64_DTPOFF32 | R_X86_64_DTPOFF64 | R_X86_64_GOTOFF64
                    | R_X86_64_GOTPC32 | R_X86_64_GOTPC64 => return Ok(()),
                    R_X86_64_TPOFF32 if !self.linker.options.shared => return Ok(()),
                    R_X86_64_64 => {
                        if !self.is_non_pie() {
                            if !writable {
                                return Err(LinkError::Unsupported(format!(
                                    "text relocation R_X86_64_64 against {}",
                                    self.symbol_label(object, rela.symbol)
                                )));
                            }
                            out.dynamic += 1;
                        }
                        return Ok(());
                    }
                    _ => {}
                },
                _ => {}
            }
            target
        } else {
            self.target(object, rela.symbol)
        };
        if let Target::Undefined(id) = target {
            self.note_undefined(object, id, out);
            return Ok(());
        }
        match rela.kind {
            R_X86_64_64 => match target {
                Target::Section { .. } | Target::Synthetic(_) => {
                    if !self.is_non_pie() {
                        if !writable {
                            return Err(LinkError::Unsupported(format!(
                                "text relocation R_X86_64_64 against {}",
                                self.symbol_label(object, rela.symbol)
                            )));
                        }
                        out.dynamic += 1;
                    }
                }
                Target::Shared(id) => {
                    if !writable {
                        return Err(LinkError::Unsupported(format!(
                            "text relocation R_X86_64_64 against {}",
                            self.symbol_label(object, rela.symbol)
                        )));
                    }
                    out.dynamic += 1;
                    out.imports.push(id);
                }
                _ => {}
            },
            R_X86_64_PC32 | R_X86_64_PLT32 => {
                if let Target::Shared(id) = target {
                    let kind = self.shared_kind(id);
                    let undef_plt = rela.kind == R_X86_64_PLT32 && matches!(self.linker.symbols[id as usize].state, State::Undefined);
                    if kind != elf::STT_FUNC && kind != elf::STT_GNU_IFUNC && !undef_plt {
                        return Err(LinkError::Unsupported(format!(
                            "copy relocation for {}",
                            self.symbol_label(object, rela.symbol)
                        )));
                    }
                    out.plt.push(id);
                    out.got(GotKey::Address(target));
                }
            }
            R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                let local = matches!(target, Target::Section { .. } | Target::Synthetic(_));
                if relaxation(rela.kind, data, rela.offset, local) == Relaxation::None {
                    out.got(GotKey::Address(target));
                }
            }
            R_X86_64_32 | R_X86_64_32S | R_X86_64_PC64 | R_X86_64_TPOFF32 => {
                let absolute = matches!(target, Target::Absolute(_) | Target::Zero);
                let shared = matches!(target, Target::Shared(_));
                let local_exec_in_library = rela.kind == R_X86_64_TPOFF32 && self.linker.options.shared;
                let abs32_disallowed = (rela.kind == R_X86_64_32 || rela.kind == R_X86_64_32S) && !absolute && !self.is_non_pie();
                if abs32_disallowed || shared || local_exec_in_library {
                    return Err(LinkError::Unsupported(format!(
                        "relocation {} against {} in a position-independent executable",
                        rela.kind,
                        self.symbol_label(object, rela.symbol)
                    )));
                }
            }
            R_X86_64_TLSGD => out.got(GotKey::TlsGd(target)),
            R_X86_64_TLSLD => out.got(GotKey::TlsLd),
            R_X86_64_GOTTPOFF => out.got(GotKey::TpOff(target)),
            R_X86_64_DTPOFF32 | R_X86_64_DTPOFF64 | R_X86_64_GOTOFF64 | R_X86_64_GOTPC32 | R_X86_64_GOTPC64 => {}
            _ => {
                return Err(LinkError::Unsupported(format!(
                    "relocation type {} against {}",
                    rela.kind,
                    self.symbol_label(object, rela.symbol)
                )));
            }
        }
        Ok(())
    }

    fn scan_target(&self, object: u32, symbol: u32, global_targets: &[Target]) -> Target {
        let file = &self.linker.objects[object as usize];
        if symbol < file.first_global {
            self.target(object, symbol)
        } else if let Some(id) = file.global(symbol)
            && id != u32::MAX
        {
            match global_targets[id as usize] {
                Target::Undefined(_) if file.symbol(symbol).weak() => Target::Zero,
                other => other,
            }
        } else {
            self.target(object, symbol)
        }
    }

    fn scan_object(&self, object_index: usize, frames: &[u32], global_targets: &[Target]) -> Result<ScanOut, LinkError> {
        let linker = self.linker;
        let object = &linker.objects[object_index];
        let mut out = ScanOut::default();
        let count = object.symbol_count();
        let has_merge = self.merge.object_has(object_index as u32);
        let can_relax_tls = !linker.options.shared;
        for section in 0..object.sections.len() {
            if object.state[section] != STATE_LIVE
                || (has_merge && self.merge.is_merged(object_index as u32, section as u32))
                || self.icf.is_folded(object_index as u32, section as u32)
            {
                continue;
            }
            let table = object.relocations(section as u32);
            if table.is_empty() {
                continue;
            }
            let writable = object.sections[section].flags & elf::SHF_WRITE != 0;
            let data = object.data(section as u32);
            let rela_count = table.len() / elf::RELA_BYTES;
            let mut index = 0;
            while index < rela_count {
                let rela = elf::rela_at(table, index);
                if rela.symbol >= count {
                    return Err(LinkError::Malformed {
                        file: linker.name(object.file),
                        what: "relocation symbol out of range".to_string(),
                    });
                }
                if can_relax_tls {
                    if rela.kind == R_X86_64_TLSGD {
                        if matches!(
                            self.scan_target(object_index as u32, rela.symbol, global_targets),
                            Target::Section { .. }
                        ) {
                            let next = if index + 1 < rela_count {
                                Some(elf::rela_at(table, index + 1))
                            } else {
                                None
                            };
                            let next_ok = next.is_some_and(|n| is_tls_get_addr_symbol(object, n.symbol));
                            if tls_gd_relaxation(data, rela, next, next_ok) != TlsGdRelax::None {
                                index += 2;
                                continue;
                            }
                        }
                    } else if rela.kind == R_X86_64_GOTTPOFF {
                        if matches!(
                            self.scan_target(object_index as u32, rela.symbol, global_targets),
                            Target::Section { .. }
                        ) && tls_ie_relaxation(data, rela) != TlsIeRelax::None
                        {
                            index += 1;
                            continue;
                        }
                    } else if rela.kind == R_X86_64_TLSLD {
                        let next = if index + 1 < rela_count {
                            Some(elf::rela_at(table, index + 1))
                        } else {
                            None
                        };
                        let next_ok = next.is_some_and(|n| is_tls_get_addr_symbol(object, n.symbol));
                        if tls_ld_relaxation(data, rela, next, next_ok) != TlsLdRelax::None {
                            out.saw_tls_ld = true;
                            if let Some(next_rela) = next {
                                out.tls_ld_skipped.push((object_index as u32, section as u32, next_rela));
                            }
                            index += 2;
                            continue;
                        } else {
                            out.unrelaxed_tls_ld = true;
                        }
                    }
                }
                self.scan_rela(object_index as u32, rela, data, writable, global_targets, &mut out)?;
                index += 1;
            }
        }
        for &frame_index in frames {
            let frame = &self.frames[frame_index as usize];
            let table = object.relocations(frame.section);
            let data = object.data(frame.section);
            for record in frame.records.iter().filter(|record| record.live && !record.duplicate) {
                for index in record.relocation_first..record.relocation_end {
                    self.scan_rela(
                        object_index as u32,
                        elf::rela_at(table, index as usize),
                        data,
                        false,
                        global_targets,
                        &mut out,
                    )?;
                }
            }
        }
        Ok(out)
    }

    fn dedup_cies(&mut self) -> Result<(), LinkError> {
        type CieRela = (u32, u32, i64, Target);
        type CieKey = (Vec<u8>, Vec<CieRela>);
        struct FrameSummary {
            cies: Vec<(usize, u32, u64, CieKey)>,
            fde_bytes: u64,
            fdes: u64,
        }
        let linker = self.linker;
        let summary_weights: Vec<u64> = self.frames.iter().map(|frame| frame.records.len() as u64).collect();
        let summaries: Vec<FrameSummary> = crate::par::map_work_steal_lpt(&summary_weights, |frame_index| {
            let frame = &self.frames[frame_index];
            let file = &linker.objects[frame.object as usize];
            let data = file.data(frame.section);
            let table = file.relocations(frame.section);
            let mut cies = Vec::new();
            let mut fde_bytes = 0u64;
            let mut fdes = 0u64;
            for (record_index, record) in frame.records.iter().enumerate() {
                if !record.live {
                    continue;
                }
                if record.cie != NONE {
                    fde_bytes += record.size as u64;
                    fdes += 1;
                    continue;
                }
                let input = record.input as usize;
                let size = record.size as usize;
                let mut normalized = data[input + 4..input + size].to_vec();
                let mut relas = Vec::new();
                for index in record.relocation_first..record.relocation_end {
                    let rela = elf::rela_at(table, index as usize);
                    let delta = (rela.offset - record.input as u64) as usize;
                    let width = relocation_bytes(rela.kind);
                    if delta >= 4 && delta + width <= size {
                        normalized[delta - 4..delta - 4 + width].fill(0);
                    }
                    let target = if rela.symbol == 0 {
                        Target::Zero
                    } else if let Some(id) = file.global(rela.symbol)
                        && id != u32::MAX
                    {
                        match linker.symbols[id as usize].state {
                            State::Defined { object, index } => {
                                let (shndx, value) = linker.objects[object as usize].symbol_shndx_value(index);
                                if shndx == elf::SHN_ABS {
                                    Target::Absolute(value)
                                } else if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                                    Target::Section {
                                        object,
                                        section: shndx,
                                        offset: value,
                                    }
                                } else {
                                    Target::Zero
                                }
                            }
                            State::Shared { .. } => Target::Shared(id),
                            State::Synthetic => Target::Synthetic(id),
                            State::Undefined => Target::Undefined(id),
                        }
                    } else {
                        let (shndx, value) = file.symbol_shndx_value(rela.symbol);
                        if shndx == elf::SHN_ABS {
                            Target::Absolute(value)
                        } else if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                            Target::Section {
                                object: frame.object,
                                section: shndx,
                                offset: value,
                            }
                        } else {
                            Target::Zero
                        }
                    };
                    relas.push((delta as u32, rela.kind, rela.addend, target));
                }
                cies.push((record_index, record.size, fde_bytes, (normalized, relas)));
            }
            FrameSummary { cies, fde_bytes, fdes }
        });
        struct FramePlan {
            base: u64,
            decisions: Vec<(usize, u32, bool)>,
        }
        let mut canonical: FastMap<CieKey, u32> = FastMap::default();
        let mut frame_plans: Vec<FramePlan> = Vec::with_capacity(summaries.len());
        let mut eh_bytes = 0u64;
        let mut eh_fdes = 0u64;
        for summary in summaries {
            let frame_base = eh_bytes;
            let mut cie_bytes = 0u64;
            let mut decisions = Vec::with_capacity(summary.cies.len());
            for (record_index, size, fde_before, key) in summary.cies {
                if let Some(&existing) = canonical.get(&key) {
                    decisions.push((record_index, existing, true));
                } else {
                    let at = (frame_base + cie_bytes + fde_before) as u32;
                    canonical.insert(key, at);
                    decisions.push((record_index, at, false));
                    cie_bytes += size as u64;
                }
            }
            eh_bytes += cie_bytes + summary.fde_bytes;
            eh_fdes += summary.fdes;
            frame_plans.push(FramePlan {
                base: frame_base,
                decisions,
            });
        }
        if eh_bytes + 4 > u32::MAX as u64 {
            return Err(LinkError::Overflow(".eh_frame larger than 4 GiB".to_string()));
        }
        let mut work: Vec<(&mut EhFrame, FramePlan)> = self.frames.iter_mut().zip(frame_plans).collect();
        let frame_weights: Vec<u64> = work.iter().map(|(frame, _)| frame.records.len() as u64).collect();
        crate::par::for_each_mut_work_steal_lpt(&mut work, &frame_weights, |_, (frame, plan)| {
            let mut cursor = plan.base;
            let mut cie_pos = 0usize;
            for (record_index, record) in frame.records.iter_mut().enumerate() {
                if !record.live {
                    continue;
                }
                if record.cie == NONE {
                    let (k_idx, output, duplicate) = plan.decisions[cie_pos];
                    debug_assert_eq!(k_idx, record_index);
                    cie_pos += 1;
                    record.output = output;
                    record.duplicate = duplicate;
                    if !duplicate {
                        cursor += record.size as u64;
                    }
                } else {
                    record.output = cursor as u32;
                    record.duplicate = false;
                    cursor += record.size as u64;
                }
            }
        });
        self.eh_bytes = if self.frames.is_empty() || eh_bytes == 0 { 0 } else { eh_bytes + 4 };
        self.eh_fdes = eh_fdes;
        Ok(())
    }

    fn scan(&mut self) -> Result<(), LinkError> {
        self.dedup_cies()?;
        let linker = self.linker;
        let symbol_count = linker.symbols.len();
        let mut global_targets = vec![Target::Zero; symbol_count];
        let shared: &Image = self;
        if symbol_count > 0 {
            const SCAN_SYM_CHUNK: usize = 16384;
            let mut chunks: Vec<(usize, &mut [Target])> = global_targets
                .chunks_mut(SCAN_SYM_CHUNK)
                .enumerate()
                .map(|(chunk, slice)| (chunk * SCAN_SYM_CHUNK, slice))
                .collect();
            crate::par::for_each_mut(&mut chunks, |_, (first, slice)| {
                for (offset, slot) in slice.iter_mut().enumerate() {
                    *slot = shared.global_target((*first + offset) as u32);
                }
            });
        }
        let mut frames_of: Vec<Vec<u32>> = vec![Vec::new(); linker.objects.len()];
        for (index, frame) in self.frames.iter().enumerate() {
            frames_of[frame.object as usize].push(index as u32);
        }
        let shared: &Image = self;
        let scan_weights: Vec<u64> = linker.objects.iter().map(|object| object.bytes.len() as u64).collect();
        let results = crate::par::map_work_steal_lpt(&scan_weights, |object_index| {
            shared.scan_object(object_index, &frames_of[object_index], &global_targets)
        });
        let mut seen_import = vec![false; symbol_count];
        let mut seen_plt = vec![false; symbol_count];
        let mut undefined: Vec<String> = Vec::new();
        let mut any_saw_tls_ld = false;
        let mut any_unrelaxed_tls_ld = false;
        let mut skipped_tls_ld: Vec<(u32, u32, elf::Rela)> = Vec::new();
        for result in results {
            let out = result?;
            any_saw_tls_ld |= out.saw_tls_ld;
            any_unrelaxed_tls_ld |= out.unrelaxed_tls_ld;
            skipped_tls_ld.extend(out.tls_ld_skipped);
            for &id in &out.imports {
                if !seen_import[id as usize] {
                    seen_import[id as usize] = true;
                    self.import(id);
                }
            }
            for &id in &out.plt {
                if !seen_plt[id as usize] {
                    seen_plt[id as usize] = true;
                    self.plt_index.insert(id, self.plt.len() as u32);
                    self.plt.push(id);
                }
            }
            for &key in &out.got {
                self.got(key);
            }
            self.section_dynamic += out.dynamic;
            for (name, from) in out.undefined {
                if undefined.len() < UNDEFINED_REPORTED_MAX && !undefined.iter().any(|seen| seen.starts_with(&format!("{name} "))) {
                    undefined.push(format!("{name} (referenced from {from})"));
                }
            }
        }
        if !self.linker.options.shared && any_saw_tls_ld && !any_unrelaxed_tls_ld {
            self.relax_tls_ld = true;
        } else if any_unrelaxed_tls_ld && !skipped_tls_ld.is_empty() {
            let mut fallback = ScanOut::default();
            for (obj, sec, next_rela) in skipped_tls_ld {
                let file = &self.linker.objects[obj as usize];
                let writable = file.sections[sec as usize].flags & elf::SHF_WRITE != 0;
                let data = file.data(sec);
                self.scan_rela(obj, next_rela, data, writable, &global_targets, &mut fallback)?;
            }
            for &id in &fallback.imports {
                if !seen_import[id as usize] {
                    seen_import[id as usize] = true;
                    self.import(id);
                }
            }
            for &id in &fallback.plt {
                if !seen_plt[id as usize] {
                    seen_plt[id as usize] = true;
                    self.plt_index.insert(id, self.plt.len() as u32);
                    self.plt.push(id);
                }
            }
            for &key in &fallback.got {
                self.got(key);
            }
            self.section_dynamic += fallback.dynamic;
        }
        if !undefined.is_empty() {
            if self.linker.options.shared {
                return Err(LinkError::Unsupported(format!(
                    "undefined symbols in a shared object: {}",
                    undefined.join(", ")
                )));
            }
            return Err(LinkError::Undefined(undefined));
        }
        Ok(())
    }

    fn string(&mut self, bytes: &[u8]) -> u32 {
        if let Some(&offset) = self.dynstr_map.get(bytes) {
            return offset;
        }
        let offset = self.dynstr.len() as u32;
        self.dynstr.extend_from_slice(bytes);
        self.dynstr.push(0);
        self.dynstr_map.insert(bytes.to_vec(), offset);
        offset
    }

    fn soname(&self, file: u32) -> Vec<u8> {
        let shared = &self.linker.shared[file as usize];
        if !shared.soname.is_empty() {
            return shared.soname.to_vec();
        }
        shared.path.rsplit('/').next().unwrap_or(&shared.path).as_bytes().to_vec()
    }

    fn dynamic_symbols(&mut self) {
        let linker = self.linker;
        for (file, shared) in linker.shared.iter().enumerate() {
            if shared.needed {
                let name = self.soname(file as u32);
                let offset = self.string(&name);
                self.needed.push(offset);
            }
        }
        if !linker.options.runpath.is_empty() {
            let joined = linker.options.runpath.join(":");
            self.runpath = Some(self.string(joined.as_bytes()));
        }
        if let Some(soname) = &linker.options.soname {
            self.soname = Some(self.string(soname.as_bytes()));
        }
        let mut exports: Vec<(u32, u32)> = Vec::new();
        for (id, symbol) in linker.symbols.iter().enumerate() {
            let State::Defined { object, index } = symbol.state else { continue };
            if symbol.flags & EXPORT == 0 && !linker.options.export_dynamic {
                continue;
            }
            let sym = linker.objects[object as usize].symbol(index);
            let visible = sym.visibility() == elf::STV_DEFAULT || sym.visibility() == elf::STV_PROTECTED;
            if visible && sym.binding() != elf::STB_LOCAL && symbol.version.is_empty() {
                exports.push((gnu_hash(symbol.name), id as u32));
            }
        }
        let buckets = (exports.len() as u32 / 4).max(1);
        let mask_words = (exports.len() as u32 * 12 / 64).max(1).next_power_of_two();
        exports.sort_by_key(|&(hash, id)| (hash % buckets, id));
        self.gnu_hash_buckets = buckets;
        self.gnu_hash_mask_words = mask_words;
        self.export_hashes = exports.iter().map(|&(hash, _)| hash).collect();
        self.exports = exports.iter().map(|&(_, id)| id).collect();
        let first_export = self.imports.len() as u32 + 1;
        for (offset, &id) in self.exports.clone().iter().enumerate() {
            self.dynsym_index.insert(id, first_export + offset as u32);
        }
        self.versym = vec![0];
        let mut version_index: FastMap<(u32, u16), u16> = FastMap::default();
        let mut next_version = 2u16;
        for position in 0..self.imports.len() {
            let id = self.imports[position];
            let symbol = &linker.symbols[id as usize];
            self.string(symbol.name);
            let State::Shared { file, index } = symbol.state else {
                self.versym.push(elf::VERSION_BASE);
                continue;
            };
            let shared = &linker.shared[file as usize];
            let version = shared.version(index) & elf::VERSYM_INDEX;
            if version <= elf::VERSION_BASE || !shared.needed {
                self.versym.push(elf::VERSION_BASE);
                continue;
            }
            let assigned = match version_index.get(&(file, version)) {
                Some(&assigned) => assigned,
                None => {
                    let assigned = next_version;
                    next_version += 1;
                    version_index.insert((file, version), assigned);
                    let file_name = self.soname(file);
                    let file_offset = self.string(&file_name);
                    let version_name = shared.version_name(version);
                    let name_offset = self.string(version_name);
                    let entry = (elf_hash(version_name), name_offset, assigned);
                    match self.verneed.iter_mut().find(|(offset, _)| *offset == file_offset) {
                        Some((_, versions)) => versions.push(entry),
                        None => self.verneed.push((file_offset, vec![entry])),
                    }
                    assigned
                }
            };
            self.versym.push(assigned);
        }
        for position in 0..self.exports.len() {
            let name = linker.symbols[self.exports[position] as usize].name;
            self.string(name);
            self.versym.push(elf::VERSION_BASE);
        }
    }

    fn dynsym_count(&self) -> u64 {
        1 + self.imports.len() as u64 + self.exports.len() as u64
    }

    fn gnu_hash_bytes(&self) -> u64 {
        16 + 8 * self.gnu_hash_mask_words as u64 + 4 * self.gnu_hash_buckets as u64 + 4 * self.exports.len() as u64
    }

    fn verneed_bytes(&self) -> u64 {
        self.verneed
            .iter()
            .map(|(_, versions)| VERNEED_ENTRY_BYTES * (1 + versions.len() as u64))
            .sum()
    }

    fn add_synthetic(&mut self, name: &'static [u8], kind: u32, flags: u64, align: u64, size: u64, synthetic: Synthetic) {
        let (class, rank) = class_rank(name, kind, flags);
        let entsize = match synthetic {
            Synthetic::Dynsym => elf::SYM_BYTES as u64,
            Synthetic::RelaDyn => elf::RELA_BYTES as u64,
            Synthetic::Dynamic => DYNAMIC_ENTRY_BYTES,
            Synthetic::Got => GOT_ENTRY_BYTES,
            Synthetic::Versym => 2,
            _ => 0,
        };
        self.outputs.push(Out {
            name,
            kind,
            flags,
            align,
            entsize,
            synthetic,
            members: Vec::new(),
            size,
            address: 0,
            class,
            rank,
        });
    }

    fn collect(&mut self, incremental: bool) {
        let linker = self.linker;
        let mut by_name: FastMap<&'a [u8], u32> = FastMap::default();
        let mut sec_base = Vec::with_capacity(linker.objects.len() + 1);
        let mut total_sections = 0usize;
        for object in &linker.objects {
            sec_base.push(total_sections);
            total_sections += object.sections.len();
        }
        sec_base.push(total_sections);
        self.sec_base = sec_base;
        self.addresses = vec![u64::MAX; total_sections];
        self.out_index = vec![u32::MAX; total_sections];
        let row_weights: Vec<u64> = linker.objects.iter().map(|object| object.sections.len() as u64).collect();
        let rows = crate::par::map_work_steal_lpt(&row_weights, |object_index| {
            let object = &linker.objects[object_index];
            let mut groups: Vec<SectionGroup<'a>> = Vec::new();
            let mut last = usize::MAX;
            for section in 0..object.sections.len() {
                if object.state[section] != STATE_LIVE {
                    continue;
                }
                if self.merge.is_merged(object_index as u32, section as u32) || self.icf.is_folded(object_index as u32, section as u32) {
                    continue;
                }
                let header = object.sections[section];
                let name = output_name_of(object, section as u32, header.kind, header.flags);
                if last == usize::MAX || groups[last].name != name {
                    last = match groups.iter().position(|group| group.name == name) {
                        Some(position) => position,
                        None => {
                            groups.push(SectionGroup {
                                name,
                                kind: header.kind,
                                flags: 0,
                                align: 1,
                                sections: Vec::new(),
                            });
                            groups.len() - 1
                        }
                    };
                }
                let group = &mut groups[last];
                let align = self.icf.section_align(object_index as u32, section as u32, header.align);
                group.align = group.align.max(align);
                group.flags |= header.flags & SHF_EXCLUDE_ALLOC_MASK;
                if header.kind != elf::SHT_NOBITS {
                    group.kind = header.kind;
                }
                group.sections.push(section as u32);
            }
            groups
        });
        self.section_slots = if incremental {
            self.linker.objects.iter().map(|o| vec![0u64; o.sections.len()]).collect()
        } else {
            Vec::new()
        };
        let total_groups: usize = rows.iter().map(Vec::len).sum();
        let mut member_counts: Vec<usize> = Vec::with_capacity(64);
        let mut place_offsets: Vec<usize> = Vec::with_capacity(rows.len() + 1);
        let mut placements: Vec<(u32, usize)> = Vec::with_capacity(total_groups);
        for groups in &rows {
            place_offsets.push(placements.len());
            for group in groups {
                let index = match by_name.get(group.name) {
                    Some(&index) => index,
                    None => {
                        let index = self.outputs.len() as u32;
                        let (class, rank) = class_rank(group.name, group.kind, group.flags);
                        self.outputs.push(Out {
                            name: group.name,
                            kind: group.kind,
                            flags: group.flags,
                            align: 1,
                            entsize: 0,
                            synthetic: Synthetic::None,
                            members: Vec::new(),
                            size: 0,
                            address: 0,
                            class,
                            rank,
                        });
                        member_counts.push(0);
                        by_name.insert(group.name, index);
                        index
                    }
                };
                let out = &mut self.outputs[index as usize];
                out.align = out.align.max(group.align);
                out.flags |= group.flags;
                if group.kind != elf::SHT_NOBITS && out.kind == elf::SHT_NOBITS {
                    out.kind = elf::SHT_PROGBITS;
                }
                let at = member_counts[index as usize];
                member_counts[index as usize] = at + group.sections.len();
                placements.push((index, at));
            }
        }
        place_offsets.push(placements.len());
        for (out, &count) in self.outputs.iter_mut().zip(member_counts.iter()) {
            out.members.resize(count, (0u32, 0u32));
        }
        let out_ptrs: Vec<usize> = self.outputs.iter_mut().map(|out| out.members.as_mut_ptr() as usize).collect();
        crate::par::for_each(rows.len(), |object_index| {
            let obj = object_index as u32;
            let groups = &rows[object_index];
            let places = &placements[place_offsets[object_index]..place_offsets[object_index + 1]];
            for (group, &(out_idx, at)) in groups.iter().zip(places.iter()) {
                let dst = (out_ptrs[out_idx as usize] as *mut (u32, u32)).wrapping_add(at);
                for (i, &section) in group.sections.iter().enumerate() {
                    unsafe {
                        dst.add(i).write((obj, section));
                    }
                }
            }
        });
        for out in &mut self.outputs {
            if out.kind == elf::SHT_NOBITS && out.flags & elf::SHF_TLS == 0 && out.class != 3 {
                out.kind = elf::SHT_PROGBITS;
            }
            if matches!(out.name, b".init_array" | b".fini_array" | b".preinit_array") {
                out.members
                    .sort_by_key(|&(object, section)| init_priority(linker.objects[object as usize].section_name(section)));
            }
        }
    }
}

impl<'l, 'a> Image<'l, 'a> {
    fn layout(&mut self, incremental: bool, mark: &mut dyn FnMut(&'static str)) -> Result<(), LinkError> {
        self.collect(incremental);
        mark("layout_collect");
        let linker = self.linker;
        let options = linker.options;
        let interpreter = options.dynamic_linker.clone().unwrap_or_else(|| DEFAULT_INTERPRETER.to_string());
        let alloc = elf::SHF_ALLOC;
        let write = elf::SHF_WRITE;
        if !options.shared {
            self.add_synthetic(
                b".interp",
                elf::SHT_PROGBITS,
                alloc,
                1,
                interpreter.len() as u64 + 1,
                Synthetic::Interp,
            );
        }
        if options.build_id {
            self.add_synthetic(
                b".note.gnu.build-id",
                elf::SHT_NOTE,
                alloc,
                4,
                (NOTE_HEADER_BYTES + BUILD_ID_BYTES) as u64,
                Synthetic::BuildId,
            );
        }
        let dynsym_bytes = self.dynsym_count() * elf::SYM_BYTES as u64;
        self.add_synthetic(b".dynsym", elf::SHT_DYNSYM, alloc, 8, dynsym_bytes, Synthetic::Dynsym);
        if !self.verneed.is_empty() {
            self.add_synthetic(
                b".gnu.version",
                elf::SHT_GNU_VERSYM,
                alloc,
                2,
                self.dynsym_count() * 2,
                Synthetic::Versym,
            );
            self.add_synthetic(
                b".gnu.version_r",
                elf::SHT_GNU_VERNEED,
                alloc,
                4,
                self.verneed_bytes(),
                Synthetic::Verneed,
            );
        }
        self.add_synthetic(b".gnu.hash", elf::SHT_GNU_HASH, alloc, 8, self.gnu_hash_bytes(), Synthetic::GnuHash);
        self.plan_growth(incremental);
        let rela_bytes = (self.section_dynamic + self.got_dynamic + self.growth.relas) * elf::RELA_BYTES as u64;
        self.add_synthetic(b".rela.dyn", elf::SHT_RELA, alloc, 8, rela_bytes, Synthetic::RelaDyn);
        let growth = self.growth;
        if growth.text != 0 {
            self.add_synthetic(
                b".nanorust.text",
                elf::SHT_PROGBITS,
                alloc | elf::SHF_EXECINSTR,
                GROWTH_ALIGN_BYTES,
                growth.text,
                Synthetic::GrowText,
            );
        }
        if growth.rodata != 0 {
            self.add_synthetic(
                b".nanorust.rodata",
                elf::SHT_PROGBITS,
                alloc,
                GROWTH_ALIGN_BYTES,
                growth.rodata,
                Synthetic::GrowRodata,
            );
        }
        if growth.data != 0 {
            self.add_synthetic(
                b".nanorust.data",
                elf::SHT_PROGBITS,
                alloc | write,
                GROWTH_ALIGN_BYTES,
                growth.data,
                Synthetic::GrowData,
            );
        }
        if !self.merge.bytes.is_empty() {
            let align = self.merge.align;
            let len = self.merge.bytes.len() as u64;
            self.add_synthetic(b".rodata.merge", elf::SHT_PROGBITS, alloc, align, len, Synthetic::Merge);
        }
        if !self.plt.is_empty() {
            let plt_bytes = self.plt.len() as u64 * PLT_ENTRY_BYTES;
            self.add_synthetic(
                b".plt",
                elf::SHT_PROGBITS,
                alloc | elf::SHF_EXECINSTR,
                16,
                plt_bytes,
                Synthetic::Plt,
            );
        }
        self.add_synthetic(
            b".got",
            elf::SHT_PROGBITS,
            alloc | write,
            8,
            (self.got_slots + self.growth.got) as u64 * GOT_ENTRY_BYTES,
            Synthetic::Got,
        );
        if self.eh_bytes > 0 {
            self.add_synthetic(b".eh_frame", elf::SHT_PROGBITS, alloc, 8, self.eh_bytes, Synthetic::EhFrame);
            if options.eh_frame_hdr {
                let hdr_bytes = EH_FRAME_HDR_HEADER_BYTES + 8 * (self.eh_fdes + self.growth.fdes);
                self.add_synthetic(b".eh_frame_hdr", elf::SHT_PROGBITS, alloc, 4, hdr_bytes, Synthetic::EhFrameHdr);
            }
        }
        self.dynamic_tags = self.tags();
        let dynamic_bytes = self.dynamic_tags.len() as u64 * DYNAMIC_ENTRY_BYTES;
        self.add_synthetic(b".dynamic", elf::SHT_DYNAMIC, alloc | write, 8, dynamic_bytes, Synthetic::Dynamic);
        let dynstr_bytes = self.dynstr.len() as u64;
        self.add_synthetic(b".dynstr", elf::SHT_STRTAB, alloc, 1, dynstr_bytes, Synthetic::Dynstr);
        for out in &mut self.outputs {
            let (class, rank) = class_rank(out.name, out.kind, out.flags);
            out.class = class;
            out.rank = rank;
        }
        let mut order: Vec<u32> = (0..self.outputs.len() as u32).collect();
        order.sort_by_key(|&index| {
            let out = &self.outputs[index as usize];
            (out.class, out.rank, index)
        });
        let mut sorted: Vec<Out<'a>> = Vec::with_capacity(self.outputs.len());
        let mut taken: Vec<Option<Out<'a>>> = std::mem::take(&mut self.outputs).into_iter().map(Some).collect();
        for &index in &order {
            sorted.push(taken[index as usize].take().expect("each output section is placed once"));
        }
        self.outputs = sorted;
        mark("layout_synthetic");
        self.place_members();
        mark("layout_members");
        self.assign_addresses();
        self.synthetic_symbols();
        self.got_addr = self.synthetic_address(Synthetic::Got).0;
        self.plt_addr = self.synthetic_address(Synthetic::Plt).0;
        self.tp_base_addr = self.tp_base();
        Ok(())
    }

    fn mark_command_line(&mut self) {
        let linker = self.linker;
        let mut command_line = vec![false; linker.objects.len()];
        let mut object_of_source: FastMap<u32, u32> = FastMap::default();
        for (index, object) in linker.objects.iter().enumerate() {
            object_of_source.insert(object.file, index as u32);
        }
        for input in &linker.resolved {
            if input.kind == state::INPUT_OBJECT
                && let Some(&object) = object_of_source.get(&input.source)
            {
                command_line[object as usize] = true;
            }
        }
        self.command_line = command_line;
    }

    fn plan_growth(&mut self, incremental: bool) {
        self.mark_command_line();
        if !incremental {
            self.growth = Growth::default();
            return;
        }
        let linker = self.linker;
        let mut fde_bytes = vec![0u64; linker.objects.len()];
        for frame in self.frames.iter() {
            let obj = frame.object as usize;
            if self.command_line[obj] {
                let bytes: u64 = frame
                    .records
                    .iter()
                    .filter(|record| record.live)
                    .map(|record| record.size as u64)
                    .sum();
                fde_bytes[obj] += bytes;
            }
        }
        let (mut text, mut rodata, mut data, mut fdes) = (0u64, 0u64, 0u64, 0u64);
        let mut totals = [0u64; 3];
        for (index, object) in linker.objects.iter().enumerate() {
            if !self.command_line[index] {
                continue;
            }
            let (mut object_text, mut object_rodata, mut object_data) = (0u64, 0u64, 0u64);
            for (section, header) in object.sections.iter().enumerate() {
                if object.state[section] != STATE_LIVE || header.flags & elf::SHF_TLS != 0 {
                    continue;
                }
                if self.merge.is_merged(index as u32, section as u32) || self.icf.is_folded(index as u32, section as u32) {
                    continue;
                }
                let bytes = align_up(header.size, header.align);
                if header.flags & elf::SHF_EXECINSTR != 0 {
                    object_text += bytes;
                } else if header.flags & elf::SHF_WRITE == 0 {
                    object_rodata += bytes;
                } else {
                    object_data += bytes;
                }
            }
            let object_fdes = fde_bytes[index];
            text = text.max(object_text);
            rodata = rodata.max(object_rodata + object_fdes);
            data = data.max(object_data);
            totals[0] += object_text;
            totals[1] += object_rodata + object_fdes;
            totals[2] += object_data;
            fdes = fdes.max(object_fdes / 16);
        }
        if text == 0 && rodata == 0 && data == 0 {
            return;
        }
        self.growth = Growth {
            text: align_up(
                (GROWTH_FACTOR * text)
                    .max(totals[0] / GROWTH_TOTAL_DIVISOR)
                    .clamp(GROWTH_TEXT_MIN_BYTES, GROWTH_TEXT_MAX_BYTES),
                GROWTH_ALIGN_BYTES,
            ),
            rodata: align_up(
                (GROWTH_FACTOR * rodata)
                    .max(totals[1] / GROWTH_TOTAL_DIVISOR)
                    .clamp(GROWTH_RODATA_MIN_BYTES, GROWTH_RODATA_MAX_BYTES),
                GROWTH_ALIGN_BYTES,
            ),
            data: align_up(
                (GROWTH_FACTOR * data)
                    .max(totals[2] / GROWTH_TOTAL_DIVISOR)
                    .clamp(GROWTH_DATA_MIN_BYTES, GROWTH_DATA_MAX_BYTES),
                GROWTH_ALIGN_BYTES,
            ),
            fdes: (GROWTH_FACTOR * fdes).clamp(GROWTH_FDES_MIN, GROWTH_FDES_MAX),
            relas: (GROWTH_FACTOR * data / 8).clamp(GROWTH_RELAS_MIN, GROWTH_RELAS_MAX),
            got: (self.got_slots / GROWTH_GOT_DIVISOR).clamp(GROWTH_GOT_MIN, GROWTH_GOT_MAX),
        };
    }

    fn tags(&self) -> Vec<u64> {
        let linker = self.linker;
        let mut tags = vec![elf::DT_NEEDED; self.needed.len()];
        if self.runpath.is_some() {
            tags.push(elf::DT_RUNPATH);
        }
        if self.soname.is_some() {
            tags.push(elf::DT_SONAME);
        }
        if !linker.options.shared {
            tags.push(elf::DT_DEBUG);
        }
        tags.extend_from_slice(&[
            elf::DT_GNU_HASH,
            elf::DT_STRTAB,
            elf::DT_SYMTAB,
            elf::DT_STRSZ,
            elf::DT_SYMENT,
            elf::DT_RELA,
            elf::DT_RELASZ,
            elf::DT_RELAENT,
            elf::DT_RELACOUNT,
        ]);
        let defined = |name: &[u8]| {
            linker
                .lookup(name)
                .is_some_and(|id| matches!(linker.symbols[id as usize].state, State::Defined { .. }))
        };
        if defined(b"_init") {
            tags.push(elf::DT_INIT);
        }
        if defined(b"_fini") {
            tags.push(elf::DT_FINI);
        }
        let has = |name: &[u8]| self.outputs.iter().any(|out| out.name == name);
        if has(b".preinit_array") {
            tags.extend_from_slice(&[elf::DT_PREINIT_ARRAY, elf::DT_PREINIT_ARRAYSZ]);
        }
        if has(b".init_array") {
            tags.extend_from_slice(&[elf::DT_INIT_ARRAY, elf::DT_INIT_ARRAYSZ]);
        }
        if has(b".fini_array") {
            tags.extend_from_slice(&[elf::DT_FINI_ARRAY, elf::DT_FINI_ARRAYSZ]);
        }
        if !self.verneed.is_empty() {
            tags.extend_from_slice(&[elf::DT_VERSYM, elf::DT_VERNEED, elf::DT_VERNEEDNUM]);
        }
        if linker.options.bind_now || (linker.options.shared && linker.options.symbolic) {
            tags.push(elf::DT_FLAGS);
        }
        tags.push(elf::DT_FLAGS_1);
        tags.push(elf::DT_NULL);
        tags
    }

    #[inline]
    fn sec_addr(&self, object: u32, section: u32) -> u64 {
        self.addresses[self.sec_base[object as usize] + section as usize]
    }

    #[inline]
    fn sec_out(&self, object: u32, section: u32) -> u32 {
        self.out_index[self.sec_base[object as usize] + section as usize]
    }

    fn place_members(&mut self) {
        let linker = self.linker;
        let icf = &self.icf;
        let command_line = &self.command_line;
        let mut text_align32: Vec<Vec<u8>> = vec![Vec::new(); self.outputs.len()];
        for (out_index, out) in self.outputs.iter_mut().enumerate() {
            if out.synthetic != Synthetic::None || out.members.is_empty() {
                continue;
            }
            if out.name == b".text" {
                let n = out.members.len();
                let members_ref = out.members.as_slice();
                let mut tags = vec![0u8; n];
                const TIER_CHUNK: usize = 2048;
                if n >= TIER_CHUNK && crate::par::threads() > 1 {
                    let mut chunks: Vec<(usize, &mut [u8])> = tags
                        .chunks_mut(TIER_CHUNK)
                        .enumerate()
                        .map(|(ci, slice)| (ci * TIER_CHUNK, slice))
                        .collect();
                    crate::par::for_each_mut(&mut chunks, |_, (start, slice)| {
                        let base = *start;
                        for (off, slot) in slice.iter_mut().enumerate() {
                            let (obj, sec) = members_ref[base + off];
                            let is_cmd = command_line.get(obj as usize).copied().unwrap_or(false);
                            let name = linker.objects[obj as usize].section_name(sec);
                            let tier = text_section_tier(is_cmd, name);
                            let align32 = u8::from(tier <= 1 && name.starts_with(b".text."));
                            *slot = tier | (align32 << 4);
                        }
                    });
                } else {
                    for (slot, &(obj, sec)) in tags.iter_mut().zip(members_ref.iter()) {
                        let is_cmd = command_line.get(obj as usize).copied().unwrap_or(false);
                        let name = linker.objects[obj as usize].section_name(sec);
                        let tier = text_section_tier(is_cmd, name);
                        let align32 = u8::from(tier <= 1 && name.starts_with(b".text."));
                        *slot = tier | (align32 << 4);
                    }
                }
                let mut counts = [0usize; 4];
                for &tag in &tags {
                    counts[(tag & 3) as usize] += 1;
                }
                let hot_count = counts[0] + counts[1];
                let mut align32_flags = vec![0u8; hot_count];
                if n > 1 {
                    let mut offsets = [0usize; 4];
                    offsets[1] = counts[0];
                    offsets[2] = offsets[1] + counts[1];
                    offsets[3] = offsets[2] + counts[2];
                    let mut sorted = vec![(0u32, 0u32); n];
                    for (&entry, &tag) in out.members.iter().zip(tags.iter()) {
                        let t = (tag & 3) as usize;
                        let pos = offsets[t];
                        offsets[t] = pos + 1;
                        sorted[pos] = entry;
                        if pos < hot_count {
                            align32_flags[pos] = tag >> 4;
                        }
                    }
                    out.members = sorted;
                } else if hot_count == 1 {
                    align32_flags[0] = tags[0] >> 4;
                }
                text_align32[out_index] = align32_flags;
            }
        }
        crate::par::for_each_mut(&mut self.outputs, |_, out| {
            if out.synthetic != Synthetic::None || out.members.len() <= 1 {
                return;
            }
            if matches!(out.name, b".rodata" | b".data.rel.ro" | b".bss" | b".tbss") {
                let n = out.members.len();
                let mut counts = [0usize; 64];
                let mut all_pow2 = true;
                let mut non_empty = 0usize;
                for &(obj, sec) in &out.members {
                    let align = icf.section_align(obj, sec, linker.objects[obj as usize].sections[sec as usize].align);
                    if !align.is_power_of_two() {
                        all_pow2 = false;
                        break;
                    }
                    let b = 63 - (align.trailing_zeros() as usize).min(63);
                    if counts[b] == 0 {
                        non_empty += 1;
                    }
                    counts[b] += 1;
                }
                if !all_pow2 {
                    out.members.sort_by(|&(obj_a, sec_a), &(obj_b, sec_b)| {
                        let align_a = icf.section_align(obj_a, sec_a, linker.objects[obj_a as usize].sections[sec_a as usize].align);
                        let align_b = icf.section_align(obj_b, sec_b, linker.objects[obj_b as usize].sections[sec_b as usize].align);
                        align_b.cmp(&align_a)
                    });
                } else if non_empty > 1 {
                    let mut offsets = [0usize; 64];
                    let mut acc = 0usize;
                    for b in 0..64 {
                        offsets[b] = acc;
                        acc += counts[b];
                    }
                    let mut sorted = vec![(0u32, 0u32); n];
                    for &(obj, sec) in &out.members {
                        let align = icf.section_align(obj, sec, linker.objects[obj as usize].sections[sec as usize].align);
                        let b = 63 - (align.trailing_zeros() as usize).min(63);
                        let pos = offsets[b];
                        offsets[b] = pos + 1;
                        sorted[pos] = (obj, sec);
                    }
                    out.members = sorted;
                }
            }
        });
        let outputs = &self.outputs;
        let text_align32_ref = &text_align32;
        let track_slots = !self.section_slots.is_empty();
        let plan_weights: Vec<u64> = outputs.iter().map(|out| out.members.len() as u64).collect();
        let planned: Vec<(u64, u64, Vec<u64>, Vec<u64>)> = crate::par::map_work_steal_lpt(&plan_weights, |out_index| {
            let out = &outputs[out_index];
            if out.synthetic != Synthetic::None {
                return (out.size, out.align, Vec::new(), Vec::new());
            }
            let align32_flags = text_align32_ref[out_index].as_slice();
            let mut cursor = 0u64;
            let mut max_align = out.align;
            let mut starts = Vec::with_capacity(out.members.len());
            for (pos, &(object, section)) in out.members.iter().enumerate() {
                let obj = &linker.objects[object as usize];
                let header = obj.sections[section as usize];
                let mut align = icf.section_align(object, section, header.align);
                if pos < align32_flags.len() && align32_flags[pos] != 0 && header.size >= 16 {
                    align = align.max(32);
                }
                max_align = max_align.max(align);
                cursor = align_up(cursor, align);
                starts.push(cursor);
                let step = if header.flags & elf::SHF_EXECINSTR != 0
                    && header.size > 0
                    && header.size < 5
                    && !matches!(out.name, b".init" | b".fini")
                {
                    5
                } else {
                    header.size
                };
                cursor += step;
            }
            let slots = if track_slots {
                let mut slots = vec![0u64; out.members.len()];
                let mut next_gt = cursor;
                let mut prev_start = u64::MAX;
                for pos in (0..out.members.len()).rev() {
                    let start = starts[pos];
                    if prev_start != u64::MAX && start < prev_start {
                        next_gt = prev_start;
                    }
                    slots[pos] = next_gt - start;
                    prev_start = start;
                }
                slots
            } else {
                Vec::new()
            };
            (cursor, max_align, starts, slots)
        });
        for (out_index, (size, max_align, _, _)) in planned.iter().enumerate() {
            if self.outputs[out_index].synthetic == Synthetic::None {
                self.outputs[out_index].size = *size;
                self.outputs[out_index].align = self.outputs[out_index].align.max(*max_align);
            }
        }
        if track_slots {
            let mut scatter_chunks: Vec<(u32, usize, usize)> = Vec::new();
            const SCATTER_CHUNK: usize = 4096;
            for (out_index, out) in self.outputs.iter().enumerate() {
                if out.synthetic != Synthetic::None || out.members.is_empty() {
                    continue;
                }
                let mut pos = 0usize;
                while pos < out.members.len() {
                    let end = (pos + SCATTER_CHUNK).min(out.members.len());
                    scatter_chunks.push((out_index as u32, pos, end));
                    pos = end;
                }
            }
            let sec_base = &self.sec_base;
            let outputs_ref = &self.outputs;
            let addr_ptr = self.addresses.as_mut_ptr() as usize;
            let out_ptr = self.out_index.as_mut_ptr() as usize;
            let slot_ptrs: Vec<usize> = self.section_slots.iter_mut().map(|row| row.as_mut_ptr() as usize).collect();
            crate::par::for_each(scatter_chunks.len(), |ci| {
                let (out_u32, start, end) = scatter_chunks[ci];
                let oi = out_u32 as usize;
                let members = &outputs_ref[oi].members[start..end];
                let starts = &planned[oi].2[start..end];
                let slots = &planned[oi].3[start..end];
                let addrs = addr_ptr as *const std::sync::atomic::AtomicU64;
                let outs = out_ptr as *const AtomicU32;
                for ((&(object, section), &addr), &slot) in members.iter().zip(starts.iter()).zip(slots.iter()) {
                    let flat = sec_base[object as usize] + section as usize;
                    let row = slot_ptrs[object as usize] as *const std::sync::atomic::AtomicU64;
                    unsafe {
                        (*addrs.add(flat)).store(addr, Ordering::Relaxed);
                        (*outs.add(flat)).store(out_u32, Ordering::Relaxed);
                        (*row.add(section as usize)).store(slot, Ordering::Relaxed);
                    }
                }
            });
        } else {
            let mut scatter_chunks: Vec<(u32, usize, usize)> = Vec::new();
            const SCATTER_CHUNK: usize = 4096;
            for (out_index, out) in self.outputs.iter().enumerate() {
                if out.synthetic != Synthetic::None || out.members.is_empty() {
                    continue;
                }
                let mut pos = 0usize;
                while pos < out.members.len() {
                    let end = (pos + SCATTER_CHUNK).min(out.members.len());
                    scatter_chunks.push((out_index as u32, pos, end));
                    pos = end;
                }
            }
            let sec_base = &self.sec_base;
            let outputs_ref = &self.outputs;
            let addr_ptr = self.addresses.as_mut_ptr() as usize;
            let out_ptr = self.out_index.as_mut_ptr() as usize;
            crate::par::for_each(scatter_chunks.len(), |ci| {
                let (out_u32, start, end) = scatter_chunks[ci];
                let oi = out_u32 as usize;
                let members = &outputs_ref[oi].members[start..end];
                let starts = &planned[oi].2[start..end];
                let addrs = addr_ptr as *const std::sync::atomic::AtomicU64;
                let outs = out_ptr as *const AtomicU32;
                for (&(object, section), &addr) in members.iter().zip(starts.iter()) {
                    let flat = sec_base[object as usize] + section as usize;
                    unsafe {
                        (*addrs.add(flat)).store(addr, Ordering::Relaxed);
                        (*outs.add(flat)).store(out_u32, Ordering::Relaxed);
                    }
                }
            });
        }
    }

    fn segment_flags(class: u8) -> u32 {
        match class {
            0 => elf::PF_R,
            1 => elf::PF_R | elf::PF_X,
            _ => elf::PF_R | elf::PF_W,
        }
    }

    fn assign_addresses(&mut self) {
        let options = self.linker.options;
        let classes: Vec<u8> = {
            let mut classes: Vec<u8> = self.outputs.iter().map(|out| out.class).collect();
            classes.dedup();
            classes
        };
        let notes = self.outputs.iter().filter(|out| out.kind == elf::SHT_NOTE).count() as u64;
        let tls = self.outputs.iter().any(|out| out.flags & elf::SHF_TLS != 0);
        let relro = options.relro && classes.contains(&2);
        let eh_frame_hdr = self.outputs.iter().any(|out| out.synthetic == Synthetic::EhFrameHdr);
        let loads = classes.iter().filter(|&&class| class != NON_ALLOC_CLASS).count() as u64;
        let interp = !options.shared as u64;
        self.phdr_count = 3 + interp + loads + notes + tls as u64 + relro as u64 + eh_frame_hdr as u64;
        let base = self.base_vaddr;
        let mut cursor = base + (elf::EHDR_BYTES + elf::PHDR_BYTES * self.phdr_count as usize) as u64;
        let mut loads: Vec<Segment> = Vec::new();
        let mut file_end = cursor - base;
        let mut previous_class = u8::MAX;
        let mut tls_start = u64::MAX;
        let mut tls_end = 0u64;
        let mut tls_align = 1u64;
        for out in &self.outputs {
            if out.flags & elf::SHF_TLS != 0 {
                tls_align = tls_align.max(out.align);
            }
        }
        for index in 0..self.outputs.len() {
            let class = self.outputs[index].class;
            if class == NON_ALLOC_CLASS {
                continue;
            }
            if class != previous_class {
                if class != 0 {
                    cursor = align_up(cursor, PAGE_BYTES);
                }
                let start = if class == 0 { base } else { cursor };
                loads.push(Segment {
                    kind: elf::PT_LOAD,
                    flags: Self::segment_flags(class),
                    offset: start - base,
                    address: start,
                    file_bytes: 0,
                    memory_bytes: 0,
                    align: PAGE_BYTES,
                });
                previous_class = class;
            }
            let out = &mut self.outputs[index];
            let tls = out.flags & elf::SHF_TLS != 0;
            let align = if tls && tls_start == u64::MAX { tls_align } else { out.align };
            if tls && out.kind == elf::SHT_NOBITS {
                let address = align_up(cursor, align);
                out.address = address;
                tls_start = tls_start.min(address);
                tls_end = tls_end.max(address + out.size);
                continue;
            }
            cursor = align_up(cursor, align);
            out.address = cursor;
            if tls {
                tls_start = tls_start.min(cursor);
                tls_end = tls_end.max(cursor + out.size);
            }
            cursor += out.size;
            if out.kind != elf::SHT_NOBITS {
                file_end = cursor - base;
            }
            let segment = loads.last_mut().expect("a segment is open");
            segment.file_bytes = file_end.max(segment.offset) - segment.offset;
            segment.memory_bytes = cursor - segment.address;
        }
        self.image_end = cursor;
        self.data_end = file_end;
        for out in self.outputs.iter_mut().filter(|out| out.class == NON_ALLOC_CLASS) {
            file_end = align_up(file_end, out.align);
            out.address = file_end;
            file_end += out.size;
        }
        self.text_end = loads
            .iter()
            .find(|segment| segment.flags & elf::PF_X != 0)
            .map_or(0, |segment| segment.address + segment.memory_bytes);
        if tls_start != u64::MAX {
            self.tls_start = tls_start;
            self.tls_bytes = tls_end - tls_start;
            self.tls_align = tls_align;
        }
        let bases: Vec<u64> = self.outputs.iter().map(|out| out.address).collect();
        let out_index_ref: &[u32] = &self.out_index;
        const ADD_CHUNK: usize = 4096;
        let mut addr_chunks: Vec<(usize, &mut [u64])> = self.addresses.chunks_mut(ADD_CHUNK).enumerate().collect();
        crate::par::for_each_mut(&mut addr_chunks, |_, (chunk_idx, slice)| {
            let base_idx = *chunk_idx * ADD_CHUNK;
            let outs = &out_index_ref[base_idx..base_idx + slice.len()];
            for (address, &out) in slice.iter_mut().zip(outs.iter()) {
                if out != u32::MAX {
                    *address += bases[out as usize];
                }
            }
        });
        self.merge_addr = 0;
        self.merge_out_index = u32::MAX;
        for (out_index, out) in self.outputs.iter().enumerate() {
            if out.synthetic == Synthetic::Merge {
                self.merge_addr = out.address;
                self.merge_out_index = out_index as u32;
            }
        }
        if self.merge_out_index != u32::MAX {
            for sec in &self.merge.sections {
                let flat = self.sec_base[sec.object as usize] + sec.section as usize;
                self.out_index[flat] = self.merge_out_index;
            }
        }
        let track_slots = !self.section_slots.is_empty();
        for &(object_index, section_index, rep_obj, rep_sec) in &self.icf.folded_list {
            let flat = self.sec_base[object_index as usize] + section_index as usize;
            let rep_flat = self.sec_base[rep_obj as usize] + rep_sec as usize;
            self.addresses[flat] = self.addresses[rep_flat];
            self.out_index[flat] = self.out_index[rep_flat];
            if track_slots {
                self.section_slots[object_index as usize][section_index as usize] = self.section_slots[rep_obj as usize][rep_sec as usize];
            }
        }
        self.segments = self.program_headers(loads, relro, tls);
        assert_eq!(self.segments.len() as u64, self.phdr_count);
        for out in &self.outputs {
            self.shstrtab.extend_from_slice(out.name);
            self.shstrtab.push(0);
        }
        self.shstrtab.extend_from_slice(b".shstrtab\0");
        self.shstrtab_offset = file_end;
        let mut cursor = file_end + self.shstrtab.len() as u64;
        if !options.strip_all {
            self.shstrtab.extend_from_slice(b".symtab\0.strtab\0");
            cursor = file_end + self.shstrtab.len() as u64;
            let (units, per_unit, listed, strings_pool, name_offsets, name_bases) = self.symtab_plan();
            let locals: u64 = units
                .iter()
                .zip(per_unit.iter())
                .filter(|(unit, _)| !unit.globals)
                .map(|(_, &count)| count)
                .sum();
            let globals: u64 = units
                .iter()
                .zip(per_unit.iter())
                .filter(|(unit, _)| unit.globals)
                .map(|(_, &count)| count)
                .sum();
            let strings_bytes = strings_pool.len() as u64;
            self.symtab = SymbolTable {
                present: true,
                offset: align_up(cursor, 8),
                count: 1 + locals + globals,
                locals: 1 + locals,
                strings_offset: 0,
                strings_bytes,
                strings_pool,
                units,
                per_unit,
                listed,
                name_offsets,
                name_bases,
            };
            self.symtab.strings_offset = self.symtab.offset + self.symtab.count * elf::SYM_BYTES as u64;
            cursor = self.symtab.strings_offset + self.symtab.strings_bytes;
        }
        self.section_headers_offset = align_up(cursor, 8);
        self.file_bytes = self.section_headers_offset + (elf::SHDR_BYTES * self.section_header_count()) as u64;
    }

    fn section_header_count(&self) -> usize {
        self.outputs.len() + 2 + if self.symtab.present { 2 } else { 0 }
    }

    fn symtab_plan(&self) -> SymtabPlan {
        let discard_all = self.linker.options.discard_all;
        let mut units = Vec::new();
        for (object, file) in self.linker.objects.iter().enumerate() {
            if !discard_all {
                let mut start = 1u32;
                let end_all = file.first_global.max(1);
                while start < end_all {
                    let end = (start + SYMTAB_UNIT_SYMBOLS).min(end_all);
                    units.push(SymbolUnit {
                        object: object as u32,
                        start,
                        end,
                        globals: false,
                    });
                    start = end;
                }
            }
            let mut start = file.first_global.max(1);
            let end_all = file.symbol_count();
            while start < end_all {
                let end = (start + SYMTAB_UNIT_SYMBOLS).min(end_all);
                units.push(SymbolUnit {
                    object: object as u32,
                    start,
                    end,
                    globals: true,
                });
                start = end;
            }
        }
        let strip_anon = true;
        let discard_local_temp = self.linker.options.discard_locals || self.linker.options.strip_debug;
        let unit_weights: Vec<u64> = units.iter().map(|unit| (unit.end - unit.start) as u64).collect();
        let mapped = crate::par::map_work_steal_lpt(&unit_weights, |index| {
            let unit = &units[index];
            let object = unit.object;
            let file = &self.linker.objects[object as usize];
            let symtab = file.symtab;
            let shndx_table = file.shndx;
            let has_shndx = !shndx_table.is_empty();
            let has_merge = self.merge.object_has(object);
            let mut symbols = Vec::new();
            if unit.globals {
                let first_global = file.first_global;
                let globals = file.globals.as_slice();
                let all_syms = self.linker.symbols.as_slice();
                for symbol in unit.start..unit.end {
                    let id = globals[(symbol - first_global) as usize];
                    if id == u32::MAX {
                        continue;
                    }
                    let defined_here = matches!(
                        all_syms[id as usize].state,
                        State::Defined { object: owner, index: at } if owner == object && at == symbol
                    );
                    if !defined_here {
                        continue;
                    }
                    let sym = file.symbol(symbol);
                    if !(sym.shndx == elf::SHN_ABS || (sym.regular() && file.state[sym.shndx as usize] == STATE_LIVE)) {
                        continue;
                    }
                    let vis = sym.other & 3;
                    if sym.shndx != elf::SHN_ABS
                        && self.icf.is_folded(object, sym.shndx)
                        && (self.growth.text == 0
                            || self.linker.is_member(file.file)
                            || file.sections[sym.shndx as usize].flags & elf::SHF_EXECINSTR == 0)
                    {
                        continue;
                    }
                    let unexported = all_syms[id as usize].flags & EXPORT == 0 && !self.linker.options.export_dynamic;
                    let hidden_or_internal = vis == elf::STV_HIDDEN || vis == elf::STV_INTERNAL;
                    let priv_scope = hidden_or_internal || (unexported && (self.growth.text == 0 || self.linker.is_member(file.file)));
                    if priv_scope && self.growth.text == 0 && unexported && sym.kind() != elf::STT_FUNC {
                        continue;
                    }
                    if priv_scope && sym.kind() != elf::STT_FUNC && strip_anon {
                        let name = file.symbol_name(&sym);
                        if name.starts_with(b"anon.")
                            || name.starts_with(b"str.")
                            || name.starts_with(b"alloc_")
                            || name.starts_with(b"const.")
                            || name.starts_with(b"local.")
                            || name.starts_with(b"__nanorust_alloc.")
                            || name.starts_with(b"__nanorust_lsda.")
                            || name.starts_with(b"__nanorust_asm_anchor.")
                            || name.starts_with(b"__unnamed_")
                            || name.starts_with(b"switch.table.")
                            || name.starts_with(b"type_id.")
                            || name.starts_with(b"_MergedGlobals")
                            || name.starts_with(b"__const.")
                            || name.starts_with(b"ref.tmp")
                        {
                            continue;
                        }
                    }
                    symbols.push(symbol);
                }
            } else {
                for symbol in unit.start..unit.end {
                    let at = symbol as usize * elf::SYM_BYTES;
                    let name_off = elf::u32_at(symtab, at);
                    if name_off == 0 {
                        continue;
                    }
                    let kind = symtab[at + 4] & 0xf;
                    if !matches!(kind, elf::STT_NOTYPE | elf::STT_OBJECT | elf::STT_FUNC | elf::STT_TLS) {
                        continue;
                    }
                    if kind != elf::STT_FUNC && self.growth.text == 0 {
                        continue;
                    }
                    let raw = elf::u16_at(symtab, at + 6) as u32;
                    let shndx = if raw == elf::SHN_XINDEX && has_shndx {
                        elf::u32_at(shndx_table, symbol as usize * 4)
                    } else if raw >= elf::RAW_LORESERVE {
                        continue;
                    } else {
                        raw
                    };
                    if shndx == elf::SHN_UNDEF
                        || shndx >= elf::SHN_LORESERVE
                        || file.state[shndx as usize] != STATE_LIVE
                        || self.icf.is_folded(object, shndx)
                        || (has_merge && self.merge.is_merged(object, shndx))
                    {
                        continue;
                    }
                    let name = elf::cstr(file.strtab, name_off as usize).unwrap_or(b"");
                    if name.is_empty()
                        || name.starts_with(b".L")
                        || name.starts_with(b"__nanorust_alloc.")
                        || name.starts_with(b"__nanorust_lsda.")
                        || name.starts_with(b"__nanorust_asm_anchor.")
                        || name.starts_with(b"GCC_except_table")
                        || name.starts_with(b".gcc_except_table.")
                    {
                        continue;
                    }
                    if discard_local_temp && (name.starts_with(b".l") || name.starts_with(b"$")) {
                        continue;
                    }
                    if kind != elf::STT_FUNC
                        && strip_anon
                        && (name.starts_with(b"anon.")
                            || name.starts_with(b"str.")
                            || name.starts_with(b"alloc_")
                            || name.starts_with(b"__unnamed_")
                            || name.starts_with(b"const.")
                            || name.starts_with(b"local.")
                            || name.starts_with(b"switch.table.")
                            || name.starts_with(b"DW.ref.")
                            || name.starts_with(b"type_id.")
                            || name.starts_with(b"_MergedGlobals")
                            || name.starts_with(b"__const.")
                            || name.starts_with(b"ref.tmp"))
                    {
                        continue;
                    }
                    symbols.push(symbol);
                }
            }
            (symbols.len() as u64, symbols)
        });
        let mut per_unit = Vec::with_capacity(mapped.len());
        let mut listed = Vec::with_capacity(mapped.len());
        for (count, symbols) in mapped {
            per_unit.push(count);
            listed.push(symbols);
        }
        let tail_compress = self.growth.text == 0;
        let (strings_pool, name_offsets, name_bases) = build_strtab_pool(self.linker, &units, &listed, tail_compress);
        (units, per_unit, listed, strings_pool, name_offsets, name_bases)
    }

    fn write_symbols(&self, unit: &SymbolUnit, symbols: &[u32], name_offsets: &[u32], entries: &mut [u8]) {
        let object_index = unit.object as usize;
        let file = &self.linker.objects[object_index];
        let has_merge = self.merge.object_has(unit.object);
        let mut at = 0usize;
        for (&index, &name_off) in symbols.iter().zip(name_offsets.iter()) {
            let sym = file.symbol(index);
            let (shndx, mut value) = if sym.shndx == elf::SHN_ABS {
                (elf::SHN_ABS as u16, sym.value)
            } else if has_merge && self.merge.is_merged(unit.object, sym.shndx) {
                let addr = self.merge.resolve(unit.object, sym.shndx, sym.value, self.merge_addr).unwrap_or(0);
                ((self.sec_out(unit.object, sym.shndx) + 1) as u16, addr)
            } else {
                let base = self.sec_addr(unit.object, sym.shndx);
                (
                    (self.sec_out(unit.object, sym.shndx) + 1) as u16,
                    if base == u64::MAX { 0 } else { base.wrapping_add(sym.value) },
                )
            };
            if sym.kind() == elf::STT_TLS {
                value = value.wrapping_sub(self.tls_start);
            }
            put_u32(entries, at, name_off);
            entries[at + 4] = sym.info;
            entries[at + 5] = sym.other;
            put_u16(entries, at + 6, shndx);
            put_u64(entries, at + 8, value);
            put_u64(entries, at + 16, sym.size);
            at += elf::SYM_BYTES;
        }
        assert_eq!(at, entries.len());
    }

    fn write_symtab(&self, out: &mut (impl ByteStore + ?Sized)) {
        let table = &self.symtab;
        if !table.present {
            return;
        }
        let total_len = (table.strings_offset + table.strings_bytes - table.offset) as usize;
        let region = out.range_mut(table.offset, total_len);
        let (entries, strings) = region.split_at_mut((table.count * elf::SYM_BYTES as u64) as usize);
        let (local_entries, global_entries) = entries[elf::SYM_BYTES..].split_at_mut(((table.locals - 1) * elf::SYM_BYTES as u64) as usize);
        let mut jobs: Vec<(usize, &mut [u8])> = Vec::with_capacity(table.units.len());
        let mut rests = [local_entries, global_entries];
        for (pass, globals) in [false, true].into_iter().enumerate() {
            for (index, (unit, &count)) in table.units.iter().zip(table.per_unit.iter()).enumerate() {
                if unit.globals != globals || count == 0 {
                    continue;
                }
                let (mine, rest) = std::mem::take(&mut rests[pass]).split_at_mut((count * elf::SYM_BYTES as u64) as usize);
                rests[pass] = rest;
                jobs.push((index, mine));
            }
        }
        let job_weights: Vec<u64> = jobs.iter().map(|(_, entries)| entries.len() as u64).collect();
        crate::par::for_each_mut_work_steal_lpt(&mut jobs, &job_weights, |_, (index, entries)| {
            let base = table.name_bases[*index];
            let syms = &table.listed[*index];
            let offsets = &table.name_offsets[base..base + syms.len()];
            self.write_symbols(&table.units[*index], syms, offsets, entries);
        });
        let pool = &table.strings_pool;
        if strings.len() >= 1 << 18 {
            let mut copy_chunks: Vec<(usize, &mut [u8])> = strings
                .chunks_mut(1 << 18)
                .enumerate()
                .map(|(i, chunk)| (i * (1 << 18), chunk))
                .collect();
            crate::par::for_each_mut(&mut copy_chunks, |_, (off, dst)| {
                dst.copy_from_slice(&pool[*off..*off + dst.len()]);
            });
        } else {
            strings.copy_from_slice(pool);
        }
    }

    fn output_named(&self, name: &[u8]) -> Option<&Out<'a>> {
        self.outputs.iter().find(|out| out.name == name)
    }

    fn synthetic_address(&self, synthetic: Synthetic) -> (u64, u64) {
        self.outputs
            .iter()
            .find(|out| out.synthetic == synthetic)
            .map_or((0, 0), |out| (out.address, out.size))
    }

    fn program_headers(&self, loads: Vec<Segment>, relro: bool, tls: bool) -> Vec<Segment> {
        let options = self.linker.options;
        let headers = elf::PHDR_BYTES as u64 * self.phdr_count;
        let mut segments = vec![Segment {
            kind: elf::PT_PHDR,
            flags: elf::PF_R,
            offset: elf::EHDR_BYTES as u64,
            address: self.base_vaddr + elf::EHDR_BYTES as u64,
            file_bytes: headers,
            memory_bytes: headers,
            align: 8,
        }];
        let (interp, interp_bytes) = self.synthetic_address(Synthetic::Interp);
        if !options.shared {
            segments.push(Segment {
                kind: elf::PT_INTERP,
                flags: elf::PF_R,
                offset: self.file_off(interp),
                address: interp,
                file_bytes: interp_bytes,
                memory_bytes: interp_bytes,
                align: 1,
            });
        }
        segments.extend(loads);
        let (dynamic, dynamic_bytes) = self.synthetic_address(Synthetic::Dynamic);
        segments.push(Segment {
            kind: elf::PT_DYNAMIC,
            flags: elf::PF_R | elf::PF_W,
            offset: self.file_off(dynamic),
            address: dynamic,
            file_bytes: dynamic_bytes,
            memory_bytes: dynamic_bytes,
            align: 8,
        });
        if relro {
            let start = self
                .outputs
                .iter()
                .find(|out| out.class == 2)
                .map_or(self.base_vaddr, |out| out.address);
            let end = self
                .outputs
                .iter()
                .filter(|out| out.class == 2 && out.kind != elf::SHT_NOBITS)
                .map(|out| out.address + out.size)
                .max()
                .unwrap_or(start);
            let end = align_up(end, PAGE_BYTES);
            segments.push(Segment {
                kind: elf::PT_GNU_RELRO,
                flags: elf::PF_R,
                offset: self.file_off(start),
                address: start,
                file_bytes: end - start,
                memory_bytes: end - start,
                align: 1,
            });
        }
        if let Some(out) = self.outputs.iter().find(|out| out.synthetic == Synthetic::EhFrameHdr) {
            segments.push(Segment {
                kind: elf::PT_GNU_EH_FRAME,
                flags: elf::PF_R,
                offset: self.file_off(out.address),
                address: out.address,
                file_bytes: out.size,
                memory_bytes: out.size,
                align: 4,
            });
        }
        let stack_flags = if options.execstack {
            elf::PF_R | elf::PF_W | elf::PF_X
        } else {
            elf::PF_R | elf::PF_W
        };
        segments.push(Segment {
            kind: elf::PT_GNU_STACK,
            flags: stack_flags,
            offset: 0,
            address: 0,
            file_bytes: 0,
            memory_bytes: 0,
            align: 16,
        });
        for out in self.outputs.iter().filter(|out| out.kind == elf::SHT_NOTE) {
            segments.push(Segment {
                kind: elf::PT_NOTE,
                flags: elf::PF_R,
                offset: self.file_off(out.address),
                address: out.address,
                file_bytes: out.size,
                memory_bytes: out.size,
                align: out.align,
            });
        }
        if tls {
            let tdata_end = self
                .outputs
                .iter()
                .filter(|out| out.flags & elf::SHF_TLS != 0 && out.kind != elf::SHT_NOBITS)
                .map(|out| out.address + out.size)
                .max();
            let file_bytes = tdata_end.map_or(0, |end| end - self.tls_start);
            segments.push(Segment {
                kind: elf::PT_TLS,
                flags: elf::PF_R,
                offset: self.file_off(self.tls_start),
                address: self.tls_start,
                file_bytes,
                memory_bytes: self.tls_bytes,
                align: self.tls_align,
            });
        }
        segments
    }

    fn synthetic_symbols(&mut self) {
        let linker = self.linker;
        let bounds = |name: &[u8]| self.output_named(name).map(|out| (out.address, out.address + out.size));
        let mut values: FastMap<u32, u64> = FastMap::default();
        for &id_u32 in &linker.synthetic_ids {
            let id = id_u32 as usize;
            let symbol = &linker.symbols[id];
            let name = symbol.name;
            let value = match name {
                b"__ehdr_start" | b"__executable_start" | b"__dso_handle" => self.base_vaddr,
                b"_GLOBAL_OFFSET_TABLE_" => self.synthetic_address(Synthetic::Got).0,
                b"_DYNAMIC" => self.synthetic_address(Synthetic::Dynamic).0,
                b"__init_array_start" => bounds(b".init_array").map_or(0, |(start, _)| start),
                b"__init_array_end" => bounds(b".init_array").map_or(0, |(_, end)| end),
                b"__fini_array_start" => bounds(b".fini_array").map_or(0, |(start, _)| start),
                b"__fini_array_end" => bounds(b".fini_array").map_or(0, |(_, end)| end),
                b"__preinit_array_start" => bounds(b".preinit_array").map_or(0, |(start, _)| start),
                b"__preinit_array_end" => bounds(b".preinit_array").map_or(0, |(_, end)| end),
                b"_end" | b"end" => self.image_end,
                b"_etext" | b"etext" => self.text_end,
                b"_edata" | b"edata" => self.base_vaddr + self.data_end,
                b"__bss_start" => bounds(b".bss").map_or(self.base_vaddr + self.data_end, |(start, _)| start),
                b"__GNU_EH_FRAME_HDR" => self.synthetic_address(Synthetic::EhFrameHdr).0,
                b"__rela_iplt_start" | b"__rela_iplt_end" => 0,
                b"_TLS_MODULE_BASE_" => self.tls_start,
                _ => {
                    if let Some(section) = name.strip_prefix(b"__start_") {
                        bounds(section).map_or(0, |(start, _)| start)
                    } else if let Some(section) = name.strip_prefix(b"__stop_") {
                        bounds(section).map_or(0, |(_, end)| end)
                    } else {
                        0
                    }
                }
            };
            values.insert(id as u32, value);
        }
        self.synthetic_values = values;
    }

    fn tp_base(&self) -> u64 {
        self.tls_start + align_up(self.tls_bytes, self.tls_align)
    }

    fn value(&self, target: Target) -> Result<u64, LinkError> {
        Ok(match target {
            Target::Section { object, section, offset } => {
                if self.merge.is_merged(object, section) {
                    return self
                        .merge
                        .resolve(object, section, offset, self.merge_addr)
                        .ok_or_else(|| LinkError::Malformed {
                            file: self.linker.name(self.linker.objects[object as usize].file),
                            what: "relocation references a merged section out of range".to_string(),
                        });
                }
                let base = self.sec_addr(object, section);
                if base == u64::MAX {
                    let file = &self.linker.objects[object as usize];
                    return Err(LinkError::Malformed {
                        file: self.linker.name(file.file),
                        what: format!(
                            "relocation against discarded or unallocated section {}",
                            String::from_utf8_lossy(file.section_name(section))
                        ),
                    });
                }
                base.wrapping_add(offset)
            }
            Target::Absolute(value) => value,
            Target::Shared(id) => match self.plt_index.get(&id) {
                Some(&slot) => self.plt_addr + slot as u64 * PLT_ENTRY_BYTES,
                None => 0,
            },
            Target::Synthetic(id) => self.synthetic_values.get(&id).copied().unwrap_or(0),
            Target::Zero | Target::Undefined(_) => 0,
        })
    }

    fn got_address(&self, key: GotKey) -> u64 {
        let slot = *self.got_slot.get(&key).expect("every GOT reference was scanned");
        self.got_addr + slot as u64 * GOT_ENTRY_BYTES
    }
}

const WRITE_JOB_BYTES: u64 = 128 << 10;
const GROWTH_ALIGN_BYTES: u64 = 4096;
const GROWTH_FACTOR: u64 = 1;
const GROWTH_TOTAL_DIVISOR: u64 = 64;
const GROWTH_TEXT_MIN_BYTES: u64 = 64 << 10;
const GROWTH_RODATA_MIN_BYTES: u64 = 32 << 10;
const GROWTH_DATA_MIN_BYTES: u64 = 32 << 10;
const GROWTH_TEXT_MAX_BYTES: u64 = 2 << 20;
const GROWTH_RODATA_MAX_BYTES: u64 = 1 << 20;
const GROWTH_DATA_MAX_BYTES: u64 = 512 << 10;
const GROWTH_FDES_MIN: u64 = 256;
const GROWTH_FDES_MAX: u64 = 4096;
const GROWTH_RELAS_MIN: u64 = 256;
const GROWTH_RELAS_MAX: u64 = 8192;
const GROWTH_GOT_MIN: u32 = 256;
const GROWTH_GOT_MAX: u32 = 4096;
const GROWTH_GOT_DIVISOR: u32 = 8;

#[derive(Clone, Copy, Default)]
struct Growth {
    text: u64,
    rodata: u64,
    data: u64,
    fdes: u64,
    relas: u64,
    got: u32,
}

#[derive(Default)]
struct ScanOut {
    got: Vec<GotKey>,
    seen: crate::FastSet<GotKey>,
    plt: Vec<u32>,
    imports: Vec<u32>,
    dynamic: u64,
    undefined: Vec<(String, String)>,
    saw_tls_ld: bool,
    unrelaxed_tls_ld: bool,
    tls_ld_skipped: Vec<(u32, u32, elf::Rela)>,
}

impl ScanOut {
    fn got(&mut self, key: GotKey) {
        if self.seen.insert(key) {
            self.got.push(key);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Relaxation {
    None,
    MovToLea,
    Call,
    Jump,
}

const OPCODE_MOV_LOAD: u8 = 0x8b;
const OPCODE_LEA: u8 = 0x8d;
const OPCODE_GROUP5: u8 = 0xff;
const MODRM_CALL_RIP: u8 = 0x15;
const MODRM_JUMP_RIP: u8 = 0x25;
const MODRM_RIP_MASK: u8 = 0xc7;
const MODRM_RIP: u8 = 0x05;
const PREFIX_ADDR32: u8 = 0x67;
const OPCODE_CALL: u8 = 0xe8;
const OPCODE_JUMP: u8 = 0xe9;
const OPCODE_NOP: u8 = 0x90;

pub fn relax(relaxation: Relaxation, bytes: &mut [u8], at: usize, value: i64) -> Result<(), ()> {
    match relaxation {
        Relaxation::None => Err(()),
        Relaxation::MovToLea => {
            bytes[at - 2] = OPCODE_LEA;
            write_i32(bytes, at, value)
        }
        Relaxation::Call => {
            bytes[at - 2] = PREFIX_ADDR32;
            bytes[at - 1] = OPCODE_CALL;
            write_i32(bytes, at, value)
        }
        Relaxation::Jump => {
            bytes[at - 2] = OPCODE_JUMP;
            let result = write_i32(bytes, at - 1, value.wrapping_add(1));
            bytes[at + 3] = OPCODE_NOP;
            result
        }
    }
}

pub fn relaxation(kind: u32, data: &[u8], offset: u64, local: bool) -> Relaxation {
    if kind != R_X86_64_GOTPCRELX && kind != R_X86_64_REX_GOTPCRELX {
        return Relaxation::None;
    }
    if !local {
        return Relaxation::None;
    }
    let at = offset as usize;
    if at < 2 || at + 4 > data.len() {
        return Relaxation::None;
    }
    let (opcode, modrm) = (data[at - 2], data[at - 1]);
    if opcode == OPCODE_MOV_LOAD && modrm & MODRM_RIP_MASK == MODRM_RIP {
        Relaxation::MovToLea
    } else if kind == R_X86_64_GOTPCRELX && opcode == OPCODE_GROUP5 && modrm == MODRM_CALL_RIP {
        Relaxation::Call
    } else if kind == R_X86_64_GOTPCRELX && opcode == OPCODE_GROUP5 && modrm == MODRM_JUMP_RIP {
        Relaxation::Jump
    } else {
        Relaxation::None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TlsGdRelax {
    None,
    Le16,
    Le15Lea,
    Le15Call,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TlsLdRelax {
    None,
    Le12,
    Le13,
    Le15,
    Le16,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TlsIeRelax {
    None,
    Mov { rex: u8, reg: u8 },
    Add { rex: u8, reg: u8 },
}

pub(crate) fn is_tls_get_addr_symbol(file: &crate::input::Object, symbol_index: u32) -> bool {
    if symbol_index >= file.symbol_count() {
        return false;
    }
    let sym = file.symbol(symbol_index);
    file.symbol_name(&sym) == b"__tls_get_addr"
}

fn is_direct_call_rela(kind: u32) -> bool {
    matches!(kind, R_X86_64_PLT32 | R_X86_64_PC32)
}

fn is_got_call_rela(kind: u32) -> bool {
    matches!(kind, R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX)
}

pub(crate) fn tls_gd_relaxation(data: &[u8], rela: elf::Rela, next: Option<elf::Rela>, next_is_tls_get_addr: bool) -> TlsGdRelax {
    if rela.kind != R_X86_64_TLSGD || rela.addend != -4 || !next_is_tls_get_addr {
        return TlsGdRelax::None;
    }
    let Some(next) = next else {
        return TlsGdRelax::None;
    };
    if next.addend != -4 {
        return TlsGdRelax::None;
    }
    let at = rela.offset as usize;
    if at >= 4 && at + 12 <= data.len() && data[at - 4..at] == [0x66, 0x48, 0x8d, 0x3d] {
        let call = &data[at + 4..at + 8];
        if next.offset == rela.offset + 8
            && ((call == [0x66, 0x66, 0x48, 0xe8] && is_direct_call_rela(next.kind))
                || (call == [0x66, 0x48, 0xff, 0x15] && is_got_call_rela(next.kind)))
        {
            return TlsGdRelax::Le16;
        }
    }
    if at >= 3 && at + 12 <= data.len() && data[at - 3..at] == [0x48, 0x8d, 0x3d] {
        let call = &data[at + 4..at + 8];
        if next.offset == rela.offset + 8
            && ((call == [0x66, 0x66, 0x48, 0xe8] && is_direct_call_rela(next.kind))
                || (call == [0x66, 0x48, 0xff, 0x15] && is_got_call_rela(next.kind)))
        {
            return TlsGdRelax::Le15Lea;
        }
    }
    if at >= 4 && at + 11 <= data.len() && data[at - 4..at] == [0x66, 0x48, 0x8d, 0x3d] {
        let call = &data[at + 4..at + 7];
        if next.offset == rela.offset + 7
            && ((call == [0x66, 0x48, 0xe8] && is_direct_call_rela(next.kind))
                || (call == [0x48, 0xff, 0x15] && is_got_call_rela(next.kind)))
        {
            return TlsGdRelax::Le15Call;
        }
    }
    TlsGdRelax::None
}

pub(crate) fn relax_tls_gd(kind: TlsGdRelax, bytes: &mut [u8], at: usize, tpoff: i64) -> Result<(), ()> {
    match kind {
        TlsGdRelax::None => Err(()),
        TlsGdRelax::Le16 => {
            bytes[at - 4..at + 8].copy_from_slice(&[0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc0]);
            write_i32(bytes, at + 8, tpoff)
        }
        TlsGdRelax::Le15Lea => {
            bytes[at - 3..at + 8].copy_from_slice(&[0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00, 0x48, 0x05]);
            write_i32(bytes, at + 8, tpoff)
        }
        TlsGdRelax::Le15Call => {
            bytes[at - 4..at + 7].copy_from_slice(&[0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00, 0x48, 0x05]);
            write_i32(bytes, at + 7, tpoff)
        }
    }
}

pub(crate) fn tls_ie_relaxation(data: &[u8], rela: elf::Rela) -> TlsIeRelax {
    if rela.kind != R_X86_64_GOTTPOFF || rela.addend != -4 {
        return TlsIeRelax::None;
    }
    let at = rela.offset as usize;
    if at < 3 || at + 4 > data.len() {
        return TlsIeRelax::None;
    }
    let (rex, op, modrm) = (data[at - 3], data[at - 2], data[at - 1]);
    if (rex != 0x48 && rex != 0x4c) || (modrm & MODRM_RIP_MASK != MODRM_RIP) {
        return TlsIeRelax::None;
    }
    let reg = (modrm >> 3) & 7;
    let new_rex = 0x48 | ((rex & 0x04) >> 2);
    match op {
        0x8b => TlsIeRelax::Mov { rex: new_rex, reg },
        0x03 => TlsIeRelax::Add { rex: new_rex, reg },
        _ => TlsIeRelax::None,
    }
}

pub(crate) fn relax_tls_ie(kind: TlsIeRelax, bytes: &mut [u8], at: usize, tpoff: i64) -> Result<(), ()> {
    match kind {
        TlsIeRelax::None => Err(()),
        TlsIeRelax::Mov { rex, reg } => {
            bytes[at - 3] = rex;
            bytes[at - 2] = 0xc7;
            bytes[at - 1] = 0xc0 | reg;
            write_i32(bytes, at, tpoff)
        }
        TlsIeRelax::Add { rex, reg } => {
            bytes[at - 3] = rex;
            bytes[at - 2] = 0x81;
            bytes[at - 1] = 0xc0 | reg;
            write_i32(bytes, at, tpoff)
        }
    }
}

pub(crate) fn tls_ld_relaxation(data: &[u8], rela: elf::Rela, next: Option<elf::Rela>, next_is_tls_get_addr: bool) -> TlsLdRelax {
    if rela.kind != R_X86_64_TLSLD || rela.addend != -4 || !next_is_tls_get_addr {
        return TlsLdRelax::None;
    }
    let Some(next) = next else {
        return TlsLdRelax::None;
    };
    if next.addend != -4 {
        return TlsLdRelax::None;
    }
    let at = rela.offset as usize;
    if at >= 3
        && at + 9 <= data.len()
        && data[at - 3..at] == [0x48, 0x8d, 0x3d]
        && data[at + 4] == 0xe8
        && next.offset == rela.offset + 5
        && is_direct_call_rela(next.kind)
    {
        return TlsLdRelax::Le12;
    }
    if at >= 3 && at + 10 <= data.len() && data[at - 3..at] == [0x48, 0x8d, 0x3d] {
        let call = &data[at + 4..at + 6];
        if next.offset == rela.offset + 6
            && ((call == [0xff, 0x15] && is_got_call_rela(next.kind)) || (call == [0x67, 0xe8] && is_direct_call_rela(next.kind)))
        {
            return TlsLdRelax::Le13;
        }
    }
    if at >= 3
        && at + 12 <= data.len()
        && data[at - 3..at] == [0x48, 0x8d, 0x3d]
        && data[at + 4..at + 8] == [0x66, 0x66, 0x48, 0xe8]
        && next.offset == rela.offset + 8
        && is_direct_call_rela(next.kind)
    {
        return TlsLdRelax::Le15;
    }
    if at >= 4
        && at + 12 <= data.len()
        && data[at - 4..at] == [0x66, 0x48, 0x8d, 0x3d]
        && data[at + 4..at + 8] == [0x66, 0x66, 0x48, 0xe8]
        && next.offset == rela.offset + 8
        && is_direct_call_rela(next.kind)
    {
        return TlsLdRelax::Le16;
    }
    TlsLdRelax::None
}

pub(crate) fn relax_tls_ld(kind: TlsLdRelax, bytes: &mut [u8], at: usize) -> Result<(), ()> {
    match kind {
        TlsLdRelax::None => Err(()),
        TlsLdRelax::Le12 => {
            bytes[at - 3..at + 9].copy_from_slice(&[0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00]);
            Ok(())
        }
        TlsLdRelax::Le13 => {
            bytes[at - 3..at + 10].copy_from_slice(&[0x0f, 0x1f, 0x40, 0x00, 0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00]);
            Ok(())
        }
        TlsLdRelax::Le15 => {
            bytes[at - 3..at + 12].copy_from_slice(&[
                0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00,
            ]);
            Ok(())
        }
        TlsLdRelax::Le16 => {
            bytes[at - 4..at + 12].copy_from_slice(&[
                0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00,
            ]);
            Ok(())
        }
    }
}

const GOT_JOB_KEYS: usize = 4096;

struct GotJob<'b> {
    keys: &'b [GotKey],
    first: u32,
    bytes: &'b mut [u8],
    result: Result<Dynamics, LinkError>,
}

struct EhJob<'b> {
    frame: usize,
    start: u32,
    bytes: &'b mut [u8],
    result: Result<(Vec<(u64, u64)>, Dynamics), LinkError>,
}

type WriteWork<'b> = ((&'b mut [u8], &'b WriteJob), &'b mut Result<Dynamics, LinkError>);

enum WriteJobKind {
    Range { output: u32, start_idx: u32, end_idx: u32 },
    Members(Vec<(u32, u32)>),
    Slice { object: u32, section: u32, offset: usize },
}

struct WriteJob {
    start: u64,
    end: u64,
    kind: WriteJobKind,
}

#[derive(Default)]
struct Dynamics {
    relative: Vec<Dyn>,
    symbolic: Vec<Dyn>,
}

pub fn write_i32(bytes: &mut [u8], at: usize, value: i64) -> Result<(), ()> {
    if !fits_i32(value) {
        return Err(());
    }
    put_u32(bytes, at, value as i32 as u32);
    Ok(())
}

pub fn relocation_bytes(kind: u32) -> usize {
    match kind {
        R_X86_64_64 | R_X86_64_PC64 | R_X86_64_DTPOFF64 | R_X86_64_GOTOFF64 | R_X86_64_GOTPC64 => 8,
        R_X86_64_NONE => 0,
        _ => 4,
    }
}

pub const DIGEST_CHUNK_BYTES: usize = 256 << 10;

pub fn digest_chunk(bytes: &[u8], index: usize) -> &[u8] {
    let start = index * DIGEST_CHUNK_BYTES;
    &bytes[start..(start + DIGEST_CHUNK_BYTES).min(bytes.len())]
}

pub fn chunk_digests(bytes: &[u8]) -> Vec<[u8; BUILD_ID_BYTES]> {
    crate::par::map(bytes.len().div_ceil(DIGEST_CHUNK_BYTES), |index| digest(digest_chunk(bytes, index)))
}

pub fn build_id_holds(bytes: &[u8]) -> Option<bool> {
    let header = elf::header(bytes).ok()?;
    let note = header.sections.iter().find(|section| {
        let at = section.offset as usize;
        section.kind == elf::SHT_NOTE
            && section.size >= (NOTE_HEADER_BYTES + BUILD_ID_BYTES) as u64
            && elf::u32_at(bytes, at) == 4
            && elf::u32_at(bytes, at + 4) == BUILD_ID_BYTES as u32
            && elf::u32_at(bytes, at + 8) == NT_GNU_BUILD_ID
            && bytes[at + 12..at + 16] == *b"GNU\0"
    })?;
    let at = note.offset as usize + NOTE_HEADER_BYTES;
    let mut zeroed = bytes.to_vec();
    zeroed[at..at + BUILD_ID_BYTES].fill(0);
    Some(combine_digests(&chunk_digests(&zeroed)) == bytes[at..at + BUILD_ID_BYTES])
}

pub fn combine_digests(parts: &[[u8; BUILD_ID_BYTES]]) -> [u8; BUILD_ID_BYTES] {
    digest(parts.as_flattened())
}

pub fn digest(bytes: &[u8]) -> [u8; BUILD_ID_BYTES] {
    const K0: u64 = 0x9e37_79b9_7f4a_7c15;
    const K1: u64 = 0xc2b2_ae3d_27d4_eb4f;
    const K2: u64 = 0x1656_67b1_9e37_79f9;
    const K3: u64 = 0x517c_c1b7_2722_0a95;
    const K4: u64 = 0x94d0_49bb_1331_11eb;
    const K5: u64 = 0xbf58_476d_1ce4_e5b9;
    const K6: u64 = 0x2545_f491_4f6c_dd1d;
    const K7: u64 = 0xd6e8_feb8_6659_fd93;
    let mut l0 = K0;
    let mut l1 = K1;
    let mut l2 = K2;
    let mut l3 = K3;
    let mut l4 = K4;
    let mut l5 = K5;
    let mut l6 = K6;
    let mut l7 = K7;
    let (blocks, tail) = bytes.as_chunks::<64>();
    for block in blocks {
        let w0 = u64::from_le_bytes(block[0..8].try_into().expect("8"));
        let w1 = u64::from_le_bytes(block[8..16].try_into().expect("8"));
        let w2 = u64::from_le_bytes(block[16..24].try_into().expect("8"));
        let w3 = u64::from_le_bytes(block[24..32].try_into().expect("8"));
        let w4 = u64::from_le_bytes(block[32..40].try_into().expect("8"));
        let w5 = u64::from_le_bytes(block[40..48].try_into().expect("8"));
        let w6 = u64::from_le_bytes(block[48..56].try_into().expect("8"));
        let w7 = u64::from_le_bytes(block[56..64].try_into().expect("8"));
        l0 = (l0 ^ w0).wrapping_mul(K3).rotate_left(29);
        l1 = l1.wrapping_add(w1).wrapping_mul(K0).rotate_left(31);
        l2 = (l2 ^ w2).wrapping_mul(K1).rotate_left(27);
        l3 = l3.wrapping_add(w3).wrapping_mul(K2).rotate_left(23);
        l4 = (l4 ^ w4).wrapping_mul(K7).rotate_left(25);
        l5 = l5.wrapping_add(w5).wrapping_mul(K4).rotate_left(33);
        l6 = (l6 ^ w6).wrapping_mul(K5).rotate_left(21);
        l7 = l7.wrapping_add(w7).wrapping_mul(K6).rotate_left(19);
    }
    let (words, rest) = tail.as_chunks::<8>();
    for chunk in words {
        let word = u64::from_le_bytes(*chunk);
        l0 = (l0 ^ word).wrapping_mul(K3).rotate_left(29);
        l1 = l1.wrapping_add(word).wrapping_mul(K0).rotate_left(31);
    }
    for &byte in rest {
        l0 = (l0 ^ byte as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    let a = l0 ^ l2.rotate_left(17) ^ l4.rotate_left(37) ^ l6.rotate_left(53);
    let b = (l1 ^ l3.rotate_left(19) ^ l5.rotate_left(41) ^ l7.rotate_left(59)) ^ bytes.len() as u64;
    let c = (a ^ b.rotate_left(23)).wrapping_mul(K5) ^ (l2.wrapping_add(l7));
    let mut out = [0u8; BUILD_ID_BYTES];
    out[..8].copy_from_slice(&a.wrapping_mul(0xff51_afd7_ed55_8ccd).to_le_bytes());
    out[8..16].copy_from_slice(&b.wrapping_mul(0xc4ce_b9fe_1a85_ec53).to_le_bytes());
    out[16..].copy_from_slice(&(c as u32).to_le_bytes());
    out
}

fn zero_chunk_digest() -> [u8; BUILD_ID_BYTES] {
    static ZERO: std::sync::OnceLock<[u8; BUILD_ID_BYTES]> = std::sync::OnceLock::new();
    *ZERO.get_or_init(|| digest(&vec![0u8; DIGEST_CHUNK_BYTES]))
}

trait ByteStore {
    fn range_mut(&mut self, addr: u64, len: usize) -> &mut [u8];
}

impl ByteStore for [u8] {
    fn range_mut(&mut self, addr: u64, len: usize) -> &mut [u8] {
        &mut self[addr as usize..addr as usize + len]
    }
}

struct MixedSpan {
    start: u64,
    bytes: Vec<u8>,
}

struct Spans(Vec<MixedSpan>);

impl ByteStore for Spans {
    fn range_mut(&mut self, addr: u64, len: usize) -> &mut [u8] {
        let idx = self.0.partition_point(|span| span.start + span.bytes.len() as u64 <= addr);
        let span = &mut self.0[idx];
        let offset = (addr - span.start) as usize;
        &mut span.bytes[offset..offset + len]
    }
}

impl<'l, 'a> Image<'l, 'a> {
    fn overflow(&self, object: u32, rela: elf::Rela) -> LinkError {
        LinkError::Overflow(format!(
            "relocation {} at offset {:#x} against {} out of range",
            rela.kind,
            rela.offset,
            self.symbol_label(object, rela.symbol)
        ))
    }

    fn dynsym_of(&self, id: u32) -> u64 {
        self.global_dynsym[id as usize] as u64
    }

    fn relocate(
        &self,
        object: u32,
        rela: elf::Rela,
        bytes: &mut [u8],
        at: usize,
        place: u64,
        dynamics: &mut Dynamics,
    ) -> Result<u64, LinkError> {
        if rela.kind == R_X86_64_NONE {
            return Ok(0);
        }
        let file = &self.linker.objects[object as usize];
        if matches!(rela.kind, R_X86_64_PC32 | R_X86_64_PLT32) {
            if let Some(id) = file.global(rela.symbol)
                && id != u32::MAX
            {
                let kind = self.global_kinds[id as usize];
                if kind != GK_DISCARDED {
                    let s = self.global_values[id as usize] as i64;
                    return write_i32(bytes, at, s.wrapping_add(rela.addend).wrapping_sub(place as i64))
                        .map(|()| s as u64)
                        .map_err(|()| self.overflow(object, rela));
                }
            } else if rela.symbol != 0 {
                let (shndx, value) = file.symbol_shndx_value(rela.symbol);
                if shndx != elf::SHN_UNDEF
                    && shndx < elf::SHN_LORESERVE
                    && !(self.merge.object_has(object) && self.merge.is_merged(object, shndx))
                {
                    let base = self.sec_addr(object, shndx);
                    if base != u64::MAX {
                        let s = base.wrapping_add(value) as i64;
                        return write_i32(bytes, at, s.wrapping_add(rela.addend).wrapping_sub(place as i64))
                            .map(|()| s as u64)
                            .map_err(|()| self.overflow(object, rela));
                    }
                }
            }
        } else if rela.kind == R_X86_64_64 {
            if let Some(id) = file.global(rela.symbol)
                && id != u32::MAX
            {
                let kind = self.global_kinds[id as usize];
                if kind == GK_SECTION || kind == GK_SYNTHETIC {
                    let s = self.global_values[id as usize] as i64;
                    let val = s.wrapping_add(rela.addend);
                    if !self.is_non_pie() {
                        dynamics.relative.push(Dyn {
                            offset: place,
                            info: R_X86_64_RELATIVE as u64,
                            addend: val.wrapping_add(self.relative_skew),
                        });
                    }
                    put_u64(bytes, at, val as u64);
                    return Ok(s as u64);
                }
            } else if rela.symbol != 0 {
                let (shndx, value) = file.symbol_shndx_value(rela.symbol);
                if shndx != elf::SHN_UNDEF
                    && shndx < elf::SHN_LORESERVE
                    && !(self.merge.object_has(object) && self.merge.is_merged(object, shndx))
                {
                    let base = self.sec_addr(object, shndx);
                    if base != u64::MAX {
                        let s = base.wrapping_add(value) as i64;
                        let val = s.wrapping_add(rela.addend);
                        if !self.is_non_pie() {
                            dynamics.relative.push(Dyn {
                                offset: place,
                                info: R_X86_64_RELATIVE as u64,
                                addend: val.wrapping_add(self.relative_skew),
                            });
                        }
                        put_u64(bytes, at, val as u64);
                        return Ok(s as u64);
                    }
                }
            }
        }
        let (s, kind, global_id, local_target) = if let Some(id) = file.global(rela.symbol)
            && id != u32::MAX
        {
            let kind = self.global_kinds[id as usize];
            if kind == GK_DISCARDED {
                return Err(LinkError::Malformed {
                    file: self.linker.name(file.file),
                    what: "relocation references a discarded section".to_string(),
                });
            }
            (self.global_values[id as usize] as i64, kind, id, Target::Zero)
        } else if rela.symbol == 0 {
            (0i64, GK_ZERO, u32::MAX, Target::Zero)
        } else {
            let (shndx, value) = file.symbol_shndx_value(rela.symbol);
            if shndx == elf::SHN_ABS {
                (value as i64, GK_ABSOLUTE, u32::MAX, Target::Absolute(value))
            } else if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                if self.merge.object_has(object) && self.merge.is_merged(object, shndx) {
                    let sym = file.symbol(rela.symbol);
                    let (resolved, adjusted_addend) = if sym.kind() == elf::STT_SECTION {
                        let addr = self
                            .merge
                            .resolve(object, shndx, rela.addend as u64, self.merge_addr)
                            .ok_or_else(|| LinkError::Malformed {
                                file: self.linker.name(file.file),
                                what: "relocation references a merged section out of range".to_string(),
                            })?;
                        (addr, 0i64)
                    } else {
                        let addr = self
                            .merge
                            .resolve(object, shndx, value, self.merge_addr)
                            .ok_or_else(|| LinkError::Malformed {
                                file: self.linker.name(file.file),
                                what: "relocation references a merged section out of range".to_string(),
                            })?;
                        (addr, rela.addend)
                    };
                    let (s, a) = (resolved as i64, adjusted_addend);
                    let p = place as i64;
                    let got_start = self.got_addr as i64;
                    let target = Target::Section {
                        object,
                        section: shndx,
                        offset: if sym.kind() == elf::STT_SECTION {
                            rela.addend as u64
                        } else {
                            value
                        },
                    };
                    let result = match rela.kind {
                        R_X86_64_64 => {
                            if !self.is_non_pie() {
                                dynamics.relative.push(Dyn {
                                    offset: place,
                                    info: R_X86_64_RELATIVE as u64,
                                    addend: s.wrapping_add(a),
                                });
                            }
                            put_u64(bytes, at, s.wrapping_add(a) as u64);
                            Ok(())
                        }
                        R_X86_64_32 => u32::try_from(s.wrapping_add(a))
                            .map(|v| put_u32(bytes, at, v))
                            .map_err(|_| self.overflow(object, rela)),
                        R_X86_64_32S => i32::try_from(s.wrapping_add(a))
                            .map(|v| put_u32(bytes, at, v as u32))
                            .map_err(|_| self.overflow(object, rela)),
                        R_X86_64_PC32 | R_X86_64_PLT32 => {
                            let v = s.wrapping_add(a).wrapping_sub(p);
                            if fits_i32(v) {
                                put_u32(bytes, at, v as i32 as u32);
                                Ok(())
                            } else {
                                Err(self.overflow(object, rela))
                            }
                        }
                        R_X86_64_PC64 => {
                            put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(p) as u64);
                            Ok(())
                        }
                        R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                            match relaxation(rela.kind, bytes, at as u64, true) {
                                Relaxation::MovToLea => {
                                    bytes[at - 2] = 0x8d;
                                    let v = s.wrapping_add(a).wrapping_sub(p);
                                    if fits_i32(v) {
                                        put_u32(bytes, at, v as i32 as u32);
                                        Ok(())
                                    } else {
                                        Err(self.overflow(object, rela))
                                    }
                                }
                                _ => {
                                    let slot = self.got_address(GotKey::Address(target)) as i64;
                                    let v = slot.wrapping_add(a).wrapping_sub(p);
                                    if fits_i32(v) {
                                        put_u32(bytes, at, v as i32 as u32);
                                        Ok(())
                                    } else {
                                        Err(self.overflow(object, rela))
                                    }
                                }
                            }
                        }
                        R_X86_64_GOTOFF64 => {
                            put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(got_start) as u64);
                            Ok(())
                        }
                        _ => Err(LinkError::Unsupported(format!(
                            "relocation kind {} against merged section",
                            rela.kind
                        ))),
                    };
                    result?;
                    return Ok(s as u64);
                }
                let base = self.sec_addr(object, shndx);
                if base == u64::MAX {
                    return Err(LinkError::Malformed {
                        file: self.linker.name(file.file),
                        what: "relocation references a discarded section".to_string(),
                    });
                }
                (
                    base.wrapping_add(value) as i64,
                    GK_SECTION,
                    u32::MAX,
                    Target::Section {
                        object,
                        section: shndx,
                        offset: value,
                    },
                )
            } else {
                (0i64, GK_ZERO, u32::MAX, Target::Zero)
            }
        };
        let a = rela.addend;
        let p = place as i64;
        let got_start = self.got_addr as i64;
        let tls_start = self.tls_start as i64;
        let result = match rela.kind {
            R_X86_64_NONE => Ok(()),
            R_X86_64_64 => {
                match kind {
                    GK_SECTION | GK_SYNTHETIC => {
                        if !self.is_non_pie() {
                            dynamics.relative.push(Dyn {
                                offset: place,
                                info: R_X86_64_RELATIVE as u64,
                                addend: s.wrapping_add(a).wrapping_add(self.relative_skew),
                            });
                        }
                        put_u64(bytes, at, s.wrapping_add(a) as u64);
                    }
                    GK_SHARED => {
                        dynamics.symbolic.push(Dyn {
                            offset: place,
                            info: (self.dynsym_of(global_id) << 32) | R_X86_64_64 as u64,
                            addend: a,
                        });
                        put_u64(bytes, at, 0);
                    }
                    _ => put_u64(bytes, at, s.wrapping_add(a) as u64),
                }
                Ok(())
            }
            R_X86_64_PC32 | R_X86_64_PLT32 => write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(p)),
            R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                let local = kind == GK_SECTION || kind == GK_SYNTHETIC;
                match relaxation(rela.kind, bytes, at as u64, local) {
                    Relaxation::None => {
                        let got_entry = if global_id != u32::MAX {
                            let raw = if self.global_got_addr.is_empty() {
                                0
                            } else {
                                self.global_got_addr[global_id as usize]
                            };
                            if raw != 0 {
                                self.got_addr + (raw - 1) as u64 * GOT_ENTRY_BYTES
                            } else {
                                let target = match self.global_target(global_id) {
                                    Target::Undefined(_) => Target::Zero,
                                    target => target,
                                };
                                self.got_address(GotKey::Address(target))
                            }
                        } else {
                            self.got_address(GotKey::Address(local_target))
                        };
                        write_i32(bytes, at, (got_entry as i64).wrapping_add(a).wrapping_sub(p))
                    }
                    relaxed => relax(relaxed, bytes, at, s.wrapping_add(a).wrapping_sub(p)),
                }
            }
            R_X86_64_32 => {
                let value = s.wrapping_add(a);
                if value < 0 || value > u32::MAX as i64 {
                    Err(())
                } else {
                    put_u32(bytes, at, value as u32);
                    Ok(())
                }
            }
            R_X86_64_32S => write_i32(bytes, at, s.wrapping_add(a)),
            R_X86_64_PC64 => {
                put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(p) as u64);
                Ok(())
            }
            R_X86_64_TLSGD => {
                let got_entry = if global_id != u32::MAX {
                    let raw = if self.global_got_tlsgd.is_empty() {
                        0
                    } else {
                        self.global_got_tlsgd[global_id as usize]
                    };
                    if raw != 0 {
                        self.got_addr + (raw - 1) as u64 * GOT_ENTRY_BYTES
                    } else {
                        let target = match self.global_target(global_id) {
                            Target::Undefined(_) => Target::Zero,
                            target => target,
                        };
                        self.got_address(GotKey::TlsGd(target))
                    }
                } else {
                    self.got_address(GotKey::TlsGd(local_target))
                };
                write_i32(bytes, at, (got_entry as i64).wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_TLSLD => {
                let got_entry = self.got_addr + self.tls_ld_slot as u64 * GOT_ENTRY_BYTES;
                write_i32(bytes, at, (got_entry as i64).wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_DTPOFF32 => {
                let base = if self.relax_tls_ld { self.tp_base_addr as i64 } else { tls_start };
                write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(base))
            }
            R_X86_64_DTPOFF64 => {
                let base = if self.relax_tls_ld { self.tp_base_addr as i64 } else { tls_start };
                put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(base) as u64);
                Ok(())
            }
            R_X86_64_GOTTPOFF => {
                let got_entry = if global_id != u32::MAX {
                    let raw = if self.global_got_tpoff.is_empty() {
                        0
                    } else {
                        self.global_got_tpoff[global_id as usize]
                    };
                    if raw != 0 {
                        self.got_addr + (raw - 1) as u64 * GOT_ENTRY_BYTES
                    } else {
                        let target = match self.global_target(global_id) {
                            Target::Undefined(_) => Target::Zero,
                            target => target,
                        };
                        self.got_address(GotKey::TpOff(target))
                    }
                } else {
                    self.got_address(GotKey::TpOff(local_target))
                };
                write_i32(bytes, at, (got_entry as i64).wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_TPOFF32 => write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(self.tp_base_addr as i64)),
            R_X86_64_GOTOFF64 => {
                put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(got_start) as u64);
                Ok(())
            }
            R_X86_64_GOTPC32 => write_i32(bytes, at, got_start.wrapping_add(a).wrapping_sub(p)),
            R_X86_64_GOTPC64 => {
                put_u64(bytes, at, got_start.wrapping_add(a).wrapping_sub(p) as u64);
                Ok(())
            }
            other => unreachable!("relocation type {other} passed the scan"),
        };
        result.map(|()| s as u64).map_err(|()| self.overflow(object, rela))
    }

    fn local_section_addr(&self, object: u32, symbol: u32) -> Option<u64> {
        let file = &self.linker.objects[object as usize];
        if symbol < file.first_global {
            if symbol == 0 {
                return None;
            }
            let (shndx, value) = file.symbol_shndx_value(symbol);
            if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                let base = self.sec_addr(object, shndx);
                if base != u64::MAX {
                    return Some(base.wrapping_add(value));
                }
            }
            None
        } else if let Some(id) = file.global(symbol)
            && id != u32::MAX
        {
            if self.global_kinds[id as usize] == GK_SECTION {
                Some(self.global_values[id as usize])
            } else {
                None
            }
        } else {
            None
        }
    }

    fn write_member(&self, object: u32, section: u32, bytes: &mut [u8], dynamics: &mut Dynamics) -> Result<(), LinkError> {
        let linker = self.linker;
        let file = &linker.objects[object as usize];
        let header = file.sections[section as usize];
        let address = self.sec_addr(object, section);
        let orig = file.data(section);
        bytes.copy_from_slice(orig);
        let table = file.relocations(section);
        let rela_count = table.len() / elf::RELA_BYTES;
        let can_relax_tls = !linker.options.shared;
        let mut index = 0;
        while index < rela_count {
            let rela = elf::rela_at(table, index);
            if rela
                .offset
                .checked_add(relocation_bytes(rela.kind) as u64)
                .is_none_or(|end| end > header.size)
            {
                return Err(LinkError::Malformed {
                    file: linker.name(file.file),
                    what: format!("relocation offset {:#x} outside its section", rela.offset),
                });
            }
            if can_relax_tls {
                if rela.kind == R_X86_64_TLSGD {
                    if let Some(sym_addr) = self.local_section_addr(object, rela.symbol) {
                        let next = if index + 1 < rela_count {
                            Some(elf::rela_at(table, index + 1))
                        } else {
                            None
                        };
                        let next_ok = next.is_some_and(|n| is_tls_get_addr_symbol(file, n.symbol));
                        let kind = tls_gd_relaxation(orig, rela, next, next_ok);
                        if kind != TlsGdRelax::None {
                            let tpoff = (sym_addr as i64).wrapping_sub(self.tp_base_addr as i64);
                            relax_tls_gd(kind, bytes, rela.offset as usize, tpoff).map_err(|()| self.overflow(object, rela))?;
                            index += 2;
                            continue;
                        }
                    }
                } else if rela.kind == R_X86_64_GOTTPOFF {
                    if let Some(sym_addr) = self.local_section_addr(object, rela.symbol) {
                        let kind = tls_ie_relaxation(orig, rela);
                        if kind != TlsIeRelax::None {
                            let tpoff = (sym_addr as i64).wrapping_sub(self.tp_base_addr as i64);
                            relax_tls_ie(kind, bytes, rela.offset as usize, tpoff).map_err(|()| self.overflow(object, rela))?;
                            index += 1;
                            continue;
                        }
                    }
                } else if rela.kind == R_X86_64_TLSLD && self.relax_tls_ld {
                    let next = if index + 1 < rela_count {
                        Some(elf::rela_at(table, index + 1))
                    } else {
                        None
                    };
                    let next_ok = next.is_some_and(|n| is_tls_get_addr_symbol(file, n.symbol));
                    let kind = tls_ld_relaxation(orig, rela, next, next_ok);
                    if kind != TlsLdRelax::None {
                        relax_tls_ld(kind, bytes, rela.offset as usize).map_err(|()| self.overflow(object, rela))?;
                        index += 2;
                        continue;
                    }
                }
            }
            self.relocate(object, rela, bytes, rela.offset as usize, address + rela.offset, dynamics)?;
            index += 1;
        }
        Ok(())
    }

    fn write_sections(&self, out: &mut [u8]) -> Result<Vec<Dynamics>, LinkError> {
        let linker = self.linker;
        let est_bytes: u64 = self
            .outputs
            .iter()
            .filter(|o| o.synthetic == Synthetic::None && o.kind != elf::SHT_NOBITS)
            .map(|o| o.size)
            .sum();
        let mut jobs: Vec<WriteJob> = Vec::with_capacity(((est_bytes / WRITE_JOB_BYTES) as usize + self.outputs.len()).max(16));
        for (out_idx, output) in self.outputs.iter().enumerate() {
            if output.synthetic != Synthetic::None {
                continue;
            }
            let non_alloc = output.class == NON_ALLOC_CLASS;
            for (member_idx, &(object, section)) in output.members.iter().enumerate() {
                let header = linker.objects[object as usize].sections[section as usize];
                if header.kind == elf::SHT_NOBITS || header.size == 0 {
                    continue;
                }
                let raw_addr = self.sec_addr(object, section);
                let address = if non_alloc { raw_addr } else { self.file_off(raw_addr) };
                if header.size > WRITE_JOB_BYTES && linker.objects[object as usize].relocations(section).is_empty() {
                    let mut pos = 0u64;
                    while pos < header.size {
                        let chunk = (header.size - pos).min(WRITE_JOB_BYTES);
                        jobs.push(WriteJob {
                            start: address + pos,
                            end: address + pos + chunk,
                            kind: WriteJobKind::Slice {
                                object,
                                section,
                                offset: pos as usize,
                            },
                        });
                        pos += chunk;
                    }
                    continue;
                }
                let mi = member_idx as u32;
                let oi = out_idx as u32;
                match jobs.last_mut() {
                    Some(WriteJob {
                        start,
                        end,
                        kind: WriteJobKind::Range { output, end_idx, .. },
                    }) if *output == oi && *end - *start < WRITE_JOB_BYTES && *end <= address => {
                        *end = address + header.size;
                        *end_idx = mi + 1;
                    }
                    _ => jobs.push(WriteJob {
                        start: address,
                        end: address + header.size,
                        kind: WriteJobKind::Range {
                            output: oi,
                            start_idx: mi,
                            end_idx: mi + 1,
                        },
                    }),
                }
            }
        }
        let mut slices: Vec<(&mut [u8], &WriteJob)> = Vec::with_capacity(jobs.len());
        let mut rest: &mut [u8] = out;
        let mut offset = 0u64;
        for job in &jobs {
            assert!(job.start >= offset, "write jobs are ordered and disjoint");
            let tail = std::mem::take(&mut rest);
            let (_, tail) = tail.split_at_mut((job.start - offset) as usize);
            let (mine, tail) = tail.split_at_mut((job.end - job.start) as usize);
            rest = tail;
            offset = job.end;
            slices.push((mine, job));
        }
        let mut results: Vec<Result<Dynamics, LinkError>> = (0..slices.len()).map(|_| Ok(Dynamics::default())).collect();
        let mut work: Vec<WriteWork> = slices.into_iter().zip(results.iter_mut()).collect();
        let work_weights: Vec<u64> = work.iter().map(|((_, job), _)| job.end - job.start).collect();
        crate::par::for_each_mut_work_steal_lpt(&mut work, &work_weights, |_, ((bytes, job), result)| {
            let mut local = Dynamics::default();
            match job.kind {
                WriteJobKind::Range {
                    output,
                    start_idx,
                    end_idx,
                } => {
                    let non_alloc = self.outputs[output as usize].class == NON_ALLOC_CLASS;
                    for &(object, section) in &self.outputs[output as usize].members[start_idx as usize..end_idx as usize] {
                        let header = linker.objects[object as usize].sections[section as usize];
                        if header.kind == elf::SHT_NOBITS || header.size == 0 {
                            continue;
                        }
                        let raw = self.sec_addr(object, section);
                        let faddr = if non_alloc { raw } else { self.file_off(raw) };
                        let at = (faddr - job.start) as usize;
                        if let Err(error) = self.write_member(object, section, &mut bytes[at..at + header.size as usize], &mut local) {
                            **result = Err(error);
                            return;
                        }
                    }
                }
                WriteJobKind::Members(ref members) => {
                    for &(object, section) in members {
                        let header = linker.objects[object as usize].sections[section as usize];
                        let faddr = self.file_off(self.sec_addr(object, section));
                        let at = (faddr - job.start) as usize;
                        if let Err(error) = self.write_member(object, section, &mut bytes[at..at + header.size as usize], &mut local) {
                            **result = Err(error);
                            return;
                        }
                    }
                }
                WriteJobKind::Slice { object, section, offset } => {
                    let source = linker.objects[object as usize].data(section);
                    bytes.copy_from_slice(&source[offset..offset + bytes.len()]);
                }
            }
            **result = Ok(local);
        });
        let mut dynamics = Vec::with_capacity(results.len());
        for result in results {
            let local = result?;
            if !local.relative.is_empty() || !local.symbolic.is_empty() {
                dynamics.push(local);
            }
        }
        Ok(dynamics)
    }

    fn write_eh_frame(&self, out: &mut (impl ByteStore + ?Sized), dynamics: &mut Dynamics) -> Result<Vec<(u64, u64)>, LinkError> {
        let (eh_address, _) = self.synthetic_address(Synthetic::EhFrame);
        let eh_bytes = self.eh_bytes;
        let mut fdes: Vec<(u64, u64)> = Vec::with_capacity(self.eh_fdes as usize);
        if eh_bytes == 0 {
            return Ok(fdes);
        }
        let region = out.range_mut(self.file_off(eh_address), eh_bytes as usize);
        let mut rest: &mut [u8] = region;
        let mut offset = 0u32;
        let mut jobs: Vec<EhJob> = Vec::new();
        for (frame_index, frame) in self.frames.iter().enumerate() {
            let Some(first) = frame.records.iter().find(|record| record.live && !record.duplicate) else {
                continue;
            };
            let last = frame
                .records
                .iter()
                .rev()
                .find(|record| record.live && !record.duplicate)
                .unwrap_or(first);
            let (start, end) = (first.output, last.output + last.size);
            let (_, tail) = std::mem::take(&mut rest).split_at_mut((start - offset) as usize);
            let (bytes, tail) = tail.split_at_mut((end - start) as usize);
            rest = tail;
            offset = end;
            jobs.push(EhJob {
                frame: frame_index,
                start,
                bytes,
                result: Ok((Vec::new(), Dynamics::default())),
            });
        }
        let eh_weights: Vec<u64> = jobs.iter().map(|job| job.bytes.len() as u64).collect();
        crate::par::for_each_mut_work_steal_lpt(&mut jobs, &eh_weights, |_, job| {
            job.result = self.write_frame(job.frame, job.start, job.bytes, eh_address);
        });
        for job in jobs {
            let (frame_fdes, local) = job.result?;
            fdes.extend(frame_fdes);
            dynamics.relative.extend(local.relative);
            dynamics.symbolic.extend(local.symbolic);
        }
        sort_fdes(&mut fdes);
        Ok(fdes)
    }

    fn write_frame(
        &self,
        frame_index: usize,
        start: u32,
        out: &mut [u8],
        eh_address: u64,
    ) -> Result<(Vec<(u64, u64)>, Dynamics), LinkError> {
        let frame = &self.frames[frame_index];
        let file = &self.linker.objects[frame.object as usize];
        let data = file.data(frame.section);
        let table = file.relocations(frame.section);
        let mut fdes = Vec::new();
        let mut dynamics = Dynamics::default();
        for record in frame.records.iter().filter(|record| record.live) {
            if record.duplicate {
                continue;
            }
            let at = (record.output - start) as usize;
            let address = eh_address + record.output as u64;
            let input = record.input as usize;
            out[at..at + record.size as usize].copy_from_slice(&data[input..input + record.size as usize]);
            if record.cie != NONE {
                let cie_output = frame.records[record.cie as usize].output;
                put_u32(out, at + 4, record.output + 4 - cie_output);
            }
            for index in record.relocation_first..record.relocation_end {
                let rela = elf::rela_at(table, index as usize);
                let delta = (rela.offset - record.input as u64) as usize;
                if delta + relocation_bytes(rela.kind) > record.size as usize {
                    return Err(LinkError::Malformed {
                        file: self.linker.name(file.file),
                        what: ".eh_frame relocation crosses its record".to_string(),
                    });
                }
                let s = self.relocate(frame.object, rela, out, at + delta, address + delta as u64, &mut dynamics)?;
                if record.cie != NONE && index == record.relocation_first && delta == 8 {
                    let pc = s.wrapping_add(rela.addend as u64);
                    fdes.push((pc, address));
                }
            }
        }
        Ok((fdes, dynamics))
    }

    fn write_got_plt(&self, out: &mut (impl ByteStore + ?Sized), dynamics: &mut Dynamics) -> Result<(), LinkError> {
        let got = self.synthetic_address(Synthetic::Got).0;
        if self.got_slots != 0 {
            let slot_of = |key: &GotKey| *self.got_slot.get(key).expect("GOT key has a slot");
            let region = out.range_mut(self.file_off(got), (self.got_slots as u64 * GOT_ENTRY_BYTES) as usize);
            let mut rest: &mut [u8] = region;
            let mut jobs: Vec<GotJob> = Vec::new();
            let keys = &self.got_keys;
            for start in (0..keys.len()).step_by(GOT_JOB_KEYS) {
                let end = (start + GOT_JOB_KEYS).min(keys.len());
                let first = slot_of(&keys[start]);
                let next = if end < keys.len() { slot_of(&keys[end]) } else { self.got_slots };
                let (bytes, tail) = std::mem::take(&mut rest).split_at_mut(((next - first) as u64 * GOT_ENTRY_BYTES) as usize);
                rest = tail;
                jobs.push(GotJob {
                    keys: &keys[start..end],
                    first,
                    bytes,
                    result: Ok(Dynamics::default()),
                });
            }
            crate::par::for_each_mut_work_steal(&mut jobs, |_, job| {
                let mut local = Dynamics::default();
                for key in job.keys {
                    let slot = slot_of(key);
                    let at = got + slot as u64 * GOT_ENTRY_BYTES;
                    let index = ((slot - job.first) as u64 * GOT_ENTRY_BYTES) as usize;
                    if let Err(error) = self.write_got_entry(*key, job.bytes, index, at, &mut local) {
                        job.result = Err(error);
                        return;
                    }
                }
                job.result = Ok(local);
            });
            for job in jobs {
                let local = job.result?;
                dynamics.relative.extend(local.relative);
                dynamics.symbolic.extend(local.symbolic);
            }
        }
        let plt = self.synthetic_address(Synthetic::Plt).0;
        if !self.plt.is_empty() {
            let plt_bytes = out.range_mut(self.file_off(plt), self.plt.len() * PLT_ENTRY_BYTES as usize);
            for (slot, &id) in self.plt.iter().enumerate() {
                let at = plt + slot as u64 * PLT_ENTRY_BYTES;
                let index = slot * PLT_ENTRY_BYTES as usize;
                let entry = &mut plt_bytes[index..index + PLT_ENTRY_BYTES as usize];
                entry.fill(0xcc);
                entry[0] = 0xff;
                entry[1] = 0x25;
                let displacement = self.got_address(GotKey::Address(Target::Shared(id))) as i64 - (at as i64 + 6);
                put_u32(entry, 2, displacement as i32 as u32);
            }
        }
        Ok(())
    }

    fn write_got_entry(&self, key: GotKey, out: &mut [u8], index: usize, at: u64, dynamics: &mut Dynamics) -> Result<(), LinkError> {
        let tp_base = self.tp_base();
        {
            match key {
                GotKey::Address(Target::Shared(id)) => {
                    dynamics.symbolic.push(Dyn {
                        offset: at,
                        info: (self.dynsym_of(id) << 32) | R_X86_64_GLOB_DAT as u64,
                        addend: 0,
                    });
                }
                GotKey::Address(target @ (Target::Section { .. } | Target::Synthetic(_))) => {
                    let value = self.value(target)?;
                    put_u64(out, index, value);
                    if !self.is_non_pie() {
                        dynamics.relative.push(Dyn {
                            offset: at,
                            info: R_X86_64_RELATIVE as u64,
                            addend: value as i64,
                        });
                    }
                }
                GotKey::Address(target) => put_u64(out, index, self.value(target)?),
                GotKey::TlsGd(Target::Shared(id)) => {
                    let symbol = self.dynsym_of(id) << 32;
                    dynamics.symbolic.push(Dyn {
                        offset: at,
                        info: symbol | R_X86_64_DTPMOD64 as u64,
                        addend: 0,
                    });
                    dynamics.symbolic.push(Dyn {
                        offset: at + 8,
                        info: symbol | R_X86_64_DTPOFF64 as u64,
                        addend: 0,
                    });
                }
                GotKey::TlsGd(target) => {
                    if self.linker.options.shared {
                        dynamics.symbolic.push(Dyn {
                            offset: at,
                            info: R_X86_64_DTPMOD64 as u64,
                            addend: 0,
                        });
                    } else {
                        put_u64(out, index, TLS_MODULE_EXECUTABLE);
                    }
                    put_u64(out, index + 8, self.value(target)?.wrapping_sub(self.tls_start));
                }
                GotKey::TlsLd if self.linker.options.shared => {
                    dynamics.symbolic.push(Dyn {
                        offset: at,
                        info: R_X86_64_DTPMOD64 as u64,
                        addend: 0,
                    });
                }
                GotKey::TlsLd => put_u64(out, index, TLS_MODULE_EXECUTABLE),
                GotKey::TpOff(Target::Shared(id)) => {
                    dynamics.symbolic.push(Dyn {
                        offset: at,
                        info: (self.dynsym_of(id) << 32) | R_X86_64_TPOFF64 as u64,
                        addend: 0,
                    });
                }
                GotKey::TpOff(target) if self.linker.options.shared => {
                    let offset = self.value(target)?.wrapping_sub(self.tls_start);
                    dynamics.symbolic.push(Dyn {
                        offset: at,
                        info: R_X86_64_TPOFF64 as u64,
                        addend: offset as i64,
                    });
                }
                GotKey::TpOff(target) => put_u64(out, index, self.value(target)?.wrapping_sub(tp_base)),
            }
        }
        Ok(())
    }

    fn write_dynsym(&self, out: &mut (impl ByteStore + ?Sized)) {
        let linker = self.linker;
        let (base, size) = self.synthetic_address(Synthetic::Dynsym);
        if size == 0 {
            return;
        }
        let out = out.range_mut(self.file_off(base), size as usize);
        let mut at = elf::SYM_BYTES;
        for &id in &self.imports {
            let symbol = &linker.symbols[id as usize];
            let binding = if symbol.flags & STRONG_REF != 0 {
                elf::STB_GLOBAL
            } else {
                elf::STB_WEAK
            };
            let kind = match self.shared_kind(id) {
                elf::STT_GNU_IFUNC => elf::STT_FUNC,
                kind => kind,
            };
            put_u32(out, at, *self.dynstr_map.get(symbol.name).expect("import name interned"));
            out[at + 4] = (binding << 4) | kind;
            at += elf::SYM_BYTES;
        }
        for &id in &self.exports {
            let symbol = &linker.symbols[id as usize];
            let State::Defined { object, index } = symbol.state else {
                unreachable!()
            };
            let sym = linker.objects[object as usize].symbol(index);
            let binding = if sym.binding() == elf::STB_WEAK {
                elf::STB_WEAK
            } else {
                elf::STB_GLOBAL
            };
            let target = self.global_target(id);
            let (shndx, value) = match target {
                Target::Section { object, section, .. } => ((self.sec_out(object, section) + 1) as u16, self.value(target).unwrap_or(0)),
                Target::Absolute(value) => (elf::SHN_ABS as u16, value),
                _ => (0, 0),
            };
            put_u32(out, at, *self.dynstr_map.get(symbol.name).expect("export name interned"));
            out[at + 4] = (binding << 4) | sym.kind();
            out[at + 5] = sym.other & 0x3;
            put_u16(out, at + 6, shndx);
            put_u64(out, at + 8, value);
            put_u64(out, at + 16, sym.size);
            at += elf::SYM_BYTES;
        }
    }

    fn write_gnu_hash(&self, out: &mut (impl ByteStore + ?Sized)) {
        let (base, size) = self.synthetic_address(Synthetic::GnuHash);
        if size == 0 {
            return;
        }
        let out = out.range_mut(self.file_off(base), size as usize);
        let buckets = self.gnu_hash_buckets;
        let mask_words = self.gnu_hash_mask_words;
        let first = 1 + self.imports.len() as u32;
        put_u32(out, 0, buckets);
        put_u32(out, 4, first);
        put_u32(out, 8, mask_words);
        put_u32(out, 12, GNU_HASH_SHIFT);
        let bloom = 16;
        let bucket_base = bloom + 8 * mask_words as usize;
        let chain_base = bucket_base + 4 * buckets as usize;
        for (position, &hash) in self.export_hashes.iter().enumerate() {
            let word = bloom + 8 * ((hash / 64) % mask_words) as usize;
            let bits = (1u64 << (hash % 64)) | (1u64 << ((hash >> GNU_HASH_SHIFT) % 64));
            let current = elf::u64_at(out, word);
            put_u64(out, word, current | bits);
            let bucket = hash % buckets;
            let slot = bucket_base + 4 * bucket as usize;
            if elf::u32_at(out, slot) == 0 {
                put_u32(out, slot, first + position as u32);
            }
            let last = self.export_hashes.get(position + 1).is_none_or(|&next| next % buckets != bucket);
            put_u32(out, chain_base + 4 * position, (hash & !1) | last as u32);
        }
    }

    fn write_verneed(&self, out: &mut (impl ByteStore + ?Sized)) {
        let (base, size) = self.synthetic_address(Synthetic::Verneed);
        if size == 0 {
            return;
        }
        let out = out.range_mut(self.file_off(base), size as usize);
        let mut at = 0usize;
        for (file_index, (file, versions)) in self.verneed.iter().enumerate() {
            let entry_bytes = VERNEED_ENTRY_BYTES as u32 * (1 + versions.len() as u32);
            put_u16(out, at, 1);
            put_u16(out, at + 2, versions.len() as u16);
            put_u32(out, at + 4, *file);
            put_u32(out, at + 8, VERNEED_ENTRY_BYTES as u32);
            put_u32(out, at + 12, if file_index + 1 == self.verneed.len() { 0 } else { entry_bytes });
            at += VERNEED_ENTRY_BYTES as usize;
            for (version_index, &(hash, name, assigned)) in versions.iter().enumerate() {
                put_u32(out, at, hash);
                put_u16(out, at + 4, 0);
                put_u16(out, at + 6, assigned);
                put_u32(out, at + 8, name);
                put_u32(
                    out,
                    at + 12,
                    if version_index + 1 == versions.len() {
                        0
                    } else {
                        VERNEED_ENTRY_BYTES as u32
                    },
                );
                at += VERNEED_ENTRY_BYTES as usize;
            }
        }
    }

    fn dynamic_value(&self, tag: u64, needed: &mut usize, relative: usize) -> u64 {
        let linker = self.linker;
        let options = linker.options;
        let symbol = |name: &[u8]| linker.lookup(name).map_or(0, |id| self.value(self.global_target(id)).unwrap_or(0));
        let bounds = |name: &[u8]| self.output_named(name).map_or((0, 0), |out| (out.address, out.size));
        match tag {
            elf::DT_NEEDED => {
                *needed += 1;
                self.needed[*needed - 1] as u64
            }
            elf::DT_RUNPATH => self.runpath.unwrap_or(0) as u64,
            elf::DT_GNU_HASH => self.synthetic_address(Synthetic::GnuHash).0,
            elf::DT_STRTAB => self.synthetic_address(Synthetic::Dynstr).0,
            elf::DT_SYMTAB => self.synthetic_address(Synthetic::Dynsym).0,
            elf::DT_STRSZ => self.dynstr.len() as u64,
            elf::DT_SYMENT => elf::SYM_BYTES as u64,
            elf::DT_RELA => self.synthetic_address(Synthetic::RelaDyn).0,
            elf::DT_RELASZ => (self.section_dynamic + self.got_dynamic) * elf::RELA_BYTES as u64,
            elf::DT_RELAENT => elf::RELA_BYTES as u64,
            elf::DT_RELACOUNT => relative as u64,
            elf::DT_INIT => symbol(b"_init"),
            elf::DT_FINI => symbol(b"_fini"),
            elf::DT_PREINIT_ARRAY => bounds(b".preinit_array").0,
            elf::DT_PREINIT_ARRAYSZ => bounds(b".preinit_array").1,
            elf::DT_INIT_ARRAY => bounds(b".init_array").0,
            elf::DT_INIT_ARRAYSZ => bounds(b".init_array").1,
            elf::DT_FINI_ARRAY => bounds(b".fini_array").0,
            elf::DT_FINI_ARRAYSZ => bounds(b".fini_array").1,
            elf::DT_VERSYM => self.synthetic_address(Synthetic::Versym).0,
            elf::DT_VERNEED => self.synthetic_address(Synthetic::Verneed).0,
            elf::DT_VERNEEDNUM => self.verneed.len() as u64,
            elf::DT_FLAGS => {
                (if options.bind_now { elf::DF_BIND_NOW } else { 0 })
                    | (if options.shared && options.symbolic { elf::DF_SYMBOLIC } else { 0 })
            }
            elf::DT_FLAGS_1 => {
                (if options.shared || !options.pie { 0 } else { elf::DF_1_PIE }) | (if options.bind_now { elf::DF_1_NOW } else { 0 })
            }
            elf::DT_SONAME => self.soname.unwrap_or(0) as u64,
            _ => 0,
        }
    }

    fn write_tables(&self, out: &mut (impl ByteStore + ?Sized), dyn_chunks: &[Dynamics], relative_total: usize, fdes: &[(u64, u64)]) {
        let options = self.linker.options;
        let interpreter = options.dynamic_linker.clone().unwrap_or_else(|| DEFAULT_INTERPRETER.to_string());
        let (interp, interp_bytes) = self.synthetic_address(Synthetic::Interp);
        if interp_bytes != 0 {
            out.range_mut(self.file_off(interp), interpreter.len())
                .copy_from_slice(interpreter.as_bytes());
        }
        if !self.merge.bytes.is_empty() {
            let (addr, size) = self.synthetic_address(Synthetic::Merge);
            if size != 0 {
                out.range_mut(self.file_off(addr), self.merge.bytes.len())
                    .copy_from_slice(&self.merge.bytes);
            }
        }
        self.write_dynsym(out);
        let (dynstr, dynstr_size) = self.synthetic_address(Synthetic::Dynstr);
        if dynstr_size != 0 {
            out.range_mut(self.file_off(dynstr), self.dynstr.len())
                .copy_from_slice(&self.dynstr);
        }
        let (versym, versym_size) = self.synthetic_address(Synthetic::Versym);
        if versym_size != 0 {
            let slice = out.range_mut(self.file_off(versym), self.versym.len() * 2);
            for (index, &version) in self.versym.iter().enumerate() {
                put_u16(slice, 2 * index, version);
            }
        }
        self.write_verneed(out);
        self.write_gnu_hash(out);
        let (rela, _) = self.synthetic_address(Synthetic::RelaDyn);
        let symbolic_total: usize = dyn_chunks.iter().map(|chunk| chunk.symbolic.len()).sum();
        let total = relative_total + symbolic_total;
        let rela_bytes = (total * elf::RELA_BYTES) as u64;
        assert_eq!(total * elf::RELA_BYTES, rela_bytes as usize);
        if rela_bytes != 0 {
            let (rel_bytes, sym_bytes) = out
                .range_mut(self.file_off(rela), rela_bytes as usize)
                .split_at_mut(relative_total * elf::RELA_BYTES);
            let mut rel_jobs: Vec<(&[Dyn], &mut [u8])> = Vec::with_capacity(dyn_chunks.len());
            let mut rest = rel_bytes;
            for chunk in dyn_chunks {
                if chunk.relative.is_empty() {
                    continue;
                }
                let (mine, tail) = std::mem::take(&mut rest).split_at_mut(chunk.relative.len() * elf::RELA_BYTES);
                rest = tail;
                rel_jobs.push((&chunk.relative, mine));
            }
            let mut sym_jobs: Vec<(&[Dyn], &mut [u8])> = Vec::with_capacity(dyn_chunks.len());
            let mut rest = sym_bytes;
            for chunk in dyn_chunks {
                if chunk.symbolic.is_empty() {
                    continue;
                }
                let (mine, tail) = std::mem::take(&mut rest).split_at_mut(chunk.symbolic.len() * elf::RELA_BYTES);
                rest = tail;
                sym_jobs.push((&chunk.symbolic, mine));
            }
            rel_jobs.extend(sym_jobs);
            let rel_weights: Vec<u64> = rel_jobs.iter().map(|(entries, _)| entries.len() as u64).collect();
            crate::par::for_each_mut_work_steal_lpt(&mut rel_jobs, &rel_weights, |_, (entries, bytes)| {
                for (entry, slot) in entries.iter().zip(bytes.as_chunks_mut::<{ elf::RELA_BYTES }>().0.iter_mut()) {
                    put_u64(slot, 0, entry.offset);
                    put_u64(slot, 8, entry.info);
                    put_u64(slot, 16, entry.addend as u64);
                }
            });
        }
        let (dyn_addr, dyn_size) = self.synthetic_address(Synthetic::Dynamic);
        if dyn_size != 0 {
            let dyn_slice = out.range_mut(self.file_off(dyn_addr), self.dynamic_tags.len() * DYNAMIC_ENTRY_BYTES as usize);
            let mut at = 0usize;
            let mut needed = 0;
            for &tag in &self.dynamic_tags {
                put_u64(dyn_slice, at, tag);
                put_u64(dyn_slice, at + 8, self.dynamic_value(tag, &mut needed, relative_total));
                at += DYNAMIC_ENTRY_BYTES as usize;
            }
        }
        let (hdr, _) = self.synthetic_address(Synthetic::EhFrameHdr);
        if hdr != 0 {
            let (eh, _) = self.synthetic_address(Synthetic::EhFrame);
            let hdr_slice = out.range_mut(self.file_off(hdr), EH_FRAME_HDR_HEADER_BYTES as usize + 8 * fdes.len());
            hdr_slice[0..4].copy_from_slice(&[1, 0x1b, 0x03, 0x3b]);
            put_u32(hdr_slice, 4, (eh as i64 - (hdr as i64 + 4)) as i32 as u32);
            put_u32(hdr_slice, 8, fdes.len() as u32);
            let table_bytes = &mut hdr_slice[EH_FRAME_HDR_HEADER_BYTES as usize..];
            if fdes.len() >= 4096 {
                let mut chunks: Vec<(usize, &mut [u8])> = table_bytes
                    .chunks_mut(4096 * 8)
                    .enumerate()
                    .map(|(chunk, bytes)| (chunk * 4096, bytes))
                    .collect();
                crate::par::for_each_mut(&mut chunks, |_, (first, bytes)| {
                    for (offset, slot) in bytes.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                        let (pc, fde) = fdes[*first + offset];
                        put_u32(slot, 0, (pc as i64 - hdr as i64) as i32 as u32);
                        put_u32(slot, 4, (fde as i64 - hdr as i64) as i32 as u32);
                    }
                });
            } else {
                for (index, &(pc, fde)) in fdes.iter().enumerate() {
                    let entry = 8 * index;
                    put_u32(table_bytes, entry, (pc as i64 - hdr as i64) as i32 as u32);
                    put_u32(table_bytes, entry + 4, (fde as i64 - hdr as i64) as i32 as u32);
                }
            }
        }
    }

    fn write_headers(&self, out: &mut (impl ByteStore + ?Sized)) {
        let linker = self.linker;
        let entry = if linker.options.shared {
            None
        } else {
            linker.lookup(linker.options.entry.as_bytes())
        };
        let entry = entry
            .map(|id| self.value(self.global_target(id)).unwrap_or(0))
            .filter(|&value| value != 0)
            .or_else(|| self.output_named(b".text").map(|out| out.address))
            .unwrap_or(0);
        {
            let head = out.range_mut(0, elf::EHDR_BYTES + self.segments.len() * elf::PHDR_BYTES);
            head[..16].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
            put_u16(head, 16, if self.is_non_pie() { elf::ET_EXEC } else { elf::ET_DYN });
            put_u16(head, 18, elf::EM_X86_64);
            put_u32(head, 20, 1);
            put_u64(head, 24, entry);
            put_u64(head, 32, elf::EHDR_BYTES as u64);
            put_u64(head, 40, self.section_headers_offset);
            put_u32(head, 48, 0);
            put_u16(head, 52, elf::EHDR_BYTES as u16);
            put_u16(head, 54, elf::PHDR_BYTES as u16);
            put_u16(head, 56, self.phdr_count as u16);
            put_u16(head, 58, elf::SHDR_BYTES as u16);
            put_u16(head, 60, self.section_header_count() as u16);
            put_u16(head, 62, (self.outputs.len() + 1) as u16);
            for (index, segment) in self.segments.iter().enumerate() {
                let at = elf::EHDR_BYTES + index * elf::PHDR_BYTES;
                put_u32(head, at, segment.kind);
                put_u32(head, at + 4, segment.flags);
                put_u64(head, at + 8, segment.offset);
                put_u64(head, at + 16, segment.address);
                put_u64(head, at + 24, segment.address);
                put_u64(head, at + 32, segment.file_bytes);
                put_u64(head, at + 40, segment.memory_bytes);
                put_u64(head, at + 48, segment.align);
            }
        }
        out.range_mut(self.shstrtab_offset, self.shstrtab.len())
            .copy_from_slice(&self.shstrtab);
        let index_of = |synthetic: Synthetic| {
            self.outputs
                .iter()
                .position(|out| out.synthetic == synthetic)
                .map_or(0, |index| index as u32 + 1)
        };
        let dynstr = index_of(Synthetic::Dynstr);
        let dynsym = index_of(Synthetic::Dynsym);
        let shdrs = out.range_mut(self.section_headers_offset, self.section_header_count() * elf::SHDR_BYTES);
        let mut name = 1u32;
        for (index, output) in self.outputs.iter().enumerate() {
            let at = (index + 1) * elf::SHDR_BYTES;
            let (link, info) = match output.synthetic {
                Synthetic::Dynsym => (dynstr, 1),
                Synthetic::GnuHash | Synthetic::Versym | Synthetic::RelaDyn => (dynsym, 0),
                Synthetic::Verneed => (dynstr, self.verneed.len() as u32),
                Synthetic::Dynamic => (dynstr, 0),
                _ => (0, 0),
            };
            put_u32(shdrs, at, name);
            put_u32(shdrs, at + 4, output.kind);
            put_u64(shdrs, at + 8, output.flags);
            let non_alloc = output.class == NON_ALLOC_CLASS;
            put_u64(shdrs, at + 16, if non_alloc { 0 } else { output.address });
            put_u64(
                shdrs,
                at + 24,
                if non_alloc {
                    output.address
                } else {
                    self.file_off(output.address).min(self.data_end)
                },
            );
            put_u64(shdrs, at + 32, output.size);
            put_u32(shdrs, at + 40, link);
            put_u32(shdrs, at + 44, info);
            put_u64(shdrs, at + 48, output.align);
            put_u64(shdrs, at + 56, output.entsize);
            name += output.name.len() as u32 + 1;
        }
        let at = (self.outputs.len() + 1) * elf::SHDR_BYTES;
        put_u32(shdrs, at, name);
        put_u32(shdrs, at + 4, elf::SHT_STRTAB);
        put_u64(shdrs, at + 24, self.shstrtab_offset);
        put_u64(shdrs, at + 32, self.shstrtab.len() as u64);
        put_u64(shdrs, at + 48, 1);
        if self.symtab.present {
            let symtab_index = self.outputs.len() as u32 + 2;
            let at = at + elf::SHDR_BYTES;
            name += ".shstrtab".len() as u32 + 1;
            put_u32(shdrs, at, name);
            put_u32(shdrs, at + 4, elf::SHT_SYMTAB);
            put_u64(shdrs, at + 24, self.symtab.offset);
            put_u64(shdrs, at + 32, self.symtab.count * elf::SYM_BYTES as u64);
            put_u32(shdrs, at + 40, symtab_index + 1);
            put_u32(shdrs, at + 44, self.symtab.locals as u32);
            put_u64(shdrs, at + 48, 8);
            put_u64(shdrs, at + 56, elf::SYM_BYTES as u64);
            let at = at + elf::SHDR_BYTES;
            name += ".symtab".len() as u32 + 1;
            put_u32(shdrs, at, name);
            put_u32(shdrs, at + 4, elf::SHT_STRTAB);
            put_u64(shdrs, at + 24, self.symtab.strings_offset);
            put_u64(shdrs, at + 32, self.symtab.strings_bytes);
            put_u64(shdrs, at + 48, 1);
        }
    }

    fn chunk_layout(&self) -> (Vec<bool>, Vec<bool>) {
        let num_chunks = (self.file_bytes as usize).div_ceil(DIGEST_CHUNK_BYTES);
        let mut is_mixed = vec![false; num_chunks];
        let mut has_data = vec![false; num_chunks];
        let mark = |flags: &mut [bool], start: u64, len: u64| {
            if len == 0 {
                return;
            }
            let c0 = (start / DIGEST_CHUNK_BYTES as u64) as usize;
            let c1 = ((start + len - 1) / DIGEST_CHUNK_BYTES as u64) as usize;
            for flag in &mut flags[c0..=c1] {
                *flag = true;
            }
        };
        mark(&mut is_mixed, 0, (elf::EHDR_BYTES + self.segments.len() * elf::PHDR_BYTES) as u64);
        for out in &self.outputs {
            if out.kind == elf::SHT_NOBITS || out.size == 0 {
                continue;
            }
            let faddr = if out.class == NON_ALLOC_CLASS {
                out.address
            } else {
                self.file_off(out.address)
            };
            match out.synthetic {
                Synthetic::GrowText | Synthetic::GrowRodata | Synthetic::GrowData => {}
                Synthetic::EhFrame => mark(&mut is_mixed, faddr, self.eh_bytes),
                Synthetic::EhFrameHdr => mark(&mut is_mixed, faddr, EH_FRAME_HDR_HEADER_BYTES + 8 * self.eh_fdes),
                Synthetic::RelaDyn => mark(
                    &mut is_mixed,
                    faddr,
                    (self.section_dynamic + self.got_dynamic) * elf::RELA_BYTES as u64,
                ),
                Synthetic::Got => mark(&mut is_mixed, faddr, self.got_slots as u64 * GOT_ENTRY_BYTES),
                Synthetic::None => {
                    mark(&mut has_data, faddr, out.size);
                }
                _ => mark(&mut is_mixed, faddr, out.size),
            }
        }
        mark(&mut is_mixed, self.shstrtab_offset, self.shstrtab.len() as u64);
        if self.symtab.present {
            mark(
                &mut is_mixed,
                self.symtab.offset,
                self.symtab.strings_offset + self.symtab.strings_bytes - self.symtab.offset,
            );
        }
        mark(
            &mut is_mixed,
            self.section_headers_offset,
            self.file_bytes - self.section_headers_offset,
        );
        (is_mixed, has_data)
    }

    fn write_stream(
        &self,
        sink: &dyn crate::OutputSink,
        mark: &mut dyn FnMut(&'static str),
    ) -> Result<(u32, Vec<[u8; BUILD_ID_BYTES]>), LinkError> {
        let linker = self.linker;
        let num_chunks = (self.file_bytes as usize).div_ceil(DIGEST_CHUNK_BYTES);
        let (is_mixed, has_data) = self.chunk_layout();
        let (note, note_bytes) = self.synthetic_address(Synthetic::BuildId);
        let want_build_id = note_bytes != 0;
        let mut pure_ranges: Vec<Vec<(usize, usize, usize)>> = (0..num_chunks).map(|_| Vec::new()).collect();
        let mut mixed_spans_def: Vec<(usize, usize)> = Vec::new();
        let mut idx = 0;
        while idx < num_chunks {
            if is_mixed[idx] {
                let start = idx;
                while idx < num_chunks && is_mixed[idx] {
                    idx += 1;
                }
                mixed_spans_def.push((start, idx));
            } else {
                idx += 1;
            }
        }
        let mut spans = Spans(crate::par::map(mixed_spans_def.len(), |i| {
            let (c0, c1) = mixed_spans_def[i];
            let start = c0 as u64 * DIGEST_CHUNK_BYTES as u64;
            let end = (c1 as u64 * DIGEST_CHUNK_BYTES as u64).min(self.file_bytes);
            MixedSpan {
                start,
                bytes: vec![0u8; (end - start) as usize],
            }
        }));
        let mut mixed_jobs: Vec<WriteJob> = Vec::new();
        let mut last_job_span = usize::MAX;
        let mut straddlers: Vec<(u32, u32, bool)> = Vec::new();
        let mut straddler_map: FastMap<(u32, u32), usize> = FastMap::default();
        for (out_idx, output) in self.outputs.iter().enumerate() {
            if output.synthetic != Synthetic::None || output.kind == elf::SHT_NOBITS || output.size == 0 || output.members.is_empty() {
                continue;
            }
            let out_c0 = (output.address / DIGEST_CHUNK_BYTES as u64) as usize;
            let out_c1 = ((output.address + output.size - 1) / DIGEST_CHUNK_BYTES as u64) as usize;
            let mut span_cursor = 0usize;
            for c in out_c0..=out_c1 {
                let c_start = c as u64 * DIGEST_CHUNK_BYTES as u64;
                let c_end = (c_start + DIGEST_CHUNK_BYTES as u64).min(self.file_bytes);
                let lo = output.members.partition_point(|&(object, section)| {
                    let size = linker.objects[object as usize].sections[section as usize].size;
                    self.sec_addr(object, section) + size <= c_start
                });
                let hi = output
                    .members
                    .partition_point(|&(object, section)| self.sec_addr(object, section) < c_end);
                if lo >= hi {
                    continue;
                }
                if !is_mixed[c] {
                    pure_ranges[c].push((out_idx, lo, hi));
                    for &member_idx in &[lo, hi - 1] {
                        let (object, section) = output.members[member_idx];
                        let file = &linker.objects[object as usize];
                        let header = file.sections[section as usize];
                        if header.kind == elf::SHT_NOBITS || header.size == 0 {
                            continue;
                        }
                        let start = self.sec_addr(object, section);
                        let end = start + header.size;
                        let mc0 = (start / DIGEST_CHUNK_BYTES as u64) as usize;
                        let mc1 = ((end - 1) / DIGEST_CHUNK_BYTES as u64) as usize;
                        if mc0 != mc1 && !file.relocations(section).is_empty() {
                            straddler_map.entry((object, section)).or_insert_with(|| {
                                let any_mixed = (mc0..=mc1).any(|cc| is_mixed[cc]);
                                let si = straddlers.len();
                                straddlers.push((object, section, any_mixed));
                                si
                            });
                        }
                    }
                    continue;
                }
                for &(object, section) in &output.members[lo..hi] {
                    let file = &linker.objects[object as usize];
                    let header = file.sections[section as usize];
                    if header.kind == elf::SHT_NOBITS || header.size == 0 {
                        continue;
                    }
                    let start = self.sec_addr(object, section);
                    let end = start + header.size;
                    let mc0 = (start / DIGEST_CHUNK_BYTES as u64) as usize;
                    let mc1 = ((end - 1) / DIGEST_CHUNK_BYTES as u64) as usize;
                    if mc0 < c {
                        continue;
                    }
                    let any_pure = (mc0..=mc1).any(|cc| !is_mixed[cc]);
                    if mc0 != mc1 && any_pure && !file.relocations(section).is_empty() {
                        straddler_map.entry((object, section)).or_insert_with(|| {
                            let si = straddlers.len();
                            straddlers.push((object, section, true));
                            si
                        });
                        continue;
                    }
                    while span_cursor < spans.0.len() && spans.0[span_cursor].start + spans.0[span_cursor].bytes.len() as u64 <= start {
                        span_cursor += 1;
                    }
                    if mc0 == mc1 || !any_pure {
                        match mixed_jobs.last_mut() {
                            Some(WriteJob {
                                start: job_start,
                                end: job_end,
                                kind: WriteJobKind::Members(members),
                            }) if *job_end - *job_start < WRITE_JOB_BYTES && *job_end <= start && last_job_span == span_cursor => {
                                *job_end = end;
                                members.push((object, section));
                            }
                            _ => {
                                last_job_span = span_cursor;
                                mixed_jobs.push(WriteJob {
                                    start,
                                    end,
                                    kind: WriteJobKind::Members(vec![(object, section)]),
                                });
                            }
                        }
                    } else {
                        for span in &mut spans.0 {
                            let span_end = span.start + span.bytes.len() as u64;
                            let mlo = start.max(span.start);
                            let mhi = end.min(span_end);
                            if mlo < mhi {
                                let source = file.data(section);
                                let dst_lo = (mlo - span.start) as usize;
                                let src_lo = (mlo - start) as usize;
                                let len = (mhi - mlo) as usize;
                                span.bytes[dst_lo..dst_lo + len].copy_from_slice(&source[src_lo..src_lo + len]);
                            }
                        }
                    }
                }
            }
        }
        let mut straddler_bytes: Vec<Vec<u8>> = Vec::with_capacity(straddlers.len());
        let mut straddler_dynamics: Vec<(u64, Dynamics)> = Vec::with_capacity(straddlers.len());
        if !straddlers.is_empty() {
            type StraddlerBuilt = Result<(u64, Vec<u8>, Dynamics), LinkError>;
            let straddler_weights: Vec<u64> = straddlers
                .iter()
                .map(|&(object, section, _)| linker.objects[object as usize].sections[section as usize].size)
                .collect();
            let built: Vec<StraddlerBuilt> = crate::par::map_work_steal_lpt(&straddler_weights, |si| {
                let (object, section, _) = straddlers[si];
                let header = linker.objects[object as usize].sections[section as usize];
                let start = self.sec_addr(object, section);
                let mut bytes = vec![0u8; header.size as usize];
                let mut local = Dynamics::default();
                self.write_member(object, section, &mut bytes, &mut local)?;
                Ok((start, bytes, local))
            });
            for (si, item) in built.into_iter().enumerate() {
                let (start, bytes, local) = item?;
                if straddlers[si].2 {
                    let end = start + bytes.len() as u64;
                    for span in &mut spans.0 {
                        let span_end = span.start + span.bytes.len() as u64;
                        let lo = start.max(span.start);
                        let hi = end.min(span_end);
                        if lo < hi {
                            let dst_lo = (lo - span.start) as usize;
                            let src_lo = (lo - start) as usize;
                            let len = (hi - lo) as usize;
                            span.bytes[dst_lo..dst_lo + len].copy_from_slice(&bytes[src_lo..src_lo + len]);
                        }
                    }
                }
                straddler_bytes.push(bytes);
                if !local.relative.is_empty() || !local.symbolic.is_empty() {
                    straddler_dynamics.push((start, local));
                }
            }
        }
        let pure_chunks: Vec<usize> = (0..num_chunks)
            .filter(|&c| !is_mixed[c] && has_data[c] && !pure_ranges[c].is_empty())
            .collect();
        let mut parts: Vec<[u8; BUILD_ID_BYTES]> = if want_build_id {
            vec![[0u8; BUILD_ID_BYTES]; num_chunks]
        } else {
            Vec::new()
        };
        if want_build_id {
            let zero = zero_chunk_digest();
            for c in 0..num_chunks {
                if !is_mixed[c] && (!has_data[c] || pure_ranges[c].is_empty()) {
                    parts[c] = zero;
                }
            }
        }
        type PureChunkResult = Result<(u64, Dynamics, [u8; BUILD_ID_BYTES]), LinkError>;
        let mut pure_results: Vec<PureChunkResult> = (0..pure_chunks.len())
            .map(|_| Ok((0, Dynamics::default(), [0; BUILD_ID_BYTES])))
            .collect();
        let pure_weights: Vec<u64> = pure_chunks
            .iter()
            .map(|&c| pure_ranges[c].iter().map(|r| (r.2 - r.1) as u64).sum::<u64>().max(1))
            .collect();
        crate::par::for_each_mut_work_steal_lpt(&mut pure_results, &pure_weights, |idx, slot| {
            let c = pure_chunks[idx];
            let chunk_start = c as u64 * DIGEST_CHUNK_BYTES as u64;
            let chunk_end = (chunk_start + DIGEST_CHUNK_BYTES as u64).min(self.file_bytes);
            let chunk_len = (chunk_end - chunk_start) as usize;
            let ranges = &pure_ranges[c];
            if ranges.len() == 1 && ranges[0].2 - ranges[0].1 == 1 {
                let (object, section) = self.outputs[ranges[0].0].members[ranges[0].1];
                let file = &linker.objects[object as usize];
                let start = self.sec_addr(object, section);
                let end = start + file.sections[section as usize].size;
                if start <= chunk_start && end >= chunk_end && file.relocations(section).is_empty() {
                    let source = file.data(section);
                    let off = (chunk_start - start) as usize;
                    let slice = &source[off..off + chunk_len];
                    let hash = if want_build_id { digest(slice) } else { [0; BUILD_ID_BYTES] };
                    if let Err(error) = sink.write_at(chunk_start, slice) {
                        *slot = Err(LinkError::Output(error));
                        return;
                    }
                    *slot = Ok((chunk_start, Dynamics::default(), hash));
                    return;
                }
            }
            thread_local! {
                static CHUNK_BUF: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
            }
            let res = CHUNK_BUF.with(|cell| {
                let mut buf = cell.borrow_mut();
                if buf.len() < chunk_len {
                    buf.resize(DIGEST_CHUNK_BYTES, 0);
                }
                let slice = &mut buf[..chunk_len];
                let mut cursor = 0usize;
                let mut local = Dynamics::default();
                for &(out_idx, rlo, rhi) in ranges {
                    for &(object, section) in &self.outputs[out_idx].members[rlo..rhi] {
                        let file = &linker.objects[object as usize];
                        let header = file.sections[section as usize];
                        if header.kind == elf::SHT_NOBITS || header.size == 0 {
                            continue;
                        }
                        let start = self.sec_addr(object, section);
                        let end = start + header.size;
                        let lo = start.max(chunk_start);
                        let hi = end.min(chunk_end);
                        if lo >= hi {
                            continue;
                        }
                        let at = (lo - chunk_start) as usize;
                        let len = (hi - lo) as usize;
                        if at > cursor {
                            slice[cursor..at].fill(0);
                        }
                        if start == lo && end == hi {
                            self.write_member(object, section, &mut slice[at..at + len], &mut local)?;
                        } else if !straddlers.is_empty()
                            && let Some(&si) = straddler_map.get(&(object, section))
                        {
                            let src_lo = (lo - start) as usize;
                            slice[at..at + len].copy_from_slice(&straddler_bytes[si][src_lo..src_lo + len]);
                        } else {
                            let source = file.data(section);
                            let src_lo = (lo - start) as usize;
                            slice[at..at + len].copy_from_slice(&source[src_lo..src_lo + len]);
                        }
                        cursor = at + len;
                    }
                }
                if cursor < chunk_len {
                    slice[cursor..chunk_len].fill(0);
                }
                let hash = if want_build_id { digest(slice) } else { [0; BUILD_ID_BYTES] };
                sink.write_at(chunk_start, slice).map_err(LinkError::Output)?;
                Ok((chunk_start, local, hash))
            });
            *slot = res;
        });
        let mut mixed_slices: Vec<(&mut [u8], &WriteJob)> = Vec::with_capacity(mixed_jobs.len());
        let mut span_rest: &mut [u8] = &mut [];
        let mut span_off = 0u64;
        let mut remaining_spans = spans.0.as_mut_slice();
        if !remaining_spans.is_empty() {
            let (first, tail) = remaining_spans.split_first_mut().expect("nonempty");
            span_rest = first.bytes.as_mut_slice();
            span_off = first.start;
            remaining_spans = tail;
        }
        for job in &mixed_jobs {
            while span_off + span_rest.len() as u64 <= job.start {
                let (next, tail) = remaining_spans.split_first_mut().expect("mixed job fits a span");
                span_rest = next.bytes.as_mut_slice();
                span_off = next.start;
                remaining_spans = tail;
            }
            let tail = std::mem::take(&mut span_rest);
            let (_, tail) = tail.split_at_mut((job.start - span_off) as usize);
            let (mine, tail) = tail.split_at_mut((job.end - job.start) as usize);
            span_rest = tail;
            span_off = job.end;
            mixed_slices.push((mine, job));
        }
        type MixedJobResult = Result<(u64, Dynamics), LinkError>;
        let mut mixed_results: Vec<MixedJobResult> = (0..mixed_slices.len()).map(|_| Ok((0, Dynamics::default()))).collect();
        let mut work: Vec<_> = mixed_slices.into_iter().zip(mixed_results.iter_mut()).collect();
        let mixed_weights: Vec<u64> = work.iter().map(|((_, job), _)| job.end - job.start).collect();
        crate::par::for_each_mut_work_steal_lpt(&mut work, &mixed_weights, |_, ((bytes, job), result)| {
            let mut local = Dynamics::default();
            if let WriteJobKind::Members(members) = &job.kind {
                for &(object, section) in members {
                    let header = linker.objects[object as usize].sections[section as usize];
                    let at = (self.sec_addr(object, section) - job.start) as usize;
                    if let Err(error) = self.write_member(object, section, &mut bytes[at..at + header.size as usize], &mut local) {
                        **result = Err(error);
                        return;
                    }
                }
            }
            **result = Ok((job.start, local));
        });
        let mut ordered_dynamics: Vec<(u64, Dynamics)> = straddler_dynamics;
        for (idx, result) in pure_results.into_iter().enumerate() {
            let (start, local, hash) = result?;
            if want_build_id {
                parts[pure_chunks[idx]] = hash;
            }
            if !local.relative.is_empty() || !local.symbolic.is_empty() {
                ordered_dynamics.push((start, local));
            }
        }
        for result in mixed_results {
            let (start, local) = result?;
            if !local.relative.is_empty() || !local.symbolic.is_empty() {
                ordered_dynamics.push((start, local));
            }
        }
        ordered_dynamics.sort_by_key(|(start, _)| *start);
        let mut dyn_chunks: Vec<Dynamics> = ordered_dynamics.into_iter().map(|(_, local)| local).collect();
        mark("sections");
        let mut extra = Dynamics::default();
        let fdes = self.write_eh_frame(&mut spans, &mut extra)?;
        self.write_got_plt(&mut spans, &mut extra)?;
        if !extra.relative.is_empty() || !extra.symbolic.is_empty() {
            dyn_chunks.push(extra);
        }
        let relative_total: usize = dyn_chunks.iter().map(|chunk| chunk.relative.len()).sum();
        let symbolic_total: usize = dyn_chunks.iter().map(|chunk| chunk.symbolic.len()).sum();
        assert_eq!((relative_total + symbolic_total) as u64, self.section_dynamic + self.got_dynamic);
        self.write_tables(&mut spans, &dyn_chunks, relative_total, &fdes);
        self.write_headers(&mut spans);
        let relative_total = relative_total as u32;
        mark("tables");
        self.write_symtab(&mut spans);
        mark("symtab");
        if want_build_id {
            let note_hdr = spans.range_mut(note, NOTE_HEADER_BYTES);
            put_u32(note_hdr, 0, 4);
            put_u32(note_hdr, 4, BUILD_ID_BYTES as u32);
            put_u32(note_hdr, 8, 3);
            note_hdr[12..16].copy_from_slice(b"GNU\0");
            let mut mixed_chunk_list: Vec<(usize, usize, usize, usize)> = Vec::new();
            for (s_idx, span) in spans.0.iter().enumerate() {
                let c0 = (span.start / DIGEST_CHUNK_BYTES as u64) as usize;
                let mut pos = 0usize;
                let mut c = c0;
                while pos < span.bytes.len() {
                    let end = (pos + DIGEST_CHUNK_BYTES).min(span.bytes.len());
                    mixed_chunk_list.push((c, s_idx, pos, end));
                    pos = end;
                    c += 1;
                }
            }
            let note_lo = note + NOTE_HEADER_BYTES as u64;
            let note_hi = note_lo + BUILD_ID_BYTES as u64;
            let mixed_results: Vec<Result<[u8; BUILD_ID_BYTES], LinkError>> = crate::par::map_work_steal(mixed_chunk_list.len(), |i| {
                let (_, s_idx, pos, end) = mixed_chunk_list[i];
                let span = &spans.0[s_idx];
                let slice = &span.bytes[pos..end];
                let hash = digest(slice);
                let start = span.start + pos as u64;
                let finish = start + slice.len() as u64;
                if finish <= note_lo || start >= note_hi {
                    sink.write_at(start, slice).map_err(LinkError::Output)?;
                }
                Ok(hash)
            });
            let mut note_slices: Vec<(usize, usize, usize)> = Vec::new();
            for ((c, s_idx, pos, end), res) in mixed_chunk_list.into_iter().zip(mixed_results) {
                parts[c] = res?;
                let start = spans.0[s_idx].start + pos as u64;
                let finish = start + (end - pos) as u64;
                if !(finish <= note_lo || start >= note_hi) {
                    note_slices.push((s_idx, pos, end));
                }
            }
            let id = combine_digests(&parts);
            spans.range_mut(note_lo, BUILD_ID_BYTES).copy_from_slice(&id);
            for (s_idx, pos, end) in note_slices {
                let span = &spans.0[s_idx];
                sink.write_at(span.start + pos as u64, &span.bytes[pos..end])
                    .map_err(LinkError::Output)?;
            }
        } else {
            write_spans_parallel(sink, &spans.0)?;
        }
        mark("build_id");
        Ok((relative_total, parts))
    }

    fn write(&self, out: &mut [u8], mark: &mut dyn FnMut(&'static str)) -> Result<(u32, Vec<[u8; BUILD_ID_BYTES]>), LinkError> {
        let mut dyn_chunks = self.write_sections(out)?;
        mark("sections");
        let mut extra = Dynamics::default();
        let fdes = self.write_eh_frame(out, &mut extra)?;
        self.write_got_plt(out, &mut extra)?;
        if !extra.relative.is_empty() || !extra.symbolic.is_empty() {
            dyn_chunks.push(extra);
        }
        let relative_total: usize = dyn_chunks.iter().map(|chunk| chunk.relative.len()).sum();
        let symbolic_total: usize = dyn_chunks.iter().map(|chunk| chunk.symbolic.len()).sum();
        assert_eq!((relative_total + symbolic_total) as u64, self.section_dynamic + self.got_dynamic);
        self.write_tables(out, &dyn_chunks, relative_total, &fdes);
        self.write_headers(out);
        let relative_total = relative_total as u32;
        mark("tables");
        self.write_symtab(out);
        mark("symtab");
        let (note, note_bytes) = self.synthetic_address(Synthetic::BuildId);
        let mut parts = Vec::new();
        if note_bytes != 0 {
            let at = self.file_off(note) as usize;
            put_u32(out, at, 4);
            put_u32(out, at + 4, BUILD_ID_BYTES as u32);
            put_u32(out, at + 8, 3);
            out[at + 12..at + 16].copy_from_slice(b"GNU\0");
            let (is_mixed, has_data) = self.chunk_layout();
            let zero = zero_chunk_digest();
            parts = crate::par::map_work_steal(out.len().div_ceil(DIGEST_CHUNK_BYTES), |index| {
                if !is_mixed[index] && !has_data[index] {
                    zero
                } else {
                    digest(digest_chunk(out, index))
                }
            });
            let id = combine_digests(&parts);
            out[at + NOTE_HEADER_BYTES..at + NOTE_HEADER_BYTES + BUILD_ID_BYTES].copy_from_slice(&id);
        }
        mark("build_id");
        Ok((relative_total, parts))
    }
}

impl<'l, 'a> Image<'l, 'a> {
    fn slot_of(&self, object: u32, section: u32) -> u64 {
        self.section_slots[object as usize][section as usize]
    }

    fn function_records(&self, object: u32, obj_symtab: Option<&FastMap<u32, u32>>) -> Vec<state::FunctionRecord> {
        let file = &self.linker.objects[object as usize];
        let Some(table) = (0..file.sections.len() as u32).find(|&section| file.name_is(section, crate::fnid::SECTION)) else {
            return Vec::new();
        };
        let Some(entries) = crate::fnid::decode(file.data(table)) else {
            return Vec::new();
        };
        let mut by_name: FastMap<&[u8], u32> = FastMap::default();
        for index in 1..file.symbol_count() {
            let sym = file.symbol(index);
            if sym.kind() == elf::STT_FUNC && sym.regular() {
                by_name.insert(file.symbol_name(&sym), index);
            }
        }
        let mut records = Vec::with_capacity(entries.len());
        for (name, link) in entries {
            let Some(&index) = by_name.get(name) else { continue };
            let sym = file.symbol(index);
            let base = self.sec_addr(object, sym.shndx);
            if base == u64::MAX {
                continue;
            }
            let slot = self.slot_of(object, sym.shndx).saturating_sub(sym.value);
            let symtab = obj_symtab.and_then(|map| map.get(&index).copied()).unwrap_or(state::NONE);
            records.push(state::FunctionRecord {
                hash: state::symbol_key(name, b""),
                check: state::symbol_check(name, b""),
                link,
                address: base + sym.value,
                slot: u32::try_from(slot).unwrap_or(u32::MAX),
                symtab,
            });
        }
        records
    }

    fn growth_region(&self, synthetic: Synthetic) -> [u64; 3] {
        let (address, size) = self.synthetic_address(synthetic);
        [address, size, 0]
    }

    fn relasz_address(&self) -> u64 {
        let (dynamic, _) = self.synthetic_address(Synthetic::Dynamic);
        self.dynamic_tags
            .iter()
            .position(|&tag| tag == elf::DT_RELASZ)
            .map_or(0, |index| dynamic + index as u64 * DYNAMIC_ENTRY_BYTES + 8)
    }

    fn got_slot_of(&self, key: GotKey) -> u32 {
        self.got_slot.get(&key).copied().unwrap_or(state::NONE)
    }

    pub fn state_serial(&self, fingerprint: u64) -> state::Builder {
        let linker = self.linker;
        let mut command_line = vec![false; linker.objects.len()];
        let mut object_of_source: FastMap<u32, u32> = FastMap::default();
        for (index, object) in linker.objects.iter().enumerate() {
            object_of_source.insert(object.file, index as u32);
        }
        for input in &linker.resolved {
            if input.kind == state::INPUT_OBJECT
                && let Some(&object) = object_of_source.get(&input.source)
            {
                command_line[object as usize] = true;
            }
        }
        let identities: Vec<state::Identity> = crate::par::map_limited(linker.resolved.len(), 8, |index| {
            linker.files.identity(&linker.resolved[index].path).unwrap_or([0; 3])
        });
        let blobs: Vec<&[u8]> = linker
            .resolved
            .iter()
            .map(|input| {
                if input.kind == state::INPUT_OBJECT
                    && let Some(&object) = object_of_source.get(&input.source)
                {
                    linker.objects[object as usize].bytes
                } else {
                    &[]
                }
            })
            .collect();
        let object_hashes = state::content_hashes(&blobs);
        let hashes: Vec<(state::Identity, u64)> = identities
            .into_iter()
            .zip(object_hashes)
            .zip(linker.resolved.iter())
            .map(|((identity, hash), input)| (identity, if input.kind == state::INPUT_OBJECT { hash } else { 0 }))
            .collect();
        let mut global_symtab = vec![state::NONE; linker.symbols.len()];
        let mut cmd_symtab: FastMap<u32, FastMap<u32, u32>> = FastMap::default();
        if self.symtab.present {
            let mut local_cursor = 1u32;
            let mut global_cursor = self.symtab.locals as u32;
            for (unit_idx, unit) in self.symtab.units.iter().enumerate() {
                let syms = &self.symtab.listed[unit_idx];
                if unit.globals {
                    let file = &linker.objects[unit.object as usize];
                    let is_cmd = command_line[unit.object as usize];
                    let entry_map = if is_cmd {
                        Some(cmd_symtab.entry(unit.object).or_default())
                    } else {
                        None
                    };
                    let mut map_ref = entry_map;
                    for &sym_idx in syms {
                        let out_idx = global_cursor;
                        global_cursor += 1;
                        if let Some(id) = file.global(sym_idx)
                            && id != u32::MAX
                        {
                            global_symtab[id as usize] = out_idx;
                        }
                        if let Some(ref mut map) = map_ref {
                            map.insert(sym_idx, out_idx);
                        }
                    }
                } else {
                    if command_line[unit.object as usize] {
                        let map = cmd_symtab.entry(unit.object).or_default();
                        for &sym_idx in syms {
                            let out_idx = local_cursor;
                            local_cursor += 1;
                            map.insert(sym_idx, out_idx);
                        }
                    } else {
                        local_cursor += syms.len() as u32;
                    }
                }
            }
        }
        let command_objects: Vec<u32> = linker
            .resolved
            .iter()
            .filter(|input| input.kind == state::INPUT_OBJECT)
            .filter_map(|input| object_of_source.get(&input.source).copied())
            .collect();
        let cmd_symtab_ref = &cmd_symtab;
        let per_object: Vec<_> = crate::par::map_unit(command_objects.len(), |pos| {
            let object = command_objects[pos];
            let file = &linker.objects[object as usize];
            let mut placed = Vec::new();
            let mut groups = Vec::new();
            for section in 0..file.sections.len() as u32 {
                let header = file.sections[section as usize];
                let address = self.sec_addr(object, section);
                if address != u64::MAX
                    && header.flags & elf::SHF_EXECINSTR == 0
                    && header.flags & elf::SHF_ALLOC != 0
                    && !self.icf.is_shared(object, section)
                {
                    placed.push(state::Placed {
                        name: state::hash_bytes(&[file.section_name(section)]),
                        section,
                        address,
                        slot: self.slot_of(object, section),
                        relative_first: 0,
                        relative_count: 0,
                        symbolic_first: 0,
                        symbolic_count: 0,
                    });
                }
                if header.kind != elf::SHT_GROUP {
                    continue;
                }
                let data = file.data(section);
                if data.len() < 8 || elf::u32_at(data, 0) & elf::GRP_COMDAT == 0 || header.info >= file.symbol_count() {
                    continue;
                }
                let first = elf::u32_at(data, 4) as usize;
                if file.state.get(first).is_some_and(|&member| member != crate::input::STATE_DISCARDED) {
                    groups.push(state::hash_bytes(&[file.symbol_name(&file.symbol(header.info))]));
                }
            }
            let functions = self.function_records(object, cmd_symtab_ref.get(&object));
            (placed, groups, functions)
        });
        let mut inputs = Vec::with_capacity(linker.resolved.len());
        let mut objects = Vec::new();
        let mut all_placed: Vec<state::Placed> = Vec::new();
        let mut groups: Vec<u64> = Vec::new();
        let mut functions: Vec<state::FunctionRecord> = Vec::new();
        let mut wanted = vec![false; linker.symbols.len()];
        for &id in &self.imports {
            wanted[id as usize] = true;
        }
        for &id in &self.exports {
            wanted[id as usize] = true;
        }
        let mut per_object = per_object.into_iter();
        for (input, (identity, hash)) in linker.resolved.iter().zip(hashes) {
            let mut record = if input.kind == state::INPUT_SCRIPT {
                input.source
            } else {
                state::NONE
            };
            if input.kind == state::INPUT_OBJECT
                && let Some(&object) = object_of_source.get(&input.source)
            {
                record = objects.len() as u32;
                let file = &linker.objects[object as usize];
                for &id in &file.globals {
                    if id != u32::MAX {
                        wanted[id as usize] = true;
                    }
                }
                let (placed, object_groups, object_functions) = per_object.next().expect("one record per command-line object");
                objects.push(state::ObjectRecord {
                    interface: 0,
                    sections: file.sections.len() as u32,
                    eh_start: 0,
                    eh_layout: 0,
                    placed_first: all_placed.len() as u32,
                    placed_count: placed.len() as u32,
                    groups_first: groups.len() as u32,
                    groups_count: object_groups.len() as u32,
                    functions_first: functions.len() as u32,
                    functions_count: object_functions.len() as u32,
                });
                functions.extend(object_functions);
                all_placed.extend(placed);
                groups.extend(object_groups);
            }
            inputs.push(state::InputRecord {
                kind: input.kind,
                identity,
                hash,
                object: record,
            });
        }
        let total_path_bytes: usize = linker.resolved.iter().map(|input| input.path.len()).sum();
        let mut names: Vec<u8> = Vec::with_capacity((linker.resolved.len() + 1) * 4 + total_path_bytes);
        let mut path_cursor = 0u32;
        for input in &linker.resolved {
            names.extend_from_slice(&path_cursor.to_le_bytes());
            path_cursor = path_cursor.saturating_add(input.path.len() as u32);
        }
        names.extend_from_slice(&path_cursor.to_le_bytes());
        for input in &linker.resolved {
            names.extend_from_slice(input.path.as_bytes());
        }
        type StateChunk = (Vec<state::SymbolRecord>, Vec<(u64, u64, u64, u32)>);
        const STATE_SYM_CHUNK: usize = 8192;
        let sym_total = linker.symbols.len();
        let sym_chunks = sym_total.div_ceil(STATE_SYM_CHUNK);
        let global_symtab_ref = &global_symtab;
        let chunked: Vec<StateChunk> = crate::par::map_unit(sym_chunks, |chunk_idx| {
            let start = chunk_idx * STATE_SYM_CHUNK;
            let end = (start + STATE_SYM_CHUNK).min(sym_total);
            let mut local_syms = Vec::new();
            let mut local_addrs = Vec::new();
            for id in start..end {
                if !wanted[id] {
                    let symbol = &linker.symbols[id];
                    let gk = self.global_kinds[id];
                    let placed = gk == GK_SECTION || gk == GK_SYNTHETIC;
                    if placed && symbol.version.is_empty() {
                        let address = self.global_values[id];
                        local_addrs.push((
                            state::symbol_key(symbol.name, b""),
                            state::symbol_check(symbol.name, b""),
                            address,
                            global_symtab_ref[id],
                        ));
                    }
                    continue;
                }
                let symbol = &linker.symbols[id];
                let gk = self.global_kinds[id];
                let (kind, value) = match gk {
                    GK_DISCARDED => (state::SYMBOL_UNPLACED, 0),
                    GK_SECTION | GK_SYNTHETIC => (state::SYMBOL_DEFINED, self.global_values[id]),
                    GK_ABSOLUTE => (state::SYMBOL_ABSOLUTE, self.global_values[id]),
                    GK_SHARED => (state::SYMBOL_SHARED, 0),
                    _ => (state::SYMBOL_UNDEFINED, 0),
                };
                let slot = match symbol.state {
                    State::Defined { object, index } if gk == GK_SECTION => {
                        let (shndx, offset) = linker.objects[object as usize].symbol_shndx_value(index);
                        if self.icf.is_shared(object, shndx) {
                            0
                        } else {
                            self.slot_of(object, shndx).saturating_sub(offset)
                        }
                    }
                    _ => 0,
                };
                let plt = if gk == GK_SHARED { self.global_values[id] } else { 0 };
                let dynsym = {
                    let idx = self.global_dynsym[id];
                    if idx == 0 { state::NONE } else { idx }
                };
                let (got, tls_gd, tp_off) = if gk == GK_SHARED || gk == GK_SYNTHETIC {
                    let decode = |table: &[u32]| {
                        if table.is_empty() {
                            state::NONE
                        } else {
                            let raw = table[id];
                            if raw == 0 { state::NONE } else { raw - 1 }
                        }
                    };
                    (
                        decode(&self.global_got_addr),
                        decode(&self.global_got_tlsgd),
                        decode(&self.global_got_tpoff),
                    )
                } else if !self.got_slot.is_empty() {
                    let target = match self.global_target(id as u32) {
                        Target::Undefined(_) => Target::Zero,
                        target => target,
                    };
                    (
                        self.got_slot_of(GotKey::Address(target)),
                        self.got_slot_of(GotKey::TlsGd(target)),
                        self.got_slot_of(GotKey::TpOff(target)),
                    )
                } else {
                    (state::NONE, state::NONE, state::NONE)
                };
                local_syms.push(state::SymbolRecord {
                    hash: state::symbol_key(symbol.name, symbol.version),
                    check: state::symbol_check(symbol.name, symbol.version),
                    kind,
                    value,
                    plt,
                    dynsym,
                    got,
                    tls_gd,
                    tp_off,
                    slot: u32::try_from(slot).unwrap_or(u32::MAX),
                    symtab: global_symtab_ref[id],
                    got_offset: 0,
                });
            }
            (local_syms, local_addrs)
        });
        let total_syms: usize = chunked.iter().map(|(s, _)| s.len()).sum();
        let total_addrs: usize = chunked.iter().map(|(_, a)| a.len()).sum();
        let mut symbols: Vec<state::SymbolRecord> = Vec::with_capacity(total_syms);
        let mut addresses: Vec<(u64, u64, u64, u32)> = Vec::with_capacity(total_addrs);
        for (local_syms, local_addrs) in chunked {
            symbols.extend(local_syms);
            addresses.extend(local_addrs);
        }
        symbols.sort_unstable_by_key(|symbol| (symbol.hash, symbol.check));
        addresses.sort_unstable();
        addresses.dedup_by_key(|entry| (entry.0, entry.1));
        let (build_id, _) = self.synthetic_address(Synthetic::BuildId);
        let version_script_hash = linker
            .options
            .version_script
            .as_deref()
            .and_then(|path| linker.files.read(path))
            .map_or(0, |bytes| state::hash_bytes(&[bytes]));
        state::Builder {
            header: state::Header {
                fingerprint,
                output_bytes: self.file_bytes,
                tls_start: self.tls_start,
                tp_base: self.tp_base(),
                got_start: self.synthetic_address(Synthetic::Got).0,
                got_slots: self.got_slots,
                tls_ld: self.got_slot_of(GotKey::TlsLd),
                build_id,
                eh_frame: self.synthetic_address(Synthetic::EhFrame).0,
                rela_dyn: self.synthetic_address(Synthetic::RelaDyn).0,
                relative_total: 0,
                grow_text: self.growth_region(Synthetic::GrowText),
                grow_rodata: self.growth_region(Synthetic::GrowRodata),
                grow_data: self.growth_region(Synthetic::GrowData),
                eh_hdr: self.synthetic_address(Synthetic::EhFrameHdr).0,
                eh_count: self.eh_fdes,
                eh_capacity: self.eh_fdes + self.growth.fdes,
                rela_used: self.section_dynamic + self.got_dynamic,
                rela_capacity: self.section_dynamic + self.got_dynamic + self.growth.relas,
                relasz_address: self.relasz_address(),
                got_capacity: self.got_slots + self.growth.got,
                flags: if linker.options.shared { state::FLAG_SHARED } else { 0 },
                version_script_hash,
                symtab_offset: if self.symtab.present { self.symtab.offset } else { 0 },
                symtab_count: if self.symtab.present { self.symtab.count } else { 0 },
            },
            inputs,
            objects,
            placed: all_placed,
            groups,
            functions,
            addresses,
            symbols,
            names,
        }
    }
}

const STRTAB_SHARDS: usize = 256;
const STRTAB_TAIL_BUCKETS: usize = 256;

fn strtab_hash(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    let (chunks, tail) = bytes.as_chunks::<8>();
    for chunk in chunks {
        hash = (hash ^ u64::from_le_bytes(*chunk)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    if !tail.is_empty() {
        let mut word = [0u8; 8];
        word[..tail.len()].copy_from_slice(tail);
        hash = (hash ^ u64::from_le_bytes(word)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    hash ^= hash >> 33;
    hash = hash.wrapping_mul(0xff51_afd7_ed55_8ccd);
    hash ^ (hash >> 33)
}

fn build_strtab_pool<'a>(
    linker: &Linker<'a>,
    units: &[SymbolUnit],
    listed: &[Vec<u32>],
    tail_compress: bool,
) -> (Vec<u8>, Vec<u32>, Vec<usize>) {
    #[derive(Clone, Copy)]
    struct ShardInput<'a> {
        flat_pos: u32,
        hash: u64,
        bytes: &'a [u8],
    }
    struct ShardOut<'a> {
        uniques: Vec<&'a [u8]>,
        refs: Vec<(u32, u32)>,
    }
    #[derive(Clone, Copy)]
    struct TailItem<'a> {
        tail_key: u64,
        shard: u8,
        local_id: u32,
        bytes: &'a [u8],
    }
    struct TailBucket {
        bytes: Vec<u8>,
        placements: Vec<(u8, u32, u32)>,
    }
    struct StrtabIndex {
        slots: Vec<u64>,
    }
    impl StrtabIndex {
        fn with_capacity(entries: usize) -> StrtabIndex {
            let cap = entries.saturating_mul(2).next_power_of_two().max(16);
            StrtabIndex { slots: vec![0u64; cap] }
        }
        #[inline]
        fn get_or_insert<'b>(&mut self, hash: u64, bytes: &'b [u8], hashes: &mut Vec<u64>, uniques: &mut Vec<&'b [u8]>) -> u32 {
            if (uniques.len() + 1) * 2 > self.slots.len() {
                let new_len = self.slots.len() * 2;
                let mut next = vec![0u64; new_len];
                let mask = new_len - 1;
                for (id, &h) in hashes.iter().enumerate() {
                    let tag = h & !0xffff_ffff;
                    let mut slot = h as usize & mask;
                    while next[slot] != 0 {
                        slot = (slot + 1) & mask;
                    }
                    next[slot] = tag | (id as u64 + 1);
                }
                self.slots = next;
            }
            let tag = hash & !0xffff_ffff;
            let mask = self.slots.len() - 1;
            let mut slot = hash as usize & mask;
            loop {
                let val = self.slots[slot];
                if val == 0 {
                    let id = uniques.len() as u32;
                    hashes.push(hash);
                    uniques.push(bytes);
                    self.slots[slot] = tag | (u64::from(id) + 1);
                    return id;
                }
                if (val & !0xffff_ffff) == tag {
                    let id = (val as u32 - 1) as usize;
                    if hashes[id] == hash && uniques[id] == bytes {
                        return id as u32;
                    }
                }
                slot = (slot + 1) & mask;
            }
        }
    }
    #[inline]
    fn strtab_tail_key(bytes: &[u8]) -> u64 {
        let n = bytes.len();
        let take = n.min(8);
        let mut key = 0u64;
        let mut i = 0usize;
        while i < take {
            key |= u64::from(bytes[n - 1 - i]) << (56 - i * 8);
            i += 1;
        }
        key
    }
    let mut unit_bases = Vec::with_capacity(listed.len());
    let mut total_listed = 0usize;
    for syms in listed {
        unit_bases.push(total_listed);
        total_listed += syms.len();
    }
    if total_listed == 0 {
        return (vec![0u8], Vec::new(), unit_bases);
    }
    if total_listed < 4096 {
        let mut index = StrtabIndex::with_capacity(total_listed);
        let mut hashes: Vec<u64> = Vec::with_capacity(total_listed);
        let mut uniques: Vec<&'a [u8]> = Vec::with_capacity(total_listed);
        let mut refs: Vec<(u32, u32)> = Vec::with_capacity(total_listed);
        for (unit_idx, symbols) in listed.iter().enumerate() {
            if symbols.is_empty() {
                continue;
            }
            let base = unit_bases[unit_idx];
            let file = &linker.objects[units[unit_idx].object as usize];
            for (pos, &sym_idx) in symbols.iter().enumerate() {
                let sym = file.symbol(sym_idx);
                let bytes = file.symbol_name(&sym);
                if bytes.is_empty() {
                    continue;
                }
                let hash = strtab_hash(bytes);
                let uid = index.get_or_insert(hash, bytes, &mut hashes, &mut uniques);
                refs.push(((base + pos) as u32, uid));
            }
        }
        let mut uid_offsets = vec![0u32; uniques.len()];
        let pool_bytes = if tail_compress {
            let mut counts = [0u32; STRTAB_TAIL_BUCKETS];
            for &bytes in &uniques {
                counts[bytes[bytes.len() - 1] as usize] += 1;
            }
            let mut starts = [0usize; STRTAB_TAIL_BUCKETS + 1];
            for b in 0..STRTAB_TAIL_BUCKETS {
                starts[b + 1] = starts[b] + counts[b] as usize;
            }
            let dummy = TailItem {
                tail_key: 0,
                shard: 0,
                local_id: 0,
                bytes: &[],
            };
            let mut flat = vec![dummy; uniques.len()];
            let mut cursor = [0usize; STRTAB_TAIL_BUCKETS];
            cursor.copy_from_slice(&starts[..STRTAB_TAIL_BUCKETS]);
            for (uid, &bytes) in uniques.iter().enumerate() {
                let b = bytes[bytes.len() - 1] as usize;
                let at = cursor[b];
                cursor[b] = at + 1;
                flat[at] = TailItem {
                    tail_key: strtab_tail_key(bytes),
                    shard: 0,
                    local_id: uid as u32,
                    bytes,
                };
            }
            let cap: usize = uniques.iter().map(|b| b.len() + 1).sum();
            let mut pool = Vec::with_capacity(1 + cap);
            pool.push(0);
            for b in 0..STRTAB_TAIL_BUCKETS {
                let s0 = starts[b];
                let s1 = starts[b + 1];
                if s0 == s1 {
                    continue;
                }
                let slice = &mut flat[s0..s1];
                slice.sort_unstable_by(|a, b| match a.tail_key.cmp(&b.tail_key) {
                    std::cmp::Ordering::Equal => {
                        let an = a.bytes.len();
                        let bn = b.bytes.len();
                        if an <= 8 && bn <= 8 {
                            an.cmp(&bn)
                        } else {
                            a.bytes[..an.saturating_sub(8)]
                                .iter()
                                .rev()
                                .cmp(b.bytes[..bn.saturating_sub(8)].iter().rev())
                        }
                    }
                    other => other,
                });
                let mut prev_bytes: &[u8] = &[];
                let mut prev_end_no_nul = 0u32;
                for item in slice.iter().rev() {
                    let off = if !prev_bytes.is_empty() && prev_bytes.ends_with(item.bytes) {
                        prev_end_no_nul - item.bytes.len() as u32
                    } else {
                        let at = pool.len() as u32;
                        pool.extend_from_slice(item.bytes);
                        prev_bytes = item.bytes;
                        prev_end_no_nul = pool.len() as u32;
                        pool.push(0);
                        at
                    };
                    uid_offsets[item.local_id as usize] = off;
                }
            }
            pool
        } else {
            let cap: usize = uniques.iter().map(|b| b.len() + 1).sum();
            let mut pool = Vec::with_capacity(1 + cap);
            pool.push(0);
            for (uid, &bytes) in uniques.iter().enumerate() {
                uid_offsets[uid] = pool.len() as u32;
                pool.extend_from_slice(bytes);
                pool.push(0);
            }
            pool
        };
        let mut name_offsets = vec![0u32; total_listed];
        for (flat_pos, uid) in refs {
            name_offsets[flat_pos as usize] = uid_offsets[uid as usize];
        }
        return (pool_bytes, name_offsets, unit_bases);
    }
    let workers = crate::par::threads().max(1);
    let target_chunks = (workers * 4).min(units.len()).max(1);
    let step = units.len().div_ceil(target_chunks).max(1);
    let chunks = units.len().div_ceil(step);
    let chunk_data: Vec<([u32; STRTAB_SHARDS], Vec<ShardInput<'a>>)> = crate::par::map_work_steal(chunks, |chunk| {
        let start = (chunk * step).min(units.len());
        let end = (start + step).min(units.len());
        let mut raw: Vec<ShardInput<'a>> = Vec::new();
        let mut counts = [0u32; STRTAB_SHARDS];
        for unit_idx in start..end {
            let symbols = &listed[unit_idx];
            if symbols.is_empty() {
                continue;
            }
            let base = unit_bases[unit_idx];
            let file = &linker.objects[units[unit_idx].object as usize];
            for (pos, &sym_idx) in symbols.iter().enumerate() {
                let sym = file.symbol(sym_idx);
                let bytes = file.symbol_name(&sym);
                if bytes.is_empty() {
                    continue;
                }
                let hash = strtab_hash(bytes);
                counts[(hash >> 56) as usize] += 1;
                raw.push(ShardInput {
                    flat_pos: (base + pos) as u32,
                    hash,
                    bytes,
                });
            }
        }
        let mut offsets = [0usize; STRTAB_SHARDS];
        let mut acc = 0usize;
        for s in 0..STRTAB_SHARDS {
            offsets[s] = acc;
            acc += counts[s] as usize;
        }
        let dummy = ShardInput {
            flat_pos: 0,
            hash: 0,
            bytes: &[],
        };
        let mut flat = vec![dummy; raw.len()];
        for entry in raw {
            let s = (entry.hash >> 56) as usize;
            let at = offsets[s];
            offsets[s] = at + 1;
            flat[at] = entry;
        }
        (counts, flat)
    });
    let mut chunk_starts: Vec<[usize; STRTAB_SHARDS]> = Vec::with_capacity(chunks);
    for (counts, _) in &chunk_data {
        let mut st = [0usize; STRTAB_SHARDS];
        let mut acc = 0usize;
        for s in 0..STRTAB_SHARDS {
            st[s] = acc;
            acc += counts[s] as usize;
        }
        chunk_starts.push(st);
    }
    let shard_weights: Vec<u64> = (0..STRTAB_SHARDS)
        .map(|s| chunk_data.iter().map(|(c, _)| c[s] as u64).sum())
        .collect();
    let sharded: Vec<ShardOut<'a>> = crate::par::map_work_steal_lpt(&shard_weights, |shard_idx| {
        let count: usize = chunk_data.iter().map(|(c, _)| c[shard_idx] as usize).sum();
        let mut index = StrtabIndex::with_capacity(count / 2);
        let mut hashes: Vec<u64> = Vec::with_capacity(count / 2);
        let mut uniques: Vec<&'a [u8]> = Vec::with_capacity(count / 2);
        let mut refs: Vec<(u32, u32)> = Vec::with_capacity(count);
        for (c_idx, (counts, flat)) in chunk_data.iter().enumerate() {
            let len = counts[shard_idx] as usize;
            if len == 0 {
                continue;
            }
            let st = chunk_starts[c_idx][shard_idx];
            for entry in &flat[st..st + len] {
                let uid = index.get_or_insert(entry.hash, entry.bytes, &mut hashes, &mut uniques);
                refs.push((entry.flat_pos, uid));
            }
        }
        ShardOut { uniques, refs }
    });
    drop(chunk_data);
    let mut shard_offsets: Vec<Vec<u32>> = sharded.iter().map(|s| vec![0u32; s.uniques.len()]).collect();
    let pool_bytes = if tail_compress {
        let shard_hist: Vec<[u32; STRTAB_TAIL_BUCKETS]> = crate::par::map_work_steal(STRTAB_SHARDS, |shard_idx| {
            let mut counts = [0u32; STRTAB_TAIL_BUCKETS];
            for &bytes in &sharded[shard_idx].uniques {
                counts[bytes[bytes.len() - 1] as usize] += 1;
            }
            counts
        });
        let mut bucket_starts = [0usize; STRTAB_TAIL_BUCKETS + 1];
        let mut shard_bucket_off: Vec<[usize; STRTAB_TAIL_BUCKETS]> = vec![[0usize; STRTAB_TAIL_BUCKETS]; STRTAB_SHARDS];
        let mut cursor = 0usize;
        for b in 0..STRTAB_TAIL_BUCKETS {
            bucket_starts[b] = cursor;
            for s in 0..STRTAB_SHARDS {
                shard_bucket_off[s][b] = cursor;
                cursor += shard_hist[s][b] as usize;
            }
        }
        bucket_starts[STRTAB_TAIL_BUCKETS] = cursor;
        let dummy = TailItem {
            tail_key: 0,
            shard: 0,
            local_id: 0,
            bytes: &[],
        };
        let mut flat_tails = vec![dummy; cursor];
        let flat_ptr = flat_tails.as_mut_ptr() as usize;
        crate::par::for_each_work_steal(STRTAB_SHARDS, |shard_idx| {
            let mut local_off = shard_bucket_off[shard_idx];
            let base_ptr = flat_ptr as *mut TailItem<'a>;
            for (local_id, &bytes) in sharded[shard_idx].uniques.iter().enumerate() {
                let b = bytes[bytes.len() - 1] as usize;
                let pos = local_off[b];
                local_off[b] = pos + 1;
                unsafe {
                    base_ptr.add(pos).write(TailItem {
                        tail_key: strtab_tail_key(bytes),
                        shard: shard_idx as u8,
                        local_id: local_id as u32,
                        bytes,
                    });
                }
            }
        });
        let non_empty: Vec<usize> = (0..STRTAB_TAIL_BUCKETS)
            .filter(|&b| bucket_starts[b] < bucket_starts[b + 1])
            .collect();
        let flat_ptr_mut = flat_tails.as_mut_ptr() as usize;
        let bucket_weights: Vec<u64> = non_empty
            .iter()
            .map(|&b| (bucket_starts[b + 1] - bucket_starts[b]) as u64)
            .collect();
        let built: Vec<TailBucket> = crate::par::map_work_steal_lpt(&bucket_weights, |idx| {
            let b = non_empty[idx];
            let s0 = bucket_starts[b];
            let s1 = bucket_starts[b + 1];
            let items = unsafe { std::slice::from_raw_parts_mut((flat_ptr_mut as *mut TailItem<'a>).add(s0), s1 - s0) };
            let mut raw_bytes = 0usize;
            for item in items.iter() {
                raw_bytes += item.bytes.len() + 1;
            }
            items.sort_unstable_by(|a, b| match a.tail_key.cmp(&b.tail_key) {
                std::cmp::Ordering::Equal => {
                    let an = a.bytes.len();
                    let bn = b.bytes.len();
                    if an <= 8 && bn <= 8 {
                        an.cmp(&bn)
                    } else {
                        a.bytes[..an.saturating_sub(8)]
                            .iter()
                            .rev()
                            .cmp(b.bytes[..bn.saturating_sub(8)].iter().rev())
                    }
                }
                other => other,
            });
            let mut bytes: Vec<u8> = Vec::with_capacity(raw_bytes);
            let mut placements: Vec<(u8, u32, u32)> = Vec::with_capacity(items.len());
            let mut prev_bytes: &[u8] = &[];
            let mut prev_end_no_nul: u32 = 0;
            for item in items.iter().rev() {
                let off = if !prev_bytes.is_empty() && prev_bytes.ends_with(item.bytes) {
                    prev_end_no_nul - item.bytes.len() as u32
                } else {
                    let at = bytes.len() as u32;
                    bytes.extend_from_slice(item.bytes);
                    prev_bytes = item.bytes;
                    prev_end_no_nul = bytes.len() as u32;
                    bytes.push(0);
                    at
                };
                placements.push((item.shard, item.local_id, off));
            }
            TailBucket { bytes, placements }
        });
        drop(flat_tails);
        let mut bucket_bases = Vec::with_capacity(built.len());
        let mut total = 1usize;
        for bucket in &built {
            bucket_bases.push(total as u32);
            total += bucket.bytes.len();
        }
        let mut pool = vec![0u8; total];
        {
            let mut rest = &mut pool[1..];
            let mut slabs: Vec<(usize, &mut [u8])> = Vec::with_capacity(built.len());
            for (idx, bucket) in built.iter().enumerate() {
                let (mine, tail) = std::mem::take(&mut rest).split_at_mut(bucket.bytes.len());
                rest = tail;
                if !mine.is_empty() {
                    slabs.push((idx, mine));
                }
            }
            let slab_weights: Vec<u64> = slabs.iter().map(|(_, dst)| dst.len() as u64).collect();
            crate::par::for_each_mut_work_steal_lpt(&mut slabs, &slab_weights, |_, (idx, dst)| {
                dst.copy_from_slice(&built[*idx].bytes);
            });
        }
        let offsets_ptr = shard_offsets.as_mut_ptr() as usize;
        let place_weights: Vec<u64> = built.iter().map(|bucket| bucket.placements.len() as u64).collect();
        crate::par::for_each_work_steal_lpt(&place_weights, |idx| {
            let base = bucket_bases[idx];
            let rows = offsets_ptr as *const Vec<u32>;
            for &(shard, local_id, off) in &built[idx].placements {
                unsafe {
                    let row = &*rows.add(shard as usize);
                    let ptr = row.as_ptr() as *const AtomicU32;
                    (*ptr.add(local_id as usize)).store(base + off, Ordering::Relaxed);
                }
            }
        });
        pool
    } else {
        let shard_sizes: Vec<usize> = crate::par::map_work_steal(STRTAB_SHARDS, |shard_idx| {
            sharded[shard_idx].uniques.iter().map(|b| b.len() + 1).sum()
        });
        let mut bases = [0u32; STRTAB_SHARDS];
        let mut total = 1usize;
        for shard_idx in 0..STRTAB_SHARDS {
            bases[shard_idx] = total as u32;
            total += shard_sizes[shard_idx];
        }
        let mut raw_pool: Vec<std::mem::MaybeUninit<u8>> = Vec::with_capacity(total);
        unsafe {
            raw_pool.set_len(total);
        }
        raw_pool[0].write(0);
        type StrtabSlab<'s> = (usize, &'s mut [std::mem::MaybeUninit<u8>], &'s mut [u32]);
        let mut slabs: Vec<StrtabSlab<'_>> = Vec::with_capacity(STRTAB_SHARDS);
        let mut rest = &mut raw_pool[1..];
        for (shard_idx, table) in shard_offsets.iter_mut().enumerate() {
            let (head, tail) = rest.split_at_mut(shard_sizes[shard_idx]);
            slabs.push((shard_idx, head, table.as_mut_slice()));
            rest = tail;
        }
        let slab_weights: Vec<u64> = slabs.iter().map(|(_, out, _)| out.len() as u64).collect();
        crate::par::for_each_mut_work_steal_lpt(&mut slabs, &slab_weights, |_, (shard_idx, out, table)| {
            let base = bases[*shard_idx];
            let mut at = 0usize;
            for (local_id, &bytes) in sharded[*shard_idx].uniques.iter().enumerate() {
                table[local_id] = base + at as u32;
                let end = at + bytes.len();
                unsafe {
                    std::ptr::copy_nonoverlapping(bytes.as_ptr(), out.as_mut_ptr().add(at) as *mut u8, bytes.len());
                }
                out[end].write(0);
                at = end + 1;
            }
        });
        let ptr = raw_pool.as_mut_ptr() as *mut u8;
        let cap = raw_pool.capacity();
        std::mem::forget(raw_pool);
        unsafe { Vec::from_raw_parts(ptr, total, cap) }
    };
    let name_offsets = if workers > 1 {
        let mut raw = vec![0u32; total_listed];
        let ptr = raw.as_mut_ptr() as *mut AtomicU32;
        let cap = raw.capacity();
        std::mem::forget(raw);
        let atomic_offsets: Vec<AtomicU32> = unsafe { Vec::from_raw_parts(ptr, total_listed, cap) };
        let ref_weights: Vec<u64> = sharded.iter().map(|shard| shard.refs.len() as u64).collect();
        crate::par::for_each_work_steal_lpt(&ref_weights, |shard_idx| {
            let table = &shard_offsets[shard_idx];
            for &(flat_pos, uid) in &sharded[shard_idx].refs {
                atomic_offsets[flat_pos as usize].store(table[uid as usize], Ordering::Relaxed);
            }
        });
        let out_ptr = atomic_offsets.as_ptr() as *mut u32;
        let out_cap = atomic_offsets.capacity();
        std::mem::forget(atomic_offsets);
        unsafe { Vec::from_raw_parts(out_ptr, total_listed, out_cap) }
    } else {
        let mut raw = vec![0u32; total_listed];
        for (shard_idx, shard) in sharded.iter().enumerate() {
            let table = &shard_offsets[shard_idx];
            for &(flat_pos, uid) in &shard.refs {
                raw[flat_pos as usize] = table[uid as usize];
            }
        }
        raw
    };
    (pool_bytes, name_offsets, unit_bases)
}

#[inline]
fn bytes_contains(hay: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || needle.len() > hay.len() {
        return false;
    }
    let first = needle[0];
    let last_start = hay.len() - needle.len();
    let mut i = 0usize;
    while i <= last_start {
        if hay[i] == first && &hay[i..i + needle.len()] == needle {
            return true;
        }
        i += 1;
    }
    false
}

#[inline]
fn is_cold_text_section(name: &[u8]) -> bool {
    if name.starts_with(b".text.unlikely") || name.starts_with(b".text.cold") {
        return true;
    }
    let Some(sym) = name.strip_prefix(b".text.") else {
        return false;
    };
    if bytes_contains(sym, b"panic")
        && (bytes_contains(sym, b"panicking")
            || bytes_contains(sym, b"panic_fmt")
            || bytes_contains(sym, b"panic_bounds")
            || bytes_contains(sym, b"panic_str")
            || bytes_contains(sym, b"panic_explicit")
            || bytes_contains(sym, b"panic_nounwind")
            || bytes_contains(sym, b"panic_cold")
            || bytes_contains(sym, b"panic_const")
            || bytes_contains(sym, b"panic_unwind")
            || bytes_contains(sym, b"panic_count")
            || bytes_contains(sym, b"panic_in_cleanup")
            || bytes_contains(sym, b"begin_panic")
            || bytes_contains(sym, b"rust_panic")
            || bytes_contains(sym, b"handle_rt_panic")
            || bytes_contains(sym, b"start_panic")
            || bytes_contains(sym, b"drop_panic"))
    {
        return true;
    }
    if bytes_contains(sym, b"unwind")
        || bytes_contains(sym, b"_Unwind_")
        || bytes_contains(sym, b"eh_personality")
        || bytes_contains(sym, b"backtrace")
        || bytes_contains(sym, b"Backtrace")
        || bytes_contains(sym, b"5gimli")
    {
        return true;
    }
    if bytes_contains(sym, b"fail")
        && (bytes_contains(sym, b"assert_failed")
            || bytes_contains(sym, b"assert_matches_failed")
            || bytes_contains(sym, b"slice_index_")
            || bytes_contains(sym, b"slice_start_index_")
            || bytes_contains(sym, b"slice_end_index_")
            || bytes_contains(sym, b"slice_error_fail")
            || bytes_contains(sym, b"unwrap_failed")
            || bytes_contains(sym, b"expect_failed"))
    {
        return true;
    }
    if bytes_contains(sym, b"capacity_overflow")
        || bytes_contains(sym, b"handle_alloc_error")
        || bytes_contains(sym, b"rust_oom")
        || bytes_contains(sym, b"alloc_error_hook")
        || bytes_contains(sym, b"expect_err")
        || bytes_contains(sym, b"unwrap_err")
    {
        return true;
    }
    if bytes_contains(sym, b"3fmt")
        && (bytes_contains(sym, b"3fmt5Debug")
            || bytes_contains(sym, b"3fmt7Display")
            || bytes_contains(sym, b"3fmt9Formatter")
            || bytes_contains(sym, b"3fmt5Write")
            || bytes_contains(sym, b"4core3fmt")
            || bytes_contains(sym, b"default_write_fmt")
            || bytes_contains(sym, b"FormatStringPayload"))
    {
        return true;
    }
    false
}

#[inline]
fn text_section_tier(is_cmdline: bool, name: &[u8]) -> u8 {
    if name.starts_with(b".text.hot") || name.starts_with(b".text.likely") {
        return 0;
    }
    if is_cold_text_section(name) {
        return 3;
    }
    if is_cmdline { 1 } else { 2 }
}

fn sort_fdes(fdes: &mut Vec<(u64, u64)>) {
    if fdes.len() < 16384 || crate::par::threads() <= 1 {
        fdes.sort_unstable();
        return;
    }
    let mut min_pc = u64::MAX;
    let mut max_pc = 0u64;
    for &(pc, _) in fdes.iter() {
        if pc < min_pc {
            min_pc = pc;
        }
        if pc > max_pc {
            max_pc = pc;
        }
    }
    let span = max_pc.saturating_sub(min_pc);
    if span == 0 {
        fdes.sort_unstable();
        return;
    }
    let shift = (64 - span.leading_zeros()).saturating_sub(8);
    let mut counts = [0usize; 256];
    for &(pc, _) in fdes.iter() {
        let b = (((pc - min_pc) >> shift) as usize).min(255);
        counts[b] += 1;
    }
    let mut buckets: Vec<Vec<(u64, u64)>> = counts.iter().map(|&c| Vec::with_capacity(c)).collect();
    for entry in fdes.drain(..) {
        let b = (((entry.0 - min_pc) >> shift) as usize).min(255);
        buckets[b].push(entry);
    }
    let fde_weights: Vec<u64> = buckets.iter().map(|bucket| bucket.len() as u64).collect();
    crate::par::for_each_mut_work_steal_lpt(&mut buckets, &fde_weights, |_, bucket| {
        bucket.sort_unstable();
    });
    for bucket in buckets {
        fdes.extend(bucket);
    }
}

fn write_spans_parallel(sink: &dyn crate::OutputSink, spans: &[MixedSpan]) -> Result<(), LinkError> {
    const SLICE_BYTES: usize = 512 * 1024;
    let mut slices: Vec<(u64, &[u8])> = Vec::new();
    for span in spans {
        if span.bytes.is_empty() {
            continue;
        }
        let mut off = 0usize;
        while off < span.bytes.len() {
            let end = (off + SLICE_BYTES).min(span.bytes.len());
            slices.push((span.start + off as u64, &span.bytes[off..end]));
            off = end;
        }
    }
    if slices.len() <= 1 || crate::par::threads() <= 1 {
        for &(start, bytes) in &slices {
            sink.write_at(start, bytes).map_err(LinkError::Output)?;
        }
        return Ok(());
    }
    let slice_weights: Vec<u64> = slices.iter().map(|(_, bytes)| bytes.len() as u64).collect();
    let results: Vec<Result<(), LinkError>> = crate::par::map_work_steal_lpt(&slice_weights, |idx| {
        let (start, bytes) = slices[idx];
        sink.write_at(start, bytes).map_err(LinkError::Output)
    });
    for res in results {
        res?;
    }
    Ok(())
}
