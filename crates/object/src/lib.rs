mod elf;
mod macho;
pub mod read;
pub mod sim;
pub mod strip;
pub mod unwind;

pub use strip::{StripOptions, strip_elf_object};

use nanorust_index::Idx;
use std::collections::HashMap;
use std::fmt;
use std::hash::{BuildHasherDefault, Hasher};

pub fn arm_macho_reject_fnid(armed: bool) {
    macho::arm_reject_fnid(armed);
}

pub fn arm_macho_fnid_name_mismatch(armed: bool) {
    macho::arm_fnid_name_mismatch(armed);
}

pub type ParallelRunner<'a> = &'a (dyn Fn(usize, &(dyn Fn(usize, usize) + Sync)) + Sync);

pub const SECTION_COUNT_MAX: usize = 1 << 24;
pub const SYMBOL_COUNT_MAX: usize = 1 << 28;
pub const SECTION_ALIGN_MAX_BYTES: u64 = 1 << 29;
pub const SECTION_SIZE_MAX_BYTES: u64 = 1 << 40;
const IMPORT_RESERVE_FRACTION: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Target {
    X86_64Linux,
    Aarch64Linux,
    Aarch64Darwin,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Format {
    Elf,
    MachO,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Arch {
    X86_64,
    Aarch64,
}

impl Target {
    pub const ALL: [Target; 3] = [Target::X86_64Linux, Target::Aarch64Linux, Target::Aarch64Darwin];

    pub fn format(self) -> Format {
        match self {
            Target::X86_64Linux | Target::Aarch64Linux => Format::Elf,
            Target::Aarch64Darwin => Format::MachO,
        }
    }

    pub fn arch(self) -> Arch {
        match self {
            Target::X86_64Linux => Arch::X86_64,
            Target::Aarch64Linux | Target::Aarch64Darwin => Arch::Aarch64,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Target::X86_64Linux => "x86_64-unknown-linux-gnu",
            Target::Aarch64Linux => "aarch64-unknown-linux-gnu",
            Target::Aarch64Darwin => "aarch64-apple-darwin",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SectionId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymbolId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GroupId(pub u32);

impl SectionId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

impl Idx for SectionId {
    #[inline]
    fn new(index: usize) -> SectionId {
        SectionId(index as u32)
    }

    #[inline]
    fn index(self) -> usize {
        self.0 as usize
    }
}

impl SymbolId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

impl GroupId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SectionKind {
    Text,
    Data,
    ReadOnly,
    ReadOnlyStrings,
    ReadOnlyRelocated,
    ZeroFill,
    TlsData,
    TlsZeroFill,
    InitArray,
    FiniArray,
    EhFrame,
    Note,
    Unallocated,
}

impl SectionKind {
    pub const ALL: [SectionKind; 13] = [
        SectionKind::Text,
        SectionKind::Data,
        SectionKind::ReadOnly,
        SectionKind::ReadOnlyStrings,
        SectionKind::ReadOnlyRelocated,
        SectionKind::ZeroFill,
        SectionKind::TlsData,
        SectionKind::TlsZeroFill,
        SectionKind::InitArray,
        SectionKind::FiniArray,
        SectionKind::EhFrame,
        SectionKind::Note,
        SectionKind::Unallocated,
    ];

    pub fn is_zero_fill(self) -> bool {
        matches!(self, SectionKind::ZeroFill | SectionKind::TlsZeroFill)
    }

    pub fn is_tls(self) -> bool {
        matches!(self, SectionKind::TlsData | SectionKind::TlsZeroFill)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Section {
    pub name: String,
    pub kind: SectionKind,
    pub align_bytes: u64,
    pub bytes: Vec<u8>,
    pub zero_fill_bytes: u64,
    pub relocations: Vec<Relocation>,
    pub group: Option<GroupId>,
    pub retain: bool,
    pub(crate) rodata_pieces: Vec<(u32, u32, u16)>,
    pub(crate) rodata_pieces_valid: bool,
}

impl Section {
    pub fn size_bytes(&self) -> u64 {
        if self.kind.is_zero_fill() {
            self.zero_fill_bytes
        } else {
            self.bytes.len() as u64
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Binding {
    Local,
    Global,
    Weak,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Visibility {
    Default,
    Hidden,
    Protected,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SymbolKind {
    NoType,
    Func,
    Data,
    Tls,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Definition {
    Undefined,
    Defined {
        section: SectionId,
        offset_bytes: u64,
        size_bytes: u64,
    },
    Absolute {
        value: u64,
    },
    Common {
        size_bytes: u64,
        align_bytes: u64,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbol {
    pub name: String,
    pub binding: Binding,
    pub visibility: Visibility,
    pub kind: SymbolKind,
    pub definition: Definition,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RelocKind {
    Abs64,
    Abs32,
    Abs32Signed,
    Pc32,
    Pc64,
    X86Plt32,
    X86GotPcRel,
    X86GotPcRelX,
    X86RexGotPcRelX,
    X86TlsGd,
    X86TlsLd,
    X86DtpOff32,
    X86GotTpOff,
    X86TpOff32,
    DtpOff64,
    A64Call26,
    A64Jump26,
    A64CondBr19,
    A64TestBr14,
    A64AdrPrelLo21,
    A64AdrPage21,
    A64AddLo12,
    A64Ldst8Lo12,
    A64Ldst16Lo12,
    A64Ldst32Lo12,
    A64Ldst64Lo12,
    A64Ldst128Lo12,
    A64MovwUabsG0Nc,
    A64MovwUabsG1Nc,
    A64MovwUabsG2Nc,
    A64MovwUabsG3,
    A64GotPage21,
    A64GotLo12,
    A64TlsLeHi12,
    A64TlsLeLo12Nc,
    A64TlsIePage21,
    A64TlsIeLo12,
    A64TlsDescPage21,
    A64TlsDescLo12,
    A64TlsDescAddLo12,
    A64TlsDescCall,
    A64TlvPage21,
    A64TlvLo12,
    PointerToGotPc32,
}

impl RelocKind {
    pub const ALL: [RelocKind; 44] = [
        RelocKind::Abs64,
        RelocKind::Abs32,
        RelocKind::Abs32Signed,
        RelocKind::Pc32,
        RelocKind::Pc64,
        RelocKind::X86Plt32,
        RelocKind::X86GotPcRel,
        RelocKind::X86GotPcRelX,
        RelocKind::X86RexGotPcRelX,
        RelocKind::X86TlsGd,
        RelocKind::X86TlsLd,
        RelocKind::X86DtpOff32,
        RelocKind::X86GotTpOff,
        RelocKind::X86TpOff32,
        RelocKind::DtpOff64,
        RelocKind::A64Call26,
        RelocKind::A64Jump26,
        RelocKind::A64CondBr19,
        RelocKind::A64TestBr14,
        RelocKind::A64AdrPrelLo21,
        RelocKind::A64AdrPage21,
        RelocKind::A64AddLo12,
        RelocKind::A64Ldst8Lo12,
        RelocKind::A64Ldst16Lo12,
        RelocKind::A64Ldst32Lo12,
        RelocKind::A64Ldst64Lo12,
        RelocKind::A64Ldst128Lo12,
        RelocKind::A64MovwUabsG0Nc,
        RelocKind::A64MovwUabsG1Nc,
        RelocKind::A64MovwUabsG2Nc,
        RelocKind::A64MovwUabsG3,
        RelocKind::A64GotPage21,
        RelocKind::A64GotLo12,
        RelocKind::A64TlsLeHi12,
        RelocKind::A64TlsLeLo12Nc,
        RelocKind::A64TlsIePage21,
        RelocKind::A64TlsIeLo12,
        RelocKind::A64TlsDescPage21,
        RelocKind::A64TlsDescLo12,
        RelocKind::A64TlsDescAddLo12,
        RelocKind::A64TlsDescCall,
        RelocKind::A64TlvPage21,
        RelocKind::A64TlvLo12,
        RelocKind::PointerToGotPc32,
    ];

    pub fn width_bytes(self) -> u64 {
        match self {
            RelocKind::Abs64 | RelocKind::Pc64 | RelocKind::DtpOff64 => 8,
            _ => 4,
        }
    }

    pub fn supported(self, target: Target) -> bool {
        match target {
            Target::X86_64Linux => elf::x86_64_type(self).is_some(),
            Target::Aarch64Linux => elf::aarch64_type(self).is_some(),
            Target::Aarch64Darwin => macho::arm64_type(self).is_some(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Relocation {
    pub offset_bytes: u64,
    pub symbol: SymbolId,
    pub addend: i64,
    pub kind: RelocKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    pub signature: SymbolId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DarwinVersion {
    pub major: u16,
    pub minor: u8,
    pub patch: u8,
}

impl DarwinVersion {
    pub fn encode(self) -> u32 {
        (u32::from(self.major) << 16) | (u32::from(self.minor) << 8) | u32::from(self.patch)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ObjectError {
    Unsupported {
        target: Target,
        what: String,
    },
    DuplicateSymbol {
        name: String,
    },
    EmptySymbolName,
    SymbolOutsideSection {
        name: String,
        offset_bytes: u64,
        size_bytes: u64,
    },
    RelocationOutsideSection {
        section: String,
        offset_bytes: u64,
        width_bytes: u64,
    },
    RelocationAddendOutOfRange {
        section: String,
        offset_bytes: u64,
        addend: i64,
    },
    BadAlignment {
        what: String,
        align_bytes: u64,
    },
    TooLarge {
        what: String,
        count: u64,
        max: u64,
    },
    UnterminatedStrings {
        section: String,
    },
    BadFrame {
        function: String,
        what: String,
    },
}

impl fmt::Display for ObjectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ObjectError::Unsupported { target, what } => write!(f, "object: {} unsupported for {}", what, target.name()),
            ObjectError::DuplicateSymbol { name } => write!(f, "object: symbol {name} defined twice"),
            ObjectError::EmptySymbolName => write!(f, "object: symbol with an empty name"),
            ObjectError::SymbolOutsideSection {
                name,
                offset_bytes,
                size_bytes,
            } => {
                write!(
                    f,
                    "object: symbol {name} at {offset_bytes:#x} size {size_bytes} lies outside its section"
                )
            }
            ObjectError::RelocationOutsideSection {
                section,
                offset_bytes,
                width_bytes,
            } => {
                write!(
                    f,
                    "object: relocation of {width_bytes} bytes at {offset_bytes:#x} lies outside section {section}"
                )
            }
            ObjectError::RelocationAddendOutOfRange {
                section,
                offset_bytes,
                addend,
            } => {
                write!(
                    f,
                    "object: relocation at {offset_bytes:#x} in {section} has addend {addend} out of range"
                )
            }
            ObjectError::BadAlignment { what, align_bytes } => write!(f, "object: {what} has alignment {align_bytes}, not a power of two"),
            ObjectError::TooLarge { what, count, max } => write!(f, "object: {count} {what} exceeds the limit {max}"),
            ObjectError::UnterminatedStrings { section } => write!(f, "object: string section {section} does not end in a NUL byte"),
            ObjectError::BadFrame { function, what } => write!(f, "object: unwind frame of {function}: {what}"),
        }
    }
}

impl std::error::Error for ObjectError {}

#[derive(Clone, Debug)]
pub struct Object {
    pub target: Target,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
    pub groups: Vec<Group>,
    pub frames: Vec<unwind::Frame>,
    pub darwin_min_version: DarwinVersion,
    pub darwin_sdk_version: DarwinVersion,
    imports: HashMap<u64, SymbolId, BuildHasherDefault<FastHasher>>,
    collided_imports: HashMap<String, SymbolId, BuildHasherDefault<FastHasher>>,
    section_pool: Vec<Section>,
    symbol_pool: Vec<Symbol>,
    frame_pool: Vec<unwind::Frame>,
}

impl PartialEq for Object {
    fn eq(&self, other: &Self) -> bool {
        self.target == other.target
            && self.sections == other.sections
            && self.symbols == other.symbols
            && self.groups == other.groups
            && self.frames == other.frames
            && self.darwin_min_version == other.darwin_min_version
            && self.darwin_sdk_version == other.darwin_sdk_version
            && self.imports == other.imports
            && self.collided_imports == other.collided_imports
    }
}

impl Eq for Object {}

impl Object {
    pub fn new(target: Target) -> Object {
        Object {
            target,
            sections: Vec::new(),
            symbols: Vec::new(),
            groups: Vec::new(),
            frames: Vec::new(),
            darwin_min_version: DarwinVersion {
                major: 11,
                minor: 0,
                patch: 0,
            },
            darwin_sdk_version: DarwinVersion {
                major: 11,
                minor: 0,
                patch: 0,
            },
            imports: HashMap::default(),
            collided_imports: HashMap::default(),
            section_pool: Vec::new(),
            symbol_pool: Vec::new(),
            frame_pool: Vec::new(),
        }
    }

    pub fn clear_for_target(&mut self, target: Target) {
        self.target = target;
        const POOL_MAX: usize = 16384;
        const BUF_MAX: usize = 64 * 1024;
        for mut sec in self.sections.drain(..) {
            if self.section_pool.len() < POOL_MAX && sec.bytes.capacity() <= BUF_MAX && sec.relocations.capacity() <= 256 {
                sec.name.clear();
                sec.bytes.clear();
                sec.relocations.clear();
                sec.zero_fill_bytes = 0;
                sec.group = None;
                sec.retain = false;
                sec.rodata_pieces.clear();
                sec.rodata_pieces_valid = true;
                self.section_pool.push(sec);
            }
        }
        for mut sym in self.symbols.drain(..) {
            if self.symbol_pool.len() < POOL_MAX && sym.name.capacity() <= 4096 {
                sym.name.clear();
                self.symbol_pool.push(sym);
            }
        }
        self.groups.clear();
        for mut frame in self.frames.drain(..) {
            if self.frame_pool.len() < POOL_MAX && frame.cfi.capacity() <= 4096 {
                frame.cfi.clear();
                frame.personality = None;
                frame.lsda = None;
                self.frame_pool.push(frame);
            }
        }
        self.darwin_min_version = DarwinVersion {
            major: 11,
            minor: 0,
            patch: 0,
        };
        self.darwin_sdk_version = DarwinVersion {
            major: 11,
            minor: 0,
            patch: 0,
        };
        self.imports.clear();
        self.collided_imports.clear();
    }

    pub fn reserve(&mut self, sections: usize, symbols: usize) {
        self.sections.reserve(sections);
        self.symbols.reserve(symbols);
        self.imports.reserve(symbols / IMPORT_RESERVE_FRACTION);
    }

    pub fn reserve_frames(&mut self, frames: usize) {
        self.frames.reserve(frames);
    }

    pub fn add_section(&mut self, name: &str, kind: SectionKind, align_bytes: u64) -> SectionId {
        assert!(self.sections.len() < SECTION_COUNT_MAX);
        assert!(align_bytes.is_power_of_two() && align_bytes <= SECTION_ALIGN_MAX_BYTES);
        let id = SectionId(self.sections.len() as u32);
        let sec = if let Some(mut recycled) = self.section_pool.pop() {
            recycled.name.clear();
            recycled.name.push_str(name);
            recycled.kind = kind;
            recycled.align_bytes = align_bytes;
            recycled
        } else {
            Section {
                name: name.to_string(),
                kind,
                align_bytes,
                bytes: Vec::new(),
                zero_fill_bytes: 0,
                relocations: Vec::new(),
                group: None,
                retain: false,
                rodata_pieces: Vec::new(),
                rodata_pieces_valid: true,
            }
        };
        self.sections.push(sec);
        id
    }

    pub fn add_section_prefixed(&mut self, prefix: &str, suffix: &str, kind: SectionKind, align_bytes: u64) -> SectionId {
        assert!(self.sections.len() < SECTION_COUNT_MAX);
        assert!(align_bytes.is_power_of_two() && align_bytes <= SECTION_ALIGN_MAX_BYTES);
        let id = SectionId(self.sections.len() as u32);
        let sec = if let Some(mut recycled) = self.section_pool.pop() {
            recycled.name.clear();
            recycled.name.reserve(prefix.len() + 1 + suffix.len());
            recycled.name.push_str(prefix);
            recycled.name.push('.');
            recycled.name.push_str(suffix);
            recycled.kind = kind;
            recycled.align_bytes = align_bytes;
            recycled
        } else {
            let mut name = String::with_capacity(prefix.len() + 1 + suffix.len());
            name.push_str(prefix);
            name.push('.');
            name.push_str(suffix);
            Section {
                name,
                kind,
                align_bytes,
                bytes: Vec::new(),
                zero_fill_bytes: 0,
                relocations: Vec::new(),
                group: None,
                retain: false,
                rodata_pieces: Vec::new(),
                rodata_pieces_valid: true,
            }
        };
        self.sections.push(sec);
        id
    }

    pub fn add_section_owned(&mut self, name: String, kind: SectionKind, align_bytes: u64) -> SectionId {
        assert!(self.sections.len() < SECTION_COUNT_MAX);
        assert!(align_bytes.is_power_of_two() && align_bytes <= SECTION_ALIGN_MAX_BYTES);
        let id = SectionId(self.sections.len() as u32);
        let sec = if let Some(mut recycled) = self.section_pool.pop() {
            recycled.name = name;
            recycled.kind = kind;
            recycled.align_bytes = align_bytes;
            recycled
        } else {
            Section {
                name,
                kind,
                align_bytes,
                bytes: Vec::new(),
                zero_fill_bytes: 0,
                relocations: Vec::new(),
                group: None,
                retain: false,
                rodata_pieces: Vec::new(),
                rodata_pieces_valid: true,
            }
        };
        self.sections.push(sec);
        id
    }

    pub fn section(&self, id: SectionId) -> &Section {
        &self.sections[id.index()]
    }

    pub fn section_mut(&mut self, id: SectionId) -> &mut Section {
        &mut self.sections[id.index()]
    }

    pub fn symbol(&self, id: SymbolId) -> &Symbol {
        &self.symbols[id.index()]
    }

    pub fn symbol_mut(&mut self, id: SymbolId) -> &mut Symbol {
        &mut self.symbols[id.index()]
    }

    pub fn append(&mut self, id: SectionId, bytes: &[u8], align_bytes: u64) -> u64 {
        assert!(align_bytes.is_power_of_two() && align_bytes <= SECTION_ALIGN_MAX_BYTES);
        let fill = if self.target.arch() == Arch::X86_64 { 0xcc } else { 0 };
        let section = &mut self.sections[id.index()];
        assert!(!section.kind.is_zero_fill());
        if section.align_bytes < align_bytes {
            section.align_bytes = align_bytes;
        }
        let fill = if section.kind == SectionKind::Text { fill } else { 0 };
        let start = align_up(section.bytes.len() as u64, align_bytes);
        section.bytes.resize(start as usize, fill);
        section.bytes.extend_from_slice(bytes);
        if section.rodata_pieces_valid && section.kind == SectionKind::ReadOnly && section.name == ".rodata" && !bytes.is_empty() {
            if let (Ok(off), Ok(len), Ok(al)) = (u32::try_from(start), u32::try_from(bytes.len()), u16::try_from(align_bytes)) {
                section.rodata_pieces.push((off, len, al));
            } else {
                section.rodata_pieces_valid = false;
            }
        }
        start
    }

    pub fn append_zeros(&mut self, id: SectionId, size_bytes: u64, align_bytes: u64) -> u64 {
        let start = self.append(id, &[], align_bytes);
        let section = &mut self.sections[id.index()];
        section.bytes.resize((start + size_bytes) as usize, 0);
        if section.rodata_pieces_valid && section.kind == SectionKind::ReadOnly && section.name == ".rodata" && size_bytes > 0 {
            if let (Ok(off), Ok(len), Ok(al)) = (u32::try_from(start), u32::try_from(size_bytes), u16::try_from(align_bytes)) {
                section.rodata_pieces.push((off, len, al));
            } else {
                section.rodata_pieces_valid = false;
            }
        }
        start
    }

    pub fn reserve_zero_fill(&mut self, id: SectionId, size_bytes: u64, align_bytes: u64) -> u64 {
        assert!(align_bytes.is_power_of_two() && align_bytes <= SECTION_ALIGN_MAX_BYTES);
        let section = &mut self.sections[id.index()];
        assert!(section.kind.is_zero_fill());
        if section.align_bytes < align_bytes {
            section.align_bytes = align_bytes;
        }
        let start = align_up(section.zero_fill_bytes, align_bytes);
        section.zero_fill_bytes = start + size_bytes;
        start
    }

    pub fn add_symbol(&mut self, symbol: Symbol) -> SymbolId {
        assert!(self.symbols.len() < SYMBOL_COUNT_MAX);
        if let Definition::Defined { section, .. } = symbol.definition {
            assert!(section.index() < self.sections.len());
        }
        let id = SymbolId(self.symbols.len() as u32);
        if symbol.definition == Definition::Undefined {
            let hash = name_hash(b"", symbol.name.as_bytes());
            match self.imports.entry(hash) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(id);
                }
                std::collections::hash_map::Entry::Occupied(slot) => {
                    let existing = *slot.get();
                    if self.symbols[existing.index()].name != symbol.name {
                        self.collided_imports.entry(symbol.name.clone()).or_insert(id);
                    }
                }
            }
        }
        self.symbols.push(symbol);
        id
    }

    fn find_import(&self, name: &str) -> Option<SymbolId> {
        let &id = self.imports.get(&name_hash(b"", name.as_bytes()))?;
        if self.symbols[id.index()].name == name {
            return Some(id);
        }
        self.collided_imports.get(name).copied()
    }

    fn take_symbol(&mut self, name: &str, binding: Binding, kind: SymbolKind, definition: Definition) -> Symbol {
        if let Some(mut sym) = self.symbol_pool.pop() {
            sym.name.clear();
            sym.name.push_str(name);
            sym.binding = binding;
            sym.visibility = Visibility::Default;
            sym.kind = kind;
            sym.definition = definition;
            sym
        } else {
            Symbol {
                name: name.to_string(),
                binding,
                visibility: Visibility::Default,
                kind,
                definition,
            }
        }
    }

    pub fn import(&mut self, name: &str, kind: SymbolKind) -> SymbolId {
        if let Some(id) = self.find_import(name) {
            return id;
        }
        let sym = self.take_symbol(name, Binding::Global, kind, Definition::Undefined);
        self.add_symbol(sym)
    }

    pub fn define(
        &mut self,
        name: &str,
        binding: Binding,
        kind: SymbolKind,
        section: SectionId,
        offset_bytes: u64,
        size_bytes: u64,
    ) -> SymbolId {
        let sym = self.take_symbol(
            name,
            binding,
            kind,
            Definition::Defined {
                section,
                offset_bytes,
                size_bytes,
            },
        );
        self.add_symbol(sym)
    }

    pub fn define_owned(
        &mut self,
        name: String,
        binding: Binding,
        kind: SymbolKind,
        section: SectionId,
        offset_bytes: u64,
        size_bytes: u64,
    ) -> SymbolId {
        self.add_symbol(Symbol {
            name,
            binding,
            visibility: Visibility::Default,
            kind,
            definition: Definition::Defined {
                section,
                offset_bytes,
                size_bytes,
            },
        })
    }

    pub fn add_relocation(&mut self, id: SectionId, relocation: Relocation) {
        assert!(relocation.symbol.index() < self.symbols.len());
        let section = &mut self.sections[id.index()];
        assert!(!section.kind.is_zero_fill());
        section.relocations.push(relocation);
    }

    pub fn add_group(&mut self, signature: SymbolId) -> GroupId {
        assert!(signature.index() < self.symbols.len());
        let id = GroupId(self.groups.len() as u32);
        self.groups.push(Group { signature });
        id
    }

    pub fn set_group(&mut self, section: SectionId, group: GroupId) {
        assert!(group.index() < self.groups.len());
        self.sections[section.index()].group = Some(group);
    }

    pub fn add_frame(&mut self, frame: unwind::Frame) {
        assert!(frame.function.index() < self.symbols.len());
        self.frames.push(frame);
    }

    pub fn add_frame_slice(
        &mut self,
        function: SymbolId,
        size_bytes: u64,
        cfi: &[(u32, unwind::Cfi)],
        personality: Option<SymbolId>,
        lsda: Option<SymbolId>,
    ) {
        assert!(function.index() < self.symbols.len());
        let frame = if let Some(mut recycled) = self.frame_pool.pop() {
            recycled.function = function;
            recycled.size_bytes = size_bytes;
            recycled.cfi.clear();
            recycled.cfi.extend_from_slice(cfi);
            recycled.personality = personality;
            recycled.lsda = lsda;
            recycled
        } else {
            unwind::Frame {
                function,
                size_bytes,
                cfi: cfi.to_vec(),
                personality,
                lsda,
            }
        };
        self.frames.push(frame);
    }

    pub fn validate(&self) -> Result<(), ObjectError> {
        self.validate_with_overlay_borrowed(&[], &[], &[])
    }

    fn validate_with_overlay_borrowed(
        &self,
        extra_sections: &[Section],
        extra_symbols: &[Symbol],
        borrowed: &[Option<&[u8]>],
    ) -> Result<(), ObjectError> {
        struct ValidateTable {
            buckets: Vec<(u32, u32)>,
            stamp: u32,
        }
        std::thread_local! {
            static VALIDATE_TABLE: std::cell::RefCell<ValidateTable> = const {
                std::cell::RefCell::new(ValidateTable {
                    buckets: Vec::new(),
                    stamp: 0,
                })
            };
        }
        let base_secs = self.sections.len();
        let base_syms = self.symbols.len();
        let sym_at = |idx: usize| -> &Symbol {
            if idx < base_syms {
                &self.symbols[idx]
            } else {
                &extra_symbols[idx - base_syms]
            }
        };
        let sec_at = |idx: usize| -> &Section {
            if idx < base_secs {
                &self.sections[idx]
            } else {
                &extra_sections[idx - base_secs]
            }
        };
        let sec_bytes = |idx: usize| -> &[u8] {
            if idx < borrowed.len()
                && let Some(slice) = borrowed[idx]
            {
                return slice;
            }
            sec_at(idx).bytes.as_slice()
        };
        let sec_size = |idx: usize| -> u64 {
            let sec = sec_at(idx);
            if sec.kind.is_zero_fill() {
                sec.zero_fill_bytes
            } else {
                sec_bytes(idx).len() as u64
            }
        };
        let total_syms = base_syms + extra_symbols.len();
        let mut defined_count = 0usize;
        for index in 0..total_syms {
            let symbol = sym_at(index);
            if symbol.binding != Binding::Local && symbol.definition != Definition::Undefined {
                defined_count += 1;
            }
        }
        VALIDATE_TABLE.with(|cell| -> Result<(), ObjectError> {
            let mut table = cell.borrow_mut();
            let table_len = if defined_count == 0 {
                0
            } else {
                (defined_count.saturating_mul(2)).next_power_of_two().max(16)
            };
            if table.buckets.len() < table_len {
                table.buckets.resize(table_len, (0, 0));
            }
            table.stamp = table.stamp.wrapping_add(1);
            if table.stamp == 0 {
                table.stamp = 1;
                table.buckets.fill((0, 0));
            }
            let stamp = table.stamp;
            let mask = table.buckets.len().saturating_sub(1);
            for index in 0..total_syms {
                let symbol = sym_at(index);
                if symbol.name.is_empty() || symbol.name == "\u{1}" {
                    return Err(ObjectError::EmptySymbolName);
                }
                match symbol.definition {
                    Definition::Defined {
                        section,
                        offset_bytes,
                        size_bytes,
                    } => {
                        let limit = sec_size(section.index());
                        if offset_bytes.checked_add(size_bytes).is_none_or(|end| end > limit) {
                            return Err(ObjectError::SymbolOutsideSection {
                                name: symbol.name.clone(),
                                offset_bytes,
                                size_bytes,
                            });
                        }
                    }
                    Definition::Common { align_bytes, .. } => {
                        if !align_bytes.is_power_of_two() {
                            return Err(ObjectError::BadAlignment {
                                what: symbol.name.clone(),
                                align_bytes,
                            });
                        }
                    }
                    Definition::Undefined | Definition::Absolute { .. } => {}
                }
                if symbol.binding != Binding::Local && symbol.definition != Definition::Undefined {
                    let mut slot = (name_hash(b"", symbol.name.as_bytes()) as usize) & mask;
                    loop {
                        let (entry_stamp, existing) = table.buckets[slot];
                        if entry_stamp != stamp {
                            table.buckets[slot] = (stamp, index as u32);
                            break;
                        }
                        if sym_at(existing as usize).name == symbol.name {
                            return Err(ObjectError::DuplicateSymbol { name: symbol.name.clone() });
                        }
                        slot = (slot + 1) & mask;
                    }
                }
            }
            Ok(())
        })?;
        let total_secs = base_secs + extra_sections.len();
        for idx in 0..total_secs {
            let section = sec_at(idx);
            let sbytes = sec_bytes(idx);
            let ssize = sec_size(idx);
            if ssize > SECTION_SIZE_MAX_BYTES {
                return Err(ObjectError::TooLarge {
                    what: format!("bytes in {}", section.name),
                    count: ssize,
                    max: SECTION_SIZE_MAX_BYTES,
                });
            }
            if section.kind == SectionKind::ReadOnlyStrings && sbytes.last().is_some_and(|&b| b != 0) {
                return Err(ObjectError::UnterminatedStrings {
                    section: section.name.clone(),
                });
            }
            let sbytes_len = sbytes.len() as u64;
            for relocation in &section.relocations {
                let width_bytes = relocation.kind.width_bytes();
                if relocation.offset_bytes.checked_add(width_bytes).is_none_or(|end| end > sbytes_len) {
                    return Err(ObjectError::RelocationOutsideSection {
                        section: section.name.clone(),
                        offset_bytes: relocation.offset_bytes,
                        width_bytes,
                    });
                }
                if !relocation.kind.supported(self.target) {
                    return Err(ObjectError::Unsupported {
                        target: self.target,
                        what: format!("relocation {:?}", relocation.kind),
                    });
                }
            }
        }
        Ok(())
    }

    pub fn lowered(&self) -> Result<Object, ObjectError> {
        let lowered = unwind::lower_frames(self)?;
        lowered.validate()?;
        Ok(lowered)
    }

    pub fn into_bytes(mut self) -> Result<Vec<u8>, ObjectError> {
        if !self.frames.is_empty() {
            unwind::lower_frames_in(&mut self)?;
        }
        self.validate()?;
        match self.target.format() {
            Format::Elf => elf::write(&self),
            Format::MachO => macho::write(&self),
        }
    }

    pub fn write(&self) -> Result<Vec<u8>, ObjectError> {
        if self.frames.is_empty() {
            self.validate()?;
            return match self.target.format() {
                Format::Elf => elf::write(self),
                Format::MachO => macho::write(self),
            };
        }
        match self.target.format() {
            Format::Elf => {
                std::thread_local! {
                    static UNWIND_OVERLAY: std::cell::RefCell<unwind::UnwindOverlay> =
                        const { std::cell::RefCell::new(unwind::UnwindOverlay::new()) };
                }
                UNWIND_OVERLAY.with(|cell| {
                    let mut overlay = cell.borrow_mut();
                    unwind::lower_frames_overlay(self, &mut overlay)?;
                    self.validate_with_overlay_borrowed(&overlay.sections, &overlay.symbols, &[])?;
                    elf::write_with_overlay(self, &overlay.sections, &overlay.symbols, &overlay.groups)
                })
            }
            Format::MachO => {
                let lowered = self.lowered()?;
                macho::write(&lowered)
            }
        }
    }

    pub fn write_elf_borrowed_parallel(
        &self,
        borrowed: &[Option<&[u8]>],
        threads: usize,
        run_parallel: Option<ParallelRunner<'_>>,
    ) -> Result<Vec<u8>, ObjectError> {
        self.write_elf_borrowed_parallel_mode(borrowed, threads, run_parallel, true)
    }

    pub fn write_elf_borrowed_parallel_unchecked(
        &self,
        borrowed: &[Option<&[u8]>],
        threads: usize,
        run_parallel: Option<ParallelRunner<'_>>,
    ) -> Result<Vec<u8>, ObjectError> {
        self.write_elf_borrowed_parallel_mode(borrowed, threads, run_parallel, false)
    }

    fn write_elf_borrowed_parallel_mode(
        &self,
        borrowed: &[Option<&[u8]>],
        threads: usize,
        run_parallel: Option<ParallelRunner<'_>>,
        validate: bool,
    ) -> Result<Vec<u8>, ObjectError> {
        assert_eq!(self.target.format(), Format::Elf);
        if self.frames.is_empty() {
            if validate {
                self.validate_with_overlay_borrowed(&[], &[], borrowed)?;
            }
            return elf::write_with_overlay_borrowed(self, &[], &[], &[], borrowed, threads, run_parallel);
        }
        std::thread_local! {
            static UNWIND_OVERLAY: std::cell::RefCell<unwind::UnwindOverlay> =
                const { std::cell::RefCell::new(unwind::UnwindOverlay::new()) };
        }
        UNWIND_OVERLAY.with(|cell| {
            let mut overlay = cell.borrow_mut();
            let res = (|| {
                unwind::lower_frames_overlay(self, &mut overlay)?;
                if validate {
                    self.validate_with_overlay_borrowed(&overlay.sections, &overlay.symbols, borrowed)?;
                }
                elf::write_with_overlay_borrowed(
                    self,
                    &overlay.sections,
                    &overlay.symbols,
                    &overlay.groups,
                    borrowed,
                    threads,
                    run_parallel,
                )
            })();
            overlay.clear();
            if overlay.sections.capacity() > 64 {
                *overlay = unwind::UnwindOverlay::new();
            }
            res
        })
    }
}

pub fn align_up(value: u64, align: u64) -> u64 {
    assert!(align.is_power_of_two());
    (value + align - 1) & !(align - 1)
}

pub(crate) struct Out {
    pub bytes: Vec<u8>,
}

impl Out {
    pub fn len(&self) -> u64 {
        self.bytes.len() as u64
    }

    pub fn u8(&mut self, value: u8) {
        self.bytes.push(value);
    }

    pub fn u16(&mut self, value: u16) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    pub fn u32(&mut self, value: u32) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    pub fn u64(&mut self, value: u64) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    pub fn name16(&mut self, name: &str) {
        let mut field = [0u8; 16];
        let bytes = name.as_bytes();
        assert!(bytes.len() <= 16);
        field[..bytes.len()].copy_from_slice(bytes);
        self.bytes.extend_from_slice(&field);
    }
}

#[derive(Clone, Copy)]
struct StrBucket {
    stamp: u32,
    hash: u32,
    offset: u32,
    len: u32,
}

const EMPTY_STR_BUCKET: StrBucket = StrBucket {
    stamp: 0,
    hash: 0,
    offset: 0,
    len: 0,
};

pub(crate) struct StringTable {
    pub bytes: Vec<u8>,
    buckets: Vec<StrBucket>,
    used: usize,
    stamp: u32,
}

#[derive(Default)]
pub struct FastHasher(u64);

impl Hasher for FastHasher {
    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, tail) = bytes.as_chunks::<8>();
        for chunk in chunks {
            let word = u64::from_le_bytes(*chunk);
            self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        if !tail.is_empty() {
            let mut word = [0u8; 8];
            word[..tail.len()].copy_from_slice(tail);
            self.0 = (self.0.rotate_left(5) ^ u64::from_le_bytes(word)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }
}

#[inline]
fn name_hash(prefix: &[u8], name: &[u8]) -> u64 {
    let mut hasher = FastHasher::default();
    if !prefix.is_empty() {
        hasher.write(prefix);
    }
    hasher.write(name);
    hasher.finish()
}

#[inline]
fn str_hash32(prefix: &[u8], name: &[u8]) -> u32 {
    let h = name_hash(prefix, name);
    (h ^ (h >> 32)) as u32
}

impl StringTable {
    pub fn new() -> StringTable {
        StringTable {
            bytes: vec![0],
            buckets: Vec::new(),
            used: 0,
            stamp: 1,
        }
    }

    pub fn with_capacity(reserve_bytes: usize, reserve_entries: usize) -> StringTable {
        let mut table = StringTable::new();
        table.reset(reserve_bytes, reserve_entries);
        table
    }

    pub fn reset(&mut self, reserve_bytes: usize, reserve_entries: usize) {
        self.bytes.clear();
        if self.bytes.capacity() < reserve_bytes {
            self.bytes.reserve(reserve_bytes);
        }
        self.bytes.push(0);
        self.used = 0;
        let needed_buckets = if reserve_entries == 0 {
            0
        } else {
            reserve_entries.saturating_mul(2).next_power_of_two().max(64)
        };
        if self.buckets.len() < needed_buckets {
            self.buckets.resize(needed_buckets, EMPTY_STR_BUCKET);
        }
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.stamp = 1;
            self.buckets.fill(EMPTY_STR_BUCKET);
        }
    }

    fn grow_buckets(&mut self) {
        let next_cap = if self.buckets.is_empty() { 64 } else { self.buckets.len() * 2 };
        let mut next = vec![EMPTY_STR_BUCKET; next_cap];
        let mask = next_cap - 1;
        let stamp = self.stamp;
        for &bucket in &self.buckets {
            if bucket.stamp != stamp {
                continue;
            }
            let mut slot = (bucket.hash as usize) & mask;
            while next[slot].stamp == stamp {
                slot = (slot + 1) & mask;
            }
            next[slot] = bucket;
        }
        self.buckets = next;
    }

    fn insert_alias(&mut self, name: &[u8], offset: u32) {
        if name.is_empty() {
            return;
        }
        let hash = str_hash32(b"", name);
        let length = name.len();
        if self.used * 2 >= self.buckets.len() {
            self.grow_buckets();
        }
        let mask = self.buckets.len() - 1;
        let stamp = self.stamp;
        let mut slot = (hash as usize) & mask;
        loop {
            let bucket = self.buckets[slot];
            if bucket.stamp != stamp {
                self.buckets[slot] = StrBucket {
                    stamp,
                    hash,
                    offset,
                    len: length as u32,
                };
                self.used += 1;
                return;
            }
            if bucket.hash == hash && bucket.len as usize == length {
                let at = bucket.offset as usize;
                if &self.bytes[at..at + length] == name {
                    return;
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    pub fn add(&mut self, name: &[u8]) -> u32 {
        self.add_prefixed(b"", name)
    }

    pub fn add_prefixed(&mut self, prefix: &[u8], name: &[u8]) -> u32 {
        if prefix.is_empty() && name.is_empty() {
            return 0;
        }
        let hash = str_hash32(prefix, name);
        let length = prefix.len() + name.len();
        let stamp = self.stamp;
        let mut found_slot: Option<usize> = None;
        if !self.buckets.is_empty() {
            let mask = self.buckets.len() - 1;
            let mut slot = (hash as usize) & mask;
            loop {
                let bucket = self.buckets[slot];
                if bucket.stamp != stamp {
                    found_slot = Some(slot);
                    break;
                }
                if bucket.hash == hash && bucket.len as usize == length {
                    let at = bucket.offset as usize;
                    let stored = &self.bytes[at..at + length];
                    if stored[..prefix.len()] == *prefix && stored[prefix.len()..] == *name {
                        return bucket.offset;
                    }
                }
                slot = (slot + 1) & mask;
            }
        }
        let slot = if self.used * 2 >= self.buckets.len() {
            self.grow_buckets();
            let mask = self.buckets.len() - 1;
            let mut s = (hash as usize) & mask;
            while self.buckets[s].stamp == stamp {
                s = (s + 1) & mask;
            }
            s
        } else {
            found_slot.expect("empty slot")
        };
        let offset = self.bytes.len() as u32;
        self.bytes.extend_from_slice(prefix);
        self.bytes.extend_from_slice(name);
        self.bytes.push(0);
        self.buckets[slot] = StrBucket {
            stamp,
            hash,
            offset,
            len: length as u32,
        };
        self.used += 1;
        offset
    }

    pub fn add_prefixed_with_suffix(&mut self, prefix: &[u8], name: &[u8]) -> u32 {
        if prefix.is_empty() {
            return self.add(name);
        }
        let prev_len = self.bytes.len();
        let offset = self.add_prefixed(prefix, name);
        if self.bytes.len() != prev_len {
            self.insert_alias(name, offset + prefix.len() as u32);
        }
        offset
    }

    #[inline(always)]
    pub fn append_raw_prefixed(&mut self, prefix: &[u8], name: &[u8]) -> u32 {
        let offset = self.bytes.len() as u32;
        self.bytes.extend_from_slice(prefix);
        self.bytes.extend_from_slice(name);
        self.bytes.push(0);
        offset
    }
}
