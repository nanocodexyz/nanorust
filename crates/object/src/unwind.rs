use crate::{
    Arch, Binding, Definition, Format, Object, ObjectError, RelocKind, Relocation, SectionId, SectionKind, Symbol, SymbolId, SymbolKind,
    Visibility,
};
use nanorust_index::{IndexSlice, IndexVec};
use std::cell::RefCell;

pub const X86_64_RSP: u16 = 7;
pub const X86_64_RBP: u16 = 6;
pub const X86_64_RIP: u16 = 16;
pub const AARCH64_FP: u16 = 29;
pub const AARCH64_LR: u16 = 30;
pub const AARCH64_SP: u16 = 31;
pub const AARCH64_V0: u16 = 64;
pub const CALL_SITE_COUNT_MAX: usize = 1 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Cfi {
    DefCfa { register: u16, offset: i64 },
    DefCfaOffset(i64),
    DefCfaRegister(u16),
    Offset { register: u16, cfa_offset: i64 },
    Restore(u16),
    RememberState,
    RestoreState,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    pub function: SymbolId,
    pub size_bytes: u64,
    pub cfi: Vec<(u32, Cfi)>,
    pub personality: Option<SymbolId>,
    pub lsda: Option<SymbolId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Action {
    Cleanup,
    CatchAll,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallSite {
    pub start: u32,
    pub length: u32,
    pub landing_pad: Option<u32>,
    pub action: Action,
}

#[inline]
fn uleb(out: &mut Vec<u8>, mut value: u64) {
    if value < 0x80 {
        out.push(value as u8);
        return;
    }
    let mut buf = [0u8; 10];
    let mut len = 0usize;
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        if value == 0 {
            buf[len] = byte;
            len += 1;
            out.extend_from_slice(&buf[..len]);
            return;
        }
        buf[len] = byte | 0x80;
        len += 1;
    }
}

#[inline]
fn sleb(out: &mut Vec<u8>, mut value: i64) {
    if (-64..64).contains(&value) {
        out.push((value as u8) & 0x7f);
        return;
    }
    let mut buf = [0u8; 10];
    let mut len = 0usize;
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        let done = (value == 0 && byte & 0x40 == 0) || (value == -1 && byte & 0x40 != 0);
        if done {
            buf[len] = byte;
            len += 1;
            out.extend_from_slice(&buf[..len]);
            return;
        }
        buf[len] = byte | 0x80;
        len += 1;
    }
}

#[inline]
fn uleb_len(value: u64) -> usize {
    if value < 0x80 {
        return 1;
    }
    let bits = (64 - value.leading_zeros()) as usize;
    bits.div_ceil(7)
}

thread_local! {
    static LSDA_SCRATCH: RefCell<Vec<[u64; 4]>> = const { RefCell::new(Vec::new()) };
}

pub fn lsda_into(call_sites: &[CallSite], out: &mut Vec<u8>) {
    assert!(call_sites.len() <= CALL_SITE_COUNT_MAX);
    LSDA_SCRATCH.with(|cell| {
        let mut merged = cell.borrow_mut();
        merged.clear();
        if merged.capacity() < call_sites.len() {
            merged.reserve(call_sites.len());
        }
        let mut catches = false;
        for site in call_sites {
            let lp = site.landing_pad.map_or(0, u64::from);
            let action = match (site.landing_pad, site.action) {
                (Some(_), Action::CatchAll) => {
                    catches = true;
                    1u64
                }
                _ => 0u64,
            };
            let start = u64::from(site.start);
            let end = start + u64::from(site.length);
            if let Some(prev) = merged.last_mut()
                && prev[2] == lp
                && prev[3] == action
                && start >= prev[0] + prev[1]
            {
                prev[1] = end - prev[0];
            } else {
                merged.push([start, end - start, lp, action]);
            }
        }
        let table_len: usize = merged
            .iter()
            .map(|fields| uleb_len(fields[0]) + uleb_len(fields[1]) + uleb_len(fields[2]) + uleb_len(fields[3]))
            .sum();
        let table_len_uleb = uleb_len(table_len as u64);
        if !catches {
            out.reserve(3 + table_len_uleb + table_len);
            out.extend_from_slice(&[0xff, 0xff, 0x01]);
            uleb(out, table_len as u64);
            for fields in merged.iter() {
                uleb(out, fields[0]);
                uleb(out, fields[1]);
                uleb(out, fields[2]);
                uleb(out, fields[3]);
            }
            return;
        }
        let actions: &[u8] = &[0x01, 0x00];
        let tail = 1 + table_len_uleb + table_len + actions.len();
        let mut base = tail + 4;
        loop {
            let header = 2 + uleb_len(base as u64);
            let padding = (4 - (header + tail) % 4) % 4;
            let next = tail + padding + 4;
            if next == base {
                out.reserve(header + next);
                out.extend_from_slice(&[0xff, 0x03]);
                uleb(out, base as u64);
                out.push(0x01);
                uleb(out, table_len as u64);
                for fields in merged.iter() {
                    uleb(out, fields[0]);
                    uleb(out, fields[1]);
                    uleb(out, fields[2]);
                    uleb(out, fields[3]);
                }
                out.extend_from_slice(actions);
                out.resize(out.len() + padding, 0);
                out.extend_from_slice(&[0, 0, 0, 0]);
                return;
            }
            base = next;
        }
    });
}

struct CieKey {
    personality: Option<SymbolId>,
    lsda: bool,
}

const X86_64_INITIAL_CFI: &[Cfi] = &[
    Cfi::DefCfa {
        register: X86_64_RSP,
        offset: 8,
    },
    Cfi::Offset {
        register: X86_64_RIP,
        cfa_offset: -8,
    },
];

const STANDARD_X86_FP_CFI: [(u32, Cfi); 3] = [
    (1, Cfi::DefCfaOffset(16)),
    (
        1,
        Cfi::Offset {
            register: X86_64_RBP,
            cfa_offset: -16,
        },
    ),
    (4, Cfi::DefCfaRegister(X86_64_RBP)),
];

const STANDARD_X86_FP_ENCODED: [u8; 8] = [0x41, 0x0e, 0x10, 0x86, 0x02, 0x43, 0x0d, 0x06];

const AARCH64_INITIAL_CFI: &[Cfi] = &[Cfi::DefCfa {
    register: AARCH64_SP,
    offset: 0,
}];

struct Conventions {
    data_align: i64,
    return_register: u16,
    initial: &'static [Cfi],
    pointer_bytes: u64,
    pointer_encoding: u8,
}

fn conventions_for(target: crate::Target) -> Conventions {
    match (target.arch(), target.format()) {
        (Arch::X86_64, _) => Conventions {
            data_align: -8,
            return_register: X86_64_RIP,
            initial: X86_64_INITIAL_CFI,
            pointer_bytes: 4,
            pointer_encoding: 0x1b,
        },
        (Arch::Aarch64, Format::Elf) => Conventions {
            data_align: -4,
            return_register: AARCH64_LR,
            initial: AARCH64_INITIAL_CFI,
            pointer_bytes: 4,
            pointer_encoding: 0x1b,
        },
        (Arch::Aarch64, Format::MachO) => Conventions {
            data_align: -8,
            return_register: AARCH64_LR,
            initial: AARCH64_INITIAL_CFI,
            pointer_bytes: 8,
            pointer_encoding: 0x10,
        },
    }
}

fn bad_frame_named(name: &str, what: &str) -> ObjectError {
    ObjectError::BadFrame {
        function: name.to_string(),
        what: what.to_string(),
    }
}

fn bad_frame_sink(sink: &UnwindSink<'_>, frame: &Frame, what: &str) -> ObjectError {
    bad_frame_named(&sink.symbol(frame.function).name, what)
}

fn factored(func_name: &str, offset: i64, data_align: i64) -> Result<i64, ObjectError> {
    if offset % data_align != 0 {
        return Err(bad_frame_named(
            func_name,
            &format!("offset {offset} is not a multiple of {}", -data_align),
        ));
    }
    Ok(offset / data_align)
}

fn encode_cfi(func_name: &str, cfi: Cfi, data_align: i64, out: &mut Vec<u8>) -> Result<(), ObjectError> {
    match cfi {
        Cfi::DefCfa { register, offset } => {
            if offset >= 0 {
                out.push(0x0c);
                uleb(out, u64::from(register));
                uleb(out, offset as u64);
            } else {
                out.push(0x12);
                uleb(out, u64::from(register));
                sleb(out, factored(func_name, offset, data_align)?);
            }
        }
        Cfi::DefCfaOffset(offset) => {
            if offset >= 0 {
                out.push(0x0e);
                uleb(out, offset as u64);
            } else {
                out.push(0x13);
                sleb(out, factored(func_name, offset, data_align)?);
            }
        }
        Cfi::DefCfaRegister(register) => {
            out.push(0x0d);
            uleb(out, u64::from(register));
        }
        Cfi::Offset { register, cfa_offset } => {
            let scaled = factored(func_name, cfa_offset, data_align)?;
            if scaled >= 0 && register < 64 {
                out.push(0x80 | register as u8);
                uleb(out, scaled as u64);
            } else if scaled >= 0 {
                out.push(0x05);
                uleb(out, u64::from(register));
                uleb(out, scaled as u64);
            } else {
                out.push(0x11);
                uleb(out, u64::from(register));
                sleb(out, scaled);
            }
        }
        Cfi::Restore(register) => {
            if register < 64 {
                out.push(0xc0 | register as u8);
            } else {
                out.push(0x06);
                uleb(out, u64::from(register));
            }
        }
        Cfi::RememberState => out.push(0x0a),
        Cfi::RestoreState => out.push(0x0b),
    }
    Ok(())
}

fn advance(delta: u32, out: &mut Vec<u8>) {
    if delta == 0 {
        return;
    }
    if delta < 64 {
        out.push(0x40 | delta as u8);
    } else if delta <= 0xff {
        out.push(0x02);
        out.push(delta as u8);
    } else if delta <= 0xffff {
        out.push(0x03);
        out.extend_from_slice(&(delta as u16).to_le_bytes());
    } else {
        out.push(0x04);
        out.extend_from_slice(&delta.to_le_bytes());
    }
}

fn finish_entry_at(bytes: &mut Vec<u8>, start: usize, align: usize) {
    let len = bytes.len() - start;
    let total = len.next_multiple_of(align);
    bytes.resize(start + total, 0);
    let length = (total - 4) as u32;
    bytes[start..start + 4].copy_from_slice(&length.to_le_bytes());
}

fn push_coalesced_cfi(ops: &mut Vec<(u32, Cfi)>, offset: u32, op: Cfi) {
    if let Some((last_off, last_op)) = ops.last_mut()
        && *last_off == offset
    {
        match (*last_op, op) {
            (Cfi::DefCfaOffset(_), Cfi::DefCfaOffset(new_off)) => {
                *last_op = Cfi::DefCfaOffset(new_off);
                return;
            }
            (Cfi::DefCfaRegister(_), Cfi::DefCfaRegister(new_reg)) => {
                *last_op = Cfi::DefCfaRegister(new_reg);
                return;
            }
            (Cfi::DefCfa { register, .. }, Cfi::DefCfaOffset(new_off)) => {
                *last_op = Cfi::DefCfa { register, offset: new_off };
                return;
            }
            (Cfi::DefCfa { offset: cfa_off, .. }, Cfi::DefCfaRegister(new_reg)) => {
                *last_op = Cfi::DefCfa {
                    register: new_reg,
                    offset: cfa_off,
                };
                return;
            }
            (Cfi::DefCfaOffset(_), Cfi::DefCfa { register, offset: new_off })
            | (Cfi::DefCfaRegister(_), Cfi::DefCfa { register, offset: new_off })
            | (Cfi::DefCfa { .. }, Cfi::DefCfa { register, offset: new_off }) => {
                *last_op = Cfi::DefCfa { register, offset: new_off };
                return;
            }
            _ => {}
        }
    }
    ops.push((offset, op));
}

pub const UNWIND_HAS_LSDA: u32 = 0x4000_0000;
pub const UNWIND_ARM64_MODE_MASK: u32 = 0x0f00_0000;
pub const UNWIND_ARM64_MODE_FRAMELESS: u32 = 0x0200_0000;
pub const UNWIND_ARM64_MODE_DWARF: u32 = 0x0300_0000;
pub const UNWIND_ARM64_MODE_FRAME: u32 = 0x0400_0000;
const EH_ALIAS_NAME: &str = ".L$eh";
const FDE_RESERVE_BYTES: usize = 32;
const COMPACT_FRAMELESS_STACK_MAX_BYTES: i64 = 4095 * 16;
const COMPACT_PAIRS: [(u16, u16, u32); 9] = [
    (19, 20, 0x1),
    (21, 22, 0x2),
    (23, 24, 0x4),
    (25, 26, 0x8),
    (27, 28, 0x10),
    (AARCH64_V0 + 8, AARCH64_V0 + 9, 0x100),
    (AARCH64_V0 + 10, AARCH64_V0 + 11, 0x200),
    (AARCH64_V0 + 12, AARCH64_V0 + 13, 0x400),
    (AARCH64_V0 + 14, AARCH64_V0 + 15, 0x800),
];

struct SavedRegs {
    entries: [(u16, i64); 24],
    len: usize,
    overflow: bool,
}

impl SavedRegs {
    fn new() -> Self {
        Self {
            entries: [(0, 0); 24],
            len: 0,
            overflow: false,
        }
    }

    fn insert(&mut self, reg: u16, off: i64) {
        for slot in &mut self.entries[..self.len] {
            if slot.0 == reg {
                slot.1 = off;
                return;
            }
        }
        if self.len < self.entries.len() {
            self.entries[self.len] = (reg, off);
            self.len += 1;
        } else {
            self.overflow = true;
        }
    }

    fn get(&self, reg: u16) -> Option<i64> {
        for &(r, off) in &self.entries[..self.len] {
            if r == reg {
                return Some(off);
            }
        }
        None
    }

    fn remove(&mut self, reg: u16) -> Option<i64> {
        for idx in 0..self.len {
            if self.entries[idx].0 == reg {
                let off = self.entries[idx].1;
                self.len -= 1;
                self.entries[idx] = self.entries[self.len];
                return Some(off);
            }
        }
        None
    }
}

fn pair_bits(saved: &SavedRegs, mut next: i64) -> Option<u32> {
    if saved.overflow {
        return None;
    }
    let mut bits = 0;
    let mut used = 0;
    for (first, second, bit) in COMPACT_PAIRS {
        match (saved.get(first), saved.get(second)) {
            (Some(a), Some(b)) if a == next && b == next - 8 => {
                bits |= bit;
                used += 2;
                next -= 16;
            }
            (None, None) => {}
            _ => return None,
        }
    }
    if used == saved.len { Some(bits) } else { None }
}

pub fn compact_encoding(frame: &Frame) -> u32 {
    let mut cfa_register = AARCH64_SP;
    let mut cfa_offset = 0i64;
    let mut saved = SavedRegs::new();
    for &(_, cfi) in &frame.cfi {
        let leaves_frame = (cfa_register == AARCH64_FP
            && matches!(cfi, Cfi::DefCfa { .. } | Cfi::DefCfaRegister(_) | Cfi::DefCfaOffset(_)))
            || (cfa_register == AARCH64_SP && matches!(cfi, Cfi::DefCfaOffset(offset) if offset < cfa_offset));
        if leaves_frame {
            break;
        }
        match cfi {
            Cfi::DefCfa { register, offset } => {
                cfa_register = register;
                cfa_offset = offset;
            }
            Cfi::DefCfaOffset(offset) => cfa_offset = offset,
            Cfi::DefCfaRegister(register) => cfa_register = register,
            Cfi::Offset { register, cfa_offset } => {
                saved.insert(register, cfa_offset);
            }
            Cfi::Restore(_) | Cfi::RememberState | Cfi::RestoreState => break,
        }
    }
    let encoding = if cfa_register == AARCH64_FP
        && cfa_offset == 16
        && saved.remove(AARCH64_FP) == Some(-16)
        && saved.remove(AARCH64_LR) == Some(-8)
    {
        pair_bits(&saved, -24).map_or(UNWIND_ARM64_MODE_DWARF, |bits| UNWIND_ARM64_MODE_FRAME | bits)
    } else {
        let frameless = cfa_register == AARCH64_SP
            && cfa_offset % 16 == 0
            && (0..=COMPACT_FRAMELESS_STACK_MAX_BYTES).contains(&cfa_offset)
            && saved.get(AARCH64_FP).is_none()
            && saved.get(AARCH64_LR).is_none();
        if frameless && let Some(bits) = pair_bits(&saved, -8) {
            UNWIND_ARM64_MODE_FRAMELESS | (((cfa_offset / 16) as u32) << 12) | bits
        } else {
            UNWIND_ARM64_MODE_DWARF
        }
    };
    if encoding != UNWIND_ARM64_MODE_DWARF
        && frame.lsda.is_some()
        && !nanorust_sim_core::armed(nanorust_sim_core::Canary::DarwinCompactLsdaBit)
    {
        encoding | UNWIND_HAS_LSDA
    } else {
        encoding
    }
}

pub(crate) struct UnwindOverlay {
    pub sections: Vec<crate::Section>,
    pub symbols: Vec<Symbol>,
    pub groups: Vec<crate::Group>,
    sec_pool: Vec<crate::Section>,
    sym_pool: Vec<Symbol>,
}

impl UnwindOverlay {
    pub(crate) const fn new() -> UnwindOverlay {
        UnwindOverlay {
            sections: Vec::new(),
            symbols: Vec::new(),
            groups: Vec::new(),
            sec_pool: Vec::new(),
            sym_pool: Vec::new(),
        }
    }

    pub(crate) fn clear(&mut self) {
        for mut sec in self.sections.drain(..) {
            if self.sec_pool.len() < 16 && sec.bytes.capacity() <= 512 * 1024 {
                sec.name.clear();
                sec.bytes.clear();
                sec.relocations.clear();
                sec.zero_fill_bytes = 0;
                sec.group = None;
                sec.retain = false;
                self.sec_pool.push(sec);
            }
        }
        for mut sym in self.symbols.drain(..) {
            if self.sym_pool.len() < 4096 && sym.name.capacity() <= 64 {
                sym.name.clear();
                self.sym_pool.push(sym);
            }
        }
        self.groups.clear();
    }
}

enum UnwindSink<'a> {
    InPlace(&'a mut Object),
    Overlay { base: &'a Object, extra: &'a mut UnwindOverlay },
}

impl<'a> UnwindSink<'a> {
    #[inline]
    fn target(&self) -> crate::Target {
        match self {
            UnwindSink::InPlace(object) => object.target,
            UnwindSink::Overlay { base, .. } => base.target,
        }
    }

    #[inline]
    fn section_len(&self) -> usize {
        match self {
            UnwindSink::InPlace(object) => object.sections.len(),
            UnwindSink::Overlay { base, extra } => base.sections.len() + extra.sections.len(),
        }
    }

    #[inline]
    fn symbol(&self, id: SymbolId) -> &Symbol {
        let idx = id.index();
        match self {
            UnwindSink::InPlace(object) => &object.symbols[idx],
            UnwindSink::Overlay { base, extra } => {
                if idx < base.symbols.len() {
                    &base.symbols[idx]
                } else {
                    &extra.symbols[idx - base.symbols.len()]
                }
            }
        }
    }

    #[inline]
    fn symbol_opt(&self, id: SymbolId) -> Option<&Symbol> {
        let idx = id.index();
        match self {
            UnwindSink::InPlace(object) => object.symbols.get(idx),
            UnwindSink::Overlay { base, extra } => {
                if idx < base.symbols.len() {
                    base.symbols.get(idx)
                } else {
                    extra.symbols.get(idx - base.symbols.len())
                }
            }
        }
    }

    #[inline]
    fn symbol_len(&self) -> usize {
        match self {
            UnwindSink::InPlace(object) => object.symbols.len(),
            UnwindSink::Overlay { base, extra } => base.symbols.len() + extra.symbols.len(),
        }
    }

    fn reserve_symbols(&mut self, additional: usize) {
        match self {
            UnwindSink::InPlace(object) => object.symbols.reserve(additional),
            UnwindSink::Overlay { extra, .. } => extra.symbols.reserve(additional),
        }
    }

    fn add_section(&mut self, name: &str, kind: SectionKind, align_bytes: u64) -> SectionId {
        match self {
            UnwindSink::InPlace(object) => object.add_section(name, kind, align_bytes),
            UnwindSink::Overlay { base, extra } => {
                let id = SectionId((base.sections.len() + extra.sections.len()) as u32);
                let sec = if let Some(mut recycled) = extra.sec_pool.pop() {
                    recycled.name.push_str(name);
                    recycled.kind = kind;
                    recycled.align_bytes = align_bytes;
                    recycled
                } else {
                    crate::Section {
                        name: name.to_string(),
                        kind,
                        align_bytes,
                        bytes: Vec::new(),
                        zero_fill_bytes: 0,
                        relocations: Vec::new(),
                        group: None,
                        retain: false,
                        rodata_pieces: Vec::new(),
                        rodata_pieces_valid: false,
                    }
                };
                extra.sections.push(sec);
                id
            }
        }
    }

    fn section_mut(&mut self, id: SectionId) -> &mut crate::Section {
        let idx = id.index();
        match self {
            UnwindSink::InPlace(object) => &mut object.sections[idx],
            UnwindSink::Overlay { base, extra } => &mut extra.sections[idx - base.sections.len()],
        }
    }

    fn append(&mut self, id: SectionId, data: &[u8], align_bytes: u64) -> u64 {
        let section = self.section_mut(id);
        let at = crate::align_up(section.bytes.len() as u64, align_bytes);
        section.bytes.resize(at as usize, 0);
        section.bytes.extend_from_slice(data);
        at
    }

    fn add_symbol(&mut self, symbol: Symbol) -> SymbolId {
        match self {
            UnwindSink::InPlace(object) => object.add_symbol(symbol),
            UnwindSink::Overlay { base, extra } => {
                let id = SymbolId((base.symbols.len() + extra.symbols.len()) as u32);
                extra.symbols.push(symbol);
                id
            }
        }
    }

    fn add_relocation(&mut self, id: SectionId, relocation: Relocation) {
        self.section_mut(id).relocations.push(relocation);
    }

    fn add_group(&mut self, signature: SymbolId) -> crate::GroupId {
        match self {
            UnwindSink::InPlace(object) => object.add_group(signature),
            UnwindSink::Overlay { base, extra } => {
                let id = crate::GroupId((base.groups.len() + extra.groups.len()) as u32);
                extra.groups.push(crate::Group { signature });
                id
            }
        }
    }

    fn set_group(&mut self, section: SectionId, group: crate::GroupId) {
        self.section_mut(section).group = Some(group);
    }
}

fn personality_pointer(sink: &mut UnwindSink<'_>, personality: SymbolId, refs: &mut Vec<(SymbolId, SymbolId)>) -> SymbolId {
    if sink.target().format() == Format::MachO {
        return personality;
    }
    for &(key, existing) in refs.iter() {
        if key == personality {
            return existing;
        }
    }
    let name = format!("DW.ref.{}", sink.symbol(personality).name);
    let section = sink.add_section(&format!(".data.rel.ro.{name}"), SectionKind::ReadOnlyRelocated, 8);
    let offset = sink.append(section, &[0; 8], 8);
    let symbol = sink.add_symbol(Symbol {
        name,
        binding: Binding::Weak,
        visibility: Visibility::Hidden,
        kind: SymbolKind::Data,
        definition: Definition::Defined {
            section,
            offset_bytes: offset,
            size_bytes: 8,
        },
    });
    sink.add_relocation(
        section,
        Relocation {
            offset_bytes: offset,
            symbol: personality,
            addend: 0,
            kind: RelocKind::Abs64,
        },
    );
    let group = sink.add_group(symbol);
    sink.set_group(section, group);
    refs.push((personality, symbol));
    symbol
}

fn local_alias(
    sink: &mut UnwindSink<'_>,
    symbol: SymbolId,
    section_aliases: &mut IndexSlice<SectionId, Option<SymbolId>>,
) -> (SymbolId, i64) {
    let original = sink.symbol(symbol);
    let Definition::Defined { section, offset_bytes, .. } = original.definition else {
        return (symbol, 0);
    };
    if sink.target().format() == Format::MachO || original.binding == Binding::Local {
        return (symbol, 0);
    }
    let addend = offset_bytes as i64;
    if let Some(alias) = section_aliases[section] {
        return (alias, addend);
    }
    let alias = match sink {
        UnwindSink::Overlay { base, extra } => {
            let id = SymbolId((base.symbols.len() + extra.symbols.len()) as u32);
            let sym = if let Some(mut recycled) = extra.sym_pool.pop() {
                recycled.name.push_str(EH_ALIAS_NAME);
                recycled.binding = Binding::Local;
                recycled.visibility = Visibility::Default;
                recycled.kind = SymbolKind::NoType;
                recycled.definition = Definition::Defined {
                    section,
                    offset_bytes: 0,
                    size_bytes: 0,
                };
                recycled
            } else {
                Symbol {
                    name: String::from(EH_ALIAS_NAME),
                    binding: Binding::Local,
                    visibility: Visibility::Default,
                    kind: SymbolKind::NoType,
                    definition: Definition::Defined {
                        section,
                        offset_bytes: 0,
                        size_bytes: 0,
                    },
                }
            };
            extra.symbols.push(sym);
            id
        }
        UnwindSink::InPlace(object) => object.define(EH_ALIAS_NAME, Binding::Local, SymbolKind::NoType, section, 0, 0),
    };
    section_aliases[section] = Some(alias);
    (alias, addend)
}

fn pointer_reloc(conventions: &Conventions) -> RelocKind {
    if conventions.pointer_bytes == 8 {
        RelocKind::Pc64
    } else {
        RelocKind::Pc32
    }
}

fn validate_frame(sink: &UnwindSink<'_>, frame: &Frame) -> Result<(), ObjectError> {
    match sink.symbol_opt(frame.function).map(|s| s.definition) {
        Some(Definition::Defined { .. }) => {}
        _ => {
            return Err(ObjectError::BadFrame {
                function: format!("symbol {}", frame.function.0),
                what: "function is not defined here".to_string(),
            });
        }
    }
    let mut last = 0u32;
    let mut depth = 0u32;
    for &(offset, cfi) in &frame.cfi {
        if offset < last || u64::from(offset) > frame.size_bytes {
            return Err(bad_frame_sink(
                sink,
                frame,
                &format!("cfi offset {offset} out of order or past the end"),
            ));
        }
        last = offset;
        match cfi {
            Cfi::RememberState => depth += 1,
            Cfi::RestoreState if depth == 0 => {
                return Err(bad_frame_sink(sink, frame, "restore_state without remember_state"));
            }
            Cfi::RestoreState => depth -= 1,
            _ => {}
        }
    }
    for id in [frame.personality, frame.lsda].into_iter().flatten() {
        if id.index() >= sink.symbol_len() {
            return Err(bad_frame_sink(sink, frame, "personality or lsda symbol out of range"));
        }
    }
    Ok(())
}

pub(crate) fn lower_frames(source: &Object) -> Result<Object, ObjectError> {
    let mut object = source.clone();
    lower_frames_in(&mut object)?;
    Ok(object)
}

pub(crate) fn lower_frames_in(object: &mut Object) -> Result<(), ObjectError> {
    let frames = std::mem::take(&mut object.frames);
    if frames.is_empty() {
        return Ok(());
    }
    let mut sink = UnwindSink::InPlace(object);
    lower_frames_sink(&mut sink, &frames)
}

pub(crate) fn lower_frames_overlay(source: &Object, overlay: &mut UnwindOverlay) -> Result<(), ObjectError> {
    overlay.clear();
    if source.frames.is_empty() {
        return Ok(());
    }
    let mut sink = UnwindSink::Overlay {
        base: source,
        extra: overlay,
    };
    lower_frames_sink(&mut sink, &source.frames)
}

fn lower_frames_sink(object: &mut UnwindSink<'_>, frames: &[Frame]) -> Result<(), ObjectError> {
    for frame in frames {
        validate_frame(object, frame)?;
    }
    let conventions = conventions_for(object.target());
    let darwin = object.target().format() == Format::MachO;
    const MAX_TRACKED_REGS: usize = 128;
    const REG_INITIAL: i64 = i64::MIN;
    const REG_UNKNOWN: i64 = i64::MAX;

    #[derive(Clone, Copy, PartialEq, Eq)]
    struct CfiState {
        cfa_reg: u16,
        cfa_off: i64,
        cfa_known: bool,
        regs: [i64; MAX_TRACKED_REGS],
    }

    struct UnwindScratch {
        dwarf_idx: Vec<usize>,
        refs: Vec<(SymbolId, SymbolId)>,
        aliases: IndexVec<SectionId, Option<SymbolId>>,
        cies: Vec<(CieKey, u64)>,
        ops: Vec<(u32, Cfi)>,
        saved_states: Vec<(CfiState, usize)>,
        entry: Vec<u8>,
    }
    std::thread_local! {
        static UNWIND_SCRATCH: RefCell<UnwindScratch> = const {
            RefCell::new(UnwindScratch {
                dwarf_idx: Vec::new(),
                refs: Vec::new(),
                aliases: IndexVec::new(),
                cies: Vec::new(),
                ops: Vec::new(),
                saved_states: Vec::new(),
                entry: Vec::new(),
            })
        };
    }
    UNWIND_SCRATCH.with(|cell| -> Result<(), ObjectError> {
        let mut s = cell.borrow_mut();
        s.dwarf_idx.clear();
        if darwin {
            let compact = object.add_section("__LD,__compact_unwind", SectionKind::Data, 8);
            for (idx, frame) in frames.iter().enumerate() {
                let encoding = compact_encoding(frame);
                let is_dwarf = encoding == UNWIND_ARM64_MODE_DWARF;
                if is_dwarf {
                    s.dwarf_idx.push(idx);
                }
                let size = u32::try_from(frame.size_bytes).map_err(|_| bad_frame_sink(object, frame, "function larger than 4 GiB"))?;
                let mut entry = [0u8; 32];
                entry[8..12].copy_from_slice(&size.to_le_bytes());
                entry[12..16].copy_from_slice(&encoding.to_le_bytes());
                let at = object.append(compact, &entry, 8);
                let pointers = if is_dwarf {
                    [(0, Some(frame.function)), (16, None), (24, None)]
                } else {
                    [(0, Some(frame.function)), (16, frame.personality), (24, frame.lsda)]
                };
                for (field, symbol) in pointers {
                    if let Some(symbol) = symbol {
                        object.add_relocation(
                            compact,
                            Relocation {
                                offset_bytes: at + field,
                                symbol,
                                addend: 0,
                                kind: RelocKind::Abs64,
                            },
                        );
                    }
                }
            }
        } else {
            s.dwarf_idx.extend(0..frames.len());
        }
        if s.dwarf_idx.is_empty() {
            return Ok(());
        }
        let dwarf_len = s.dwarf_idx.len();
        let mut eh_frame: Option<SectionId> = None;
        let mut init_regs = [REG_INITIAL; MAX_TRACKED_REGS];
        let mut init_cfa_reg = 0u16;
        let mut init_cfa_off = 0i64;
        let mut init_cfa_known = false;
        for &cfi in conventions.initial {
            match cfi {
                Cfi::DefCfa { register, offset } => {
                    init_cfa_reg = register;
                    init_cfa_off = offset;
                    init_cfa_known = true;
                }
                Cfi::Offset { register, cfa_offset } => {
                    let r = register as usize;
                    if r < MAX_TRACKED_REGS {
                        init_regs[r] = cfa_offset;
                    }
                }
                _ => {}
            }
        }
        let init_state = CfiState {
            cfa_reg: init_cfa_reg,
            cfa_off: init_cfa_off,
            cfa_known: init_cfa_known,
            regs: init_regs,
        };
        s.refs.clear();
        s.aliases.clear();
        s.aliases.resize(object.section_len(), None);
        s.cies.clear();
        let pointer_kind = pointer_reloc(&conventions);
        let UnwindScratch {
            dwarf_idx,
            refs,
            aliases,
            cies,
            ops,
            saved_states,
            entry,
        } = &mut *s;
        let mut state = init_state;
        let mut dirty_regs = [0u8; MAX_TRACKED_REGS];
        let x86_elf = !darwin && conventions.data_align == -8 && conventions.return_register == X86_64_RIP;
        for (pos, &frame_i) in dwarf_idx.iter().enumerate() {
            let frame = &frames[frame_i];
            let fast_std_fp = x86_elf && frame.cfi.as_slice() == STANDARD_X86_FP_CFI;
            if !fast_std_fp {
                ops.clear();
                saved_states.clear();
                state.cfa_reg = init_cfa_reg;
                state.cfa_off = init_cfa_off;
                state.cfa_known = init_cfa_known;
                let mut dirty_len = 0usize;
                let mut dirty_all = false;
                let func_name_len_check = object.symbol(frame.function).name.as_str();
                for &(offset, cfi) in &frame.cfi {
                    match cfi {
                        Cfi::DefCfa { register, offset: cfa } => {
                            if cfa < 0 {
                                let _ = factored(func_name_len_check, cfa, conventions.data_align)?;
                            }
                            if state.cfa_known && register == state.cfa_reg && cfa == state.cfa_off {
                                continue;
                            }
                            let op = if state.cfa_known && register == state.cfa_reg {
                                Cfi::DefCfaOffset(cfa)
                            } else if state.cfa_known && cfa == state.cfa_off {
                                Cfi::DefCfaRegister(register)
                            } else {
                                Cfi::DefCfa { register, offset: cfa }
                            };
                            state.cfa_reg = register;
                            state.cfa_off = cfa;
                            state.cfa_known = true;
                            push_coalesced_cfi(ops, offset, op);
                        }
                        Cfi::DefCfaOffset(cfa) => {
                            if cfa < 0 {
                                let _ = factored(func_name_len_check, cfa, conventions.data_align)?;
                            }
                            if state.cfa_known && cfa == state.cfa_off {
                                continue;
                            }
                            state.cfa_off = cfa;
                            push_coalesced_cfi(ops, offset, Cfi::DefCfaOffset(cfa));
                        }
                        Cfi::DefCfaRegister(register) => {
                            if state.cfa_known && register == state.cfa_reg {
                                continue;
                            }
                            state.cfa_reg = register;
                            push_coalesced_cfi(ops, offset, Cfi::DefCfaRegister(register));
                        }
                        Cfi::Offset { register, cfa_offset } => {
                            let _ = factored(func_name_len_check, cfa_offset, conventions.data_align)?;
                            let r = register as usize;
                            if r < MAX_TRACKED_REGS && state.regs[r] == cfa_offset {
                                continue;
                            }
                            if r < MAX_TRACKED_REGS && cfa_offset != REG_INITIAL && cfa_offset != REG_UNKNOWN {
                                if state.regs[r] == init_regs[r] && !dirty_all {
                                    if dirty_len < MAX_TRACKED_REGS {
                                        dirty_regs[dirty_len] = r as u8;
                                        dirty_len += 1;
                                    } else {
                                        dirty_all = true;
                                    }
                                }
                                state.regs[r] = cfa_offset;
                            }
                            ops.push((offset, cfi));
                        }
                        Cfi::Restore(register) => {
                            let r = register as usize;
                            if r < MAX_TRACKED_REGS && state.regs[r] == init_regs[r] {
                                continue;
                            }
                            if r < MAX_TRACKED_REGS {
                                state.regs[r] = init_regs[r];
                            }
                            ops.push((offset, cfi));
                        }
                        Cfi::RememberState => {
                            saved_states.push((state, ops.len()));
                            ops.push((offset, Cfi::RememberState));
                        }
                        Cfi::RestoreState => {
                            if let Some((prev_state, remember_idx)) = saved_states.pop() {
                                if ops.len() == remember_idx + 1 {
                                    ops.pop();
                                } else if prev_state == state {
                                    ops.remove(remember_idx);
                                } else {
                                    ops.push((offset, Cfi::RestoreState));
                                    state = prev_state;
                                    dirty_all = true;
                                }
                            } else {
                                ops.push((offset, Cfi::RestoreState));
                                state.cfa_known = false;
                                state.regs.fill(REG_UNKNOWN);
                                dirty_all = true;
                            }
                        }
                    }
                }
                if dirty_all {
                    state.regs = init_regs;
                } else {
                    for &r in &dirty_regs[..dirty_len] {
                        state.regs[r as usize] = init_regs[r as usize];
                    }
                }
                while let Some((_, remember_idx)) = saved_states.pop() {
                    ops.remove(remember_idx);
                }
            }
            let has_lsda = frame.lsda.is_some();
            if !fast_std_fp && !darwin && !has_lsda && ops.is_empty() {
                continue;
            }
            let eh_sec = match eh_frame {
                Some(sec) => sec,
                None => {
                    let sec: SectionId = object.add_section(".eh_frame", SectionKind::EhFrame, 8);
                    let rem = dwarf_len - pos;
                    {
                        let section = object.section_mut(sec);
                        section.bytes.reserve(rem * FDE_RESERVE_BYTES + 64);
                        section.relocations.reserve(rem * 2 + 4);
                    }
                    let section_count = object.section_len();
                    object.reserve_symbols(section_count.min(rem));
                    if aliases.len() < section_count {
                        aliases.resize(section_count, None);
                    }
                    eh_frame = Some(sec);
                    sec
                }
            };
            let effective_personality = if !darwin && !has_lsda { None } else { frame.personality };
            let found = cies
                .iter()
                .find(|(key, _)| key.personality == effective_personality && key.lsda == has_lsda)
                .map(|(_, at)| *at);
            let cie_at = match found {
                Some(at) => at,
                None => {
                    entry.clear();
                    let fname = object.symbol(frame.function).name.as_str();
                    for &cfi in conventions.initial {
                        encode_cfi(fname, cfi, conventions.data_align, entry)?;
                    }
                    let sec_bytes = &mut object.section_mut(eh_sec).bytes;
                    let at = crate::align_up(sec_bytes.len() as u64, conventions.pointer_bytes);
                    let start = at as usize;
                    sec_bytes.resize(start, 0);
                    sec_bytes.extend_from_slice(&[0u8; 8]);
                    sec_bytes.push(1);
                    sec_bytes.push(b'z');
                    if effective_personality.is_some() {
                        sec_bytes.push(b'P');
                    }
                    if has_lsda {
                        sec_bytes.push(b'L');
                    }
                    sec_bytes.push(b'R');
                    sec_bytes.push(0);
                    uleb(sec_bytes, 1);
                    sleb(sec_bytes, conventions.data_align);
                    uleb(sec_bytes, u64::from(conventions.return_register));
                    let mut data = [0u8; 16];
                    let mut data_len = 0usize;
                    let mut personality_field = None;
                    if effective_personality.is_some() {
                        data[data_len] = 0x9b;
                        data_len += 1;
                        personality_field = Some(data_len);
                        data_len += 4;
                    }
                    if has_lsda {
                        data[data_len] = conventions.pointer_encoding;
                        data_len += 1;
                    }
                    data[data_len] = conventions.pointer_encoding;
                    data_len += 1;
                    uleb(sec_bytes, data_len as u64);
                    let data_start = sec_bytes.len() - start;
                    sec_bytes.extend_from_slice(&data[..data_len]);
                    sec_bytes.extend_from_slice(entry);
                    finish_entry_at(sec_bytes, start, conventions.pointer_bytes as usize);
                    if let (Some(personality), Some(field)) = (effective_personality, personality_field) {
                        let target = personality_pointer(object, personality, refs);
                        let sec_len = object.section_len();
                        if aliases.len() < sec_len {
                            aliases.resize(sec_len, None);
                        }
                        let kind = if darwin { RelocKind::PointerToGotPc32 } else { RelocKind::Pc32 };
                        let offset_bytes = at + (data_start + field) as u64;
                        object.add_relocation(
                            eh_sec,
                            Relocation {
                                offset_bytes,
                                symbol: target,
                                addend: 0,
                                kind,
                            },
                        );
                    }
                    cies.push((
                        CieKey {
                            personality: effective_personality,
                            lsda: has_lsda,
                        },
                        at,
                    ));
                    at
                }
            };
            let fde_at = crate::align_up(object.section_mut(eh_sec).bytes.len() as u64, conventions.pointer_bytes);
            let cie_pointer = (fde_at + 4 - cie_at) as u32;
            let size_u32 = if conventions.pointer_bytes == 8 {
                0u32
            } else {
                u32::try_from(frame.size_bytes).map_err(|_| bad_frame_sink(object, frame, "function larger than 4 GiB"))?
            };
            entry.clear();
            if fast_std_fp {
                entry.extend_from_slice(&STANDARD_X86_FP_ENCODED);
            } else {
                let fname = object.symbol(frame.function).name.as_str();
                let mut location = 0u32;
                for &(offset, op) in ops.iter() {
                    advance(offset - location, entry);
                    location = offset;
                    encode_cfi(fname, op, conventions.data_align, entry)?;
                }
            }
            let sec_bytes = &mut object.section_mut(eh_sec).bytes;
            let start = fde_at as usize;
            sec_bytes.resize(start, 0);
            sec_bytes.extend_from_slice(&0u32.to_le_bytes());
            sec_bytes.extend_from_slice(&cie_pointer.to_le_bytes());
            let begin_field = sec_bytes.len() - start;
            sec_bytes.resize(sec_bytes.len() + conventions.pointer_bytes as usize, 0);
            if conventions.pointer_bytes == 8 {
                sec_bytes.extend_from_slice(&frame.size_bytes.to_le_bytes());
            } else {
                sec_bytes.extend_from_slice(&size_u32.to_le_bytes());
            }
            let mut lsda_field = None;
            if has_lsda {
                uleb(sec_bytes, conventions.pointer_bytes);
                lsda_field = Some(sec_bytes.len() - start);
                sec_bytes.resize(sec_bytes.len() + conventions.pointer_bytes as usize, 0);
            } else {
                sec_bytes.push(0);
            }
            sec_bytes.extend_from_slice(entry);
            finish_entry_at(sec_bytes, start, conventions.pointer_bytes as usize);
            let at = fde_at;
            let (begin, begin_addend) = local_alias(object, frame.function, aliases);
            object.add_relocation(
                eh_sec,
                Relocation {
                    offset_bytes: at + begin_field as u64,
                    symbol: begin,
                    addend: begin_addend,
                    kind: pointer_kind,
                },
            );
            if let (Some(lsda), Some(field)) = (frame.lsda, lsda_field) {
                let (lsda_sym, lsda_addend) = local_alias(object, lsda, aliases);
                object.add_relocation(
                    eh_sec,
                    Relocation {
                        offset_bytes: at + field as u64,
                        symbol: lsda_sym,
                        addend: lsda_addend,
                        kind: pointer_kind,
                    },
                );
            }
        }
        Ok(())
    })
}
