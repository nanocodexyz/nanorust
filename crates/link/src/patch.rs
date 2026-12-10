use crate::args::Options;
use crate::ehframe::{EhFrame, NONE as EH_NONE};
use crate::elf::{self, Sym, align_up, put_u32, put_u64};
use crate::image::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_DTPOFF32, R_X86_64_DTPOFF64, R_X86_64_GLOB_DAT, R_X86_64_GOTOFF64, R_X86_64_GOTPC32,
    R_X86_64_GOTPC64, R_X86_64_GOTPCREL, R_X86_64_GOTPCRELX, R_X86_64_GOTTPOFF, R_X86_64_NONE, R_X86_64_PC32, R_X86_64_PC64,
    R_X86_64_PLT32, R_X86_64_RELATIVE, R_X86_64_REX_GOTPCRELX, R_X86_64_TLSGD, R_X86_64_TLSLD, R_X86_64_TPOFF32, Relaxation, TlsGdRelax,
    TlsIeRelax, TlsLdRelax, is_tls_get_addr_symbol, relax, relax_tls_gd, relax_tls_ie, relax_tls_ld, relaxation, relocation_bytes,
    tls_gd_relaxation, tls_ie_relaxation, tls_ld_relaxation,
};
use crate::input::Object;
use crate::resolve::Linker;
use crate::state::{self, Header, InputRecord, State, SymbolRecord};
use crate::{FastMap, Files, Outcome, OutputFile};
use nanorust_index::DenseBitSet;

const GOT_ENTRY_BYTES: u64 = 8;
const PLT_STUB_BYTES: u64 = 16;
const NOTE_DESC_OFFSET: usize = 16;
const R_X86_64_DTPMOD64: u32 = 16;
const R_X86_64_TPOFF64: u32 = 18;
const BUILD_ID_BYTES: usize = 20;
const EH_HDR_HEADER_BYTES: u64 = 12;
const EH_HDR_ENTRY_BYTES: u64 = 8;
const EH_HDR_COUNT_OFFSET: usize = 8;
const STALE_SCAN_ENTRIES: usize = 1 << 14;
const TRAMPOLINE_BYTES: u64 = 5;
const SCRATCH_BYTES: u64 = 8;
const PATCH_SHARE_MAX_DIVISOR: u64 = 4;
const PATCH_ALWAYS_BYTES: u64 = 32 << 20;
const OPCODE_JUMP: u8 = 0xe9;
const UNPLACED: u64 = u64::MAX;

#[derive(Clone, Copy)]
enum Resolved {
    Address(u64),
    Absolute(u64),
    Shared { plt: u64, dynsym: u32 },
    Zero,
}

type Target = (Resolved, Option<SymbolRecord>);
type Dynamics = (Vec<(u64, u64, i64)>, Vec<(u64, u64, i64)>);
type InputChanges = (Vec<(state::Identity, u64)>, Vec<(usize, u32)>, u64);

fn split_version(name: &[u8]) -> (&[u8], &[u8]) {
    match name.iter().position(|&byte| byte == b'@') {
        Some(at) => {
            let version = &name[at + 1..];
            (&name[..at], version.strip_prefix(b"@").unwrap_or(version))
        }
        None => (name, b""),
    }
}

fn fits_i32(value: i64) -> bool {
    value >= i32::MIN as i64 && value <= i32::MAX as i64
}

fn write_i32(bytes: &mut [u8], at: usize, value: i64) -> Option<()> {
    if !fits_i32(value) {
        return None;
    }
    put_u32(bytes, at, value as i32 as u32);
    Some(())
}

struct Site<'b> {
    bytes: &'b mut [u8],
    at: usize,
    place: u64,
    writable: bool,
}

impl Patcher<'_, '_> {
    fn apply(&self, kind: u32, addend: i64, site: Site, target: Target, plan: &mut Dynamics) -> Option<()> {
        let (resolved, record) = target;
        let Site {
            bytes,
            at,
            place,
            writable,
        } = site;
        let s = match resolved {
            Resolved::Address(value) | Resolved::Absolute(value) => value,
            Resolved::Shared { plt, .. } => plt,
            Resolved::Zero => 0,
        } as i64;
        let a = addend;
        let p = place as i64;
        let shared = matches!(resolved, Resolved::Shared { .. });
        match kind {
            R_X86_64_NONE => Some(()),
            R_X86_64_64 => match resolved {
                Resolved::Address(_) => {
                    if !writable {
                        return None;
                    }
                    plan.0.push((place, R_X86_64_RELATIVE as u64, s.wrapping_add(a)));
                    put_u64(bytes, at, s.wrapping_add(a) as u64);
                    Some(())
                }
                Resolved::Shared { dynsym, .. } => {
                    if !writable || dynsym == state::NONE {
                        return None;
                    }
                    plan.1.push((place, ((dynsym as u64) << 32) | R_X86_64_64 as u64, a));
                    put_u64(bytes, at, 0);
                    Some(())
                }
                _ => {
                    put_u64(bytes, at, s.wrapping_add(a) as u64);
                    Some(())
                }
            },
            R_X86_64_PC32 | R_X86_64_PLT32 => {
                let target = if shared && s == 0 {
                    let Resolved::Shared { dynsym, .. } = resolved else {
                        return None;
                    };
                    if dynsym == state::NONE {
                        return None;
                    }
                    self.plt_or_new(record?, dynsym)? as i64
                } else {
                    s
                };
                write_i32(bytes, at, target.wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                let local = matches!(resolved, Resolved::Address(_));
                match relaxation(kind, bytes, at as u64, local) {
                    Relaxation::None => {
                        let got = match record {
                            Some(rec) => self.got_or_new(rec, resolved)?,
                            None => match resolved {
                                Resolved::Address(addr) => self.got_for_address(addr)?,
                                Resolved::Absolute(val) => self.got_for_const(1, val, Resolved::Absolute(val))?,
                                Resolved::Zero => self.got_for_const(2, 0, Resolved::Zero)?,
                                Resolved::Shared { .. } => return None,
                            },
                        };
                        write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))
                    }
                    relaxed => relax(relaxed, bytes, at, s.wrapping_add(a).wrapping_sub(p)).ok(),
                }
            }
            R_X86_64_32 | R_X86_64_32S => {
                if !matches!(resolved, Resolved::Absolute(_) | Resolved::Zero) {
                    return None;
                }
                let value = s.wrapping_add(a);
                if kind == R_X86_64_32 {
                    put_u32(bytes, at, u32::try_from(value).ok()?);
                    Some(())
                } else {
                    write_i32(bytes, at, value)
                }
            }
            R_X86_64_PC64 if !shared => {
                put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(p) as u64);
                Some(())
            }
            R_X86_64_TLSGD => {
                let got = match record.and_then(|r| self.got(r.tls_gd)) {
                    Some(slot) => slot,
                    None => match record {
                        Some(rec) => self.tls_got_or_new((rec.hash, rec.check), resolved, true)?,
                        None => match resolved {
                            Resolved::Address(addr) => self.tls_got_or_new((0, addr), resolved, true)?,
                            _ => return None,
                        },
                    },
                };
                write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_TLSLD => {
                let got = match self.got(self.header.tls_ld) {
                    Some(slot) => slot,
                    None => self.tls_ld_or_new()?,
                };
                write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_GOTTPOFF => {
                let got = match record.and_then(|r| self.got(r.tp_off)) {
                    Some(slot) => slot,
                    None => match record {
                        Some(rec) => self.tls_got_or_new((rec.hash, rec.check), resolved, false)?,
                        None => match resolved {
                            Resolved::Address(addr) => self.tls_got_or_new((0, addr), resolved, false)?,
                            _ => return None,
                        },
                    },
                };
                write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_DTPOFF32 => {
                let base = if !self.header.is_shared() && self.header.tls_ld == state::NONE {
                    self.header.tp_base as i64
                } else {
                    self.header.tls_start as i64
                };
                write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(base))
            }
            R_X86_64_DTPOFF64 => {
                let base = if !self.header.is_shared() && self.header.tls_ld == state::NONE {
                    self.header.tp_base as i64
                } else {
                    self.header.tls_start as i64
                };
                put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(base) as u64);
                Some(())
            }
            R_X86_64_TPOFF32 if !shared && !self.header.is_shared() => {
                write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(self.header.tp_base as i64))
            }
            R_X86_64_GOTOFF64 => {
                put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(self.header.got_start as i64) as u64);
                Some(())
            }
            R_X86_64_GOTPC32 => write_i32(bytes, at, (self.header.got_start as i64).wrapping_add(a).wrapping_sub(p)),
            R_X86_64_GOTPC64 => {
                put_u64(bytes, at, (self.header.got_start as i64).wrapping_add(a).wrapping_sub(p) as u64);
                Some(())
            }
            _ => None,
        }
    }
}

struct Patcher<'s, 'a> {
    state: &'s State<'a>,
    header: Header,
    got_used: std::cell::Cell<u32>,
    assigned: std::cell::RefCell<FastMap<(u64, u64), u32>>,
    new_slots: std::cell::RefCell<Vec<(u32, Resolved, u64)>>,
    tls_assigned: std::cell::RefCell<FastMap<(u64, u64, bool), u32>>,
    new_tls_slots: std::cell::RefCell<Vec<(u32, Resolved, bool)>>,
    tls_ld_slot: std::cell::Cell<u32>,
    new_tls_ld: std::cell::Cell<Option<u32>>,
    text_used: std::cell::Cell<u64>,
    plt_assigned: std::cell::RefCell<FastMap<u32, u64>>,
    new_plts: std::cell::RefCell<Vec<(u64, u64)>>,
}

struct Changed<'a> {
    object: Object<'a>,
    record: state::ObjectRecord,
    path: String,
    live: DenseBitSet<usize>,
    addresses: Vec<u64>,
    kept: DenseBitSet<usize>,
    old_functions: Vec<(u32, u64, u32)>,
    reused: Vec<(u64, u64)>,
}

#[derive(Default)]
struct Patch {
    data: Vec<u8>,
    writes: Vec<(u64, usize, usize)>,
    dynamics: Dynamics,
    fdes: Vec<(u64, u64)>,
    trampolines: Vec<u64>,
    symtab_updates: Vec<(u32, u64, u64)>,
    reused: Vec<(u64, u64)>,
    scratch: u64,
    state_edits: Vec<(u64, Vec<u8>)>,
}

impl Patch {
    fn push_write(&mut self, address: u64, bytes: &[u8]) {
        let offset = self.data.len();
        self.data.extend_from_slice(bytes);
        self.writes.push((address, offset, bytes.len()));
    }
}

fn class_of(flags: u64) -> usize {
    if flags & elf::SHF_EXECINSTR != 0 {
        0
    } else if flags & elf::SHF_WRITE == 0 {
        1
    } else {
        2
    }
}

impl<'s, 'a> Patcher<'s, 'a> {
    fn record(&self, name: &[u8], version: &[u8]) -> Option<SymbolRecord> {
        self.state.symbol(name, version)
    }

    fn got_or_new(&self, record: SymbolRecord, resolved: Resolved) -> Option<i64> {
        if record.got != state::NONE {
            return self.got(record.got);
        }
        if let Resolved::Shared { dynsym, .. } = resolved
            && dynsym == state::NONE
        {
            return None;
        }
        let key = (record.hash, record.check);
        let slot = self.assigned.borrow().get(&key).copied();
        let slot = match slot {
            Some(slot) => slot,
            None => {
                let slot = self.got_used.get();
                if slot >= self.header.got_capacity {
                    return None;
                }
                self.got_used.set(slot + 1);
                self.assigned.borrow_mut().insert(key, slot);
                self.new_slots.borrow_mut().push((slot, resolved, record.got_offset));
                slot
            }
        };
        Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
    }

    fn got_for_address(&self, address: u64) -> Option<i64> {
        self.got_for_const(0, address, Resolved::Address(address))
    }

    fn got_for_const(&self, tag: u64, value: u64, resolved: Resolved) -> Option<i64> {
        let key = (tag, value);
        let slot = self.assigned.borrow().get(&key).copied();
        let slot = match slot {
            Some(slot) => slot,
            None => {
                let slot = self.got_used.get();
                if slot >= self.header.got_capacity {
                    return None;
                }
                self.got_used.set(slot + 1);
                self.assigned.borrow_mut().insert(key, slot);
                self.new_slots.borrow_mut().push((slot, resolved, 0));
                slot
            }
        };
        Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
    }

    fn plt_or_new(&self, record: SymbolRecord, dynsym: u32) -> Option<u64> {
        if let Some(&stub) = self.plt_assigned.borrow().get(&dynsym) {
            return Some(stub);
        }
        let got = self.got_or_new(record, Resolved::Shared { plt: 0, dynsym })? as u64;
        let offset = align_up(self.text_used.get(), PLT_STUB_BYTES);
        if offset + PLT_STUB_BYTES > self.header.grow_text[1] {
            return None;
        }
        self.text_used.set(offset + PLT_STUB_BYTES);
        let stub = self.header.grow_text[0] + offset;
        self.plt_assigned.borrow_mut().insert(dynsym, stub);
        self.new_plts.borrow_mut().push((stub, got));
        Some(stub)
    }

    fn got(&self, slot: u32) -> Option<i64> {
        if slot == state::NONE || slot >= self.header.got_slots {
            return None;
        }
        Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
    }

    fn tls_got_or_new(&self, id: (u64, u64), resolved: Resolved, gd: bool) -> Option<i64> {
        let slots_needed = if gd { 2u32 } else { 1u32 };
        let key = (id.0, id.1, gd);
        if let Some(&slot) = self.tls_assigned.borrow().get(&key) {
            return Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64);
        }
        let slot = self.got_used.get();
        if slot + slots_needed > self.header.got_capacity {
            return None;
        }
        self.got_used.set(slot + slots_needed);
        self.tls_assigned.borrow_mut().insert(key, slot);
        self.new_tls_slots.borrow_mut().push((slot, resolved, gd));
        Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
    }

    fn tls_ld_or_new(&self) -> Option<i64> {
        let existing = self.tls_ld_slot.get();
        if existing != state::NONE {
            return Some((self.header.got_start + existing as u64 * GOT_ENTRY_BYTES) as i64);
        }
        let slot = self.got_used.get();
        if slot + 2 > self.header.got_capacity {
            return None;
        }
        self.got_used.set(slot + 2);
        self.tls_ld_slot.set(slot);
        self.new_tls_ld.set(Some(slot));
        Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
    }

    fn grow(&mut self, class: usize, size: u64, align: u64) -> Result<u64, String> {
        let region = match class {
            0 => &mut self.header.grow_text,
            1 => &mut self.header.grow_rodata,
            _ => &mut self.header.grow_data,
        };
        let offset = align_up(region[2], align.max(1));
        if offset + size > region[1] {
            return Err(format!(
                "the growth region {class} is full ({} of {} bytes used, {size} more wanted)",
                region[2], region[1]
            ));
        }
        region[2] = offset + size;
        if class == 0 {
            self.text_used.set(region[2]);
        }
        Ok(region[0] + offset)
    }

    fn resolve_global(
        &self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
        sym: &Sym,
        name: &[u8],
    ) -> Result<Target, String> {
        let (base, version) = if sym.shndx == elf::SHN_UNDEF {
            split_version(name)
        } else {
            (name, &b""[..])
        };
        let hash = state::symbol_key(base, version);
        let check = state::symbol_check(base, version);
        if let Some(record) = self.state.symbol_by_hash(hash, check) {
            let resolved = match record.kind {
                state::SYMBOL_DEFINED => Resolved::Address(record.value),
                state::SYMBOL_ABSOLUTE => Resolved::Absolute(record.value),
                state::SYMBOL_SHARED => Resolved::Shared {
                    plt: record.plt,
                    dynsym: record.dynsym,
                },
                state::SYMBOL_UNDEFINED if sym.weak() => Resolved::Zero,
                _ => Resolved::Zero,
            };
            if record.kind != state::SYMBOL_UNPLACED && record.kind != state::SYMBOL_UNDEFINED {
                return Ok((resolved, Some(record)));
            }
        }
        if let Some((index, address, got, symtab)) = self.state.address_by_hash(hash, check) {
            let record = SymbolRecord {
                hash,
                check,
                kind: state::SYMBOL_DEFINED,
                value: address,
                plt: 0,
                dynsym: state::NONE,
                got,
                tls_gd: state::NONE,
                tp_off: state::NONE,
                slot: 0,
                symtab,
                got_offset: self.state.address_got_offset(index),
            };
            return Ok((Resolved::Address(address), Some(record)));
        }
        if let Some(&(owner, index)) = definitions.get(base)
            && version.is_empty()
        {
            let definition = changed[owner].object.symbol(index);
            if definition.shndx == elf::SHN_ABS {
                return Ok((Resolved::Absolute(definition.value), None));
            }
            let address = changed[owner].addresses[definition.shndx as usize];
            if address != UNPLACED {
                return Ok((Resolved::Address(address.wrapping_add(definition.value)), None));
            }
        }
        if sym.weak() {
            return Ok((Resolved::Zero, None));
        }
        Err(format!("{} is not in the last link", String::from_utf8_lossy(name)))
    }

    fn resolve(
        &self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
        cache: &mut [Option<Target>],
        owner: usize,
        index: u32,
    ) -> Result<Target, String> {
        if index == 0 {
            return Ok((Resolved::Zero, None));
        }
        let entry = &changed[owner];
        let sym = entry.object.symbol(index);
        let local = index < entry.object.first_global || sym.binding() == elf::STB_LOCAL;
        if local {
            if sym.shndx == elf::SHN_ABS {
                return Ok((Resolved::Absolute(sym.value), None));
            }
            if !sym.regular() {
                return Ok((Resolved::Zero, None));
            }
            let address = entry.addresses[sym.shndx as usize];
            if address == UNPLACED {
                return Err(format!(
                    "{}: a local reference to dropped section {} (live {})",
                    entry.path,
                    String::from_utf8_lossy(entry.object.section_name(sym.shndx)),
                    entry.live.contains(sym.shndx as usize)
                ));
            }
            return Ok((Resolved::Address(address.wrapping_add(sym.value)), None));
        }
        let slot = (index - entry.object.first_global) as usize;
        if let Some(hit) = cache[slot] {
            return Ok(hit);
        }
        let name = entry.object.symbol_name(&sym);
        let resolved = self.resolve_global(changed, definitions, &sym, name)?;
        cache[slot] = Some(resolved);
        Ok(resolved)
    }

    fn decide(&self, entry: &mut Changed) -> Result<(), String> {
        let object = &entry.object;
        let won: Vec<u64> = (entry.record.groups_first..entry.record.groups_first + entry.record.groups_count)
            .map(|index| self.state.group(index as usize))
            .collect();
        let count = object.sections.len();
        let mut discarded = DenseBitSet::new_empty(count);
        for section in 0..count as u32 {
            let header = object.sections[section as usize];
            if header.kind != elf::SHT_GROUP {
                continue;
            }
            let data = object.data(section);
            if data.len() < 4 || elf::u32_at(data, 0) & elf::GRP_COMDAT == 0 || header.info >= object.symbol_count() {
                continue;
            }
            let signature = state::hash_bytes(&[object.symbol_name(&object.symbol(header.info))]);
            if !won.contains(&signature) {
                for at in (4..data.len()).step_by(4) {
                    let member = elf::u32_at(data, at) as usize;
                    if member < discarded.domain_size() {
                        discarded.insert(member);
                    }
                }
            }
        }
        let mut live = DenseBitSet::new_empty(count);
        let mut work = Vec::new();
        for (section, header) in object.sections.iter().enumerate() {
            let alloc = header.flags & elf::SHF_ALLOC != 0 && !discarded.contains(section) && header.kind != elf::SHT_GROUP;
            if !alloc || object.name_is(section as u32, b".eh_frame") {
                continue;
            }
            if matches!(header.kind, elf::SHT_INIT_ARRAY | elf::SHT_FINI_ARRAY | elf::SHT_PREINIT_ARRAY)
                || object.name_starts(section as u32, b".init_array")
                || object.name_starts(section as u32, b".fini_array")
            {
                if header.size == 0 {
                    continue;
                }
                return Err(format!("{} has constructors or destructors", entry.path));
            }
            if header.flags & elf::SHF_GNU_RETAIN != 0
                || header.kind == elf::SHT_NOTE
                || object.name_starts(section as u32, b".gcc_except_table")
            {
                live.insert(section);
                work.push(section as u32);
            }
        }
        for index in object.first_global..object.symbol_count() {
            let sym = object.symbol(index);
            if sym.regular()
                && !discarded.contains(sym.shndx as usize)
                && !live.contains(sym.shndx as usize)
                && object.sections[sym.shndx as usize].flags & elf::SHF_ALLOC != 0
            {
                live.insert(sym.shndx as usize);
                work.push(sym.shndx);
            }
        }
        while let Some(section) = work.pop() {
            let table = object.relocations(section);
            for index in 0..table.len() / elf::RELA_BYTES {
                let rela = elf::rela_at(table, index);
                if rela.symbol >= object.symbol_count() {
                    return Err(format!("{}: relocation symbol out of range", entry.path));
                }
                let sym = object.symbol(rela.symbol);
                let local = rela.symbol < object.first_global || sym.binding() == elf::STB_LOCAL;
                if local && sym.regular() && !discarded.contains(sym.shndx as usize) && live.insert(sym.shndx as usize) {
                    work.push(sym.shndx);
                }
            }
        }
        entry.live = live;
        Ok(())
    }

    fn place(&mut self, entry: &mut Changed) -> Result<(), String> {
        let object = &entry.object;
        let count = object.sections.len();
        let mut addresses = vec![UNPLACED; count];
        let mut anchored = DenseBitSet::new_empty(count);
        let neutralize_nobits = nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchNeutralizesNobits);
        for index in object.first_global..object.symbol_count() {
            let sym = object.symbol(index);
            if !sym.regular() || !entry.live.contains(sym.shndx as usize) {
                continue;
            }
            let header = object.sections[sym.shndx as usize];
            if header.flags & (elf::SHF_EXECINSTR | elf::SHF_MERGE) != 0 {
                continue;
            }
            let Some(record) = self.record(object.symbol_name(&sym), b"") else {
                continue;
            };
            if record.kind != state::SYMBOL_DEFINED {
                continue;
            }
            if header.flags & elf::SHF_WRITE == 0 && record.slot == 0 {
                continue;
            }
            let start = record.value.wrapping_sub(sym.value);
            if header.size > record.slot as u64 + sym.value || start % header.align != 0 {
                return Err(format!(
                    "{} grew past its place",
                    String::from_utf8_lossy(object.section_name(sym.shndx))
                ));
            }
            if anchored.contains(sym.shndx as usize) && addresses[sym.shndx as usize] != start {
                return Err("a data section's symbols moved apart".to_string());
            }
            anchored.insert(sym.shndx as usize);
            addresses[sym.shndx as usize] = start;
            if (header.flags & elf::SHF_WRITE != 0 && header.kind != elf::SHT_NOBITS) || neutralize_nobits {
                entry.reused.push((start, record.slot as u64 + sym.value));
            }
        }
        let mut reused = anchored.clone();
        let old_placed: FastMap<u64, state::Placed> = (entry.record.placed_first..entry.record.placed_first + entry.record.placed_count)
            .filter_map(|index| self.state.placed(index as usize))
            .map(|placed| (placed.name, placed))
            .collect();
        for section in 0..count {
            let header = object.sections[section];
            if !entry.live.contains(section) || anchored.contains(section) || header.flags & elf::SHF_EXECINSTR != 0 {
                continue;
            }
            let name = state::hash_bytes(&[object.section_name(section as u32)]);
            let old = old_placed
                .get(&name)
                .filter(|old| header.size <= old.slot && old.address % header.align == 0);
            if let Some(old) = old {
                addresses[section] = old.address;
                reused.insert(section);
                if (header.flags & elf::SHF_WRITE != 0 && header.kind != elf::SHT_NOBITS) || neutralize_nobits {
                    entry.reused.push((old.address, old.slot));
                }
            } else if header.flags & elf::SHF_TLS != 0 {
                return Err("a thread-local section is new or grew".to_string());
            } else {
                addresses[section] = self.grow(class_of(header.flags), header.size, header.align)?;
            }
        }
        let (kept, old_functions) = self.keep(entry, &mut addresses, &reused);
        for section in 0..count {
            let header = object.sections[section];
            if entry.live.contains(section) && header.flags & elf::SHF_EXECINSTR != 0 && !kept.contains(section) {
                addresses[section] = self.grow(0, header.size, header.align)?;
            }
        }
        entry.kept = kept;
        entry.old_functions = old_functions;
        entry.addresses = addresses;
        Ok(())
    }

    fn keep(&self, entry: &Changed, addresses: &mut [u64], reused: &DenseBitSet<usize>) -> (DenseBitSet<usize>, Vec<(u32, u64, u32)>) {
        let object = &entry.object;
        let count = object.sections.len();
        let mut kept = DenseBitSet::new_empty(count);
        let mut old_functions = Vec::new();
        let Some(table) = (0..count as u32).find(|&section| object.name_is(section, crate::fnid::SECTION)) else {
            return (kept, old_functions);
        };
        let Some(entries) = crate::fnid::decode(object.data(table)) else {
            return (kept, old_functions);
        };
        let mut old: FastMap<(u64, u64), (u32, state::FunctionRecord)> = FastMap::default();
        for index in entry.record.functions_first..entry.record.functions_first + entry.record.functions_count {
            if let Some(record) = self.state.function(index as usize) {
                old.insert((record.hash, record.check), (index, record));
                old_functions.push((index, record.address, record.slot));
            }
        }
        let mut by_name: FastMap<&[u8], u32> = FastMap::default();
        let mut redirected = DenseBitSet::new_empty(count);
        for index in 1..object.symbol_count() {
            let sym = object.symbol(index);
            if sym.kind() == elf::STT_FUNC && sym.regular() {
                let name = object.symbol_name(&sym);
                by_name.insert(name, index);
                if old.contains_key(&(state::symbol_key(name, b""), state::symbol_check(name, b""))) {
                    redirected.insert(sym.shndx as usize);
                }
            }
        }
        let stale = nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchKeepsChangedFunction);
        for (name, link) in entries {
            let Some(&index) = by_name.get(name) else { continue };
            let sym = object.symbol(index);
            let section = sym.shndx as usize;
            let header = object.sections[section];
            if !entry.live.contains(section) || header.flags & elf::SHF_EXECINSTR == 0 || sym.value != 0 {
                continue;
            }
            let Some(&(_, record)) = old.get(&(state::symbol_key(name, b""), state::symbol_check(name, b""))) else {
                continue;
            };
            if record.link == [0; 16]
                || (record.link != link && !stale)
                || header.size > record.slot as u64
                || record.address % header.align != 0
            {
                continue;
            }
            kept.insert(section);
            addresses[section] = record.address;
        }
        for (section, address) in addresses.iter_mut().enumerate().take(count) {
            if !kept.contains(section) {
                continue;
            }
            let table = object.relocations(section as u32);
            let stable = (0..table.len() / elf::RELA_BYTES).all(|index| {
                let rela = elf::rela_at(table, index);
                if rela.symbol >= object.symbol_count() {
                    return false;
                }
                let sym = object.symbol(rela.symbol);
                let local = rela.symbol < object.first_global || sym.binding() == elf::STB_LOCAL;
                if !local || !sym.regular() {
                    return true;
                }
                let target = sym.shndx as usize;
                let code = object.sections[target].flags & elf::SHF_EXECINSTR != 0;
                kept.contains(target) || (code && redirected.contains(target)) || (!code && reused.contains(target))
            });
            if !stable {
                kept.remove(section);
                *address = UNPLACED;
            }
        }
        (kept, old_functions)
    }

    fn relocate_section(
        &self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
        cache: &mut [Option<Target>],
        owner: usize,
        section: u32,
        patch: &mut Patch,
    ) -> Result<(), String> {
        let entry = &changed[owner];
        let object = &entry.object;
        let header = object.sections[section as usize];
        let address = entry.addresses[section as usize];
        if header.kind == elf::SHT_NOBITS || entry.kept.contains(section as usize) {
            return Ok(());
        }
        let raw = object.data(section);
        let offset = patch.data.len();
        patch.data.extend_from_slice(raw);
        let len = raw.len();
        let bytes = &mut patch.data[offset..offset + len];
        let table = object.relocations(section);
        let writable = header.flags & elf::SHF_WRITE != 0;
        let rela_count = table.len() / elf::RELA_BYTES;
        let can_relax_tls = !self.header.is_shared();
        let mut index = 0;
        while index < rela_count {
            let rela = elf::rela_at(table, index);
            if rela
                .offset
                .checked_add(relocation_bytes(rela.kind) as u64)
                .is_none_or(|end| end > header.size)
            {
                return Err(format!("{}: relocation outside its section", entry.path));
            }
            let target = self.resolve(changed, definitions, cache, owner, rela.symbol)?;
            if can_relax_tls {
                if rela.kind == R_X86_64_TLSGD {
                    if let Resolved::Address(sym_addr) = target.0 {
                        let next = if index + 1 < rela_count {
                            Some(elf::rela_at(table, index + 1))
                        } else {
                            None
                        };
                        let next_ok = next.is_some_and(|n| is_tls_get_addr_symbol(object, n.symbol));
                        let kind = tls_gd_relaxation(raw, rela, next, next_ok);
                        if kind != TlsGdRelax::None {
                            let tpoff = (sym_addr as i64).wrapping_sub(self.header.tp_base as i64);
                            relax_tls_gd(kind, bytes, rela.offset as usize, tpoff)
                                .map_err(|()| format!("{}: TLS GD relaxation overflow", entry.path))?;
                            index += 2;
                            continue;
                        }
                    }
                } else if rela.kind == R_X86_64_GOTTPOFF {
                    if let Resolved::Address(sym_addr) = target.0 {
                        let kind = tls_ie_relaxation(raw, rela);
                        if kind != TlsIeRelax::None {
                            let tpoff = (sym_addr as i64).wrapping_sub(self.header.tp_base as i64);
                            relax_tls_ie(kind, bytes, rela.offset as usize, tpoff)
                                .map_err(|()| format!("{}: TLS IE relaxation overflow", entry.path))?;
                            index += 1;
                            continue;
                        }
                    }
                } else if rela.kind == R_X86_64_TLSLD && self.header.tls_ld == state::NONE {
                    let next = if index + 1 < rela_count {
                        Some(elf::rela_at(table, index + 1))
                    } else {
                        None
                    };
                    let next_ok = next.is_some_and(|n| is_tls_get_addr_symbol(object, n.symbol));
                    let kind = tls_ld_relaxation(raw, rela, next, next_ok);
                    if kind != TlsLdRelax::None {
                        relax_tls_ld(kind, bytes, rela.offset as usize)
                            .map_err(|()| format!("{}: TLS LD relaxation failed", entry.path))?;
                        index += 2;
                        continue;
                    }
                    return Err(format!("{}: unrelaxed TLS LD relocation requires full link", entry.path));
                }
            }
            let site = Site {
                bytes,
                at: rela.offset as usize,
                place: address + rela.offset,
                writable,
            };
            self.apply(rela.kind, rela.addend, site, target, &mut patch.dynamics)
                .ok_or_else(|| format!("{}: relocation {} cannot be patched", entry.path, rela.kind))?;
            index += 1;
        }
        patch.writes.push((address, offset, len));
        Ok(())
    }

    fn frames(
        &mut self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
        cache: &mut [Option<Target>],
        owner: usize,
        patch: &mut Patch,
    ) -> Result<(), String> {
        let entry = &changed[owner];
        let object = &entry.object;
        let mut frames = Vec::new();
        let mut total = 0u32;
        for section in 0..object.sections.len() as u32 {
            if object.sections[section as usize].flags & elf::SHF_ALLOC == 0 || !object.name_is(section, b".eh_frame") {
                continue;
            }
            let mut frame = EhFrame::parse(0, object, section).map_err(|what| format!("{}: {what}", entry.path))?;
            for index in 0..frame.records.len() {
                let item = frame.records[index];
                if item.cie == EH_NONE {
                    continue;
                }
                let target = item.target as usize;
                let moved = item.target != EH_NONE
                    && entry.addresses.get(target).is_some_and(|&address| address != UNPLACED)
                    && object.sections[target].flags & elf::SHF_EXECINSTR != 0
                    && !entry.kept.contains(target);
                frame.records[index].live = moved;
                if moved {
                    frame.records[item.cie as usize].live = true;
                }
            }
            for item in frame.records.iter_mut().filter(|item| item.live) {
                item.output = total;
                total += item.size;
            }
            frames.push(frame);
        }
        if total == 0 {
            return Ok(());
        }
        let base = self.grow(1, total as u64, 8)?;
        let offset = patch.data.len();
        patch.data.resize(offset + total as usize, 0);
        let buffer = &mut patch.data[offset..offset + total as usize];
        let mut ignored: Dynamics = (Vec::new(), Vec::new());
        for frame in &frames {
            let data = object.data(frame.section);
            let table = object.relocations(frame.section);
            for item in frame.records.iter().filter(|item| item.live) {
                let at = item.output as usize;
                let input = item.input as usize;
                buffer[at..at + item.size as usize].copy_from_slice(&data[input..input + item.size as usize]);
                if item.cie != EH_NONE {
                    put_u32(buffer, at + 4, item.output + 4 - frame.records[item.cie as usize].output);
                }
                for index in item.relocation_first..item.relocation_end {
                    let rela = elf::rela_at(table, index as usize);
                    let delta = (rela.offset - item.input as u64) as usize;
                    if rela.symbol >= object.symbol_count() || delta + relocation_bytes(rela.kind) > item.size as usize {
                        return Err(format!("{}: malformed .eh_frame relocation", entry.path));
                    }
                    let target = self.resolve(changed, definitions, cache, owner, rela.symbol)?;
                    if item.cie != EH_NONE && index == item.relocation_first && delta == 8 {
                        let pc = match target.0 {
                            Resolved::Address(value) => value.wrapping_add(rela.addend as u64),
                            _ => return Err("an FDE covers code outside the patch".to_string()),
                        };
                        patch.fdes.push((pc, base + at as u64));
                    }
                    let site = Site {
                        bytes: buffer,
                        at: at + delta,
                        place: base + (at + delta) as u64,
                        writable: false,
                    };
                    self.apply(rela.kind, rela.addend, site, target, &mut ignored)
                        .ok_or("an .eh_frame relocation cannot be patched")?;
                }
            }
        }
        if !ignored.0.is_empty() || !ignored.1.is_empty() {
            return Err(".eh_frame needs dynamic relocations".to_string());
        }
        patch.writes.push((base, offset, total as usize));
        Ok(())
    }

    fn trampoline(&self, at: u64, slot: u64, target: u64, name: &[u8], patch: &mut Patch) -> Result<(), String> {
        if slot < TRAMPOLINE_BYTES {
            return Err(format!("{} is too small for a trampoline", String::from_utf8_lossy(name)));
        }
        let displacement = target as i64 - (at as i64 + TRAMPOLINE_BYTES as i64);
        let mut bytes = [OPCODE_JUMP, 0, 0, 0, 0];
        write_i32(&mut bytes, 1, displacement).ok_or("trampoline out of range")?;
        patch.push_write(at, &bytes);
        patch.trampolines.push(at);
        Ok(())
    }

    fn trampolines(&self, changed: &[Changed], patch: &mut Patch) -> Result<(), String> {
        if nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchSkipsTrampolines) {
            return Ok(());
        }
        for entry in changed {
            let object = &entry.object;
            let old: FastMap<u64, (u64, u32)> = entry
                .old_functions
                .iter()
                .map(|&(_, address, slot)| (address, (address, slot)))
                .collect();
            let mut by_key: FastMap<(u64, u64), (u64, u32)> = FastMap::default();
            for index in entry.record.functions_first..entry.record.functions_first + entry.record.functions_count {
                if let Some(record) = self.state.function(index as usize) {
                    by_key.insert((record.hash, record.check), (record.address, record.symtab));
                }
            }
            for index in 1..object.symbol_count() {
                let sym = object.symbol(index);
                if !sym.regular() || entry.addresses[sym.shndx as usize] == UNPLACED || entry.kept.contains(sym.shndx as usize) {
                    continue;
                }
                if object.sections[sym.shndx as usize].flags & elf::SHF_EXECINSTR == 0 {
                    continue;
                }
                let name = object.symbol_name(&sym);
                let target = entry.addresses[sym.shndx as usize].wrapping_add(sym.value);
                let global = index >= object.first_global && sym.binding() != elf::STB_LOCAL;
                if global
                    && let Some(record) = self.record(name, b"")
                    && record.kind == state::SYMBOL_DEFINED
                {
                    self.trampoline(record.value, record.slot as u64, target, name, patch)?;
                    if record.symtab != state::NONE {
                        patch.symtab_updates.push((record.symtab, target, sym.size));
                    }
                    continue;
                }
                if global
                    && let Some((_, address, _, symtab)) = self
                        .state
                        .address_by_hash(state::symbol_key(name, b""), state::symbol_check(name, b""))
                {
                    self.trampoline(address, TRAMPOLINE_BYTES, target, name, patch)?;
                    if symtab != state::NONE {
                        patch.symtab_updates.push((symtab, target, sym.size));
                    }
                    continue;
                }
                if sym.kind() == elf::STT_FUNC {
                    let hash = state::symbol_key(name, b"");
                    let check = state::symbol_check(name, b"");
                    if let Some(&(address, symtab)) = by_key.get(&(hash, check))
                        && let Some(&(_, slot)) = old.get(&address)
                    {
                        self.trampoline(address, slot as u64, target, name, patch)?;
                        if symtab != state::NONE {
                            patch.symtab_updates.push((symtab, target, sym.size));
                        }
                    } else if entry.record.functions_count == 0 {
                        if let Some(record) = self.record(name, b"")
                            && record.kind == state::SYMBOL_DEFINED
                        {
                            self.trampoline(record.value, record.slot as u64, target, name, patch)?;
                            if record.symtab != state::NONE {
                                patch.symtab_updates.push((record.symtab, target, sym.size));
                            }
                        } else if let Some((_, address, _, symtab)) = self.state.address_by_hash(hash, check) {
                            self.trampoline(address, TRAMPOLINE_BYTES, target, name, patch)?;
                            if symtab != state::NONE {
                                patch.symtab_updates.push((symtab, target, sym.size));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

pub fn state_path(output: &str) -> String {
    format!("{output}.nanorust-link")
}

fn changed_inputs(old: &State, linker: &Linker, files: &dyn Files, identities: &[Option<state::Identity>]) -> Result<InputChanges, String> {
    assert_eq!(identities.len(), linker.resolved.len());
    let mut suspects = Vec::new();
    for (index, identity) in identities.iter().enumerate() {
        let input = &linker.resolved[index];
        let record = old.input(index);
        if input.kind == record.kind && input.kind == state::INPUT_OBJECT && identity.is_some_and(|identity| identity != record.identity) {
            suspects.push(index);
        }
    }
    let blobs: Vec<&[u8]> = suspects
        .iter()
        .map(|&index| files.read(&linker.resolved[index].path).unwrap_or(&[]))
        .collect();
    let rehashed: u64 = blobs.iter().map(|blob| blob.len() as u64).sum();
    let mut fresh = suspects.iter().copied().zip(state::content_hashes(&blobs)).peekable();
    let mut changed = Vec::new();
    let mut result_identities = Vec::with_capacity(identities.len());
    for (index, identity) in identities.iter().enumerate() {
        let input = &linker.resolved[index];
        let record = old.input(index);
        let identity = (*identity).ok_or_else(|| format!("{} changed and is not an object of this link", linker.resolved[index].path))?;
        if input.kind != record.kind {
            return Err(format!("{} changed and is not an object of this link", linker.resolved[index].path));
        }
        let (hash, differs) = if identity == record.identity {
            (record.hash, false)
        } else if input.kind != state::INPUT_OBJECT {
            return Err(format!("{} changed and is not an object of this link", linker.resolved[index].path));
        } else {
            let (suspect, hash) = fresh
                .next_if(|&(suspect, _)| suspect == index)
                .ok_or_else(|| format!("{} changed and is not an object of this link", linker.resolved[index].path))?;
            assert_eq!(suspect, index);
            (hash, hash != record.hash)
        };
        result_identities.push((identity, hash));
        if differs {
            let object = record.object;
            if object == state::NONE || object as usize >= old.object_count() {
                return Err(format!("{} is new to this link", linker.resolved[index].path));
            }
            changed.push((index, object));
        }
    }
    Ok((result_identities, changed, rehashed))
}

fn build(patcher: &mut Patcher, changed: &mut [Changed]) -> Result<Patch, String> {
    for entry in changed.iter_mut() {
        patcher.decide(entry)?;
    }
    for entry in changed.iter_mut() {
        patcher.place(entry)?;
    }
    let mut definitions: FastMap<&[u8], (usize, u32)> = FastMap::default();
    for (owner, entry) in changed.iter().enumerate() {
        let object = &entry.object;
        for index in object.first_global..object.symbol_count() {
            let sym = object.symbol(index);
            if sym.shndx != elf::SHN_UNDEF && sym.binding() != elf::STB_LOCAL && (sym.shndx == elf::SHN_ABS || sym.regular()) {
                definitions.entry(object.symbol_name(&sym)).or_insert((owner, index));
            }
        }
    }
    let estimated_bytes: usize = changed
        .iter()
        .flat_map(|entry| {
            entry
                .object
                .sections
                .iter()
                .enumerate()
                .filter(|&(index, header)| entry.live.contains(index) && !entry.kept.contains(index) && header.kind != elf::SHT_NOBITS)
                .map(|(_, header)| header.size as usize)
        })
        .sum();
    let mut patch = Patch {
        data: Vec::with_capacity(estimated_bytes + 4096),
        ..Patch::default()
    };
    for owner in 0..changed.len() {
        let globals = (changed[owner].object.symbol_count() - changed[owner].object.first_global) as usize;
        let mut cache: Vec<Option<Target>> = vec![None; globals];
        for section in 0..changed[owner].object.sections.len() as u32 {
            if changed[owner].live.contains(section as usize) {
                patcher.relocate_section(changed, &definitions, &mut cache, owner, section, &mut patch)?;
            }
        }
        patcher.frames(changed, &definitions, &mut cache, owner, &mut patch)?;
    }
    patcher.trampolines(changed, &mut patch)?;
    patcher.header.grow_text[2] = patcher.text_used.get();
    for (stub_addr, got_addr) in patcher.new_plts.borrow().iter().copied() {
        let disp = got_addr as i64 - (stub_addr as i64 + 6);
        if !fits_i32(disp) {
            return Err("synthetic PLT stub displacement out of range".to_string());
        }
        let mut stub = [0xccu8; PLT_STUB_BYTES as usize];
        stub[0] = 0xff;
        stub[1] = 0x25;
        put_u32(&mut stub, 2, disp as i32 as u32);
        patch.push_write(stub_addr, &stub);
    }
    for (slot, resolved, offset) in patcher.new_slots.borrow().iter().copied() {
        let at = patcher.header.got_start + slot as u64 * GOT_ENTRY_BYTES;
        let value = match resolved {
            Resolved::Address(value) => {
                patch.dynamics.0.push((at, R_X86_64_RELATIVE as u64, value as i64));
                value
            }
            Resolved::Shared { dynsym, .. } => {
                patch.dynamics.1.push((at, ((dynsym as u64) << 32) | R_X86_64_GLOB_DAT as u64, 0));
                0
            }
            Resolved::Absolute(value) => value,
            Resolved::Zero => 0,
        };
        patch.push_write(at, &value.to_le_bytes());
        if offset != 0 {
            patch.state_edits.push((offset, slot.to_le_bytes().to_vec()));
        }
    }
    let is_shared = patcher.header.is_shared();
    for (slot, resolved, gd) in patcher.new_tls_slots.borrow().iter().copied() {
        let at = patcher.header.got_start + slot as u64 * GOT_ENTRY_BYTES;
        if gd {
            match resolved {
                Resolved::Shared { dynsym, .. } => {
                    patch.dynamics.1.push((at, ((dynsym as u64) << 32) | R_X86_64_DTPMOD64 as u64, 0));
                    patch
                        .dynamics
                        .1
                        .push((at + GOT_ENTRY_BYTES, ((dynsym as u64) << 32) | R_X86_64_DTPOFF64 as u64, 0));
                    patch.push_write(at, &[0u8; 16]);
                }
                Resolved::Address(value) => {
                    let offset = value.wrapping_sub(patcher.header.tls_start);
                    let mut pair = [0u8; 16];
                    if is_shared {
                        patch.dynamics.1.push((at, R_X86_64_DTPMOD64 as u64, 0));
                    } else {
                        pair[..8].copy_from_slice(&1u64.to_le_bytes());
                    }
                    pair[8..16].copy_from_slice(&offset.to_le_bytes());
                    patch.push_write(at, &pair);
                }
                _ => patch.push_write(at, &[0u8; 16]),
            }
        } else {
            match resolved {
                Resolved::Shared { dynsym, .. } => {
                    patch.dynamics.1.push((at, ((dynsym as u64) << 32) | R_X86_64_TPOFF64 as u64, 0));
                    patch.push_write(at, &0u64.to_le_bytes());
                }
                Resolved::Address(value) => {
                    if is_shared {
                        let offset = value.wrapping_sub(patcher.header.tls_start) as i64;
                        patch.dynamics.1.push((at, R_X86_64_TPOFF64 as u64, offset));
                        patch.push_write(at, &0u64.to_le_bytes());
                    } else {
                        let offset = value.wrapping_sub(patcher.header.tp_base);
                        patch.push_write(at, &offset.to_le_bytes());
                    }
                }
                _ => patch.push_write(at, &0u64.to_le_bytes()),
            }
        }
    }
    if let Some(slot) = patcher.new_tls_ld.get() {
        let at = patcher.header.got_start + slot as u64 * GOT_ENTRY_BYTES;
        let mut pair = [0u8; 16];
        if is_shared {
            patch.dynamics.1.push((at, R_X86_64_DTPMOD64 as u64, 0));
        } else {
            pair[..8].copy_from_slice(&1u64.to_le_bytes());
        }
        patch.push_write(at, &pair);
        patcher.header.tls_ld = slot;
    }
    patcher.header.got_slots = patcher.got_used.get();
    patch.reused = changed.iter().flat_map(|entry| entry.reused.iter().copied()).collect();
    patch.reused.sort_unstable();
    if !patch.reused.is_empty() {
        patch.scratch = patcher.grow(2, SCRATCH_BYTES, SCRATCH_BYTES)?;
    }
    Ok(patch)
}

fn apply_patch(patcher: &mut Patcher, patch: &mut Patch, out: &mut [u8]) -> Result<(), String> {
    let header = &mut patcher.header;
    let mut touched: Vec<(usize, usize)> = Vec::new();
    let new_entries = patch.dynamics.0.len() + patch.dynamics.1.len();
    if header.rela_used + new_entries as u64 > header.rela_capacity {
        return Err("no room for new dynamic relocations".to_string());
    }
    patch.fdes.sort_unstable();
    if header.eh_count + patch.fdes.len() as u64 > header.eh_capacity {
        return Err("no room for new unwind entries".to_string());
    }
    if !patch.reused.is_empty() && !nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchKeepsStaleRelocations) {
        let reused = &patch.reused;
        let min_addr = reused[0].0;
        let max_end = reused.iter().map(|&(start, len)| start + len).max().unwrap_or(min_addr);
        let rela_dyn = header.rela_dyn as usize;
        let used = header.rela_used as usize;
        let view: &[u8] = out;
        let stale = crate::par::map_limited(used.div_ceil(STALE_SCAN_ENTRIES), 8, |chunk| {
            (chunk * STALE_SCAN_ENTRIES..((chunk + 1) * STALE_SCAN_ENTRIES).min(used))
                .map(|index| rela_dyn + index * elf::RELA_BYTES)
                .filter(|&at| {
                    let offset = elf::u64_at(view, at);
                    if offset < min_addr || offset >= max_end {
                        return false;
                    }
                    let position = reused.partition_point(|&(start, _)| start <= offset);
                    position > 0 && offset < reused[position - 1].0 + reused[position - 1].1
                })
                .collect::<Vec<usize>>()
        });
        for at in stale.into_iter().flatten() {
            put_u64(out, at, patch.scratch);
            touched.push((at, 8));
        }
    }
    for &(address, _, len) in &patch.writes {
        let start = address as usize;
        if start.checked_add(len).is_none_or(|end| end > out.len()) {
            return Err("a patch falls outside the output".to_string());
        }
    }
    let stale_build_id = nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchStaleBuildId);
    for &(address, offset, len) in &patch.writes {
        let start = address as usize;
        out[start..start + len].copy_from_slice(&patch.data[offset..offset + len]);
        if !stale_build_id {
            touched.push((start, len));
        }
    }
    if header.symtab_offset != 0 && !patch.symtab_updates.is_empty() {
        let symtab_base = header.symtab_offset as usize;
        for &(sym_index, value, size) in &patch.symtab_updates {
            if (sym_index as u64) < header.symtab_count {
                let at = symtab_base + sym_index as usize * elf::SYM_BYTES;
                if at + elf::SYM_BYTES <= out.len() {
                    put_u64(out, at + 8, value);
                    put_u64(out, at + 16, size);
                    if !stale_build_id {
                        touched.push((at + 8, 16));
                    }
                }
            }
        }
    }
    let mut index = header.rela_used as usize;
    touched.push((
        header.rela_dyn as usize + index * elf::RELA_BYTES,
        (patch.dynamics.0.len() + patch.dynamics.1.len()) * elf::RELA_BYTES,
    ));
    for &(offset, info, addend) in patch.dynamics.0.iter().chain(patch.dynamics.1.iter()) {
        let at = header.rela_dyn as usize + index * elf::RELA_BYTES;
        put_u64(out, at, offset);
        put_u64(out, at + 8, info);
        put_u64(out, at + 16, addend as u64);
        index += 1;
    }
    header.rela_used = index as u64;
    if header.relasz_address != 0 {
        put_u64(out, header.relasz_address as usize, header.rela_used * elf::RELA_BYTES as u64);
        touched.push((header.relasz_address as usize, 8));
    }
    if header.eh_hdr != 0 && !patch.fdes.is_empty() {
        let hdr = header.eh_hdr as usize;
        touched.push((hdr + EH_HDR_COUNT_OFFSET, 4));
        touched.push((
            hdr + (EH_HDR_HEADER_BYTES + EH_HDR_ENTRY_BYTES * header.eh_count) as usize,
            patch.fdes.len() * EH_HDR_ENTRY_BYTES as usize,
        ));
        for &(pc, fde) in &patch.fdes {
            let at = hdr + (EH_HDR_HEADER_BYTES + EH_HDR_ENTRY_BYTES * header.eh_count) as usize;
            put_u32(out, at, (pc as i64 - header.eh_hdr as i64) as i32 as u32);
            put_u32(out, at + 4, (fde as i64 - header.eh_hdr as i64) as i32 as u32);
            header.eh_count += 1;
        }
        put_u32(out, hdr + EH_HDR_COUNT_OFFSET, header.eh_count as u32);
    }
    if header.build_id != 0 {
        let at = header.build_id as usize + NOTE_DESC_OFFSET;
        out[at..at + BUILD_ID_BYTES].fill(0);
        touched.push((at, BUILD_ID_BYTES));
        let id = rehash(patcher.state, out, &touched, &mut patch.state_edits);
        out[at..at + BUILD_ID_BYTES].copy_from_slice(&id);
    }
    Ok(())
}

fn rehash(state: &State, out: &[u8], touched: &[(usize, usize)], edits: &mut Vec<(u64, Vec<u8>)>) -> [u8; BUILD_ID_BYTES] {
    let chunk = crate::image::DIGEST_CHUNK_BYTES;
    let count = out.len().div_ceil(chunk);
    if state.digest_count() != count {
        return crate::image::combine_digests(&crate::image::chunk_digests(out));
    }
    let mut dirty: Vec<usize> = touched
        .iter()
        .filter(|&&(_, bytes)| bytes > 0)
        .flat_map(|&(start, bytes)| start / chunk..=(start + bytes - 1) / chunk)
        .collect();
    dirty.sort_unstable();
    dirty.dedup();
    let fresh: Vec<[u8; BUILD_ID_BYTES]> = if dirty.len() <= 8 {
        dirty
            .iter()
            .map(|&index| crate::image::digest(crate::image::digest_chunk(out, index)))
            .collect()
    } else {
        crate::par::map_limited(dirty.len(), 8, |index| {
            crate::image::digest(crate::image::digest_chunk(out, dirty[index]))
        })
    };
    let mut parts: Vec<[u8; BUILD_ID_BYTES]> = (0..count).map(|index| state.digest(index)).collect();
    for (&index, part) in dirty.iter().zip(fresh) {
        parts[index] = part;
        edits.push((state.digest_offset(index), part.to_vec()));
    }
    crate::image::combine_digests(&parts)
}

pub fn try_patch(
    arguments: &[String],
    options: &Options,
    files: &dyn Files,
    output: &mut dyn OutputFile,
    mark: &mut dyn FnMut(&'static str),
) -> Result<Outcome, String> {
    let bytes = files
        .read(&output.state_path(&options.output))
        .ok_or("no state from a previous link")?;
    let old = State::parse(bytes).ok_or("state from a previous link is unreadable")?;
    if old.header.fingerprint != state::fingerprint(arguments) {
        return Err("link arguments changed".to_string());
    }
    if old.header.is_shared() != options.shared {
        return Err("output mode changed".to_string());
    }
    let version_script_hash = options
        .version_script
        .as_deref()
        .and_then(|path| files.read(path))
        .map_or(0, |bytes| state::hash_bytes(&[bytes]));
    if old.header.version_script_hash != version_script_hash {
        return Err("version script changed".to_string());
    }
    if output.identity(&options.output) != Some(old.output_identity) || old.output_identity[0] != old.header.output_bytes {
        return Err("the output changed since the last link".to_string());
    }
    mark("patch_state");
    let mut linker = Linker::new(options, files);
    let pre_identities = linker.expand_for_patch(&old).map_err(|error| error.to_string())?;
    if linker.resolved.len() != old.input_count() {
        return Err("the input list changed".to_string());
    }
    mark("patch_expand");
    let (identities, changed, rehashed) = changed_inputs(&old, &linker, files, &pre_identities)?;
    mark("patch_inputs");
    let mut written = 0u64;
    let mut retired: Vec<u32> = Vec::new();
    let mut slot_edits: Vec<(u64, Vec<u8>)> = Vec::new();
    let mut patcher = Patcher {
        state: &old,
        header: old.header,
        got_used: std::cell::Cell::new(old.header.got_slots),
        assigned: std::cell::RefCell::new(FastMap::default()),
        new_slots: std::cell::RefCell::new(Vec::new()),
        tls_assigned: std::cell::RefCell::new(FastMap::default()),
        new_tls_slots: std::cell::RefCell::new(Vec::new()),
        tls_ld_slot: std::cell::Cell::new(old.header.tls_ld),
        new_tls_ld: std::cell::Cell::new(None),
        text_used: std::cell::Cell::new(old.header.grow_text[2]),
        plt_assigned: std::cell::RefCell::new(FastMap::default()),
        new_plts: std::cell::RefCell::new(Vec::new()),
    };
    if !changed.is_empty() {
        let object_bytes = |index: usize| identities[index].0[0];
        let total: u64 = (0..linker.resolved.len())
            .filter(|&index| linker.resolved[index].kind == state::INPUT_OBJECT)
            .map(object_bytes)
            .sum();
        let moved: u64 = changed.iter().map(|&(index, _)| object_bytes(index)).sum();
        if moved > PATCH_ALWAYS_BYTES && moved * PATCH_SHARE_MAX_DIVISOR > total {
            return Err(format!(
                "{} objects changed ({moved} of {total} bytes): a full link is cheaper",
                changed.len()
            ));
        }
        let parsed_entries: Vec<Result<Changed, String>> = if changed.len() > 1 {
            crate::par::map_limited(changed.len(), 8, |position| {
                let (index, object) = changed[position];
                let path = linker.resolved[index].path.clone();
                let bytes = files.read(&path).ok_or_else(|| format!("{path} is unreadable"))?;
                let parsed = Object::parse(0, bytes).map_err(|what| format!("{path}: {what}"))?;
                Ok(Changed {
                    object: parsed,
                    record: old.object(object as usize),
                    path,
                    live: DenseBitSet::new_empty(0),
                    addresses: Vec::new(),
                    kept: DenseBitSet::new_empty(0),
                    old_functions: Vec::new(),
                    reused: Vec::new(),
                })
            })
        } else {
            changed
                .iter()
                .map(|&(index, object)| {
                    let path = linker.resolved[index].path.clone();
                    let bytes = files.read(&path).ok_or_else(|| format!("{path} is unreadable"))?;
                    let parsed = Object::parse(0, bytes).map_err(|what| format!("{path}: {what}"))?;
                    Ok(Changed {
                        object: parsed,
                        record: old.object(object as usize),
                        path,
                        live: DenseBitSet::new_empty(0),
                        addresses: Vec::new(),
                        kept: DenseBitSet::new_empty(0),
                        old_functions: Vec::new(),
                        reused: Vec::new(),
                    })
                })
                .collect()
        };
        let mut entries = Vec::with_capacity(changed.len());
        for entry in parsed_entries {
            entries.push(entry?);
        }
        mark("patch_parse");
        let mut patch = build(&mut patcher, &mut entries).map_err(|why| format!("{why} ({} objects changed)", changed.len()))?;
        mark("patch_build");
        let out = output
            .existing(&options.output, old.header.output_bytes)
            .ok_or("the output cannot be opened for patching")?;
        apply_patch(&mut patcher, &mut patch, out)?;
        mark("patch_apply");
        slot_edits = std::mem::take(&mut patch.state_edits);
        let trampolined: crate::FastSet<u64> = patch.trampolines.iter().copied().collect();
        for entry in &entries {
            retired.extend(
                entry
                    .old_functions
                    .iter()
                    .filter(|(_, address, _)| trampolined.contains(address))
                    .map(|&(index, _, _)| index),
            );
        }
        written = patch.writes.iter().map(|&(_, _, len)| len as u64).sum::<u64>()
            + ((patch.dynamics.0.len() + patch.dynamics.1.len()) * elf::RELA_BYTES) as u64
            + patch.fdes.len() as u64 * EH_HDR_ENTRY_BYTES;
    }
    let inputs: Vec<InputRecord> = identities
        .into_iter()
        .enumerate()
        .map(|(index, (identity, hash))| {
            let record = old.input(index);
            InputRecord {
                kind: record.kind,
                identity,
                hash,
                object: record.object,
            }
        })
        .collect();
    let mut edits = old.edits(&patcher.header, &inputs, &retired);
    edits.extend(slot_edits);
    Ok(Outcome::Patched {
        path: options.output.clone(),
        changed: changed.len(),
        written,
        rehashed,
        state: edits,
    })
}

pub struct DeltaPatch {
    pub written: u64,
    pub trampolines: usize,
    pub state_edits: Vec<(u64, Vec<u8>)>,
}

pub fn patch_delta(image: &mut [u8], state_bytes: &[u8], delta_object: &[u8]) -> Result<DeltaPatch, String> {
    let old = State::parse(state_bytes).ok_or("state from a previous link is unreadable")?;
    if image.len() as u64 != old.header.output_bytes {
        return Err("image size does not match state".to_string());
    }
    let parsed = Object::parse(0, delta_object).map_err(|what| format!("delta object: {what}"))?;
    let sections = parsed.sections.len() as u32;
    let mut patcher = Patcher {
        state: &old,
        header: old.header,
        got_used: std::cell::Cell::new(old.header.got_slots),
        assigned: std::cell::RefCell::new(FastMap::default()),
        new_slots: std::cell::RefCell::new(Vec::new()),
        tls_assigned: std::cell::RefCell::new(FastMap::default()),
        new_tls_slots: std::cell::RefCell::new(Vec::new()),
        tls_ld_slot: std::cell::Cell::new(old.header.tls_ld),
        new_tls_ld: std::cell::Cell::new(None),
        text_used: std::cell::Cell::new(old.header.grow_text[2]),
        plt_assigned: std::cell::RefCell::new(FastMap::default()),
        new_plts: std::cell::RefCell::new(Vec::new()),
    };
    let mut entries = vec![Changed {
        object: parsed,
        record: state::ObjectRecord {
            interface: 0,
            sections,
            eh_start: 0,
            eh_layout: 0,
            placed_first: 0,
            placed_count: 0,
            groups_first: 0,
            groups_count: 0,
            functions_first: 0,
            functions_count: 0,
        },
        path: "<delta>".to_string(),
        live: DenseBitSet::new_empty(0),
        addresses: Vec::new(),
        kept: DenseBitSet::new_empty(0),
        old_functions: Vec::new(),
        reused: Vec::new(),
    }];
    let mut patch = build(&mut patcher, &mut entries)?;
    apply_patch(&mut patcher, &mut patch, image)?;
    let written = patch.writes.iter().map(|&(_, _, len)| len as u64).sum::<u64>()
        + ((patch.dynamics.0.len() + patch.dynamics.1.len()) * elf::RELA_BYTES) as u64
        + patch.fdes.len() as u64 * EH_HDR_ENTRY_BYTES;
    let trampolines = patch.trampolines.len();
    let mut state_edits = vec![old.header_edit(&patcher.header)];
    state_edits.extend(patch.state_edits);
    Ok(DeltaPatch {
        written,
        trampolines,
        state_edits,
    })
}
