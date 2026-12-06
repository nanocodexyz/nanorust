use crate::args::Options;
use crate::ehframe::{EhFrame, NONE as EH_NONE};
use crate::elf::{self, Sym, align_up, put_u32, put_u64};
use crate::image::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_DTPOFF32, R_X86_64_DTPOFF64, R_X86_64_GOTOFF64, R_X86_64_GOTPC32, R_X86_64_GOTPC64,
    R_X86_64_GOTPCREL, R_X86_64_GOTPCRELX, R_X86_64_GOTTPOFF, R_X86_64_NONE, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32,
    R_X86_64_RELATIVE, R_X86_64_REX_GOTPCRELX, R_X86_64_TLSGD, R_X86_64_TLSLD, R_X86_64_TPOFF32, Relaxation, relax, relaxation,
    relocation_bytes,
};
use crate::input::Object;
use crate::resolve::Linker;
use crate::state::{self, Header, InputRecord, State, SymbolRecord};
use crate::{FastMap, Files, Outcome, OutputFile};

const GOT_ENTRY_BYTES: u64 = 8;
const NOTE_DESC_OFFSET: usize = 16;
const BUILD_ID_BYTES: usize = 20;
const EH_HDR_HEADER_BYTES: u64 = 12;
const EH_HDR_ENTRY_BYTES: u64 = 8;
const EH_HDR_COUNT_OFFSET: usize = 8;
const TRAMPOLINE_BYTES: u64 = 5;
const OPCODE_JUMP: u8 = 0xe9;
const UNPLACED: u64 = u64::MAX;

#[derive(Clone, Copy)]
enum Resolved {
    Address(u64),
    Absolute(u64),
    Shared { plt: u64, dynsym: u32 },
    Zero,
}

type Dynamics = (Vec<(u64, u64, i64)>, Vec<(u64, u64, i64)>);
type InputChanges = (Vec<(state::Identity, u64)>, Vec<(usize, u32)>);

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
    fn apply(&self, kind: u32, addend: i64, site: Site, target: (Resolved, Option<SymbolRecord>), plan: &mut Dynamics) -> Option<()> {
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
                if shared && s == 0 {
                    return None;
                }
                write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                let local = matches!(resolved, Resolved::Address(_));
                match relaxation(kind, bytes, at as u64, local) {
                    Relaxation::None => {
                        let got = self.got(record?.got)?;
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
            R_X86_64_TLSGD => write_i32(bytes, at, self.got(record?.tls_gd)?.wrapping_add(a).wrapping_sub(p)),
            R_X86_64_TLSLD => write_i32(bytes, at, self.got(self.header.tls_ld)?.wrapping_add(a).wrapping_sub(p)),
            R_X86_64_GOTTPOFF => write_i32(bytes, at, self.got(record?.tp_off)?.wrapping_add(a).wrapping_sub(p)),
            R_X86_64_DTPOFF32 => write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(self.header.tls_start as i64)),
            R_X86_64_DTPOFF64 => {
                put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(self.header.tls_start as i64) as u64);
                Some(())
            }
            R_X86_64_TPOFF32 if !shared => write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(self.header.tp_base as i64)),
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
}

struct Changed<'a> {
    object: Object<'a>,
    record: state::ObjectRecord,
    path: String,
    live: Vec<bool>,
    addresses: Vec<u64>,
}

#[derive(Default)]
struct Patch {
    writes: Vec<(u64, Vec<u8>)>,
    dynamics: Dynamics,
    fdes: Vec<(u64, u64)>,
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

    fn got(&self, slot: u32) -> Option<i64> {
        if slot == state::NONE || slot >= self.header.got_slots {
            return None;
        }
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
            return Err("the growth region is full".to_string());
        }
        region[2] = offset + size;
        Ok(region[0] + offset)
    }

    fn resolve_global(
        &self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
        sym: &Sym,
        name: &[u8],
    ) -> Result<(Resolved, Option<SymbolRecord>), String> {
        let (base, version) = if sym.shndx == elf::SHN_UNDEF {
            split_version(name)
        } else {
            (name, &b""[..])
        };
        let record = self.record(base, version);
        if let Some(record) = record {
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
        owner: usize,
        index: u32,
    ) -> Result<(Resolved, Option<SymbolRecord>), String> {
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
                    entry.live[sym.shndx as usize]
                ));
            }
            return Ok((Resolved::Address(address.wrapping_add(sym.value)), None));
        }
        let name = entry.object.symbol_name(&sym);
        self.resolve_global(changed, definitions, &sym, name)
    }

    fn decide(&self, entry: &mut Changed) -> Result<(), String> {
        let object = &entry.object;
        let won: Vec<u64> = (entry.record.groups_first..entry.record.groups_first + entry.record.groups_count)
            .map(|index| self.state.group(index as usize))
            .collect();
        let count = object.sections.len();
        let mut discarded = vec![false; count];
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
                    if let Some(member) = discarded.get_mut(elf::u32_at(data, at) as usize) {
                        *member = true;
                    }
                }
            }
        }
        let mut live = vec![false; count];
        let mut work = Vec::new();
        for (section, header) in object.sections.iter().enumerate() {
            let alloc = header.flags & elf::SHF_ALLOC != 0 && !discarded[section] && header.kind != elf::SHT_GROUP;
            if !alloc || object.name_is(section as u32, b".eh_frame") {
                continue;
            }
            if matches!(header.kind, elf::SHT_INIT_ARRAY | elf::SHT_FINI_ARRAY | elf::SHT_PREINIT_ARRAY)
                || object.name_starts(section as u32, b".init_array")
                || object.name_starts(section as u32, b".fini_array")
            {
                return Err(format!("{} has constructors or destructors", entry.path));
            }
            if header.flags & elf::SHF_GNU_RETAIN != 0
                || header.kind == elf::SHT_NOTE
                || object.name_starts(section as u32, b".gcc_except_table")
            {
                live[section] = true;
                work.push(section as u32);
            }
        }
        for index in object.first_global..object.symbol_count() {
            let sym = object.symbol(index);
            if sym.regular()
                && !discarded[sym.shndx as usize]
                && !live[sym.shndx as usize]
                && object.sections[sym.shndx as usize].flags & elf::SHF_ALLOC != 0
            {
                live[sym.shndx as usize] = true;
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
                if local && sym.regular() && !discarded[sym.shndx as usize] && !live[sym.shndx as usize] {
                    live[sym.shndx as usize] = true;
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
        let mut anchored = vec![false; count];
        for index in object.first_global..object.symbol_count() {
            let sym = object.symbol(index);
            if !sym.regular() || !entry.live[sym.shndx as usize] {
                continue;
            }
            let header = object.sections[sym.shndx as usize];
            if header.flags & elf::SHF_EXECINSTR != 0 {
                continue;
            }
            let Some(record) = self.record(object.symbol_name(&sym), b"") else {
                continue;
            };
            if record.kind != state::SYMBOL_DEFINED {
                continue;
            }
            let start = record.value.wrapping_sub(sym.value);
            if header.size > record.slot as u64 + sym.value || start % header.align != 0 {
                return Err(format!(
                    "{} grew past its place",
                    String::from_utf8_lossy(object.section_name(sym.shndx))
                ));
            }
            if anchored[sym.shndx as usize] && addresses[sym.shndx as usize] != start {
                return Err("a data section's symbols moved apart".to_string());
            }
            anchored[sym.shndx as usize] = true;
            addresses[sym.shndx as usize] = start;
        }
        for section in 0..count {
            if !entry.live[section] || anchored[section] {
                continue;
            }
            let header = object.sections[section];
            if header.flags & elf::SHF_TLS != 0 {
                let name = state::hash_bytes(&[object.section_name(section as u32)]);
                let old = (entry.record.placed_first..entry.record.placed_first + entry.record.placed_count)
                    .filter_map(|index| self.state.placed(index as usize))
                    .find(|placed| placed.name == name)
                    .ok_or("a thread-local section is new")?;
                if header.size > old.slot || old.address % header.align != 0 {
                    return Err("a thread-local section grew".to_string());
                }
                addresses[section] = old.address;
                continue;
            }
            addresses[section] = self.grow(class_of(header.flags), header.size, header.align)?;
        }
        entry.addresses = addresses;
        Ok(())
    }

    fn relocate_section(
        &self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
        owner: usize,
        section: u32,
        patch: &mut Patch,
    ) -> Result<(), String> {
        let entry = &changed[owner];
        let object = &entry.object;
        let header = object.sections[section as usize];
        let address = entry.addresses[section as usize];
        if header.kind == elf::SHT_NOBITS {
            return Ok(());
        }
        let mut bytes = object.data(section).to_vec();
        let table = object.relocations(section);
        let writable = header.flags & elf::SHF_WRITE != 0;
        for index in 0..table.len() / elf::RELA_BYTES {
            let rela = elf::rela_at(table, index);
            if rela
                .offset
                .checked_add(relocation_bytes(rela.kind) as u64)
                .is_none_or(|end| end > header.size)
            {
                return Err(format!("{}: relocation outside its section", entry.path));
            }
            let target = self.resolve(changed, definitions, owner, rela.symbol)?;
            let site = Site {
                bytes: &mut bytes,
                at: rela.offset as usize,
                place: address + rela.offset,
                writable,
            };
            self.apply(rela.kind, rela.addend, site, target, &mut patch.dynamics)
                .ok_or_else(|| format!("{}: relocation {} cannot be patched", entry.path, rela.kind))?;
        }
        patch.writes.push((address, bytes));
        Ok(())
    }

    fn frames(
        &mut self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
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
                    && object.sections[target].flags & elf::SHF_EXECINSTR != 0;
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
        let mut buffer = vec![0u8; total as usize];
        let mut ignored: Dynamics = (Vec::new(), Vec::new());
        for frame in &frames {
            let data = object.data(frame.section);
            let table = object.relocations(frame.section);
            for item in frame.records.iter().filter(|item| item.live) {
                let at = item.output as usize;
                let input = item.input as usize;
                buffer[at..at + item.size as usize].copy_from_slice(&data[input..input + item.size as usize]);
                if item.cie != EH_NONE {
                    put_u32(&mut buffer, at + 4, item.output + 4 - frame.records[item.cie as usize].output);
                }
                for index in item.relocation_first..item.relocation_end {
                    let rela = elf::rela_at(table, index as usize);
                    let delta = (rela.offset - item.input as u64) as usize;
                    if rela.symbol >= object.symbol_count() || delta + relocation_bytes(rela.kind) > item.size as usize {
                        return Err(format!("{}: malformed .eh_frame relocation", entry.path));
                    }
                    let target = self.resolve(changed, definitions, owner, rela.symbol)?;
                    if item.cie != EH_NONE && index == item.relocation_first && delta == 8 {
                        let pc = match target.0 {
                            Resolved::Address(value) => value.wrapping_add(rela.addend as u64),
                            _ => return Err("an FDE covers code outside the patch".to_string()),
                        };
                        patch.fdes.push((pc, base + at as u64));
                    }
                    let site = Site {
                        bytes: &mut buffer,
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
        patch.writes.push((base, buffer));
        Ok(())
    }

    fn trampolines(&self, changed: &[Changed], patch: &mut Patch) -> Result<(), String> {
        if nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchSkipsTrampolines) {
            return Ok(());
        }
        for entry in changed {
            let object = &entry.object;
            for index in object.first_global..object.symbol_count() {
                let sym = object.symbol(index);
                if !sym.regular() || entry.addresses[sym.shndx as usize] == UNPLACED {
                    continue;
                }
                if object.sections[sym.shndx as usize].flags & elf::SHF_EXECINSTR == 0 {
                    continue;
                }
                let Some(record) = self.record(object.symbol_name(&sym), b"") else {
                    continue;
                };
                if record.kind != state::SYMBOL_DEFINED {
                    continue;
                }
                if (record.slot as u64) < TRAMPOLINE_BYTES {
                    return Err(format!(
                        "{} is too small for a trampoline",
                        String::from_utf8_lossy(object.symbol_name(&sym))
                    ));
                }
                let target = entry.addresses[sym.shndx as usize].wrapping_add(sym.value);
                let displacement = target as i64 - (record.value as i64 + TRAMPOLINE_BYTES as i64);
                let mut bytes = vec![OPCODE_JUMP, 0, 0, 0, 0];
                write_i32(&mut bytes, 1, displacement).ok_or("trampoline out of range")?;
                patch.writes.push((record.value, bytes));
            }
        }
        Ok(())
    }
}

pub fn state_path(output: &str) -> String {
    format!("{output}.nanorust-link")
}

fn changed_inputs(old: &State, linker: &Linker, files: &dyn Files) -> Result<InputChanges, String> {
    let checks = crate::par::map(linker.resolved.len(), |index| -> Option<(state::Identity, u64, bool)> {
        let input = &linker.resolved[index];
        let record = old.input(index);
        if input.kind != record.kind {
            return None;
        }
        let identity = files.identity(&input.path)?;
        if identity == record.identity {
            return Some((identity, record.hash, false));
        }
        if input.kind != state::INPUT_OBJECT {
            return None;
        }
        let hash = state::content_hash(files.read(&input.path)?);
        Some((identity, hash, hash != record.hash))
    });
    let mut changed = Vec::new();
    let mut identities = Vec::with_capacity(checks.len());
    for (index, check) in checks.into_iter().enumerate() {
        let (identity, hash, differs) =
            check.ok_or_else(|| format!("{} changed and is not an object of this link", linker.resolved[index].path))?;
        identities.push((identity, hash));
        if differs {
            let object = old.input(index).object;
            if object == state::NONE || object as usize >= old.object_count() {
                return Err(format!("{} is new to this link", linker.resolved[index].path));
            }
            changed.push((index, object));
        }
    }
    Ok((identities, changed))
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
    let mut patch = Patch::default();
    for owner in 0..changed.len() {
        for section in 0..changed[owner].object.sections.len() as u32 {
            if changed[owner].live[section as usize] {
                patcher.relocate_section(changed, &definitions, owner, section, &mut patch)?;
            }
        }
        patcher.frames(changed, &definitions, owner, &mut patch)?;
    }
    patcher.trampolines(changed, &mut patch)?;
    Ok(patch)
}

fn apply_patch(patcher: &mut Patcher, patch: &mut Patch, out: &mut [u8]) -> Result<(), String> {
    let header = &mut patcher.header;
    let new_entries = patch.dynamics.0.len() + patch.dynamics.1.len();
    if header.rela_used + new_entries as u64 > header.rela_capacity {
        return Err("no room for new dynamic relocations".to_string());
    }
    patch.fdes.sort_unstable();
    if header.eh_count + patch.fdes.len() as u64 > header.eh_capacity {
        return Err("no room for new unwind entries".to_string());
    }
    for (address, bytes) in &patch.writes {
        let start = *address as usize;
        if start.checked_add(bytes.len()).is_none_or(|end| end > out.len()) {
            return Err("a patch falls outside the output".to_string());
        }
    }
    for (address, bytes) in &patch.writes {
        let start = *address as usize;
        out[start..start + bytes.len()].copy_from_slice(bytes);
    }
    let mut index = header.rela_used as usize;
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
    }
    if header.eh_hdr != 0 && !patch.fdes.is_empty() {
        let hdr = header.eh_hdr as usize;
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
        let id = crate::image::parallel_digest(out);
        out[at..at + BUILD_ID_BYTES].copy_from_slice(&id);
    }
    Ok(())
}

pub fn try_patch(arguments: &[String], options: &Options, files: &dyn Files, output: &mut dyn OutputFile) -> Result<Outcome, String> {
    let bytes = files
        .read(&output.state_path(&options.output))
        .ok_or("no state from a previous link")?;
    let old = State::parse(bytes).ok_or("state from a previous link is unreadable")?;
    if old.header.fingerprint != state::fingerprint(arguments) {
        return Err("link arguments changed".to_string());
    }
    if output.identity(&options.output) != Some(old.output_identity) || old.output_identity[0] != old.header.output_bytes {
        return Err("the output changed since the last link".to_string());
    }
    let mut linker = Linker::new(options, files);
    linker.resolve_only = true;
    linker.expand_inputs().map_err(|error| error.to_string())?;
    if linker.resolved.len() != old.input_count() {
        return Err("the input list changed".to_string());
    }
    let (identities, changed) = changed_inputs(&old, &linker, files)?;
    let mut written = 0u64;
    let mut patcher = Patcher {
        state: &old,
        header: old.header,
    };
    if !changed.is_empty() {
        let mut entries = Vec::with_capacity(changed.len());
        for &(index, object) in &changed {
            let path = linker.resolved[index].path.clone();
            let bytes = files.read(&path).ok_or_else(|| format!("{path} is unreadable"))?;
            let parsed = Object::parse(0, bytes).map_err(|what| format!("{path}: {what}"))?;
            entries.push(Changed {
                object: parsed,
                record: old.object(object as usize),
                path,
                live: Vec::new(),
                addresses: Vec::new(),
            });
        }
        let mut patch = build(&mut patcher, &mut entries)?;
        let out = output
            .existing(&options.output, old.header.output_bytes)
            .ok_or("the output cannot be opened for patching")?;
        apply_patch(&mut patcher, &mut patch, out)?;
        written = patch.writes.iter().map(|(_, bytes)| bytes.len() as u64).sum::<u64>()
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
    let bytes = old.rewrite(&patcher.header, &inputs);
    Ok(Outcome::Patched {
        path: options.output.clone(),
        changed: changed.len(),
        written,
        state: bytes,
    })
}
