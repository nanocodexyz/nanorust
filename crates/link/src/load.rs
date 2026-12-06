use crate::elf::{self, align_up, put_u32, put_u64};
use crate::image::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_GOTPCREL, R_X86_64_GOTPCRELX, R_X86_64_NONE, R_X86_64_PC32, R_X86_64_PC64,
    R_X86_64_PLT32, R_X86_64_REX_GOTPCRELX, relocation_bytes,
};
use crate::input::Object;
use crate::{FastMap, FastSet, LinkError};

const STUB_BYTES: u64 = 16;
const SLOT_BYTES: u64 = 8;
const PAGE_BYTES: u64 = 4096;
const OPCODE_GROUP5: u8 = 0xff;
const MODRM_JUMP_RIP: u8 = 0x25;
const FILL_CODE: u8 = 0xcc;

pub struct Loaded {
    pub symbols: Vec<(Vec<u8>, u64)>,
    pub eh_frames: Vec<(u64, u64)>,
    pub used_bytes: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Place {
    Section { object: u32, section: u32, offset: u64 },
    External(u64),
    Absolute(u64),
    Zero,
}

struct Loader<'a> {
    objects: Vec<Object<'a>>,
    names: Vec<String>,
    addresses: Vec<Vec<u64>>,
    globals: FastMap<&'a [u8], (u32, u32)>,
    externals: FastMap<&'a [u8], u64>,
    slots: FastMap<Place, u64>,
    stubs: FastMap<u64, u64>,
}

fn class_of(flags: u64) -> u8 {
    if flags & elf::SHF_EXECINSTR != 0 {
        0
    } else if flags & elf::SHF_WRITE == 0 {
        1
    } else {
        2
    }
}

fn malformed(name: &str, what: &str) -> LinkError {
    LinkError::Malformed {
        file: name.to_string(),
        what: what.to_string(),
    }
}

impl<'a> Loader<'a> {
    fn place(&self, object: u32, index: u32) -> Place {
        let file = &self.objects[object as usize];
        if index == 0 {
            return Place::Zero;
        }
        let sym = file.symbol(index);
        let local = index < file.first_global || sym.binding() == elf::STB_LOCAL;
        if local || sym.shndx != elf::SHN_UNDEF {
            return if sym.shndx == elf::SHN_ABS {
                Place::Absolute(sym.value)
            } else if sym.regular() {
                Place::Section {
                    object,
                    section: sym.shndx,
                    offset: sym.value,
                }
            } else {
                Place::Zero
            };
        }
        let name = file.symbol_name(&sym);
        if let Some(&(owner, at)) = self.globals.get(name) {
            let definition = self.objects[owner as usize].symbol(at);
            if definition.shndx == elf::SHN_ABS {
                return Place::Absolute(definition.value);
            }
            return Place::Section {
                object: owner,
                section: definition.shndx,
                offset: definition.value,
            };
        }
        self.externals.get(name).map_or(Place::Zero, |&address| Place::External(address))
    }

    fn address(&self, place: Place) -> u64 {
        match place {
            Place::Section { object, section, offset } => self.addresses[object as usize][section as usize].wrapping_add(offset),
            Place::External(address) | Place::Absolute(address) => address,
            Place::Zero => 0,
        }
    }

    fn define(&mut self, discarded: &[Vec<bool>]) -> Result<(), LinkError> {
        for (object_index, object) in self.objects.iter().enumerate() {
            for index in object.first_global..object.symbol_count() {
                let sym = object.symbol(index);
                if sym.binding() == elf::STB_LOCAL || sym.shndx == elf::SHN_UNDEF || sym.shndx == elf::SHN_COMMON {
                    continue;
                }
                if sym.regular() && discarded[object_index][sym.shndx as usize] {
                    continue;
                }
                let name = object.symbol_name(&sym);
                match self.globals.get(name) {
                    Some(&(owner, at)) if !self.objects[owner as usize].symbol(at).weak() && !sym.weak() => {
                        return Err(LinkError::Duplicate(format!(
                            "{} in {}",
                            String::from_utf8_lossy(name),
                            self.names[object_index]
                        )));
                    }
                    Some(&(owner, at)) if !self.objects[owner as usize].symbol(at).weak() || sym.weak() => {}
                    _ => {
                        self.globals.insert(name, (object_index as u32, index));
                    }
                }
            }
        }
        Ok(())
    }

    fn discard_groups(&self) -> Vec<Vec<bool>> {
        let mut winners: FastSet<&'a [u8]> = FastSet::default();
        let mut discarded: Vec<Vec<bool>> = self.objects.iter().map(|object| vec![false; object.sections.len()]).collect();
        for (object_index, object) in self.objects.iter().enumerate() {
            for section in 0..object.sections.len() as u32 {
                let header = object.sections[section as usize];
                let data = object.data(section);
                if header.kind != elf::SHT_GROUP
                    || data.len() < 4
                    || elf::u32_at(data, 0) & elf::GRP_COMDAT == 0
                    || header.info >= object.symbol_count()
                {
                    continue;
                }
                if winners.insert(object.symbol_name(&object.symbol(header.info))) {
                    continue;
                }
                for at in (4..data.len() - data.len() % 4).step_by(4) {
                    if let Some(member) = discarded[object_index].get_mut(elf::u32_at(data, at) as usize) {
                        *member = true;
                    }
                }
            }
        }
        discarded
    }

    fn scan(
        &mut self,
        resolve: &mut dyn FnMut(&[u8]) -> Option<u64>,
        discarded: &[Vec<bool>],
    ) -> Result<(Vec<Place>, Vec<u64>), LinkError> {
        let mut slot_targets = Vec::new();
        let mut stub_targets = Vec::new();
        let mut seen_slots: FastSet<Place> = FastSet::default();
        let mut seen_stubs: FastSet<u64> = FastSet::default();
        for object_index in 0..self.objects.len() {
            for section in 0..self.objects[object_index].sections.len() as u32 {
                let header = self.objects[object_index].sections[section as usize];
                if header.flags & elf::SHF_ALLOC == 0 || discarded[object_index][section as usize] {
                    continue;
                }
                let file = &self.objects[object_index];
                let table = file.relocations(section);
                for index in 0..table.len() / elf::RELA_BYTES {
                    let rela = elf::rela_at(table, index);
                    if rela.symbol >= file.symbol_count() {
                        return Err(malformed(&self.names[object_index], "relocation symbol out of range"));
                    }
                    let sym = file.symbol(rela.symbol);
                    let local = rela.symbol < file.first_global || sym.binding() == elf::STB_LOCAL;
                    if !local && sym.shndx == elf::SHN_UNDEF {
                        let name = file.symbol_name(&sym);
                        if !self.globals.contains_key(name) && !self.externals.contains_key(name) {
                            match resolve(name) {
                                Some(address) => {
                                    self.externals.insert(name, address);
                                }
                                None if sym.weak() => {}
                                None => return Err(LinkError::Undefined(vec![String::from_utf8_lossy(name).into_owned()])),
                            }
                        }
                    }
                    let place = self.place(object_index as u32, rela.symbol);
                    match rela.kind {
                        R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX if seen_slots.insert(place) => {
                            slot_targets.push(place)
                        }
                        R_X86_64_PC32 | R_X86_64_PLT32 => {
                            if let Place::External(address) = place
                                && seen_stubs.insert(address)
                            {
                                stub_targets.push(address);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        for &target in &stub_targets {
            if seen_slots.insert(Place::External(target)) {
                slot_targets.push(Place::External(target));
            }
        }
        Ok((slot_targets, stub_targets))
    }

    fn relocate(&self, object: u32, section: u32, bytes: &mut [u8], base: u64) -> Result<(), LinkError> {
        let file = &self.objects[object as usize];
        let table = file.relocations(section);
        let size = file.sections[section as usize].size;
        for index in 0..table.len() / elf::RELA_BYTES {
            let rela = elf::rela_at(table, index);
            if rela
                .offset
                .checked_add(relocation_bytes(rela.kind) as u64)
                .is_none_or(|end| end > size)
            {
                return Err(malformed(&self.names[object as usize], "relocation outside its section"));
            }
            let place = self.place(object, rela.symbol);
            let s = self.address(place) as i64;
            let a = rela.addend;
            let p = (base + rela.offset) as i64;
            let at = rela.offset as usize;
            let far = |value: i64| value < i32::MIN as i64 || value > i32::MAX as i64;
            let overflow = || LinkError::Overflow(format!("relocation {} in {} out of range", rela.kind, self.names[object as usize]));
            match rela.kind {
                R_X86_64_NONE => {}
                R_X86_64_64 => put_u64(bytes, at, s.wrapping_add(a) as u64),
                R_X86_64_PC64 => put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(p) as u64),
                R_X86_64_PC32 | R_X86_64_PLT32 => {
                    let mut value = s.wrapping_add(a).wrapping_sub(p);
                    if let Place::External(address) = place
                        && let Some(&stub) = self.stubs.get(&address)
                        && far(value)
                    {
                        value = (stub as i64).wrapping_add(a).wrapping_sub(p);
                    }
                    if far(value) {
                        return Err(overflow());
                    }
                    put_u32(bytes, at, value as i32 as u32);
                }
                R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                    let slot = self.slots.get(&place).copied().ok_or_else(overflow)?;
                    let value = (slot as i64).wrapping_add(a).wrapping_sub(p);
                    if far(value) {
                        return Err(overflow());
                    }
                    put_u32(bytes, at, value as i32 as u32);
                }
                R_X86_64_32 => put_u32(bytes, at, u32::try_from(s.wrapping_add(a)).map_err(|_| overflow())?),
                R_X86_64_32S => {
                    let value = s.wrapping_add(a);
                    if far(value) {
                        return Err(overflow());
                    }
                    put_u32(bytes, at, value as i32 as u32);
                }
                other => return Err(LinkError::Unsupported(format!("relocation type {other} in the in-memory loader"))),
            }
        }
        Ok(())
    }
}

const TRAMPOLINE_BYTES: usize = 5;
const OPCODE_JUMP: u8 = 0xe9;

pub fn redirect(memory: &mut [u8], base: u64, from: u64, to: u64) -> Result<(), LinkError> {
    let at = from
        .checked_sub(base)
        .ok_or_else(|| LinkError::Overflow("redirect source below the region".to_string()))? as usize;
    if at + TRAMPOLINE_BYTES > memory.len() {
        return Err(LinkError::Overflow("redirect source outside the region".to_string()));
    }
    let displacement = to as i64 - (from as i64 + TRAMPOLINE_BYTES as i64);
    if displacement < i32::MIN as i64 || displacement > i32::MAX as i64 {
        return Err(LinkError::Overflow("redirect target out of range".to_string()));
    }
    memory[at] = OPCODE_JUMP;
    put_u32(memory, at + 1, displacement as i32 as u32);
    Ok(())
}

pub fn load_objects(
    objects: &[(&str, &[u8])],
    base: u64,
    memory: &mut [u8],
    resolve: &mut dyn FnMut(&[u8]) -> Option<u64>,
) -> Result<Loaded, LinkError> {
    load_objects_from(objects, base, 0, memory, resolve)
}

pub fn load_objects_from(
    objects: &[(&str, &[u8])],
    base: u64,
    start: u64,
    memory: &mut [u8],
    resolve: &mut dyn FnMut(&[u8]) -> Option<u64>,
) -> Result<Loaded, LinkError> {
    let mut loader = Loader {
        objects: Vec::with_capacity(objects.len()),
        names: Vec::with_capacity(objects.len()),
        addresses: Vec::new(),
        globals: FastMap::default(),
        externals: FastMap::default(),
        slots: FastMap::default(),
        stubs: FastMap::default(),
    };
    for (index, (name, bytes)) in objects.iter().enumerate() {
        let object = Object::parse(index as u32, bytes).map_err(|what| malformed(name, what))?;
        if object.machine != elf::EM_X86_64 {
            return Err(LinkError::Unsupported(format!("{name} is not an x86-64 object")));
        }
        loader.objects.push(object);
        loader.names.push(name.to_string());
    }
    let discarded = loader.discard_groups();
    loader.define(&discarded)?;
    let (slot_targets, stub_targets) = loader.scan(resolve, &discarded)?;
    let mut cursor = start;
    loader.addresses = loader.objects.iter().map(|object| vec![u64::MAX; object.sections.len()]).collect();
    let mut eh_frames = Vec::new();
    for class in 0..3u8 {
        cursor = align_up(cursor, PAGE_BYTES);
        for (object_index, object) in loader.objects.iter().enumerate() {
            for (section, header) in object.sections.iter().enumerate() {
                if header.flags & elf::SHF_ALLOC == 0
                    || discarded[object_index][section]
                    || class_of(header.flags) != class
                    || header.flags & elf::SHF_TLS != 0
                {
                    continue;
                }
                cursor = align_up(cursor, header.align);
                loader.addresses[object_index][section] = base + cursor;
                if object.name_is(section as u32, b".eh_frame") {
                    eh_frames.push((base + cursor, header.size));
                }
                cursor += header.size;
            }
        }
        if class == 0 {
            cursor = align_up(cursor, STUB_BYTES);
            for &target in &stub_targets {
                loader.stubs.insert(target, base + cursor);
                cursor += STUB_BYTES;
            }
        }
        if class == 1 {
            cursor = align_up(cursor, SLOT_BYTES);
            for &target in &slot_targets {
                loader.slots.insert(target, base + cursor);
                cursor += SLOT_BYTES;
            }
        }
    }
    if cursor > memory.len() as u64 {
        return Err(LinkError::Overflow(format!(
            "in-memory image needs {cursor} bytes, the region has {}",
            memory.len()
        )));
    }
    for (object_index, object) in loader.objects.iter().enumerate() {
        if object
            .sections
            .iter()
            .any(|header| header.flags & elf::SHF_TLS != 0 && header.flags & elf::SHF_ALLOC != 0 && header.size > 0)
        {
            return Err(LinkError::Unsupported(format!(
                "thread-local data in {} (in-memory loader)",
                loader.names[object_index]
            )));
        }
    }
    for (object_index, object) in loader.objects.iter().enumerate() {
        for (section, header) in object.sections.iter().enumerate() {
            let address = loader.addresses[object_index][section];
            if address == u64::MAX || header.kind == elf::SHT_NOBITS {
                continue;
            }
            let start = (address - base) as usize;
            let bytes = &mut memory[start..start + header.size as usize];
            bytes.copy_from_slice(object.data(section as u32));
            loader.relocate(object_index as u32, section as u32, bytes, address)?;
        }
    }
    for (&target, &slot) in &loader.slots {
        put_u64(memory, (slot - base) as usize, loader.address(target));
    }
    for (&target, &stub) in &loader.stubs {
        let at = (stub - base) as usize;
        let slot = loader.slots[&Place::External(target)];
        memory[at..at + STUB_BYTES as usize].fill(FILL_CODE);
        memory[at] = OPCODE_GROUP5;
        memory[at + 1] = MODRM_JUMP_RIP;
        put_u32(memory, at + 2, (slot as i64 - (stub as i64 + 6)) as i32 as u32);
    }
    let mut symbols: Vec<(Vec<u8>, u64)> = loader
        .globals
        .iter()
        .map(|(&name, &(object, index))| {
            let sym = loader.objects[object as usize].symbol(index);
            (
                name.to_vec(),
                loader
                    .address(loader.place(object, index))
                    .max(if sym.shndx == elf::SHN_ABS { sym.value } else { 0 }),
            )
        })
        .collect();
    symbols.sort();
    Ok(Loaded {
        symbols,
        eh_frames,
        used_bytes: cursor,
    })
}
