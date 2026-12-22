use crate::elf::{self, align_up, put_u32, put_u64};
use crate::image::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_GLOB_DAT, R_X86_64_GOTPCREL, R_X86_64_GOTPCRELX, R_X86_64_NONE, R_X86_64_PC32,
    R_X86_64_PC64, R_X86_64_PLT32, R_X86_64_RELATIVE, R_X86_64_REX_GOTPCRELX, relocation_bytes,
};
use crate::input::Object;
use crate::{FastMap, FastSet, LinkError};
use nanorust_index::DenseBitSet;
use std::collections::BTreeMap;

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
    preserved: FastMap<&'a [u8], u64>,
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
        if !local && sym.kind() != elf::STT_FUNC {
            let name = file.symbol_name(&sym);
            if let Some(&existing) = self.preserved.get(name) {
                return Place::External(existing);
            }
        }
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

    fn define(&mut self, discarded: &[DenseBitSet<usize>]) -> Result<(), LinkError> {
        for (object_index, object) in self.objects.iter().enumerate() {
            let local_end = object.first_global.min(object.symbol_count());
            for index in 1..local_end {
                let sym = object.symbol(index);
                if sym.shndx == elf::SHN_UNDEF || sym.shndx == elf::SHN_COMMON {
                    continue;
                }
                if sym.regular() && discarded[object_index].contains(sym.shndx as usize) {
                    continue;
                }
                let name = object.symbol_name(&sym);
                if name.starts_with(b"__nr_oc_") {
                    self.globals.entry(name).or_insert((object_index as u32, index));
                }
            }
            for index in object.first_global..object.symbol_count() {
                let sym = object.symbol(index);
                if sym.binding() == elf::STB_LOCAL || sym.shndx == elf::SHN_UNDEF || sym.shndx == elf::SHN_COMMON {
                    continue;
                }
                if sym.regular() && discarded[object_index].contains(sym.shndx as usize) {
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

    fn discard_groups(&self) -> Vec<DenseBitSet<usize>> {
        let mut winners: FastSet<&'a [u8]> = FastSet::default();
        let mut discarded: Vec<DenseBitSet<usize>> = self
            .objects
            .iter()
            .map(|object| DenseBitSet::new_empty(object.sections.len()))
            .collect();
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
                    let member = elf::u32_at(data, at) as usize;
                    if member < discarded[object_index].domain_size() {
                        discarded[object_index].insert(member);
                    }
                }
            }
        }
        discarded
    }

    fn scan(
        &mut self,
        resolve: &mut dyn FnMut(&[u8]) -> Option<u64>,
        discarded: &[DenseBitSet<usize>],
    ) -> Result<(Vec<Place>, Vec<u64>), LinkError> {
        let mut slot_targets = Vec::new();
        let mut stub_targets = Vec::new();
        let mut seen_slots: FastSet<Place> = FastSet::default();
        let mut seen_stubs: FastSet<u64> = FastSet::default();
        for object_index in 0..self.objects.len() {
            for section in 0..self.objects[object_index].sections.len() as u32 {
                let header = self.objects[object_index].sections[section as usize];
                if header.flags & elf::SHF_ALLOC == 0 || discarded[object_index].contains(section as usize) {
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

const R_X86_64_JUMP_SLOT: u32 = 7;

pub fn load_objects_from(
    objects: &[(&str, &[u8])],
    base: u64,
    start: u64,
    memory: &mut [u8],
    resolve: &mut dyn FnMut(&[u8]) -> Option<u64>,
) -> Result<Loaded, LinkError> {
    load_objects_inner(objects, base, start, memory, None, resolve)
}

fn load_objects_inner<'a>(
    objects: &[(&str, &'a [u8])],
    base: u64,
    start: u64,
    memory: &mut [u8],
    preserved_data: Option<&BTreeMap<Vec<u8>, u64>>,
    resolve: &mut dyn FnMut(&[u8]) -> Option<u64>,
) -> Result<Loaded, LinkError> {
    let mut loader = Loader {
        objects: Vec::with_capacity(objects.len()),
        names: Vec::with_capacity(objects.len()),
        addresses: Vec::new(),
        globals: FastMap::default(),
        externals: FastMap::default(),
        preserved: FastMap::default(),
        slots: FastMap::default(),
        stubs: FastMap::default(),
    };
    let weights: Vec<u64> = objects.iter().map(|(_, bytes)| bytes.len() as u64).collect();
    let parsed: Vec<Result<Object<'a>, LinkError>> = crate::par::map_work_steal_lpt(&weights, |index| {
        let (name, bytes) = &objects[index];
        let object = Object::parse(index as u32, bytes).map_err(|what| malformed(name, what))?;
        if object.machine != elf::EM_X86_64 {
            return Err(LinkError::Unsupported(format!("{name} is not an x86-64 object")));
        }
        Ok(object)
    });
    for (index, item) in parsed.into_iter().enumerate() {
        loader.objects.push(item?);
        loader.names.push(objects[index].0.to_string());
    }
    let discarded = loader.discard_groups();
    loader.define(&discarded)?;
    if let Some(preserved) = preserved_data {
        for (&name, &(owner, index)) in &loader.globals {
            let sym = loader.objects[owner as usize].symbol(index);
            if sym.kind() != elf::STT_FUNC
                && let Some(&existing) = preserved.get(name)
            {
                loader.preserved.insert(name, existing);
            }
        }
    }
    let (slot_targets, stub_targets) = loader.scan(resolve, &discarded)?;
    let mut cursor = start;
    loader.addresses = loader.objects.iter().map(|object| vec![u64::MAX; object.sections.len()]).collect();
    let mut eh_frames = Vec::new();
    for class in 0..3u8 {
        cursor = align_up(cursor, PAGE_BYTES);
        for (object_index, object) in loader.objects.iter().enumerate() {
            for (section, header) in object.sections.iter().enumerate() {
                if header.flags & elf::SHF_ALLOC == 0
                    || discarded[object_index].contains(section)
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

fn lookup_sorted(symbols: &[(Vec<u8>, u64)], name: &[u8]) -> Option<u64> {
    if let Ok(index) = symbols.binary_search_by(|(key, _)| key.as_slice().cmp(name)) {
        return Some(symbols[index].1);
    }
    symbols.iter().find(|(key, _)| key.as_slice() == name).map(|(_, addr)| *addr)
}

fn write_direct_stub(memory: &mut [u8], offset: u64, target: u64) -> Result<(), LinkError> {
    let end = (offset + STUB_BYTES) as usize;
    if end > memory.len() {
        return Err(LinkError::Overflow("loaded image exceeds mapped region".to_string()));
    }
    let at = offset as usize;
    memory[at..at + 6].copy_from_slice(&[OPCODE_GROUP5, MODRM_JUMP_RIP, 0x00, 0x00, 0x00, 0x00]);
    put_u64(memory, at + 6, target);
    memory[at + 14..at + 16].fill(FILL_CODE);
    Ok(())
}

impl Loaded {
    pub fn from_premapped(mut symbols: Vec<(Vec<u8>, u64)>, used_bytes: u64) -> Loaded {
        symbols.sort_by(|a, b| a.0.cmp(&b.0));
        symbols.dedup_by(|a, b| a.0 == b.0);
        Loaded {
            symbols,
            eh_frames: Vec::new(),
            used_bytes,
        }
    }

    pub fn from_image(
        image: &[u8],
        base: u64,
        memory: &mut [u8],
        resolve: &mut dyn FnMut(&[u8]) -> Option<u64>,
    ) -> Result<Loaded, LinkError> {
        if image.len() < elf::EHDR_BYTES || !elf::is_elf(image) {
            return Err(malformed("<image>", "truncated ELF header"));
        }
        if image[4] != 2 || image[5] != 1 {
            return Err(malformed("<image>", "not a little-endian ELF64 image"));
        }
        let kind = elf::u16_at(image, 16);
        let machine = elf::u16_at(image, 18);
        if machine != elf::EM_X86_64 {
            return Err(LinkError::Unsupported("image is not x86-64".to_string()));
        }
        if kind != elf::ET_DYN && kind != 2 {
            return Err(LinkError::Unsupported("image is not an ELF executable or PIE".to_string()));
        }
        let phoff = elf::u64_at(image, 32) as usize;
        let phentsize = elf::u16_at(image, 54) as usize;
        let phnum = elf::u16_at(image, 56) as usize;
        if phentsize < elf::PHDR_BYTES || phoff.checked_add(phentsize * phnum).is_none_or(|end| end > image.len()) {
            return Err(malformed("<image>", "program header table out of bounds"));
        }
        let mut min_vaddr = u64::MAX;
        let mut max_vaddr = 0u64;
        let mut loads = Vec::new();
        for index in 0..phnum {
            let at = phoff + index * phentsize;
            if elf::u32_at(image, at) != elf::PT_LOAD {
                continue;
            }
            let p_offset = elf::u64_at(image, at + 8);
            let p_vaddr = elf::u64_at(image, at + 16);
            let p_filesz = elf::u64_at(image, at + 32);
            let p_memsz = elf::u64_at(image, at + 40);
            if p_filesz > p_memsz || p_offset.checked_add(p_filesz).is_none_or(|end| end > image.len() as u64) {
                return Err(malformed("<image>", "PT_LOAD segment out of bounds"));
            }
            min_vaddr = min_vaddr.min(p_vaddr & !(PAGE_BYTES - 1));
            let seg_end = p_vaddr
                .checked_add(p_memsz)
                .ok_or_else(|| LinkError::Overflow("PT_LOAD address overflow".to_string()))?;
            max_vaddr = max_vaddr.max(seg_end);
            loads.push((p_offset, p_vaddr, p_filesz));
        }
        if loads.is_empty() {
            return Err(malformed("<image>", "image has no PT_LOAD segments"));
        }
        let span = align_up(max_vaddr - min_vaddr, PAGE_BYTES);
        if span > memory.len() as u64 {
            return Err(LinkError::Overflow(format!(
                "in-memory image needs {span} bytes, the region has {}",
                memory.len()
            )));
        }
        memory[..span as usize].fill(0);
        for (p_offset, p_vaddr, p_filesz) in loads {
            let dst = (p_vaddr - min_vaddr) as usize;
            let src = p_offset as usize;
            let len = p_filesz as usize;
            memory[dst..dst + len].copy_from_slice(&image[src..src + len]);
        }

        let header = elf::header(image).map_err(|what| malformed("<image>", what))?;
        let shoff = elf::u64_at(image, 40) as usize;
        let shstrtab = header
            .sections
            .get(header.shstrndx as usize)
            .map(|section| elf::section_data(image, section))
            .unwrap_or(&[]);

        let mut sym_map: BTreeMap<Vec<u8>, u64> = BTreeMap::new();
        let mut eh_frames = Vec::new();
        for (index, section) in header.sections.iter().enumerate() {
            let name = elf::cstr(shstrtab, section.name as usize).unwrap_or(b"");
            if name == b".eh_frame" && section.size > 0 && shoff > 0 {
                let sh_addr = elf::u64_at(image, shoff + index * elf::SHDR_BYTES + 16);
                if sh_addr >= min_vaddr {
                    eh_frames.push((base + (sh_addr - min_vaddr), section.size));
                }
            }
            if !matches!(section.kind, elf::SHT_SYMTAB | elf::SHT_DYNSYM) {
                continue;
            }
            let Some(str_section) = header.sections.get(section.link as usize) else {
                continue;
            };
            let table = elf::section_data(image, section);
            let strings = elf::section_data(image, str_section);
            for sym_index in 1..table.len() / elf::SYM_BYTES {
                let sym = elf::sym_at(table, &[], sym_index);
                if !sym.regular() || sym.value < min_vaddr {
                    continue;
                }
                if !matches!(sym.kind(), elf::STT_FUNC | elf::STT_OBJECT | elf::STT_NOTYPE) {
                    continue;
                }
                let Some(sym_name) = elf::cstr(strings, sym.name as usize) else {
                    continue;
                };
                if sym_name.is_empty() {
                    continue;
                }
                let addr = base + (sym.value - min_vaddr);
                if section.kind == elf::SHT_SYMTAB {
                    sym_map.insert(sym_name.to_vec(), addr);
                } else {
                    sym_map.entry(sym_name.to_vec()).or_insert(addr);
                }
            }
        }

        for section in &header.sections {
            if section.kind != elf::SHT_RELA || section.flags & elf::SHF_ALLOC == 0 {
                continue;
            }
            let table = elf::section_data(image, section);
            let sym_section = header.sections.get(section.link as usize);
            let str_section = sym_section.and_then(|s| header.sections.get(s.link as usize));
            let sym_table = sym_section.map(|s| elf::section_data(image, s)).unwrap_or(&[]);
            let str_table = str_section.map(|s| elf::section_data(image, s)).unwrap_or(&[]);
            for index in 0..table.len() / elf::RELA_BYTES {
                let rela = elf::rela_at(table, index);
                if rela.offset < min_vaddr {
                    continue;
                }
                let at = (rela.offset - min_vaddr) as usize;
                if at + 8 > span as usize {
                    return Err(LinkError::Overflow("image relocation out of bounds".to_string()));
                }
                match rela.kind {
                    R_X86_64_NONE => {}
                    R_X86_64_RELATIVE => {
                        let target = base.wrapping_add((rela.addend as u64).wrapping_sub(min_vaddr));
                        put_u64(memory, at, target);
                    }
                    R_X86_64_GLOB_DAT | R_X86_64_JUMP_SLOT | R_X86_64_64 => {
                        let sym = elf::sym_at(sym_table, &[], rela.symbol as usize);
                        let sym_name = elf::cstr(str_table, sym.name as usize).unwrap_or(b"");
                        let addr = if let Some(&existing) = sym_map.get(sym_name) {
                            existing
                        } else if let Some(resolved) = resolve(sym_name) {
                            resolved
                        } else if sym.weak() {
                            0
                        } else {
                            return Err(LinkError::Undefined(vec![String::from_utf8_lossy(sym_name).into_owned()]));
                        };
                        let value = if rela.kind == R_X86_64_64 {
                            addr.wrapping_add(rela.addend as u64)
                        } else {
                            addr
                        };
                        put_u64(memory, at, value);
                    }
                    other => {
                        return Err(LinkError::Unsupported(format!("image dynamic relocation {other}")));
                    }
                }
            }
        }

        let symbols = sym_map.into_iter().collect();
        Ok(Loaded {
            symbols,
            eh_frames,
            used_bytes: span,
        })
    }

    pub fn symbol(&self, name: &[u8]) -> Option<u64> {
        lookup_sorted(&self.symbols, name)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn patch_function(
        &mut self,
        base: u64,
        memory: &mut [u8],
        name: &[u8],
        code: &[u8],
        align: u64,
        relocs: &[(u64, u32, &[u8], i64)],
        resolve: &mut dyn FnMut(&[u8]) -> Option<u64>,
    ) -> Result<u64, LinkError> {
        let placed = self.patch_functions(base, memory, &[(name, code, align, relocs)], resolve)?;
        Ok(placed[0])
    }

    #[allow(clippy::type_complexity)]
    pub fn patch_functions(
        &mut self,
        base: u64,
        memory: &mut [u8],
        functions: &[(&[u8], &[u8], u64, &[(u64, u32, &[u8], i64)])],
        resolve: &mut dyn FnMut(&[u8]) -> Option<u64>,
    ) -> Result<Vec<u64>, LinkError> {
        let mut cursor = self.used_bytes;
        let mut placements = Vec::with_capacity(functions.len());
        let mut batch: BTreeMap<&[u8], u64> = BTreeMap::new();
        for &(name, code, align, _) in functions {
            let align = align.max(16);
            if !align.is_power_of_two() {
                return Err(malformed(
                    &String::from_utf8_lossy(name),
                    "function alignment is not a power of two",
                ));
            }
            cursor = align_up(cursor, align);
            let end = cursor
                .checked_add(code.len() as u64)
                .ok_or_else(|| LinkError::Overflow("patched function exceeds address space".to_string()))?;
            if end > memory.len() as u64 {
                return Err(LinkError::Overflow("loaded image exceeds mapped region".to_string()));
            }
            memory[cursor as usize..end as usize].copy_from_slice(code);
            let addr = base + cursor;
            placements.push((cursor, addr));
            batch.insert(name, addr);
            cursor = end;
        }

        let mut got_slots: BTreeMap<Vec<u8>, u64> = BTreeMap::new();
        let mut plt_stubs: BTreeMap<Vec<u8>, u64> = BTreeMap::new();
        let mut resolved_ext: BTreeMap<Vec<u8>, u64> = BTreeMap::new();

        for (index, &(name, code, _, relocs)) in functions.iter().enumerate() {
            let (fn_offset, fn_addr) = placements[index];
            for &(reloc_offset, kind, target_name, addend) in relocs {
                if kind == R_X86_64_NONE {
                    continue;
                }
                if reloc_offset >= code.len() as u64 {
                    return Err(LinkError::Overflow(format!(
                        "relocation offset out of bounds in {}",
                        String::from_utf8_lossy(name)
                    )));
                }
                let target = if let Some(&addr) = batch.get(target_name) {
                    addr
                } else if let Some(addr) = self.symbol(target_name) {
                    addr
                } else if let Some(&addr) = resolved_ext.get(target_name) {
                    addr
                } else if let Some(addr) = resolve(target_name) {
                    resolved_ext.insert(target_name.to_vec(), addr);
                    addr
                } else {
                    return Err(LinkError::Undefined(vec![String::from_utf8_lossy(target_name).into_owned()]));
                };

                let at = (fn_offset + reloc_offset) as usize;
                let place = fn_addr + reloc_offset;
                match kind {
                    R_X86_64_64 => {
                        put_u64(memory, at, target.wrapping_add(addend as u64));
                    }
                    R_X86_64_PC64 => {
                        put_u64(memory, at, target.wrapping_add(addend as u64).wrapping_sub(place));
                    }
                    R_X86_64_PC32 | R_X86_64_PLT32 => {
                        let destination = if i32::try_from(target as i128 + addend as i128 - place as i128).is_ok() {
                            target
                        } else if let Some(&stub) = plt_stubs.get(target_name) {
                            stub
                        } else {
                            cursor = align_up(cursor, 16);
                            write_direct_stub(memory, cursor, target)?;
                            let stub = base + cursor;
                            cursor += STUB_BYTES;
                            plt_stubs.insert(target_name.to_vec(), stub);
                            stub
                        };
                        let delta = destination as i128 + addend as i128 - place as i128;
                        let value = i32::try_from(delta)
                            .map_err(|_| LinkError::Overflow("patch pc-relative relocation out of 32-bit range".to_string()))?;
                        put_u32(memory, at, value as u32);
                    }
                    R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                        let slot = if let Some(&existing) = got_slots.get(target_name) {
                            existing
                        } else {
                            cursor = align_up(cursor, SLOT_BYTES);
                            let end = cursor + SLOT_BYTES;
                            if end > memory.len() as u64 {
                                return Err(LinkError::Overflow("loaded image exceeds mapped region".to_string()));
                            }
                            put_u64(memory, cursor as usize, target);
                            let slot = base + cursor;
                            cursor = end;
                            got_slots.insert(target_name.to_vec(), slot);
                            slot
                        };
                        let delta = slot as i128 + addend as i128 - place as i128;
                        let value = i32::try_from(delta)
                            .map_err(|_| LinkError::Overflow("patch GOT relocation out of 32-bit range".to_string()))?;
                        put_u32(memory, at, value as u32);
                    }
                    R_X86_64_32 => {
                        let value = u32::try_from(target.wrapping_add(addend as u64))
                            .map_err(|_| LinkError::Overflow("patch R_X86_64_32 out of 32-bit range".to_string()))?;
                        put_u32(memory, at, value);
                    }
                    R_X86_64_32S => {
                        let value = i32::try_from(target as i128 + addend as i128)
                            .map_err(|_| LinkError::Overflow("patch R_X86_64_32S out of signed 32-bit range".to_string()))?;
                        put_u32(memory, at, value as u32);
                    }
                    other => {
                        return Err(LinkError::Unsupported(format!("patch relocation {other}")));
                    }
                }
            }
        }

        let mut added = false;
        let mut results = Vec::with_capacity(functions.len());
        for (index, &(name, _, _, _)) in functions.iter().enumerate() {
            let new_addr = placements[index].1;
            if let Some(old_addr) = self.symbol(name) {
                if old_addr != new_addr {
                    redirect(memory, base, old_addr, new_addr)?;
                }
            } else {
                self.symbols.push((name.to_vec(), new_addr));
                added = true;
            }
            results.push(new_addr);
        }
        if added {
            self.symbols.sort_by(|a, b| a.0.cmp(&b.0));
        }
        self.used_bytes = cursor;
        Ok(results)
    }

    pub fn patch_objects_preserving_data(
        &mut self,
        objects: &[(&str, &[u8])],
        base: u64,
        memory: &mut [u8],
        resolve: &mut dyn FnMut(&[u8]) -> Option<u64>,
    ) -> Result<usize, LinkError> {
        let preserved: BTreeMap<Vec<u8>, u64> = self.symbols.iter().cloned().collect();
        let mut combined_resolve = |name: &[u8]| -> Option<u64> {
            if let Some(&addr) = preserved.get(name) {
                return Some(addr);
            }
            resolve(name)
        };
        let loaded = load_objects_inner(objects, base, self.used_bytes, memory, Some(&preserved), &mut combined_resolve)?;
        let mut redirected = 0usize;
        let mut added = false;
        for (name, addr) in loaded.symbols {
            if let Some(&old) = preserved.get(&name) {
                if old != addr {
                    redirect(memory, base, old, addr)?;
                    redirected += 1;
                }
            } else {
                self.symbols.push((name, addr));
                added = true;
            }
        }
        if added {
            self.symbols.sort_by(|a, b| a.0.cmp(&b.0));
        }
        self.eh_frames.extend(loaded.eh_frames);
        self.used_bytes = loaded.used_bytes;
        Ok(redirected)
    }
}
