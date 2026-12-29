use crate::ehframe::{EhFrame, NONE};
use crate::elf;
use crate::input::{STATE_DEAD, STATE_DISCARDED, STATE_EH_FRAME, STATE_IGNORED, STATE_LIVE};
use crate::resolve::{EXPORT, Linker, State};
use crate::{FastMap, LinkError};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

const SHF_EXCLUDE: u64 = 0x8000_0000;
const SPECIAL_NONE: u32 = u32::MAX;
const SPECIAL_BOUND: u32 = u32::MAX - 1;
const PAR_FRONTIER_MIN: usize = 64;
const FRONTIER_CHUNK: usize = 32;

pub fn classify(linker: &mut Linker) {
    let initial = if linker.options.gc_sections { STATE_DEAD } else { STATE_LIVE };
    let weights: Vec<u64> = linker.objects.iter().map(|object| object.sections.len() as u64).collect();
    crate::par::for_each_mut_work_steal_lpt(&mut linker.objects, &weights, |_, object| {
        for index in 0..object.sections.len() {
            if object.state[index] == STATE_DISCARDED {
                continue;
            }
            let section = object.sections[index];
            if section.flags & elf::SHF_ALLOC == 0 {
                object.state[index] = if linker.options.shared && object.name_is(index as u32, b".rustc") {
                    STATE_LIVE
                } else {
                    STATE_IGNORED
                };
            } else if section.flags & SHF_EXCLUDE != 0
                || matches!(
                    section.kind,
                    elf::SHT_GROUP | elf::SHT_SYMTAB | elf::SHT_STRTAB | elf::SHT_RELA | elf::SHT_REL
                )
            {
                object.state[index] = STATE_IGNORED;
            } else {
                let second = object.shstrtab.get(section.name as usize + 1).copied().unwrap_or(0);
                object.state[index] = match second {
                    b'e' if object.name_is(index as u32, b".eh_frame") => STATE_EH_FRAME,
                    b'n' if object.name_is(index as u32, b".note.gnu.property") || object.name_starts(index as u32, b".note.GNU-stack") => {
                        STATE_IGNORED
                    }
                    _ => initial,
                };
            }
        }
    });
}

#[inline]
fn root_section(object: &crate::input::Object, index: u32) -> bool {
    let section = object.sections[index as usize];
    if matches!(
        section.kind,
        elf::SHT_INIT_ARRAY | elf::SHT_FINI_ARRAY | elf::SHT_PREINIT_ARRAY | elf::SHT_NOTE
    ) || section.flags & elf::SHF_GNU_RETAIN != 0
    {
        return true;
    }
    let start = section.name as usize;
    if object.shstrtab.get(start).copied() != Some(b'.') {
        return false;
    }
    if section.flags & elf::SHF_EXECINSTR != 0 {
        return match object.shstrtab.get(start + 1).copied().unwrap_or(0) {
            b'i' => object.name_is(index, b".init"),
            b'f' => object.name_is(index, b".fini"),
            _ => false,
        };
    }
    match object.shstrtab.get(start + 1).copied().unwrap_or(0) {
        b'i' => object.name_is(index, b".init") || object.name_starts(index, b".init_array"),
        b'f' => object.name_is(index, b".fini") || object.name_starts(index, b".fini_array"),
        b'j' => object.name_is(index, b".jcr"),
        b'c' => object.name_starts(index, b".ctors"),
        b'd' => object.name_starts(index, b".dtors"),
        b'p' => object.name_starts(index, b".preinit_array"),
        _ => false,
    }
}

struct Marker<'l, 'a> {
    linker: &'l Linker<'a>,
    eh: &'l [EhFrame],
    eh_first: Vec<u32>,
    eh_extra: Vec<(u32, u32)>,
    has_fde: Vec<u64>,
    global_flat: Vec<u32>,
    global_def: Vec<(u32, u32)>,
    named: FastMap<&'a [u8], Vec<(u32, u32)>>,
    base: Vec<u32>,
    total: u32,
    visited: Vec<AtomicU64>,
}

impl Marker<'_, '_> {
    #[inline]
    fn try_mark_flat(&self, flat: u32) -> bool {
        let word = &self.visited[(flat >> 6) as usize];
        let mask = 1u64 << (flat & 63);
        word.load(Ordering::Relaxed) & mask == 0 && word.fetch_or(mask, Ordering::Relaxed) & mask == 0
    }

    #[inline]
    fn section(&self, object: u32, section: u32, work: &mut Vec<(u32, u32)>) {
        let flat = self.base[object as usize] + section;
        if self.try_mark_flat(flat) {
            work.push((object, section));
        }
    }

    #[inline]
    fn global(&self, id: u32, work: &mut Vec<(u32, u32)>) {
        let flat = self.global_flat[id as usize];
        if flat < self.total {
            if self.try_mark_flat(flat) {
                work.push(self.global_def[id as usize]);
            }
            return;
        }
        if flat == SPECIAL_BOUND {
            let name = self.linker.symbols[id as usize].name;
            let bounded = name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_"));
            if let Some(sections) = bounded.and_then(|bounded| self.named.get(bounded)) {
                for &(object, section) in sections {
                    self.section(object, section, work);
                }
            }
        }
    }

    fn relocations(
        &self,
        object: u32,
        table: &[u8],
        range: (usize, usize),
        skip: usize,
        work: &mut Vec<(u32, u32)>,
    ) -> Result<(), LinkError> {
        let file = &self.linker.objects[object as usize];
        let count = file.symbol_count();
        let first_global = file.first_global;
        let globals = file.globals.as_slice();
        let global_flat = self.global_flat.as_slice();
        let symtab = file.symtab;
        let shndx_table = file.shndx;
        let has_shndx = !shndx_table.is_empty();
        let common_empty = file.common_syms.is_empty();
        let obj_base = self.base[object as usize];
        for index in range.0..range.1 {
            if index == skip {
                continue;
            }
            let symbol = elf::u32_at(table, index * elf::RELA_BYTES + 12);
            if symbol >= count {
                return Err(LinkError::Malformed {
                    file: self.linker.name(file.file),
                    what: "relocation symbol out of range".to_string(),
                });
            }
            if symbol == 0 {
                continue;
            }
            if symbol >= first_global {
                let id = globals[(symbol - first_global) as usize];
                if id != u32::MAX {
                    let flat = global_flat[id as usize];
                    if flat < self.total {
                        if self.try_mark_flat(flat) {
                            work.push(self.global_def[id as usize]);
                        }
                    } else if flat == SPECIAL_BOUND {
                        self.global(id, work);
                    }
                    continue;
                }
            }
            let sym_at = symbol as usize * elf::SYM_BYTES;
            let raw = elf::u16_at(symtab, sym_at + 6) as u32;
            let shndx = if raw == elf::SHN_XINDEX && has_shndx {
                elf::u32_at(shndx_table, symbol as usize * 4)
            } else if raw >= elf::RAW_LORESERVE {
                elf::RAW_SPECIAL | raw
            } else {
                raw
            };
            if shndx == elf::SHN_COMMON && !common_empty {
                let resolved = file.symbol_shndx(symbol);
                if resolved != elf::SHN_UNDEF && resolved < elf::SHN_LORESERVE && self.try_mark_flat(obj_base + resolved) {
                    work.push((object, resolved));
                }
            } else if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE && self.try_mark_flat(obj_base + shndx) {
                work.push((object, shndx));
            }
        }
        Ok(())
    }

    fn visit_frame(&self, object: u32, section: u32, frame_index: u32, work: &mut Vec<(u32, u32)>) -> Result<(), LinkError> {
        let frame = &self.eh[frame_index as usize];
        let eh_table = self.linker.objects[object as usize].relocations(frame.section);
        for &(_, record) in frame.fdes_of(section) {
            let record = frame.records[record as usize];
            let first = record.relocation_first as usize;
            self.relocations(object, eh_table, (first, record.relocation_end as usize), first, work)?;
        }
        Ok(())
    }

    #[inline]
    fn visit(&self, object: u32, section: u32, work: &mut Vec<(u32, u32)>) -> Result<(), LinkError> {
        let table = self.linker.objects[object as usize].relocations(section);
        if !table.is_empty() {
            self.relocations(object, table, (0, table.len() / elf::RELA_BYTES), usize::MAX, work)?;
        }
        let bit = (self.base[object as usize] + section) as usize;
        if (self.has_fde[bit >> 6] >> (bit & 63)) & 1 != 0 {
            let first = self.eh_first[object as usize];
            if first != u32::MAX {
                self.visit_frame(object, section, first, work)?;
            }
            if !self.eh_extra.is_empty() {
                for &(obj, frame_index) in &self.eh_extra {
                    if obj == object {
                        self.visit_frame(object, section, frame_index, work)?;
                    }
                }
            }
        }
        Ok(())
    }
}

fn wanted_bounds<'a>(linker: &Linker<'a>) -> Vec<&'a [u8]> {
    let mut wanted: Vec<&[u8]> = linker
        .symbols
        .iter()
        .filter(|symbol| symbol.state == State::Synthetic)
        .filter_map(|symbol| {
            symbol
                .name
                .strip_prefix(b"__start_")
                .or_else(|| symbol.name.strip_prefix(b"__stop_"))
        })
        .collect();
    wanted.sort_unstable();
    wanted.dedup();
    wanted
}

pub fn mark(linker: &mut Linker, eh: &[EhFrame]) -> Result<(), LinkError> {
    if !linker.options.gc_sections {
        return Ok(());
    }
    let shared: &Linker = linker;
    let wanted = wanted_bounds(shared);
    let wanted_ref = wanted.as_slice();
    let obj_count = shared.objects.len();
    let root_weights: Vec<u64> = shared.objects.iter().map(|object| object.sections.len() as u64).collect();
    let per_object = crate::par::map_work_steal_lpt(&root_weights, |object_index| {
        let object = &shared.objects[object_index];
        let mut roots = Vec::new();
        let mut names = Vec::new();
        let need_bounds = !wanted_ref.is_empty();
        for index in 0..object.sections.len() {
            if object.state[index] != STATE_DEAD {
                continue;
            }
            if need_bounds {
                let name = object.section_name(index as u32);
                if wanted_ref.binary_search(&name).is_ok() {
                    names.push((name, index as u32));
                }
            }
            if root_section(object, index as u32) {
                roots.push(index as u32);
            }
        }
        (roots, names)
    });

    let mut base: Vec<u32> = Vec::with_capacity(obj_count + 1);
    let mut total = 0u32;
    for object in &shared.objects {
        base.push(total);
        total += object.sections.len() as u32;
    }
    base.push(total);

    let mut eh_first = vec![u32::MAX; obj_count];
    let mut eh_extra: Vec<(u32, u32)> = Vec::new();
    for (index, frame) in eh.iter().enumerate() {
        let obj = frame.object as usize;
        if eh_first[obj] == u32::MAX {
            eh_first[obj] = index as u32;
        } else {
            eh_extra.push((frame.object, index as u32));
        }
    }

    let words = (total as usize).div_ceil(64).max(1);
    let mut raw_fde = vec![0u64; words];
    let fde_ptr = raw_fde.as_mut_ptr() as *mut AtomicU64;
    let fde_cap = raw_fde.capacity();
    std::mem::forget(raw_fde);
    let atomic_fde: Vec<AtomicU64> = unsafe { Vec::from_raw_parts(fde_ptr, words, fde_cap) };
    crate::par::for_each(eh.len(), |frame_index| {
        let frame = &eh[frame_index];
        let obj_base = base[frame.object as usize] as usize;
        for &(target, _) in &frame.by_target {
            let bit = obj_base + target as usize;
            let word = bit >> 6;
            let mask = 1u64 << (bit & 63);
            if atomic_fde[word].load(Ordering::Relaxed) & mask == 0 {
                atomic_fde[word].fetch_or(mask, Ordering::Relaxed);
            }
        }
    });
    let has_fde_ptr = atomic_fde.as_ptr() as *mut u64;
    let has_fde_cap = atomic_fde.capacity();
    std::mem::forget(atomic_fde);
    let has_fde: Vec<u64> = unsafe { Vec::from_raw_parts(has_fde_ptr, words, has_fde_cap) };

    let sym_count = shared.symbols.len();
    let mut global_flat = vec![SPECIAL_NONE; sym_count];
    let mut global_def = vec![(0u32, 0u32); sym_count];
    {
        type DefSlice<'s> = (usize, &'s mut [u32], &'s mut [(u32, u32)]);
        const CHUNK: usize = 8192;
        let base_ref: &[u32] = &base;
        let mut slices: Vec<DefSlice<'_>> = global_flat
            .chunks_mut(CHUNK)
            .zip(global_def.chunks_mut(CHUNK))
            .enumerate()
            .map(|(i, (f, d))| (i * CHUNK, f, d))
            .collect();
        crate::par::for_each_mut(&mut slices, |_, (start, flat_out, def_out)| {
            let offset = *start;
            for pos in 0..flat_out.len() {
                let sym = &shared.symbols[offset + pos];
                match sym.state {
                    State::Defined { object, index } => {
                        let shndx = shared.objects[object as usize].symbol_shndx(index);
                        if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                            flat_out[pos] = base_ref[object as usize] + shndx;
                            def_out[pos] = (object, shndx);
                        }
                    }
                    State::Synthetic
                        if !wanted_ref.is_empty() && (sym.name.starts_with(b"__start_") || sym.name.starts_with(b"__stop_")) =>
                    {
                        flat_out[pos] = SPECIAL_BOUND;
                    }
                    _ => {}
                }
            }
        });
    }

    let visited: Vec<AtomicU64> = {
        let mut raw = vec![0u64; words];
        let ptr = raw.as_mut_ptr() as *mut AtomicU64;
        let cap = raw.capacity();
        std::mem::forget(raw);
        unsafe { Vec::from_raw_parts(ptr, words, cap) }
    };
    {
        let base_ref: &[u32] = &base;
        let visited_ref: &[AtomicU64] = &visited;
        let scan_weights: Vec<u64> = shared.objects.iter().map(|object| object.sections.len() as u64).collect();
        crate::par::for_each_work_steal_lpt(&scan_weights, |object_index| {
            let object = &shared.objects[object_index];
            let obj_base = base_ref[object_index] as usize;
            let len = object.sections.len();
            let mut pos = 0usize;
            while pos < len {
                let bit = obj_base + pos;
                let word_idx = bit >> 6;
                let bit_in_word = bit & 63;
                let take = (64 - bit_in_word).min(len - pos);
                let mut mask = 0u64;
                for i in 0..take {
                    if object.state[pos + i] != STATE_DEAD {
                        mask |= 1u64 << (bit_in_word + i);
                    }
                }
                if mask != 0 {
                    visited_ref[word_idx].fetch_or(mask, Ordering::Relaxed);
                }
                pos += take;
            }
        });
    }

    let mut named: FastMap<&[u8], Vec<(u32, u32)>> = FastMap::default();
    let mut frontier = Vec::with_capacity(1024);
    for (object_index, (roots, names)) in per_object.iter().enumerate() {
        for &(name, section) in names {
            named.entry(name).or_default().push((object_index as u32, section));
        }
        let obj_base = base[object_index];
        for &section in roots {
            let bit = (obj_base + section) as usize;
            visited[bit >> 6].fetch_or(1u64 << (bit & 63), Ordering::Relaxed);
            frontier.push((object_index as u32, section));
        }
    }

    let options = shared.options;
    let marker = Marker {
        linker: shared,
        eh,
        eh_first,
        eh_extra,
        has_fde,
        global_flat,
        global_def,
        named,
        base,
        total,
        visited,
    };
    for name in [options.entry.as_str(), "_init", "_fini"]
        .into_iter()
        .chain(options.undefined.iter().map(String::as_str))
    {
        if let Some(id) = shared.lookup(name.as_bytes()) {
            marker.global(id, &mut frontier);
        }
    }
    for (id, symbol) in shared.symbols.iter().enumerate() {
        if symbol.flags & EXPORT != 0 {
            if let State::Defined { object, index } = symbol.state {
                let vis = shared.objects[object as usize].symbol(index).visibility();
                if vis == elf::STV_HIDDEN || vis == elf::STV_INTERNAL {
                    continue;
                }
            }
            marker.global(id as u32, &mut frontier);
        }
    }
    for frame in eh {
        let eh_table = shared.objects[frame.object as usize].relocations(frame.section);
        for record in &frame.records {
            if record.cie == NONE && record.relocation_end > record.relocation_first {
                marker.relocations(
                    frame.object,
                    eh_table,
                    (record.relocation_first as usize, record.relocation_end as usize),
                    usize::MAX,
                    &mut frontier,
                )?;
            }
        }
    }

    let workers = crate::par::threads();
    if workers <= 1 {
        while let Some((object, section)) = frontier.pop() {
            marker.visit(object, section, &mut frontier)?;
        }
    } else {
        type WorkerSlot = (Vec<(u32, u32)>, Option<LinkError>);
        let mut worker_slots: Vec<WorkerSlot> = (0..workers).map(|_| (Vec::with_capacity(1024), None)).collect();
        let mut next_frontier: Vec<(u32, u32)> = Vec::with_capacity(4096);
        while !frontier.is_empty() {
            if frontier.len() < PAR_FRONTIER_MIN {
                while let Some((object, section)) = frontier.pop() {
                    marker.visit(object, section, &mut frontier)?;
                    if frontier.len() >= PAR_FRONTIER_MIN * 2 {
                        break;
                    }
                }
                if frontier.is_empty() {
                    break;
                }
            }
            let cursor = AtomicUsize::new(0);
            let cur: &[(u32, u32)] = &frontier;
            let len = cur.len();
            let marker_ref = &marker;
            let cursor_ref = &cursor;
            crate::par::for_each_mut(&mut worker_slots, |_, (local, err)| {
                local.clear();
                *err = None;
                loop {
                    let start = cursor_ref.fetch_add(FRONTIER_CHUNK, Ordering::Relaxed);
                    if start >= len {
                        break;
                    }
                    let end = (start + FRONTIER_CHUNK).min(len);
                    for &(object, section) in &cur[start..end] {
                        if let Err(error) = marker_ref.visit(object, section, local) {
                            *err = Some(error);
                            return;
                        }
                    }
                }
            });
            for (_, err) in &mut worker_slots {
                if let Some(error) = err.take() {
                    return Err(error);
                }
            }
            next_frontier.clear();
            let added: usize = worker_slots.iter().map(|(v, _)| v.len()).sum();
            if added == 0 {
                break;
            }
            next_frontier.reserve(added);
            for (local, _) in &worker_slots {
                next_frontier.extend_from_slice(local);
            }
            std::mem::swap(&mut frontier, &mut next_frontier);
        }
    }

    let Marker { base, visited, .. } = marker;
    let visited_words: Vec<u64> = {
        let ptr = visited.as_ptr() as *mut u64;
        let len = visited.len();
        let cap = visited.capacity();
        std::mem::forget(visited);
        unsafe { Vec::from_raw_parts(ptr, len, cap) }
    };
    let mark_weights: Vec<u64> = linker.objects.iter().map(|object| object.sections.len() as u64).collect();
    crate::par::for_each_mut_work_steal_lpt(&mut linker.objects, &mark_weights, |object_index, object| {
        let obj_base = base[object_index] as usize;
        for (index, state) in object.state.iter_mut().enumerate() {
            if *state == STATE_DEAD {
                let bit = obj_base + index;
                if (visited_words[bit >> 6] >> (bit & 63)) & 1 != 0 {
                    *state = STATE_LIVE;
                }
            }
        }
    });
    Ok(())
}
