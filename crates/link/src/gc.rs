use crate::ehframe::{EhFrame, NONE};
use crate::elf;
use crate::input::{STATE_DEAD, STATE_DISCARDED, STATE_EH_FRAME, STATE_IGNORED, STATE_LIVE};
use crate::resolve::{EXPORT, Linker, State};
use crate::{FastMap, LinkError};
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};

const SHF_EXCLUDE: u64 = 0x8000_0000;
const PARALLEL_FRONTIER_MIN: usize = 512;

pub fn classify(linker: &mut Linker) {
    let initial = if linker.options.gc_sections { STATE_DEAD } else { STATE_LIVE };
    crate::par::for_each_mut(&mut linker.objects, |_, object| {
        for index in 0..object.sections.len() {
            if object.state[index] == STATE_DISCARDED {
                continue;
            }
            let section = object.sections[index];
            if section.flags & elf::SHF_ALLOC == 0 {
                object.state[index] = if object.name_is(index as u32, b".rustc") {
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
    eh_of: Vec<Vec<u32>>,
    has_fde: Vec<u64>,
    global_def: Vec<(u32, u32)>,
    named: FastMap<&'a [u8], Vec<(u32, u32)>>,
    base: Vec<usize>,
    flags: Vec<AtomicU8>,
}

impl Marker<'_, '_> {
    fn section(&self, object: u32, section: u32, work: &mut Vec<(u32, u32)>) {
        let flag = &self.flags[self.base[object as usize] + section as usize];
        if flag.load(Ordering::Relaxed) == 0 && flag.swap(1, Ordering::Relaxed) == 0 {
            work.push((object, section));
        }
    }

    fn global(&self, id: u32, work: &mut Vec<(u32, u32)>) {
        let (object, section) = self.global_def[id as usize];
        if object != u32::MAX {
            self.section(object, section, work);
        } else if section == 0 {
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
        section: u32,
        range: (usize, usize),
        skip: usize,
        work: &mut Vec<(u32, u32)>,
    ) -> Result<(), LinkError> {
        let file = &self.linker.objects[object as usize];
        let table = file.relocations(section);
        let count = file.symbol_count();
        let first_global = file.first_global;
        let globals = file.globals.as_slice();
        let global_def = self.global_def.as_slice();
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
                    let (target_obj, target_sec) = global_def[id as usize];
                    if target_obj != u32::MAX {
                        self.section(target_obj, target_sec, work);
                    } else if target_sec == 0 {
                        self.global(id, work);
                    }
                    continue;
                }
            }
            let shndx = file.symbol_shndx(symbol);
            if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                self.section(object, shndx, work);
            }
        }
        Ok(())
    }

    fn visit(&self, object: u32, section: u32, work: &mut Vec<(u32, u32)>) -> Result<(), LinkError> {
        let count = self.linker.objects[object as usize].relocations(section).len() / elf::RELA_BYTES;
        self.relocations(object, section, (0, count), usize::MAX, work)?;
        let bit = self.base[object as usize] + section as usize;
        if (self.has_fde[bit >> 6] >> (bit & 63)) & 1 != 0 {
            for &frame_index in &self.eh_of[object as usize] {
                let frame = &self.eh[frame_index as usize];
                for &(_, record) in frame.fdes_of(section) {
                    let record = frame.records[record as usize];
                    let first = record.relocation_first as usize;
                    self.relocations(object, frame.section, (first, record.relocation_end as usize), first, work)?;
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
    let mut eh_of = vec![Vec::new(); linker.objects.len()];
    for (index, frame) in eh.iter().enumerate() {
        eh_of[frame.object as usize].push(index as u32);
    }
    let wanted = wanted_bounds(linker);
    let shared: &Linker = linker;
    let per_object = crate::par::map(shared.objects.len(), |object_index| {
        let object = &shared.objects[object_index];
        let mut roots = Vec::new();
        let mut named = Vec::new();
        for index in 0..object.sections.len() as u32 {
            if object.state[index as usize] != STATE_DEAD {
                continue;
            }
            if root_section(object, index) {
                roots.push(index);
            }
            if !wanted.is_empty()
                && let Some(&name) = wanted.iter().find(|name| object.name_is(index, name))
            {
                named.push((name, index));
            }
        }
        (roots, named)
    });
    let mut named: FastMap<&[u8], Vec<(u32, u32)>> = FastMap::default();
    let mut base = Vec::with_capacity(shared.objects.len());
    let mut total = 0usize;
    for object in &shared.objects {
        base.push(total);
        total += object.sections.len();
    }
    let fde_words = total.div_ceil(64).max(1);
    let has_fde = if eh.len() >= 64 && crate::par::threads() > 1 {
        let atomic_fde: Vec<AtomicU64> = (0..fde_words).map(|_| AtomicU64::new(0)).collect();
        crate::par::for_each(eh.len(), |index| {
            let frame = &eh[index];
            let obj_base = base[frame.object as usize];
            for &(target, _) in &frame.by_target {
                let bit = obj_base + target as usize;
                atomic_fde[bit >> 6].fetch_or(1u64 << (bit & 63), Ordering::Relaxed);
            }
        });
        let raw_ptr = atomic_fde.as_ptr() as *mut u64;
        let raw_cap = atomic_fde.capacity();
        std::mem::forget(atomic_fde);
        unsafe { Vec::from_raw_parts(raw_ptr, fde_words, raw_cap) }
    } else {
        let mut raw = vec![0u64; fde_words];
        for frame in eh {
            let obj_base = base[frame.object as usize];
            for &(target, _) in &frame.by_target {
                let bit = obj_base + target as usize;
                raw[bit >> 6] |= 1u64 << (bit & 63);
            }
        }
        raw
    };
    const SYM_CHUNK: usize = 1 << 14;
    let sym_count = shared.symbols.len();
    let mut global_def = vec![(u32::MAX, u32::MAX); sym_count];
    let mut sym_slices: Vec<(usize, &mut [(u32, u32)])> = global_def
        .chunks_mut(SYM_CHUNK)
        .enumerate()
        .map(|(part, slice)| (part * SYM_CHUNK, slice))
        .collect();
    crate::par::for_each_mut(&mut sym_slices, |_, (start, out)| {
        for (offset, slot) in out.iter_mut().enumerate() {
            let id = *start + offset;
            *slot = match shared.symbols[id].state {
                State::Defined { object, index } => {
                    let shndx = shared.objects[object as usize].symbol_shndx(index);
                    if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                        (object, shndx)
                    } else {
                        (u32::MAX, u32::MAX)
                    }
                }
                State::Synthetic => (u32::MAX, 0),
                _ => (u32::MAX, u32::MAX),
            };
        }
    });
    let mut raw_flags = vec![2u8; total];
    let mut flag_slices: Vec<(usize, &mut [u8])> = Vec::with_capacity(shared.objects.len());
    let mut rest: &mut [u8] = &mut raw_flags;
    for (object_index, object) in shared.objects.iter().enumerate() {
        let (head, tail) = rest.split_at_mut(object.sections.len());
        flag_slices.push((object_index, head));
        rest = tail;
    }
    crate::par::for_each_mut(&mut flag_slices, |_, (object_index, out)| {
        let state = &shared.objects[*object_index].state;
        for (dst, &st) in out.iter_mut().zip(state.iter()) {
            if st == STATE_DEAD {
                *dst = 0;
            }
        }
    });
    let raw_ptr = raw_flags.as_mut_ptr() as *mut AtomicU8;
    let raw_cap = raw_flags.capacity();
    std::mem::forget(raw_flags);
    let flags: Vec<AtomicU8> = unsafe { Vec::from_raw_parts(raw_ptr, total, raw_cap) };
    let mut work = Vec::new();
    for (object_index, (roots, names)) in per_object.iter().enumerate() {
        for &(name, section) in names {
            named.entry(name).or_default().push((object_index as u32, section));
        }
        for &section in roots {
            flags[base[object_index] + section as usize].store(1, Ordering::Relaxed);
            work.push((object_index as u32, section));
        }
    }
    let options = shared.options;
    let marker = Marker {
        linker: shared,
        eh,
        eh_of,
        has_fde,
        global_def,
        named,
        base,
        flags,
    };
    for name in [options.entry.as_str(), "_init", "_fini"]
        .into_iter()
        .chain(options.undefined.iter().map(String::as_str))
    {
        if let Some(id) = shared.lookup(name.as_bytes()) {
            marker.global(id, &mut work);
        }
    }
    for (id, symbol) in shared.symbols.iter().enumerate() {
        if symbol.flags & EXPORT != 0 {
            marker.global(id as u32, &mut work);
        }
    }
    for frame in eh {
        for record in &frame.records {
            if record.cie == NONE {
                let range = (record.relocation_first as usize, record.relocation_end as usize);
                marker.relocations(frame.object, frame.section, range, usize::MAX, &mut work)?;
            }
        }
    }
    let workers = crate::par::threads();
    let mut frontier = work;
    while !frontier.is_empty() {
        if workers <= 1 {
            while let Some((object, section)) = frontier.pop() {
                marker.visit(object, section, &mut frontier)?;
            }
            break;
        }
        if frontier.len() < PARALLEL_FRONTIER_MIN {
            let mut steps = 0usize;
            while frontier.len() < PARALLEL_FRONTIER_MIN && steps < PARALLEL_FRONTIER_MIN {
                let Some((object, section)) = frontier.pop() else {
                    break;
                };
                marker.visit(object, section, &mut frontier)?;
                steps += 1;
            }
            if frontier.len() < PARALLEL_FRONTIER_MIN {
                continue;
            }
        }
        let chunks = (workers * 4).min(frontier.len().div_ceil(64)).max(1);
        let step = frontier.len().div_ceil(chunks);
        let frontier_ref: &[(u32, u32)] = &frontier;
        let marker_ref = &marker;
        let parts: Vec<Result<Vec<(u32, u32)>, LinkError>> = crate::par::map(chunks, |chunk| {
            let start = chunk * step;
            if start >= frontier_ref.len() {
                return Ok(Vec::new());
            }
            let end = (start + step).min(frontier_ref.len());
            let mut local = Vec::new();
            for &(object, section) in &frontier_ref[start..end] {
                marker_ref.visit(object, section, &mut local)?;
                let mut burst = 0usize;
                while burst < 64 && local.len() < 512 {
                    let Some((next_obj, next_sec)) = local.pop() else {
                        break;
                    };
                    marker_ref.visit(next_obj, next_sec, &mut local)?;
                    burst += 1;
                }
            }
            Ok(local)
        });
        let mut total_next = 0usize;
        let mut ready = Vec::with_capacity(parts.len());
        for part in parts {
            let local = part?;
            total_next += local.len();
            if !local.is_empty() {
                ready.push(local);
            }
        }
        frontier.clear();
        frontier.reserve(total_next);
        for local in ready {
            frontier.extend_from_slice(&local);
        }
    }
    let Marker { base, flags, .. } = marker;
    crate::par::for_each_mut(&mut linker.objects, |object_index, object| {
        let start = base[object_index];
        for (index, state) in object.state.iter_mut().enumerate() {
            if *state == STATE_DEAD && flags[start + index].load(Ordering::Relaxed) == 1 {
                *state = STATE_LIVE;
            }
        }
    });
    Ok(())
}
