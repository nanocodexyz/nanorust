use crate::ehframe::{EhFrame, NONE};
use crate::elf;
use crate::input::{STATE_DEAD, STATE_DISCARDED, STATE_EH_FRAME, STATE_IGNORED, STATE_LIVE};
use crate::resolve::{EXPORT, Linker, State};
use crate::{FastMap, LinkError};
use std::sync::atomic::{AtomicU8, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};

const SHF_EXCLUDE: u64 = 0x8000_0000;

pub fn classify(linker: &mut Linker) {
    let initial = if linker.options.gc_sections { STATE_DEAD } else { STATE_LIVE };
    crate::par::for_each_mut_unit(&mut linker.objects, |_, object| {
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
    if section.flags & elf::SHF_EXECINSTR != 0 {
        let start = section.name as usize;
        if object.shstrtab.get(start).copied() != Some(b'.') {
            return false;
        }
        return match object.shstrtab.get(start + 1).copied().unwrap_or(0) {
            b'i' => object.name_is(index, b".init"),
            b'f' => object.name_is(index, b".fini"),
            _ => false,
        };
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
    #[inline]
    fn section(&self, object: u32, section: u32, work: &mut Vec<(u32, u32)>) {
        let flag = &self.flags[self.base[object as usize] + section as usize];
        if flag.load(Ordering::Relaxed) == 0 && flag.swap(1, Ordering::Relaxed) == 0 {
            work.push((object, section));
        }
    }

    #[inline]
    fn global(&self, id: u32, work: &mut Vec<(u32, u32)>) {
        let (object, section) = self.global_def[id as usize];
        if section == 0 {
            return;
        }
        if object != u32::MAX {
            self.section(object, section, work);
        } else {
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
        let symtab = file.symtab;
        let shndx_table = file.shndx;
        let has_shndx = !shndx_table.is_empty();
        let common_empty = file.common_syms.is_empty();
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
                    if target_sec != 0 {
                        if target_obj != u32::MAX {
                            self.section(target_obj, target_sec, work);
                        } else {
                            self.global(id, work);
                        }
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
                if resolved != elf::SHN_UNDEF && resolved < elf::SHN_LORESERVE {
                    self.section(object, resolved, work);
                }
            } else if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                self.section(object, shndx, work);
            }
        }
        Ok(())
    }

    #[inline]
    fn visit(&self, object: u32, section: u32, work: &mut Vec<(u32, u32)>) -> Result<(), LinkError> {
        let count = self.linker.objects[object as usize].relocations(section).len() / elf::RELA_BYTES;
        if count > 0 {
            self.relocations(object, section, (0, count), usize::MAX, work)?;
        }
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
    if !linker.options.gc_sections {
        return Ok(());
    }
    let shared: &Linker = linker;
    let wanted = wanted_bounds(shared);
    let wanted_ref = wanted.as_slice();
    let per_object = crate::par::map_unit(shared.objects.len(), |object_index| {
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

    let mut base = Vec::with_capacity(shared.objects.len() + 1);
    let mut total = 0usize;
    for object in &shared.objects {
        base.push(total);
        total += object.sections.len();
    }
    base.push(total);

    let mut eh_of = vec![Vec::new(); shared.objects.len()];
    for (index, frame) in eh.iter().enumerate() {
        eh_of[frame.object as usize].push(index as u32);
    }

    let words = total.div_ceil(64).max(1);
    let mut raw_fde = vec![0u64; words];
    let fde_ptr = raw_fde.as_mut_ptr() as *mut AtomicU64;
    let fde_cap = raw_fde.capacity();
    std::mem::forget(raw_fde);
    let atomic_fde: Vec<AtomicU64> = unsafe { Vec::from_raw_parts(fde_ptr, words, fde_cap) };
    crate::par::for_each(eh.len(), |frame_index| {
        let frame = &eh[frame_index];
        let obj_base = base[frame.object as usize];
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

    let mut global_def = vec![(0u32, 0u32); shared.symbols.len()];
    crate::par::for_each_mut(&mut global_def, |id, slot| {
        let sym = &shared.symbols[id];
        match sym.state {
            State::Defined { object, index } => {
                let shndx = shared.objects[object as usize].symbol_shndx(index);
                if shndx != elf::SHN_UNDEF && shndx < elf::SHN_LORESERVE {
                    *slot = (object, shndx);
                }
            }
            State::Synthetic if !wanted_ref.is_empty() && (sym.name.starts_with(b"__start_") || sym.name.starts_with(b"__stop_")) => {
                *slot = (u32::MAX, 1);
            }
            _ => {}
        }
    });

    let mut named: FastMap<&[u8], Vec<(u32, u32)>> = FastMap::default();
    let mut raw_flags = vec![0u8; total];
    let raw_ptr = raw_flags.as_mut_ptr() as *mut AtomicU8;
    let raw_cap = raw_flags.capacity();
    std::mem::forget(raw_flags);
    let flags: Vec<AtomicU8> = unsafe { Vec::from_raw_parts(raw_ptr, total, raw_cap) };
    crate::par::for_each(shared.objects.len(), |object_index| {
        let object = &shared.objects[object_index];
        let obj_base = base[object_index];
        let mine = &flags[obj_base..obj_base + object.sections.len()];
        for (slot, &state) in mine.iter().zip(object.state.iter()) {
            if state != STATE_DEAD {
                slot.store(2, Ordering::Relaxed);
            }
        }
    });

    let mut work = Vec::with_capacity(1024);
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

    let workers = crate::par::threads().min(shared.objects.len()).max(1);
    if workers <= 1 || work.is_empty() {
        while let Some((object, section)) = work.pop() {
            marker.visit(object, section, &mut work)?;
        }
    } else {
        struct WorkQueue {
            items: Vec<(u32, u32)>,
            active: usize,
            err: Option<LinkError>,
        }
        let queue = Mutex::new(WorkQueue {
            items: work,
            active: workers,
            err: None,
        });
        let cv = Condvar::new();
        let idle_workers = AtomicUsize::new(0);
        crate::par::for_each_unit(workers, |_| {
            let mut local: Vec<(u32, u32)> = Vec::with_capacity(512);
            loop {
                let mut guard = queue.lock().unwrap();
                loop {
                    if guard.err.is_some() {
                        guard.active -= 1;
                        cv.notify_all();
                        return;
                    }
                    if !guard.items.is_empty() {
                        let avail = guard.items.len();
                        let take = (avail / workers).clamp(16, 128).min(avail);
                        let split = avail - take;
                        local.extend_from_slice(&guard.items[split..]);
                        guard.items.truncate(split);
                        break;
                    }
                    guard.active -= 1;
                    if guard.active == 0 {
                        cv.notify_all();
                        return;
                    }
                    idle_workers.fetch_add(1, Ordering::Relaxed);
                    guard = cv.wait(guard).unwrap();
                    idle_workers.fetch_sub(1, Ordering::Relaxed);
                    guard.active += 1;
                }
                drop(guard);
                while let Some((object, section)) = local.pop() {
                    if let Err(error) = marker.visit(object, section, &mut local) {
                        let mut guard = queue.lock().unwrap();
                        if guard.err.is_none() {
                            guard.err = Some(error);
                        }
                        guard.active -= 1;
                        cv.notify_all();
                        return;
                    }
                    if local.len() >= 128 && idle_workers.load(Ordering::Relaxed) > 0 {
                        let half = local.len() >> 1;
                        let mut guard = queue.lock().unwrap();
                        guard.items.extend_from_slice(&local[half..]);
                        local.truncate(half);
                        cv.notify_all();
                    }
                }
            }
        });
        if let Some(error) = queue.into_inner().unwrap().err {
            return Err(error);
        }
    }

    let Marker { base, flags, .. } = marker;
    crate::par::for_each_mut(&mut linker.objects, |object_index, object| {
        let obj_base = base[object_index];
        for index in 0..object.sections.len() {
            if object.state[index] == STATE_DEAD && flags[obj_base + index].load(Ordering::Relaxed) == 1 {
                object.state[index] = STATE_LIVE;
            }
        }
    });
    Ok(())
}
