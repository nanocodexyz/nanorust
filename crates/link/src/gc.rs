use crate::ehframe::EhFrame;
use crate::elf;
use crate::input::{STATE_DEAD, STATE_DISCARDED, STATE_EH_FRAME, STATE_IGNORED, STATE_LIVE};
use crate::resolve::{EXPORT, Linker, State};
use crate::{FastMap, LinkError};

pub fn classify(linker: &mut Linker) {
    let initial = if linker.options.gc_sections { STATE_DEAD } else { STATE_LIVE };
    for object in &mut linker.objects {
        for index in 0..object.sections.len() {
            if object.state[index] == STATE_DISCARDED {
                continue;
            }
            let section = object.sections[index];
            let name = object.section_name(index as u32);
            object.state[index] = if name == b".eh_frame" && section.flags & elf::SHF_ALLOC != 0 {
                STATE_EH_FRAME
            } else if section.flags & elf::SHF_ALLOC == 0
                || matches!(
                    section.kind,
                    elf::SHT_GROUP | elf::SHT_SYMTAB | elf::SHT_STRTAB | elf::SHT_RELA | elf::SHT_REL
                )
                || name == b".note.gnu.property"
                || name.starts_with(b".note.GNU-stack")
                || section.flags & 0x8000_0000 != 0
            {
                STATE_IGNORED
            } else {
                initial
            };
        }
    }
}

fn root_section(name: &[u8], kind: u32, flags: u64) -> bool {
    matches!(
        kind,
        elf::SHT_INIT_ARRAY | elf::SHT_FINI_ARRAY | elf::SHT_PREINIT_ARRAY | elf::SHT_NOTE
    ) || flags & elf::SHF_GNU_RETAIN != 0
        || name == b".init"
        || name == b".fini"
        || name == b".jcr"
        || name.starts_with(b".ctors")
        || name.starts_with(b".dtors")
        || name.starts_with(b".init_array")
        || name.starts_with(b".fini_array")
        || name.starts_with(b".preinit_array")
}

struct Marker<'l, 'a> {
    linker: &'l mut Linker<'a>,
    eh: &'l [EhFrame],
    eh_of: Vec<Vec<u32>>,
    named: FastMap<&'a [u8], Vec<(u32, u32)>>,
    work: Vec<(u32, u32)>,
}

impl Marker<'_, '_> {
    fn section(&mut self, object: u32, section: u32) {
        let state = &mut self.linker.objects[object as usize].state[section as usize];
        if *state == STATE_DEAD {
            *state = STATE_LIVE;
            self.work.push((object, section));
        }
    }

    fn global(&mut self, id: u32) {
        let symbol = &self.linker.symbols[id as usize];
        match symbol.state {
            State::Defined { object, index } => {
                let sym = self.linker.objects[object as usize].symbol(index);
                if sym.regular() {
                    self.section(object, sym.shndx);
                }
            }
            State::Synthetic => {
                let name = symbol.name;
                let bounded = name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_"));
                if let Some(sections) = bounded.and_then(|bounded| self.named.get(bounded)) {
                    for (object, section) in sections.clone() {
                        self.section(object, section);
                    }
                }
            }
            _ => {}
        }
    }

    fn symbol(&mut self, object: u32, index: u32) {
        let file = &self.linker.objects[object as usize];
        if let Some(id) = file.global(index)
            && id != u32::MAX
        {
            self.global(id);
            return;
        }
        let sym = file.symbol(index);
        if sym.regular() {
            self.section(object, sym.shndx);
        }
    }

    fn relocations(&mut self, object: u32, section: u32, first: usize, end: usize, skip: usize) -> Result<(), LinkError> {
        let (table, count, file) = {
            let file = &self.linker.objects[object as usize];
            (file.relocations(section), file.symbol_count(), file.file)
        };
        for index in first..end {
            if index == skip {
                continue;
            }
            let rela = elf::rela_at(table, index);
            if rela.symbol >= count {
                return Err(LinkError::Malformed {
                    file: self.linker.names[file as usize].clone(),
                    what: "relocation symbol out of range".to_string(),
                });
            }
            if rela.symbol != 0 {
                self.symbol(object, rela.symbol);
            }
        }
        Ok(())
    }

    fn run(&mut self) -> Result<(), LinkError> {
        while let Some((object, section)) = self.work.pop() {
            let count = self.linker.objects[object as usize].relocations(section).len() / elf::RELA_BYTES;
            self.relocations(object, section, 0, count, usize::MAX)?;
            let eh = self.eh;
            for slot in 0..self.eh_of[object as usize].len() {
                let frame = &eh[self.eh_of[object as usize][slot] as usize];
                for &(_, record) in frame.fdes_of(section) {
                    let record = frame.records[record as usize];
                    let first = record.relocation_first as usize;
                    self.relocations(object, frame.section, first, record.relocation_end as usize, first)?;
                }
            }
        }
        Ok(())
    }
}

pub fn mark(linker: &mut Linker, eh: &[EhFrame]) -> Result<(), LinkError> {
    let mut eh_of = vec![Vec::new(); linker.objects.len()];
    for (index, frame) in eh.iter().enumerate() {
        eh_of[frame.object as usize].push(index as u32);
    }
    let mut named: FastMap<&[u8], Vec<(u32, u32)>> = FastMap::default();
    let mut work = Vec::new();
    for (object_index, object) in linker.objects.iter().enumerate() {
        for index in 0..object.sections.len() {
            let name = object.section_name(index as u32);
            let section = object.sections[index];
            if object.state[index] == STATE_DEAD || object.state[index] == STATE_LIVE {
                if crate::resolve::c_identifier(name) {
                    named.entry(name).or_default().push((object_index as u32, index as u32));
                }
                if root_section(name, section.kind, section.flags) || object.state[index] == STATE_LIVE {
                    work.push((object_index as u32, index as u32));
                }
            }
        }
    }
    for &(object, section) in &work {
        linker.objects[object as usize].state[section as usize] = STATE_LIVE;
    }
    let options = linker.options;
    let mut marker = Marker {
        linker,
        eh,
        eh_of,
        named,
        work,
    };
    let mut roots: Vec<u32> = Vec::new();
    for name in [options.entry.as_str(), "_init", "_fini"]
        .into_iter()
        .chain(options.undefined.iter().map(String::as_str))
    {
        if let Some(id) = marker.linker.lookup(name.as_bytes()) {
            roots.push(id);
        }
    }
    for (id, symbol) in marker.linker.symbols.iter().enumerate() {
        if symbol.flags & EXPORT != 0 || (options.export_dynamic && matches!(symbol.state, State::Defined { .. })) {
            roots.push(id as u32);
        }
    }
    for id in roots {
        marker.global(id);
    }
    for frame in eh {
        for record in &frame.records {
            if record.cie == crate::ehframe::NONE {
                let (first, end) = (record.relocation_first as usize, record.relocation_end as usize);
                marker.relocations(frame.object, frame.section, first, end, usize::MAX)?;
            }
        }
    }
    marker.run()
}
