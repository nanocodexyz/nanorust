use crate::elf;
use crate::input::{Object, STATE_LIVE};

pub const NONE: u32 = u32::MAX;
const EXTENDED_LENGTH: u32 = 0xffff_ffff;

#[derive(Clone, Copy, Debug)]
pub struct Record {
    pub input: u32,
    pub size: u32,
    pub cie: u32,
    pub target: u32,
    pub relocation_first: u32,
    pub relocation_end: u32,
    pub live: bool,
    pub duplicate: bool,
    pub output: u32,
}

pub struct EhFrame {
    pub object: u32,
    pub section: u32,
    pub records: Vec<Record>,
    pub by_target: Vec<(u32, u32)>,
}

impl EhFrame {
    pub fn parse(object_index: u32, object: &Object, section: u32) -> Result<EhFrame, &'static str> {
        let data = object.data(section);
        let relocations = object.relocations(section);
        let relocation_count = relocations.len() / elf::RELA_BYTES;
        let mut previous = 0u64;
        for index in 0..relocation_count {
            let offset = elf::rela_at(relocations, index).offset;
            if offset < previous {
                return Err("unsorted .eh_frame relocations");
            }
            previous = offset;
        }
        let mut records = Vec::new();
        let mut cies: Vec<(u32, u32)> = Vec::new();
        let mut relocation = 0usize;
        let mut at = 0usize;
        while at < data.len() {
            if at + 4 > data.len() {
                return Err("truncated .eh_frame record");
            }
            let length = elf::u32_at(data, at);
            if length == 0 {
                at += 4;
                continue;
            }
            if length == EXTENDED_LENGTH {
                return Err("64-bit .eh_frame record");
            }
            let size = 4 + length as usize;
            if at + size > data.len() || size < 8 {
                return Err(".eh_frame record out of bounds");
            }
            let first = relocation;
            while relocation < relocation_count && (elf::rela_at(relocations, relocation).offset as usize) < at + size {
                if (elf::rela_at(relocations, relocation).offset as usize) < at {
                    return Err(".eh_frame relocation between records");
                }
                relocation += 1;
            }
            let id = elf::u32_at(data, at + 4);
            let mut record = Record {
                input: at as u32,
                size: size as u32,
                cie: NONE,
                target: NONE,
                relocation_first: first as u32,
                relocation_end: relocation as u32,
                live: false,
                duplicate: false,
                output: 0,
            };
            if id == 0 {
                cies.push((at as u32, records.len() as u32));
            } else {
                let cie_input = (at + 4).checked_sub(id as usize).ok_or("FDE points before its section")? as u32;
                let found = cies
                    .binary_search_by_key(&cie_input, |&(input, _)| input)
                    .map_err(|_| "FDE points at no CIE")?;
                record.cie = cies[found].1;
                if first < relocation {
                    let pc_begin = elf::rela_at(relocations, first);
                    if pc_begin.offset as usize == at + 8 {
                        if pc_begin.symbol >= object.symbol_count() {
                            return Err(".eh_frame relocation symbol out of range");
                        }
                        let sym = object.symbol(pc_begin.symbol);
                        if sym.regular() {
                            record.target = sym.shndx;
                        }
                    }
                }
            }
            records.push(record);
            at += size;
        }
        let mut by_target: Vec<(u32, u32)> = records
            .iter()
            .enumerate()
            .filter(|(_, record)| record.target != NONE)
            .map(|(index, record)| (record.target, index as u32))
            .collect();
        by_target.sort_unstable();
        Ok(EhFrame {
            object: object_index,
            section,
            records,
            by_target,
        })
    }

    pub fn fdes_of(&self, section: u32) -> &[(u32, u32)] {
        let start = self.by_target.partition_point(|&(target, _)| target < section);
        let mut end = start;
        while end < self.by_target.len() && self.by_target[end].0 == section {
            end += 1;
        }
        &self.by_target[start..end]
    }

    pub fn decide(&mut self, object: &Object) {
        for index in 0..self.records.len() {
            let record = self.records[index];
            if record.cie == NONE {
                continue;
            }
            let live = record.target != NONE && object.state[record.target as usize] == STATE_LIVE;
            self.records[index].live = live;
            if live {
                self.records[record.cie as usize].live = true;
            }
        }
    }
}

pub fn drop_folded(frames: &mut [EhFrame], icf: &crate::icf::IcfMap) {
    if icf.folded.is_empty() {
        return;
    }
    let weights: Vec<u64> = frames.iter().map(|frame| frame.records.len() as u64).collect();
    crate::par::for_each_mut_work_steal_lpt(frames, &weights, |_, frame| {
        let obj = frame.object;
        for record in &mut frame.records {
            if record.cie == NONE || (record.live && record.target != NONE && icf.is_folded(obj, record.target)) {
                record.live = false;
            }
        }
        for index in 0..frame.records.len() {
            if !frame.records[index].live {
                continue;
            }
            let cie = frame.records[index].cie;
            if cie != NONE {
                frame.records[cie as usize].live = true;
            }
        }
    });
}
