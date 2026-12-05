use crate::cfg::Cfg;
use crate::util::{def_data, iconst_of};
use nanorust_ir::{BinaryOp, Body, InstData, Type, Value};

pub const ROOT_CHAIN_MAX: u32 = 16;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Root {
    Slot(u32),
    Data(u32),
    Value(Value),
}

#[derive(Clone, Copy)]
pub struct Loc {
    pub root: Root,
    pub offset: i64,
    pub size: u32,
}

pub fn root_of(body: &Body, mut value: Value, mut offset: i64) -> (Root, i64) {
    for _ in 0..ROOT_CHAIN_MAX {
        match def_data(body, value) {
            Some(InstData::StackAddr { slot, offset: base }) => return (Root::Slot(slot.0), offset + i64::from(base)),
            Some(InstData::DataAddr { data, offset: base }) => return (Root::Data(data.0), offset + i64::from(base)),
            Some(InstData::Binary { op: BinaryOp::Iadd, args }) => match iconst_of(body, args[1]) {
                Some(imm) => {
                    offset = offset.wrapping_add(Type::Ptr.sign_extend(imm) as i64);
                    value = args[0];
                }
                None => break,
            },
            _ => break,
        }
    }
    (Root::Value(value), offset)
}

pub struct Memory {
    pub escaped: Vec<bool>,
}

impl Memory {
    pub fn may_alias(&self, a: Loc, b: Loc) -> bool {
        let overlap = a.offset < b.offset + i64::from(b.size) && b.offset < a.offset + i64::from(a.size);
        match (a.root, b.root) {
            (x, y) if x == y => overlap,
            (Root::Slot(_), Root::Slot(_))
            | (Root::Data(_), Root::Data(_))
            | (Root::Slot(_), Root::Data(_))
            | (Root::Data(_), Root::Slot(_)) => false,
            (Root::Slot(slot), Root::Value(_)) | (Root::Value(_), Root::Slot(slot)) => self.escaped[slot as usize],
            _ => true,
        }
    }

    pub fn call_clobbers(&self, loc: Loc) -> bool {
        match loc.root {
            Root::Slot(slot) => self.escaped[slot as usize],
            _ => true,
        }
    }
}

pub fn escaped_slots(body: &Body, cfg: &Cfg) -> Vec<bool> {
    escapes(body, cfg, &mut |_, _| {})
}

pub fn escapes(body: &Body, cfg: &Cfg, seen: &mut dyn FnMut(u32, nanorust_ir::Block)) -> Vec<bool> {
    let mut escaped = vec![false; body.slots.len()];
    if body.slots.is_empty() {
        return escaped;
    }
    let mut addr: Vec<Option<u32>> = vec![None; body.values.len()];
    for block in &cfg.rpo {
        for inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::StackAddr { slot, .. } => addr[body.inst_results(*inst)[0].index()] = Some(slot.0),
                InstData::Binary { op: BinaryOp::Iadd, args } if iconst_of(body, args[1]).is_some() => {
                    if let Some(slot) = addr[args[0].index()] {
                        addr[body.inst_results(*inst)[0].index()] = Some(slot);
                    }
                    if let Some(slot) = addr[args[1].index()] {
                        escaped[slot as usize] = true;
                        seen(slot, *block);
                    }
                }
                InstData::Load { .. } => {}
                InstData::Store { args, .. } => {
                    if let Some(slot) = addr[args[0].index()] {
                        escaped[slot as usize] = true;
                        seen(slot, *block);
                    }
                }
                _ => body.for_each_arg(*inst, |value| {
                    if let Some(slot) = addr[value.index()] {
                        escaped[slot as usize] = true;
                        seen(slot, *block);
                    }
                }),
            }
        }
    }
    escaped
}
