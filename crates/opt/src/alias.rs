use crate::cfg::Cfg;
use crate::util::{def_data, iconst_of};
use nanorust_ir::{BinaryOp, Body, InstData, Type, Value};
use nanorust_sim_core::{Canary, armed};

pub const ROOT_CHAIN_MAX: u32 = 16;
pub const NO_OWNER: u32 = u32::MAX;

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
            Some(InstData::StackAddr { slot, offset: base }) => {
                return (Root::Slot(slot.0), offset.wrapping_add(i64::from(base)));
            }
            Some(InstData::DataAddr { data, offset: base }) => {
                return (Root::Data(data.0), offset.wrapping_add(i64::from(base)));
            }
            Some(InstData::Binary { op: BinaryOp::Iadd, args }) => {
                if let Some(imm) = iconst_of(body, args[1]) {
                    offset = offset.wrapping_add(Type::Ptr.sign_extend(imm) as i64);
                    value = args[0];
                } else if let Some(imm) = iconst_of(body, args[0]) {
                    offset = offset.wrapping_add(Type::Ptr.sign_extend(imm) as i64);
                    value = args[1];
                } else {
                    break;
                }
            }
            Some(InstData::Cast {
                op: nanorust_ir::CastOp::Bitcast,
                arg,
                ..
            }) => {
                value = arg;
            }
            _ => break,
        }
    }
    (Root::Value(value), offset)
}

pub struct Memory {
    pub escaped: Vec<bool>,
    pub owner: Vec<u32>,
    entry_param: Vec<u32>,
    entry_noalias: Vec<bool>,
}

impl Memory {
    pub fn new(escaped: Vec<bool>) -> Memory {
        Memory {
            escaped,
            owner: Vec::new(),
            entry_param: Vec::new(),
            entry_noalias: Vec::new(),
        }
    }

    pub fn with_noalias(escaped: Vec<bool>, body: &Body, cfg: &Cfg, noalias: &[Option<u32>]) -> Memory {
        let entry = body.entry();
        let params = &body.blocks[entry.index()].params;
        let mut entry_param = vec![NO_OWNER; body.values.len()];
        let mut entry_noalias = vec![false; params.len()];
        for (index, param) in params.iter().enumerate() {
            entry_param[param.index()] = index as u32;
            if noalias.get(index).copied().flatten().is_some() {
                entry_noalias[index] = true;
            }
        }
        Memory {
            escaped,
            owner: noalias_owners(body, cfg, noalias),
            entry_param,
            entry_noalias,
        }
    }

    fn owner_of(&self, loc: Loc) -> u32 {
        match loc.root {
            Root::Value(value) => self.owner.get(value.index()).copied().unwrap_or(NO_OWNER),
            _ => NO_OWNER,
        }
    }

    fn entry_param_of(&self, loc: Loc) -> u32 {
        match loc.root {
            Root::Value(value) => self.entry_param.get(value.index()).copied().unwrap_or(NO_OWNER),
            _ => NO_OWNER,
        }
    }

    pub fn may_alias(&self, a: Loc, b: Loc) -> bool {
        let (owner_a, owner_b) = (self.owner_of(a), self.owner_of(b));
        if owner_a != owner_b && (owner_a != NO_OWNER || owner_b != NO_OWNER) {
            return false;
        }
        let (pa, pb) = (self.entry_param_of(a), self.entry_param_of(b));
        if pa != NO_OWNER && pb != NO_OWNER && pa != pb && (self.entry_noalias[pa as usize] || self.entry_noalias[pb as usize]) {
            return false;
        }
        let overlap = a.offset < b.offset + i64::from(b.size) && b.offset < a.offset + i64::from(a.size);
        match (a.root, b.root) {
            (x, y) if x == y => overlap,
            (Root::Slot(_), Root::Slot(_))
            | (Root::Data(_), Root::Data(_))
            | (Root::Slot(_), Root::Data(_))
            | (Root::Data(_), Root::Slot(_)) => false,
            (Root::Slot(slot), Root::Value(_)) => self.escaped[slot as usize] && pb == NO_OWNER,
            (Root::Value(_), Root::Slot(slot)) => self.escaped[slot as usize] && pa == NO_OWNER,
            _ => true,
        }
    }

    pub fn call_clobbers(&self, loc: Loc) -> bool {
        if self.owner_of(loc) != NO_OWNER {
            return false;
        }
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

fn noalias_owners(body: &Body, cfg: &Cfg, noalias: &[Option<u32>]) -> Vec<u32> {
    let entry = body.entry();
    let params = &body.blocks[entry.index()].params;
    if !(0..params.len()).any(|index| noalias.get(index).copied().flatten().is_some()) {
        return Vec::new();
    }
    let planted = armed(Canary::OptNoAlias);
    let mut owner = vec![NO_OWNER; body.values.len()];
    for (index, param) in params.iter().enumerate() {
        if noalias.get(index).copied().flatten().is_some() {
            owner[param.index()] = index as u32;
        }
    }
    let mut captured = vec![false; body.blocks[entry.index()].params.len()];
    let capture = |owner: &[u32], value: Value, captured: &mut [bool]| {
        let index = owner[value.index()];
        if index != NO_OWNER {
            captured[index as usize] = true;
        }
    };
    for block in &cfg.rpo {
        for inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args,
                } => {
                    let (a, b) = (owner[args[0].index()], owner[args[1].index()]);
                    let result = body.inst_results(*inst)[0];
                    match (a, b) {
                        (NO_OWNER, NO_OWNER) => {}
                        (x, NO_OWNER) | (NO_OWNER, x) => owner[result.index()] = x,
                        _ => {
                            capture(&owner, args[0], &mut captured);
                            capture(&owner, args[1], &mut captured);
                        }
                    }
                }
                InstData::Cast {
                    op: nanorust_ir::CastOp::Bitcast,
                    arg,
                    ..
                } => {
                    let result = body.inst_results(*inst)[0];
                    owner[result.index()] = owner[arg.index()];
                }
                InstData::Load { .. } | InstData::Icmp { .. } => {}
                InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                    capture(&owner, args[2], &mut captured)
                }
                InstData::Store { args, .. } => capture(&owner, args[0], &mut captured),
                _ => {
                    body.for_each_arg(*inst, |value| capture(&owner, value, &mut captured));
                    if data.is_terminator() {
                        crate::cfg::for_each_successor(body, *inst, |call| {
                            for value in body.block_call_args(call) {
                                capture(&owner, *value, &mut captured);
                            }
                        });
                    }
                }
            }
        }
    }
    if planted {
        captured.iter_mut().for_each(|flag| *flag = false);
    }
    for index in owner.iter_mut() {
        if *index != NO_OWNER && captured[*index as usize] {
            *index = NO_OWNER;
        }
    }
    owner
}
