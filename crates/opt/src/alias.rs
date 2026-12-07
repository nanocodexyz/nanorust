use crate::cfg::Cfg;
use crate::util::{def_data, iconst_of};
use nanorust_ir::{BinaryOp, Block, Body, CastOp, InstData, Module, Type, Value};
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
    pub slot_owner: Vec<u32>,
    pub owner: Vec<u32>,
    entry_param: Vec<u32>,
    entry_noalias: Vec<bool>,
    readonly_data: Vec<bool>,
}

impl Memory {
    pub fn new(module: &Module, body: &Body, cfg: &Cfg, noalias: &[Option<u32>]) -> Memory {
        let (slot_owner, escaped) = escapes_with_owners(body, cfg, &mut |_, _| {});
        let (entry_param, entry_noalias) = entry_param_owners(body, cfg, noalias);
        Memory {
            escaped,
            slot_owner,
            owner: noalias_owners(body, cfg, noalias),
            entry_param,
            entry_noalias,
            readonly_data: module.datas.iter().map(|d| !d.mutable).collect(),
        }
    }

    pub fn with_loop_scope(
        escaped: Vec<bool>,
        reaches: &[bool],
        module: &Module,
        body: &Body,
        cfg: &Cfg,
        noalias: &[Option<u32>],
    ) -> Memory {
        let (slot_owner, _) = slot_owners(body, cfg);
        let (entry_param, entry_noalias) = entry_param_owners(body, cfg, noalias);
        Memory {
            escaped,
            slot_owner,
            owner: noalias_owners_scoped(body, cfg, noalias, Some(reaches)),
            entry_param,
            entry_noalias,
            readonly_data: module.datas.iter().map(|d| !d.mutable).collect(),
        }
    }

    pub fn is_readonly_data(&self, loc: Loc) -> bool {
        match loc.root {
            Root::Data(data) => self.readonly_data.get(data as usize).copied().unwrap_or(false),
            _ => false,
        }
    }

    pub fn slot_of(&self, loc: Loc) -> u32 {
        match loc.root {
            Root::Slot(slot) => slot,
            Root::Value(value) => self.slot_owner.get(value.index()).copied().unwrap_or(NO_OWNER),
            _ => NO_OWNER,
        }
    }

    pub fn slot_of_value(&self, value: Value) -> u32 {
        self.slot_owner.get(value.index()).copied().unwrap_or(NO_OWNER)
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
        let (sa, sb) = (self.slot_of(a), self.slot_of(b));
        if sa != NO_OWNER && sb != NO_OWNER {
            if sa != sb {
                return false;
            }
            if a.root == b.root {
                return a.offset < b.offset + i64::from(b.size) && b.offset < a.offset + i64::from(a.size);
            }
            return true;
        }
        if sa != NO_OWNER && !self.escaped[sa as usize] && sb == NO_OWNER {
            return false;
        }
        if sb != NO_OWNER && !self.escaped[sb as usize] && sa == NO_OWNER {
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
        if self.is_readonly_data(loc) {
            return false;
        }
        if self.owner_of(loc) != NO_OWNER {
            return false;
        }
        let slot = self.slot_of(loc);
        if slot != NO_OWNER {
            return self.escaped[slot as usize];
        }
        true
    }
}

const MIXED: u32 = u32::MAX - 1;

fn slot_owners(body: &Body, cfg: &Cfg) -> (Vec<u32>, Vec<bool>) {
    if body.slots.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let mut owner = vec![NO_OWNER; body.values.len()];
    let mut escaped = vec![false; body.slots.len()];
    for _ in 0..4 {
        let mut param_changed = false;
        for &block in &cfg.rpo {
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::StackAddr { slot, .. } => {
                        let r = body.inst_results(inst)[0].index();
                        owner[r] = slot.0;
                    }
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args,
                    } => {
                        let a = owner[args[0].index()];
                        let b = owner[args[1].index()];
                        let r = body.inst_results(inst)[0].index();
                        let next = match (a, b, data) {
                            (NO_OWNER, NO_OWNER, _) => NO_OWNER,
                            (s, NO_OWNER, _) if s < MIXED => s,
                            (NO_OWNER, s, InstData::Binary { op: BinaryOp::Iadd, .. }) if s < MIXED => s,
                            _ => MIXED,
                        };
                        if next == MIXED {
                            if a < MIXED {
                                escaped[a as usize] = true;
                            }
                            if b < MIXED {
                                escaped[b as usize] = true;
                            }
                        }
                        owner[r] = next;
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg,
                    } if body.value_type(arg) == Type::Ptr => {
                        let next = owner[arg.index()];
                        let r = body.inst_results(inst)[0].index();
                        owner[r] = next;
                    }
                    InstData::Select { args } => {
                        let a = owner[args[1].index()];
                        let b = owner[args[2].index()];
                        let r = body.inst_results(inst)[0].index();
                        let next = if a == b {
                            a
                        } else if a == NO_OWNER && b == NO_OWNER {
                            NO_OWNER
                        } else {
                            MIXED
                        };
                        if next == MIXED {
                            if a < MIXED {
                                escaped[a as usize] = true;
                            }
                            if b < MIXED {
                                escaped[b as usize] = true;
                            }
                        }
                        owner[r] = next;
                    }
                    _ => {}
                }
                if data.is_terminator() {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                            let src = owner[arg.index()];
                            if src == NO_OWNER {
                                continue;
                            }
                            let dst = owner[param.index()];
                            let next = if dst == NO_OWNER || dst == src { src } else { MIXED };
                            if next == MIXED {
                                if src < MIXED {
                                    escaped[src as usize] = true;
                                }
                                if dst < MIXED {
                                    escaped[dst as usize] = true;
                                }
                            }
                            if owner[param.index()] != next {
                                owner[param.index()] = next;
                                param_changed = true;
                            }
                        }
                    });
                }
            }
        }
        if !param_changed {
            break;
        }
    }
    for &block in &cfg.rpo {
        if let Some(term) = body.terminator(block) {
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_call(call).block;
                let params = &body.blocks[target.index()].params;
                for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                    let dst = owner[param.index()];
                    let src = owner[arg.index()];
                    if dst < MIXED && src != dst {
                        escaped[dst as usize] = true;
                        owner[param.index()] = MIXED;
                    }
                }
            });
        }
    }
    for slot in owner.iter_mut() {
        if *slot == MIXED {
            *slot = NO_OWNER;
        }
    }
    (owner, escaped)
}

fn entry_param_owners(body: &Body, cfg: &Cfg, noalias: &[Option<u32>]) -> (Vec<u32>, Vec<bool>) {
    let entry = body.entry();
    let params = &body.blocks[entry.index()].params;
    let mut entry_noalias = vec![false; params.len()];
    let mut has_any = false;
    for (index, _) in params.iter().enumerate() {
        if noalias.get(index).copied().flatten().is_some() {
            entry_noalias[index] = true;
            has_any = true;
        }
    }
    let mut entry_param = vec![NO_OWNER; body.values.len()];
    for (index, param) in params.iter().enumerate() {
        entry_param[param.index()] = index as u32;
    }
    if !has_any {
        return (entry_param, entry_noalias);
    }
    for _ in 0..4 {
        let mut param_changed = false;
        for &block in &cfg.rpo {
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args,
                    } => {
                        let a = entry_param[args[0].index()];
                        let b = entry_param[args[1].index()];
                        let r = body.inst_results(inst)[0].index();
                        let next = match (a, b, data) {
                            (NO_OWNER, NO_OWNER, _) => NO_OWNER,
                            (p, NO_OWNER, _) if p < MIXED => p,
                            (NO_OWNER, p, InstData::Binary { op: BinaryOp::Iadd, .. }) if p < MIXED => p,
                            _ => MIXED,
                        };
                        entry_param[r] = next;
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg,
                    } if body.value_type(arg) == Type::Ptr => {
                        let next = entry_param[arg.index()];
                        let r = body.inst_results(inst)[0].index();
                        entry_param[r] = next;
                    }
                    _ => {}
                }
                if data.is_terminator() {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let target_params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                            let src = entry_param[arg.index()];
                            if src == NO_OWNER {
                                continue;
                            }
                            let dst = entry_param[param.index()];
                            let next = if dst == NO_OWNER || dst == src { src } else { MIXED };
                            if entry_param[param.index()] != next {
                                entry_param[param.index()] = next;
                                param_changed = true;
                            }
                        }
                    });
                }
            }
        }
        if !param_changed {
            break;
        }
    }
    for &block in &cfg.rpo {
        if let Some(term) = body.terminator(block) {
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_call(call).block;
                let target_params = &body.blocks[target.index()].params;
                for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                    let dst = entry_param[param.index()];
                    let src = entry_param[arg.index()];
                    if dst < MIXED && src != dst {
                        entry_param[param.index()] = MIXED;
                    }
                }
            });
        }
    }
    for slot in entry_param.iter_mut() {
        if *slot == MIXED {
            *slot = NO_OWNER;
        }
    }
    (entry_param, entry_noalias)
}

pub fn escaped_slots(body: &Body, cfg: &Cfg) -> Vec<bool> {
    escapes(body, cfg, &mut |_, _| {})
}

pub fn escapes(body: &Body, cfg: &Cfg, seen: &mut dyn FnMut(u32, Block)) -> Vec<bool> {
    escapes_with_owners(body, cfg, seen).1
}

fn escapes_with_owners(body: &Body, cfg: &Cfg, seen: &mut dyn FnMut(u32, Block)) -> (Vec<u32>, Vec<bool>) {
    if body.slots.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let (addr, mut escaped) = slot_owners(body, cfg);
    for (slot, &esc) in escaped.iter().enumerate() {
        if esc {
            seen(slot as u32, body.entry());
        }
    }
    for &block in &cfg.rpo {
        for &inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::StackAddr { .. } | InstData::Load { .. } | InstData::Icmp { .. } => {}
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args,
                } => {
                    let a = addr[args[0].index()];
                    let b = addr[args[1].index()];
                    if a != NO_OWNER && b != NO_OWNER {
                        escaped[a as usize] = true;
                        seen(a, block);
                        escaped[b as usize] = true;
                        seen(b, block);
                    } else if matches!(data, InstData::Binary { op: BinaryOp::Isub, .. }) && b != NO_OWNER {
                        escaped[b as usize] = true;
                        seen(b, block);
                    }
                }
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg,
                } if body.value_type(arg) == Type::Ptr => {}
                InstData::Select { args } => {
                    let c = addr[args[0].index()];
                    if c != NO_OWNER {
                        escaped[c as usize] = true;
                        seen(c, block);
                    }
                    let a = addr[args[1].index()];
                    let b = addr[args[2].index()];
                    if a != b {
                        if a != NO_OWNER {
                            escaped[a as usize] = true;
                            seen(a, block);
                        }
                        if b != NO_OWNER {
                            escaped[b as usize] = true;
                            seen(b, block);
                        }
                    }
                }
                InstData::Store { args, .. } => {
                    let s = addr[args[0].index()];
                    if s != NO_OWNER {
                        escaped[s as usize] = true;
                        seen(s, block);
                    }
                }
                InstData::Memcpy { args } | InstData::Memmove { args } => {
                    let s = addr[args[2].index()];
                    if s != NO_OWNER {
                        escaped[s as usize] = true;
                        seen(s, block);
                    }
                }
                InstData::Memset { args } => {
                    for &v in &args[1..] {
                        let s = addr[v.index()];
                        if s != NO_OWNER {
                            escaped[s as usize] = true;
                            seen(s, block);
                        }
                    }
                }
                InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } => {
                    body.for_each_arg(inst, |value| {
                        let s = addr[value.index()];
                        if s != NO_OWNER {
                            escaped[s as usize] = true;
                            seen(s, block);
                        }
                    });
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                            let s = addr[arg.index()];
                            if s != NO_OWNER && addr[param.index()] != s {
                                escaped[s as usize] = true;
                                seen(s, block);
                            }
                        }
                    });
                }
                _ => {
                    body.for_each_arg(inst, |value| {
                        let s = addr[value.index()];
                        if s != NO_OWNER {
                            escaped[s as usize] = true;
                            seen(s, block);
                        }
                    });
                    if data.is_terminator() {
                        crate::cfg::for_each_successor(body, inst, |call| {
                            let target = body.block_call(call).block;
                            let params = &body.blocks[target.index()].params;
                            for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                                let s = addr[arg.index()];
                                if s != NO_OWNER && addr[param.index()] != s {
                                    escaped[s as usize] = true;
                                    seen(s, block);
                                }
                            }
                        });
                    }
                }
            }
        }
    }
    (addr, escaped)
}

fn noalias_owners(body: &Body, cfg: &Cfg, noalias: &[Option<u32>]) -> Vec<u32> {
    noalias_owners_scoped(body, cfg, noalias, None)
}

fn noalias_owners_scoped(body: &Body, cfg: &Cfg, noalias: &[Option<u32>], reaches: Option<&[bool]>) -> Vec<u32> {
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
    let mut captured = vec![false; params.len()];
    for _ in 0..4 {
        let mut param_changed = false;
        for &block in &cfg.rpo {
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args,
                    } => {
                        let (a, b) = (owner[args[0].index()], owner[args[1].index()]);
                        let r = body.inst_results(inst)[0].index();
                        let next = match (a, b, data) {
                            (NO_OWNER, NO_OWNER, _) => NO_OWNER,
                            (x, NO_OWNER, _) if x < MIXED => x,
                            (NO_OWNER, x, InstData::Binary { op: BinaryOp::Iadd, .. }) if x < MIXED => x,
                            _ => MIXED,
                        };
                        owner[r] = next;
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg,
                    } if body.value_type(arg) == Type::Ptr => {
                        let next = owner[arg.index()];
                        let r = body.inst_results(inst)[0].index();
                        owner[r] = next;
                    }
                    _ => {}
                }
                if matches!(data, InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. }) {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let target_params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                            let src = owner[arg.index()];
                            if src == NO_OWNER {
                                continue;
                            }
                            let dst = owner[param.index()];
                            let next = if dst == NO_OWNER || dst == src { src } else { MIXED };
                            if owner[param.index()] != next {
                                owner[param.index()] = next;
                                param_changed = true;
                            }
                        }
                    });
                }
            }
        }
        if !param_changed {
            break;
        }
    }
    for &block in &cfg.rpo {
        if let Some(term) = body.terminator(block) {
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_call(call).block;
                let target_params = &body.blocks[target.index()].params;
                for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                    let dst = owner[param.index()];
                    let src = owner[arg.index()];
                    if dst < MIXED && src != dst {
                        captured[dst as usize] = true;
                        owner[param.index()] = MIXED;
                    }
                }
            });
        }
    }
    let capture = |owner: &[u32], value: Value, captured: &mut [bool]| {
        let index = owner[value.index()];
        if index < MIXED {
            captured[index as usize] = true;
        }
    };
    for &block in &cfg.rpo {
        if reaches.is_some_and(|r| !r[block.index()]) {
            continue;
        }
        for &inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args,
                } => {
                    let (a, b) = (owner[args[0].index()], owner[args[1].index()]);
                    if a != NO_OWNER && b != NO_OWNER {
                        capture(&owner, args[0], &mut captured);
                        capture(&owner, args[1], &mut captured);
                    } else if matches!(data, InstData::Binary { op: BinaryOp::Isub, .. }) && b != NO_OWNER {
                        capture(&owner, args[1], &mut captured);
                    }
                }
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg,
                } if body.value_type(arg) == Type::Ptr => {}
                InstData::Load { .. } | InstData::Icmp { .. } => {}
                InstData::Memcpy { args } | InstData::Memmove { args } => capture(&owner, args[2], &mut captured),
                InstData::Memset { args } => {
                    capture(&owner, args[1], &mut captured);
                    capture(&owner, args[2], &mut captured);
                }
                InstData::Store { args, .. } => capture(&owner, args[0], &mut captured),
                InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } => {
                    body.for_each_arg(inst, |value| capture(&owner, value, &mut captured));
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let target_params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                            let src = owner[arg.index()];
                            if src < MIXED && owner[param.index()] != src {
                                captured[src as usize] = true;
                            }
                        }
                    });
                }
                _ => {
                    body.for_each_arg(inst, |value| capture(&owner, value, &mut captured));
                    if data.is_terminator() {
                        crate::cfg::for_each_successor(body, inst, |call| {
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
        if *index == MIXED || (*index != NO_OWNER && captured[*index as usize]) {
            *index = NO_OWNER;
        }
    }
    owner
}
