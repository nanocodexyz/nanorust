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

#[derive(Clone, Copy, PartialEq, Eq)]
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
    if !has_any && (body.slots.is_empty() || params.is_empty()) {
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
                    match data {
                        InstData::Brif { cond, .. } => {
                            let s = addr[cond.index()];
                            if s != NO_OWNER {
                                escaped[s as usize] = true;
                                seen(s, block);
                            }
                        }
                        InstData::Switch { arg, .. } => {
                            let s = addr[arg.index()];
                            if s != NO_OWNER {
                                escaped[s as usize] = true;
                                seen(s, block);
                            }
                        }
                        _ => {}
                    }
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
                InstData::Invoke { args, .. } => {
                    for &arg in body.list(args) {
                        let s = addr[arg.index()];
                        if s != NO_OWNER {
                            escaped[s as usize] = true;
                            seen(s, block);
                        }
                    }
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
                    InstData::Select { args } => {
                        let (a, b) = (owner[args[1].index()], owner[args[2].index()]);
                        let next = if a == b {
                            a
                        } else if a == NO_OWNER && b == NO_OWNER {
                            NO_OWNER
                        } else {
                            MIXED
                        };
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
                InstData::Select { args } => {
                    capture(&owner, args[0], &mut captured);
                    if owner[args[1].index()] != owner[args[2].index()] {
                        capture(&owner, args[1], &mut captured);
                        capture(&owner, args[2], &mut captured);
                    }
                }
                InstData::Return { .. } => {}
                InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } => {
                    match data {
                        InstData::Brif { cond, .. } => capture(&owner, cond, &mut captured),
                        InstData::Switch { arg, .. } => capture(&owner, arg, &mut captured),
                        _ => {}
                    }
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
                InstData::Invoke { args, .. } => {
                    for &arg in body.list(args) {
                        capture(&owner, arg, &mut captured);
                    }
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

pub fn is_readonly_import(name: &str) -> bool {
    matches!(
        name,
        "memcmp"
            | "bcmp"
            | "strlen"
            | "memchr"
            | "memrchr"
            | "strnlen"
            | "strcmp"
            | "strncmp"
            | "__rust_no_alloc_shim_is_unstable_v2"
            | "sqrt"
            | "sqrtf"
            | "fabs"
            | "fabsf"
            | "floor"
            | "floorf"
            | "ceil"
            | "ceilf"
            | "trunc"
            | "truncf"
            | "round"
            | "roundf"
            | "fma"
            | "fmaf"
            | "sin"
            | "cos"
            | "tan"
            | "exp"
            | "exp2"
            | "log"
            | "log2"
            | "log10"
            | "pow"
            | "sinf"
            | "cosf"
            | "tanf"
            | "expf"
            | "exp2f"
            | "logf"
            | "log2f"
            | "log10f"
            | "powf"
            | "copysign"
            | "copysignf"
            | "cbrt"
            | "cbrtf"
            | "hypot"
            | "hypotf"
            | "expm1"
            | "expm1f"
            | "log1p"
            | "log1pf"
            | "asin"
            | "asinf"
            | "acos"
            | "acosf"
            | "atan"
            | "atanf"
            | "atan2"
            | "atan2f"
            | "sinh"
            | "sinhf"
            | "cosh"
            | "coshf"
            | "tanh"
            | "tanhf"
            | "fmod"
            | "fmodf"
            | "fmin"
            | "fminf"
            | "fmax"
            | "fmaxf"
            | "rint"
            | "rintf"
            | "nearbyint"
            | "nearbyintf"
    )
}

pub fn is_readonly_call(module: &Module, readonly: &[bool], data: InstData) -> bool {
    match data {
        InstData::Call {
            callee: nanorust_ir::Callee::Direct(f),
            ..
        } => {
            if let Some(&flag) = readonly.get(f.index()) {
                return flag;
            }
            let func = module.func(f);
            func.linkage == nanorust_ir::Linkage::Import && is_readonly_import(&func.name)
        }
        InstData::Invoke {
            callee: nanorust_ir::Callee::Direct(f),
            ..
        } => {
            let func = module.func(f);
            func.linkage == nanorust_ir::Linkage::Import && is_readonly_import(&func.name)
        }
        _ => false,
    }
}

fn reaches_return(body: &Body) -> Vec<bool> {
    let mut reaches = vec![false; body.blocks.len()];
    for &block in &body.layout {
        if let Some(term) = body.terminator(block)
            && matches!(body.insts[term.index()], InstData::Return { .. })
        {
            reaches[block.index()] = true;
        }
    }
    loop {
        let mut changed = false;
        for &block in body.layout.iter().rev() {
            if reaches[block.index()] {
                continue;
            }
            let Some(term) = body.terminator(block) else {
                continue;
            };
            let mut hits = false;
            crate::cfg::for_each_successor(body, term, |call| {
                if reaches[body.block_call(call).block.index()] {
                    hits = true;
                }
            });
            if hits {
                reaches[block.index()] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    reaches
}

fn local_slot_of(body: &Body, mut value: Value) -> Option<u32> {
    for _ in 0..ROOT_CHAIN_MAX {
        match def_data(body, value) {
            Some(InstData::StackAddr { slot, .. }) => return Some(slot.0),
            Some(InstData::Binary {
                op: BinaryOp::Iadd | BinaryOp::Isub,
                args,
            }) => {
                if iconst_of(body, args[1]).is_some() {
                    value = args[0];
                } else if matches!(def_data(body, value), Some(InstData::Binary { op: BinaryOp::Iadd, .. }))
                    && iconst_of(body, args[0]).is_some()
                {
                    value = args[1];
                } else {
                    return None;
                }
            }
            Some(InstData::Cast {
                op: CastOp::Bitcast,
                to: Type::Ptr,
                arg,
            }) if body.value_type(arg) == Type::Ptr => {
                value = arg;
            }
            _ => return None,
        }
    }
    None
}

pub fn compute_readonly(module: &Module) -> Vec<bool> {
    let count = module.funcs.len();
    let mut readonly = vec![false; count];
    let mut edge_start = vec![0u32; count + 1];
    let mut edges: Vec<u32> = Vec::new();
    let mut slot_escaped: Vec<bool> = Vec::new();
    for (idx, func) in module.funcs.iter().enumerate() {
        edge_start[idx] = edges.len() as u32;
        let Some(body) = func.body.as_ref() else {
            readonly[idx] = func.linkage == nanorust_ir::Linkage::Import && is_readonly_import(&func.name);
            continue;
        };
        if body.blocks.is_empty() {
            readonly[idx] = true;
            continue;
        }
        slot_escaped.clear();
        slot_escaped.resize(body.slots.len(), false);
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Load { .. } | InstData::Icmp { .. } => {}
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg,
                    } if body.value_type(arg) == Type::Ptr => {}
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args,
                    } => {
                        let c0 = iconst_of(body, args[0]).is_some();
                        let c1 = iconst_of(body, args[1]).is_some();
                        if !c1 {
                            if let Some(s) = local_slot_of(body, args[1]) {
                                slot_escaped[s as usize] = true;
                            }
                            if (!c0 || matches!(data, InstData::Binary { op: BinaryOp::Isub, .. }))
                                && let Some(s) = local_slot_of(body, args[0])
                            {
                                slot_escaped[s as usize] = true;
                            }
                        }
                    }
                    InstData::Store { args, .. } => {
                        if let Some(s) = local_slot_of(body, args[0]) {
                            slot_escaped[s as usize] = true;
                        }
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } => {
                        if let Some(s) = local_slot_of(body, args[2]) {
                            slot_escaped[s as usize] = true;
                        }
                    }
                    InstData::Memset { args } => {
                        if let Some(s) = local_slot_of(body, args[1]) {
                            slot_escaped[s as usize] = true;
                        }
                        if let Some(s) = local_slot_of(body, args[2]) {
                            slot_escaped[s as usize] = true;
                        }
                    }
                    _ => {
                        body.for_each_arg(inst, |v| {
                            if let Some(s) = local_slot_of(body, v) {
                                slot_escaped[s as usize] = true;
                            }
                        });
                        if data.is_terminator() {
                            crate::cfg::for_each_successor(body, inst, |call| {
                                for &v in body.block_call_args(call) {
                                    if let Some(s) = local_slot_of(body, v) {
                                        slot_escaped[s as usize] = true;
                                    }
                                }
                            });
                        }
                    }
                }
            }
        }
        let ret_reach = reaches_return(body);
        let mut ok = true;
        let start = edges.len();
        'blocks: for &block in &body.layout {
            if !ret_reach[block.index()] {
                continue;
            }
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Store { flags, args, .. } => {
                        if flags.volatile || !local_slot_of(body, args[1]).is_some_and(|s| !slot_escaped[s as usize]) {
                            ok = false;
                            break 'blocks;
                        }
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                        if !local_slot_of(body, args[0]).is_some_and(|s| !slot_escaped[s as usize]) {
                            ok = false;
                            break 'blocks;
                        }
                    }
                    InstData::Load { flags, .. } => {
                        if flags.volatile {
                            ok = false;
                            break 'blocks;
                        }
                    }
                    InstData::Call { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                        nanorust_ir::Callee::Direct(cid) => {
                            if cid.index() != idx {
                                edges.push(cid.0);
                            }
                        }
                        nanorust_ir::Callee::Indirect { .. } => {
                            ok = false;
                            break 'blocks;
                        }
                    },
                    InstData::AtomicLoad { .. }
                    | InstData::AtomicStore { .. }
                    | InstData::AtomicRmw { .. }
                    | InstData::AtomicCas { .. }
                    | InstData::Fence { .. }
                    | InstData::X86 { .. }
                    | InstData::Arm { .. } => {
                        ok = false;
                        break 'blocks;
                    }
                    _ => {}
                }
            }
        }
        if !ok {
            edges.truncate(start);
        }
        readonly[idx] = ok;
    }
    edge_start[count] = edges.len() as u32;
    loop {
        let mut changed = false;
        for idx in 0..count {
            if !readonly[idx] {
                continue;
            }
            let s = edge_start[idx] as usize;
            let e = edge_start[idx + 1] as usize;
            for &callee in &edges[s..e] {
                if !readonly[callee as usize] {
                    readonly[idx] = false;
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }
    readonly
}
