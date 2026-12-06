use crate::alias::{Loc, Memory, Root, escaped_slots, escapes, root_of};
use crate::cfg::Cfg;
use crate::util::{can_trap, iconst_of, incoming_edges, is_pure, remove_unreachable, set_call};
use nanorust_ir::{Block, Body, Inst, InstData, MemFlags, Type, Value};
use nanorust_sim_core::{Canary, armed};

pub const LOOP_BLOCKS_MAX: usize = 4096;
pub const ROUNDS_MAX: u32 = 8;

struct Loop {
    header: Block,
    blocks: Vec<Block>,
}

fn find_loops(body: &Body, cfg: &Cfg) -> Vec<Loop> {
    let mut loops: Vec<Loop> = Vec::new();
    for header in &cfg.rpo {
        let latches: Vec<Block> = cfg
            .preds(*header)
            .iter()
            .copied()
            .filter(|pred| cfg.dominates(*header, *pred))
            .collect();
        if latches.is_empty() {
            continue;
        }
        let mut in_loop = vec![false; body.blocks.len()];
        in_loop[header.index()] = true;
        let mut blocks = vec![*header];
        let mut work = latches.clone();
        while let Some(block) = work.pop() {
            if in_loop[block.index()] {
                continue;
            }
            in_loop[block.index()] = true;
            blocks.push(block);
            for pred in cfg.preds(block) {
                if !in_loop[pred.index()] {
                    work.push(*pred);
                }
            }
        }
        if blocks.len() <= LOOP_BLOCKS_MAX {
            loops.push(Loop { header: *header, blocks });
        }
    }
    loops.sort_by_key(|lp| lp.blocks.len());
    loops
}

fn existing_preheader(body: &Body, cfg: &Cfg, lp: &Loop, in_loop: &[bool]) -> Option<Block> {
    let outside: Vec<Block> = cfg.preds(lp.header).iter().copied().filter(|pred| !in_loop[pred.index()]).collect();
    if outside.len() != 1 || cfg.edges_in[lp.header.index()] as usize != cfg.preds(lp.header).len() {
        return None;
    }
    let pred = outside[0];
    let term = body.terminator(pred)?;
    if matches!(body.insts[term.index()], InstData::Jump { .. }) {
        return Some(pred);
    }
    None
}

fn make_preheader(body: &mut Body, lp: &Loop, in_loop: &[bool]) -> bool {
    if body.blocks[lp.header.index()].catch {
        return false;
    }
    let incoming = incoming_edges(body);
    let outside_edges: Vec<_> = incoming[lp.header.index()]
        .iter()
        .filter(|edge| !in_loop[edge.from.index()])
        .collect();
    if outside_edges.is_empty() || outside_edges.iter().any(|edge| edge.invoke) {
        return false;
    }
    let header = lp.header;
    let fresh = body.make_block();
    let types: Vec<_> = body.block_params(header).iter().map(|param| body.value_type(*param)).collect();
    let params: Vec<Value> = types.iter().map(|ty| body.append_block_param(fresh, *ty)).collect();
    for edge in outside_edges {
        let args = body.block_call_args(edge.call).to_vec();
        set_call(body, edge.call, fresh, &args);
    }
    let dest = body.make_block_call(header, &params);
    let jump = body.make_inst(InstData::Jump { dest }, &[]);
    body.blocks[fresh.index()].insts.push(jump);
    let at = body.layout.iter().position(|block| *block == header).expect("header placed");
    body.layout.insert(at, fresh);
    true
}

fn hoistable(body: &Body, data: &InstData) -> bool {
    if armed(Canary::OptLicm) && matches!(data, InstData::Load { .. }) {
        return true;
    }
    !can_trap(body, data)
        && !matches!(
            data,
            InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::StackAddr { .. }
                | InstData::FuncAddr { .. }
                | InstData::DataAddr { .. }
        )
}

pub fn run(body: &mut Body, noalias: &[Option<u32>]) -> bool {
    remove_unreachable(body);
    let mut changed = false;
    for _ in 0..ROUNDS_MAX {
        let (round, restart) = round(body, noalias);
        changed |= round;
        if !restart {
            break;
        }
    }
    changed
}

struct Writes {
    locs: Vec<Loc>,
    calls: bool,
    unknown: bool,
}

fn loop_writes(body: &Body, lp: &Loop) -> Writes {
    let mut writes = Writes {
        locs: Vec::new(),
        calls: false,
        unknown: false,
    };
    let span = |body: &Body, pointer: Value, len: Value| -> Loc {
        let (root, offset) = root_of(body, pointer, 0);
        let size = iconst_of(body, len).and_then(|len| u32::try_from(len).ok()).unwrap_or(u32::MAX);
        Loc { root, offset, size }
    };
    for block in &lp.blocks {
        for inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::Store { flags, offset, args } if !flags.volatile => {
                    let (root, base) = root_of(body, args[1], i64::from(offset));
                    writes.locs.push(Loc {
                        root,
                        offset: base,
                        size: body.value_type(args[0]).bytes(),
                    });
                }
                InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                    writes.locs.push(span(body, args[0], args[2]));
                }
                InstData::Call { .. } | InstData::Invoke { .. } => writes.calls = true,
                InstData::Load { flags, .. } if !flags.volatile => {}
                InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } | InstData::Return { .. } => {}
                InstData::Trap | InstData::Unreachable => {}
                other if is_pure(&other) => {}
                _ => writes.unknown = true,
            }
        }
    }
    writes
}

struct Hoist<'a> {
    memory: &'a Memory,
    writes: Writes,
    noalias: &'a [Option<u32>],
    params: Vec<Value>,
}

impl Hoist<'_> {
    fn load(&self, body: &Body, header: Block, block: Block, position: usize, data: InstData) -> bool {
        let InstData::Load { ty, flags, offset, addr } = data else {
            return false;
        };
        if flags.volatile || self.writes.unknown {
            return false;
        }
        let (root, base) = root_of(body, addr, i64::from(offset));
        let loc = Loc {
            root,
            offset: base,
            size: ty.bytes(),
        };
        if self.writes.calls && self.memory.call_clobbers(loc) {
            return false;
        }
        if self.writes.locs.iter().any(|write| self.memory.may_alias(*write, loc)) {
            return false;
        }
        let dereferenceable = match root {
            Root::Value(value) => self.params.iter().zip(self.noalias).any(|(param, facts)| {
                *param == value && facts.is_some_and(|bytes| base >= 0 && base + i64::from(ty.bytes()) <= i64::from(bytes))
            }),
            _ => false,
        };
        let first = block == header
            && body.blocks[block.index()].insts[..position]
                .iter()
                .all(|earlier| !can_trap(body, &body.insts[earlier.index()]));
        dereferenceable || first
    }
}

fn round(body: &mut Body, noalias: &[Option<u32>]) -> (bool, bool) {
    let mut changed = false;
    let cfg = Cfg::new(body);
    let loops = find_loops(body, &cfg);
    let memory = Memory::with_noalias(escaped_slots(body, &cfg), body, &cfg, noalias);
    let params = body.blocks[body.entry().index()].params.clone();
    let mut defined_in: Vec<u32> = vec![u32::MAX; body.values.len()];
    for block in &body.layout {
        for param in &body.blocks[block.index()].params {
            defined_in[param.index()] = block.0;
        }
        for inst in &body.blocks[block.index()].insts {
            for result in body.inst_results(*inst) {
                defined_in[result.index()] = block.0;
            }
        }
    }
    for lp in &loops {
        let mut in_loop = vec![false; body.blocks.len()];
        for block in &lp.blocks {
            in_loop[block.index()] = true;
        }
        let mut candidates: Vec<(Block, Inst)> = Vec::new();
        let mut hoisted = vec![false; body.values.len()];
        let hoist = Hoist {
            memory: &memory,
            writes: loop_writes(body, lp),
            noalias,
            params: params.clone(),
        };
        for block in cfg.rpo.iter().filter(|block| in_loop[block.index()]) {
            for (position, inst) in body.blocks[block.index()].insts.iter().enumerate() {
                let data = body.insts[inst.index()];
                if !hoistable(body, &data) && !hoist.load(body, lp.header, *block, position, data) {
                    continue;
                }
                let mut invariant = true;
                body.for_each_arg(*inst, |value| {
                    let block_of = defined_in.get(value.index()).copied().unwrap_or(u32::MAX);
                    let inside = block_of != u32::MAX && in_loop[block_of as usize];
                    if inside && !hoisted.get(value.index()).copied().unwrap_or(false) {
                        invariant = false;
                    }
                });
                if !invariant {
                    continue;
                }
                for result in body.inst_results(*inst) {
                    hoisted[result.index()] = true;
                }
                candidates.push((*block, *inst));
            }
        }
        if candidates.is_empty() {
            if let Some(pre) = existing_preheader(body, &cfg, lp, &in_loop)
                && promote(body, &cfg, lp, &in_loop, pre, &defined_in)
            {
                return (true, true);
            }
            continue;
        }
        let Some(pre) = existing_preheader(body, &cfg, lp, &in_loop) else {
            if make_preheader(body, lp, &in_loop) {
                return (true, true);
            }
            continue;
        };
        let moved: Vec<Inst> = candidates.iter().map(|(_, inst)| *inst).collect();
        for (block, inst) in &candidates {
            body.blocks[block.index()].insts.retain(|candidate| candidate != inst);
            for result in body.inst_results(*inst).to_vec() {
                defined_in[result.index()] = pre.0;
            }
        }
        let insts = &mut body.blocks[pre.index()].insts;
        let term = insts.pop().expect("preheader has a terminator");
        insts.extend(moved);
        insts.push(term);
        changed = true;
    }
    (changed, false)
}

#[derive(Clone, Copy)]
struct Access {
    inst: Inst,
    addr: Value,
    offset: i32,
    ty: Type,
    flags: MemFlags,
    store: bool,
    loc: Loc,
}

fn promote(body: &mut Body, cfg: &Cfg, lp: &Loop, in_loop: &[bool], pre: Block, defined_in: &[u32]) -> bool {
    if body.slots.is_empty() {
        return false;
    }
    let mut accesses: Vec<Access> = Vec::new();
    for block in &lp.blocks {
        for inst in &body.blocks[block.index()].insts {
            let (addr, offset, ty, flags, store) = match body.insts[inst.index()] {
                InstData::Load { ty, flags, offset, addr } => (addr, offset, ty, flags, false),
                InstData::Store { flags, offset, args } => (args[1], offset, body.value_type(args[0]), flags, true),
                InstData::Call { .. }
                | InstData::Invoke { .. }
                | InstData::Memcpy { .. }
                | InstData::Memmove { .. }
                | InstData::Memset { .. }
                | InstData::AtomicLoad { .. }
                | InstData::AtomicStore { .. }
                | InstData::AtomicRmw { .. }
                | InstData::AtomicCas { .. }
                | InstData::Fence { .. } => return false,
                _ => continue,
            };
            if flags.volatile {
                return false;
            }
            let (root, base) = root_of(body, addr, i64::from(offset));
            let loc = Loc {
                root,
                offset: base,
                size: ty.bytes(),
            };
            accesses.push(Access {
                inst: *inst,
                addr,
                offset,
                ty,
                flags,
                store,
                loc,
            });
        }
    }
    let mut reaches = vec![false; body.blocks.len()];
    let mut work = vec![lp.header];
    reaches[lp.header.index()] = true;
    while let Some(block) = work.pop() {
        for pred in cfg.preds(block) {
            if !reaches[pred.index()] {
                reaches[pred.index()] = true;
                work.push(*pred);
            }
        }
    }
    let mut early = vec![false; body.slots.len()];
    let escaped = escapes(body, cfg, &mut |slot, block| {
        if reaches[block.index()] {
            early[slot as usize] = true;
        }
    });
    let memory = Memory::new(early);
    let invariant = |value: Value| -> bool {
        let block_of = defined_in.get(value.index()).copied().unwrap_or(u32::MAX);
        block_of == u32::MAX || !in_loop[block_of as usize]
    };
    for candidate in &accesses {
        let Root::Slot(slot) = candidate.loc.root else { continue };
        if !escaped[slot as usize] || !invariant(candidate.addr) {
            continue;
        }
        let size = i64::from(body.slots[slot as usize].size);
        if candidate.loc.offset < 0 || candidate.loc.offset + i64::from(candidate.ty.bytes()) > size {
            continue;
        }
        let same = |other: &Access| other.addr == candidate.addr && other.offset == candidate.offset && other.ty == candidate.ty;
        let group: Vec<Access> = accesses.iter().copied().filter(|other| same(other)).collect();
        if !group.iter().any(|access| access.store) || !group.iter().any(|access| !access.store) {
            continue;
        }
        if accesses
            .iter()
            .any(|other| !same(other) && memory.may_alias(other.loc, candidate.loc))
        {
            continue;
        }
        let align_log2 = group.iter().map(|access| access.flags.align_log2).min().expect("non-empty group");
        let outer = MemFlags {
            align_log2,
            volatile: false,
        };
        let ty = candidate.ty;
        let inner = MemFlags::aligned(ty.bytes());
        let shadow = body.make_slot(ty.bytes(), ty.bytes());
        let term = body.blocks[pre.index()].insts.pop().expect("preheader terminator");
        let shadow_addr = body.append_inst(pre, InstData::StackAddr { slot: shadow, offset: 0 }, &[Type::Ptr]);
        let shadow_addr = body.inst_results(shadow_addr)[0];
        let first = body.append_inst(
            pre,
            InstData::Load {
                ty,
                flags: outer,
                offset: candidate.offset,
                addr: candidate.addr,
            },
            &[ty],
        );
        let first = body.inst_results(first)[0];
        body.append_inst(
            pre,
            InstData::Store {
                flags: inner,
                offset: 0,
                args: [first, shadow_addr],
            },
            &[],
        );
        body.blocks[pre.index()].insts.push(term);
        for access in &group {
            body.insts[access.inst.index()] = match body.insts[access.inst.index()] {
                InstData::Load { ty, .. } => InstData::Load {
                    ty,
                    flags: inner,
                    offset: 0,
                    addr: shadow_addr,
                },
                InstData::Store { args, .. } => InstData::Store {
                    flags: inner,
                    offset: 0,
                    args: [args[0], shadow_addr],
                },
                other => other,
            };
        }
        let mut exits: Vec<nanorust_ir::BlockCall> = Vec::new();
        for block in &lp.blocks {
            let Some(term) = body.terminator(*block) else { continue };
            crate::cfg::for_each_successor(body, term, |call| {
                if !in_loop[body.block_calls[call.index()].block.index()] {
                    exits.push(call);
                }
            });
        }
        for call in exits {
            let data = body.block_call(call);
            let target = data.block;
            let args = body.list(data.args).to_vec();
            let exit = body.make_block();
            body.blocks[exit.index()].cold = body.blocks[target.index()].cold;
            let types: Vec<Type> = body.block_params(target).iter().map(|param| body.value_type(*param)).collect();
            let params: Vec<Value> = types.iter().map(|ty| body.append_block_param(exit, *ty)).collect();
            let value = body.append_inst(
                exit,
                InstData::Load {
                    ty,
                    flags: inner,
                    offset: 0,
                    addr: shadow_addr,
                },
                &[ty],
            );
            let value = body.inst_results(value)[0];
            let stored = if armed(Canary::OptLicm) { first } else { value };
            body.append_inst(
                exit,
                InstData::Store {
                    flags: outer,
                    offset: candidate.offset,
                    args: [stored, candidate.addr],
                },
                &[],
            );
            let dest = body.make_block_call(target, &params);
            body.append_inst(exit, InstData::Jump { dest }, &[]);
            set_call(body, call, exit, &args);
            body.layout.push(exit);
        }
        return true;
    }
    false
}
