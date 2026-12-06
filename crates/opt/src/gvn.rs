use crate::alias::{Loc, Memory, escaped_slots, root_of};
use crate::cfg::Cfg;
use crate::util::{Repl, iconst_of, is_pure, remove_unreachable};
use nanorust_ir::{BinaryOp, Block, Body, Inst, InstData, Module, Type, Value};
use nanorust_sim_core::{Canary, armed};
use std::collections::HashMap;

pub const AVAILABLE_MAX: usize = 64;

#[derive(Clone, Copy)]
struct Avail {
    ty: Type,
    value: Value,
    loc: Loc,
    store: Option<Inst>,
}

fn commutative(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Iadd | BinaryOp::Imul | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Umulhi | BinaryOp::Smulhi
    )
}

fn swap_operands(body: &Body, args: [Value; 2]) -> bool {
    match (iconst_of(body, args[0]).is_some(), iconst_of(body, args[1]).is_some()) {
        (true, false) => true,
        (false, true) => false,
        _ => args[1] < args[0],
    }
}

fn canonical(body: &Body, data: InstData) -> InstData {
    match data {
        InstData::Binary { op, args } if armed(Canary::OptGvn) && op == BinaryOp::Isub && args[1] < args[0] => InstData::Binary {
            op,
            args: [args[1], args[0]],
        },
        InstData::Binary { op, args } if commutative(op) && swap_operands(body, args) => InstData::Binary {
            op,
            args: [args[1], args[0]],
        },
        InstData::Icmp { cond, args } if swap_operands(body, args) => InstData::Icmp {
            cond: crate::fold::swap_cond(cond),
            args: [args[1], args[0]],
        },
        other => other,
    }
}

pub fn run(_module: &Module, body: &mut Body, noalias: &[Option<u32>]) -> bool {
    remove_unreachable(body);
    hoist_constants(body);
    let cfg = Cfg::new(body);
    let memory = Memory::with_noalias(escaped_slots(body, &cfg), body, &cfg, noalias);
    let mut repl = Repl::new(body);
    let mut table: HashMap<InstData, Inst, crate::util::FxBuild> = HashMap::default();
    let mut undo: Vec<(InstData, Option<Inst>)> = Vec::new();
    let mut marks: Vec<usize> = Vec::new();
    let mut exit_state: Vec<Option<Vec<Avail>>> = vec![None; body.blocks.len()];
    let mut changed = false;
    let mut scratch: Vec<Inst> = Vec::new();
    let mut stack: Vec<(Block, bool)> = vec![(body.entry(), false)];
    while let Some((block, leaving)) = stack.pop() {
        if leaving {
            let mark = marks.pop().expect("scope mark");
            while undo.len() > mark {
                let (key, previous) = undo.pop().expect("undo entry");
                match previous {
                    Some(inst) => {
                        table.insert(key, inst);
                    }
                    None => {
                        table.remove(&key);
                    }
                }
            }
            continue;
        }
        marks.push(undo.len());
        let mut avail: Vec<Avail> = match cfg.idom_of(block) {
            Some(parent) if cfg.edges_in[block.index()] == 1 => exit_state[parent.index()].clone().unwrap_or_default(),
            _ => Vec::new(),
        };
        let mut out = std::mem::take(&mut body.blocks[block.index()].insts);
        scratch.clear();
        scratch.extend_from_slice(&out);
        out.clear();
        let mut dead_stores: Vec<Inst> = Vec::new();
        for inst in scratch.iter().copied() {
            repl.rewrite_inst(body, inst);
            let data = canonical(body, body.insts[inst.index()]);
            body.insts[inst.index()] = data;
            if is_pure(&data) {
                if let Some(existing) = table.get(&data).copied() {
                    let old = body.inst_results(inst).to_vec();
                    let new = body.inst_results(existing).to_vec();
                    for (from, to) in old.iter().zip(&new) {
                        repl.set(*from, *to);
                    }
                    changed = true;
                    continue;
                }
                let previous = table.insert(data, inst);
                undo.push((data, previous));
                out.push(inst);
                continue;
            }
            match data {
                InstData::Load { ty, flags, offset, addr } if !flags.volatile => {
                    let (root, base) = root_of(body, addr, i64::from(offset));
                    let loc = Loc {
                        root,
                        offset: base,
                        size: ty.bytes(),
                    };
                    let found = avail
                        .iter()
                        .rev()
                        .find(|entry| entry.ty == ty && entry.loc.root == loc.root && entry.loc.offset == loc.offset)
                        .copied();
                    if let Some(entry) = found {
                        let result = body.inst_results(inst)[0];
                        repl.set(result, entry.value);
                        changed = true;
                        continue;
                    }
                    for entry in avail.iter_mut() {
                        if entry.store.is_some() && memory.may_alias(entry.loc, loc) {
                            entry.store = None;
                        }
                    }
                    push_avail(
                        &mut avail,
                        Avail {
                            ty,
                            value: body.inst_results(inst)[0],
                            loc,
                            store: None,
                        },
                    );
                }
                InstData::Store { flags, offset, args } if !flags.volatile => {
                    let ty = body.value_type(args[0]);
                    let (root, base) = root_of(body, args[1], i64::from(offset));
                    let loc = Loc {
                        root,
                        offset: base,
                        size: ty.bytes(),
                    };
                    let redundant = avail
                        .iter()
                        .rev()
                        .find(|entry| entry.ty == ty && entry.loc.root == loc.root && entry.loc.offset == loc.offset)
                        .is_some_and(|entry| entry.value == args[0]);
                    if redundant {
                        changed = true;
                        continue;
                    }
                    let mut killed_store: Option<Inst> = None;
                    avail.retain(|entry| {
                        if entry.ty == ty && entry.loc.root == loc.root && entry.loc.offset == loc.offset && entry.store.is_some() {
                            killed_store = entry.store;
                            return false;
                        }
                        !memory.may_alias(entry.loc, loc)
                    });
                    if let Some(dead) = killed_store {
                        dead_stores.push(dead);
                        changed = true;
                    }
                    push_avail(
                        &mut avail,
                        Avail {
                            ty,
                            value: args[0],
                            loc,
                            store: Some(inst),
                        },
                    );
                }
                InstData::Load { .. } => avail.clear(),
                InstData::Store { args, offset, .. } => {
                    let ty = body.value_type(args[0]);
                    let (root, base) = root_of(body, args[1], i64::from(offset));
                    let loc = Loc {
                        root,
                        offset: base,
                        size: ty.bytes(),
                    };
                    avail.retain(|entry| !memory.may_alias(entry.loc, loc));
                    for entry in avail.iter_mut() {
                        entry.store = None;
                    }
                }
                InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                    let is_set = matches!(data, InstData::Memset { .. });
                    match iconst_of(body, args[2]) {
                        Some(len) if len <= u128::from(u32::MAX) => {
                            let (root, base) = root_of(body, args[0], 0);
                            let dst = Loc {
                                root,
                                offset: base,
                                size: len as u32,
                            };
                            avail.retain(|entry| !memory.may_alias(entry.loc, dst));
                            if !is_set {
                                let (root, base) = root_of(body, args[1], 0);
                                let src = Loc {
                                    root,
                                    offset: base,
                                    size: len as u32,
                                };
                                for entry in avail.iter_mut() {
                                    if memory.may_alias(entry.loc, src) {
                                        entry.store = None;
                                    }
                                }
                            }
                        }
                        _ => avail.clear(),
                    }
                }
                InstData::Call { .. } | InstData::Invoke { .. } => {
                    avail.retain(|entry| !memory.call_clobbers(entry.loc));
                    for entry in avail.iter_mut() {
                        entry.store = None;
                    }
                }
                InstData::AtomicLoad { .. }
                | InstData::AtomicStore { .. }
                | InstData::AtomicRmw { .. }
                | InstData::AtomicCas { .. }
                | InstData::Fence { .. } => avail.clear(),
                InstData::Return { .. } => {}
                _ => {
                    for entry in avail.iter_mut() {
                        entry.store = None;
                    }
                }
            }
            out.push(inst);
        }
        if !dead_stores.is_empty() {
            out.retain(|inst| !dead_stores.contains(inst));
        }
        body.blocks[block.index()].insts = out;
        for entry in avail.iter_mut() {
            entry.store = None;
        }
        exit_state[block.index()] = Some(avail);
        stack.push((block, true));
        for child in cfg.children(block).iter().rev() {
            stack.push((*child, false));
        }
    }
    repl.apply(body);
    changed
}

fn push_avail(avail: &mut Vec<Avail>, entry: Avail) {
    if avail.len() >= AVAILABLE_MAX {
        avail.remove(0);
    }
    avail.push(entry);
}

fn hoist_constants(body: &mut Body) {
    let entry = body.entry();
    let mut constants: Vec<Inst> = Vec::new();
    for block in body.layout.clone() {
        if block == entry {
            continue;
        }
        let insts = &mut body.blocks[block.index()].insts;
        let before = constants.len();
        for inst in insts.iter() {
            if matches!(
                body.insts[inst.index()],
                InstData::Iconst { ty, .. } if ty != Type::V128
            ) || matches!(body.insts[inst.index()], InstData::Fconst { .. })
            {
                constants.push(*inst);
            }
        }
        if constants.len() != before {
            let moved = &constants[before..];
            insts.retain(|inst| !moved.contains(inst));
        }
    }
    if constants.is_empty() {
        return;
    }
    let insts = &mut body.blocks[entry.index()].insts;
    constants.extend(insts.iter().copied());
    *insts = constants;
}
