use crate::alias::{Loc, Memory, root_of};
use crate::cfg::Cfg;
use crate::util::{Repl, can_trap, iconst_of, is_pure, remove_unreachable, set_call};
use nanorust_ir::{BinaryOp, Block, Body, CastOp, Inst, InstData, Module, Type, Value, ValueDef};
use nanorust_sim_core::{Canary, armed};
use std::collections::HashMap;

pub const AVAILABLE_MAX: usize = 64;
const PHI_PROMOTE_MAX: usize = 4;

fn append_edge_arg(body: &mut Body, pred: Block, target: Block, arg: Value) {
    let term = body.terminator(pred).expect("pred terminator");
    let mut found = None;
    crate::cfg::for_each_successor(body, term, |call| {
        if body.block_call(call).block == target {
            found = Some(call);
        }
    });
    let call = found.expect("edge to target");
    let mut args = body.block_call_args(call).to_vec();
    args.push(arg);
    set_call(body, call, target, &args);
}

fn value_def_block(body: &Body, inst_block: &[u32], value: Value) -> Option<Block> {
    match body.values[value.index()].def {
        ValueDef::Param(block, _) => Some(block),
        ValueDef::Result(inst, _) => {
            let b = inst_block.get(inst.index()).copied().unwrap_or(u32::MAX);
            if b == u32::MAX { None } else { Some(Block(b)) }
        }
        _ => None,
    }
}

fn find_avail(list: &[Avail], loc: Loc, ty: Type) -> Option<Value> {
    list.iter()
        .rev()
        .find(|entry| entry.ty == ty && entry.loc.root == loc.root && entry.loc.offset == loc.offset)
        .map(|entry| entry.value)
}

#[derive(Clone, Copy)]
struct Avail {
    ty: Type,
    value: Value,
    loc: Loc,
    store: Option<Inst>,
}

#[derive(Clone, Copy)]
struct MemsetAvail {
    loc: Loc,
    byte: u8,
}

const MEMSET_AVAIL_MAX: usize = 16;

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

const MERGE_PREDS_MAX: usize = 8;

struct FuncWrites {
    locs: Vec<Loc>,
    calls: bool,
    unknown: bool,
}

impl FuncWrites {
    fn collect(body: &Body) -> Self {
        let mut locs: Vec<Loc> = Vec::new();
        let mut calls = false;
        let mut unknown = false;
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                match body.insts[inst.index()] {
                    InstData::Store { offset, args, .. } => {
                        let ty = body.value_type(args[0]);
                        let (root, base) = root_of(body, args[1], i64::from(offset));
                        locs.push(Loc {
                            root,
                            offset: base,
                            size: ty.bytes(),
                        });
                    }
                    InstData::Memcpy { args, .. } | InstData::Memmove { args, .. } | InstData::Memset { args, .. } => {
                        let (root, offset) = root_of(body, args[0], 0);
                        let size = crate::util::iconst_of(body, args[2])
                            .and_then(|len| u32::try_from(len).ok())
                            .unwrap_or(u32::MAX);
                        locs.push(Loc { root, offset, size });
                    }
                    InstData::Call { .. } | InstData::Invoke { .. } => {
                        calls = true;
                    }
                    InstData::AtomicLoad { .. }
                    | InstData::AtomicStore { .. }
                    | InstData::AtomicRmw { .. }
                    | InstData::AtomicCas { .. }
                    | InstData::Fence { .. } => {
                        unknown = true;
                    }
                    _ => {}
                }
            }
        }
        Self { locs, calls, unknown }
    }

    fn clobbers(&self, memory: &Memory, loc: Loc) -> bool {
        if memory.is_readonly_data(loc) {
            return false;
        }
        if self.unknown {
            return true;
        }
        if self.calls && memory.call_clobbers(loc) {
            return true;
        }
        self.locs.iter().any(|&w| memory.may_alias(w, loc))
    }
}

fn bitcast_forwardable(from: Type, to: Type) -> bool {
    if from == to || from.bits() != to.bits() {
        return false;
    }
    (from.is_int() && to.is_int())
        || matches!(
            (from, to),
            (Type::I32, Type::F32) | (Type::F32, Type::I32) | (Type::I64, Type::F64) | (Type::F64, Type::I64)
        )
}

fn merge_avail(
    body: &Body,
    cfg: &Cfg,
    block: Block,
    exit_state: &[Option<Vec<Avail>>],
    memory: &Memory,
    func_writes: &mut Option<FuncWrites>,
) -> Vec<Avail> {
    if cfg.edges_in[block.index()] == 1 {
        return cfg
            .idom_of(block)
            .and_then(|parent| exit_state[parent.index()].clone())
            .unwrap_or_default();
    }
    let preds = cfg.preds(block);
    if preds.len() < 2
        || preds.len() > MERGE_PREDS_MAX
        || preds
            .iter()
            .any(|pred| cfg.dominates(block, *pred) || exit_state[pred.index()].is_none())
    {
        let Some(parent) = cfg.idom_of(block) else {
            return Vec::new();
        };
        let Some(list) = exit_state[parent.index()].as_ref() else {
            return Vec::new();
        };
        let writes = func_writes.get_or_insert_with(|| FuncWrites::collect(body));
        return list
            .iter()
            .filter(|entry| !writes.clobbers(memory, entry.loc))
            .map(|entry| Avail {
                ty: entry.ty,
                value: entry.value,
                loc: entry.loc,
                store: None,
            })
            .collect();
    }
    let first = exit_state[preds[0].index()].as_ref().expect("checked");
    if first.is_empty() {
        return Vec::new();
    }
    let mut merged: Vec<Avail> = Vec::new();
    for entry in first {
        let common = preds[1..].iter().all(|pred| {
            exit_state[pred.index()].as_ref().is_some_and(|list| {
                list.iter().any(|other| {
                    other.ty == entry.ty
                        && other.loc.root == entry.loc.root
                        && other.loc.offset == entry.loc.offset
                        && other.value == entry.value
                })
            })
        });
        if common {
            merged.push(Avail {
                ty: entry.ty,
                value: entry.value,
                loc: entry.loc,
                store: None,
            });
        }
    }
    merged
}

pub fn run(module: &Module, body: &mut Body, noalias: &[Option<u32>]) -> bool {
    if crate::inline::is_stub(body) {
        return false;
    }
    remove_unreachable(body);
    hoist_constants(body);
    let cfg = Cfg::new(body);
    let memory = Memory::new(module, body, &cfg, noalias);
    let mut func_writes: Option<FuncWrites> = None;
    let mut repl = Repl::new(body);
    let mut table: HashMap<InstData, Inst, crate::util::FxBuild> = HashMap::default();
    let mut undo: Vec<(InstData, Option<Inst>)> = Vec::new();
    let mut marks: Vec<usize> = Vec::new();
    let mut exit_state: Vec<Option<Vec<Avail>>> = vec![None; body.blocks.len()];
    let mut exit_memsets: Vec<Option<Vec<MemsetAvail>>> = vec![None; body.blocks.len()];
    let mut inst_block: Option<Vec<u32>> = None;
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
        let mut avail = merge_avail(body, &cfg, block, &exit_state, &memory, &mut func_writes);
        let mut memsets: Vec<MemsetAvail> = if cfg.edges_in[block.index()] == 1 {
            cfg.idom_of(block)
                .and_then(|parent| exit_memsets[parent.index()].clone())
                .unwrap_or_default()
        } else {
            Vec::new()
        };
        let join_preds: Option<(Block, Block)> =
            if cfg.edges_in[block.index()] == 2 && !body.blocks[block.index()].catch && !body.blocks[block.index()].cold {
                let preds = cfg.preds(block);
                if preds.len() == 2
                    && preds[0] != preds[1]
                    && !cfg.dominates(block, preds[0])
                    && !cfg.dominates(block, preds[1])
                    && exit_state[preds[0].index()].is_some()
                    && exit_state[preds[1].index()].is_some()
                {
                    Some((preds[0], preds[1]))
                } else {
                    None
                }
            } else {
                None
            };
        let mut block_writes: Vec<Loc> = Vec::new();
        let mut block_had_call = false;
        let mut block_had_unknown = false;
        let mut block_had_trap = false;
        let mut phis_added = 0usize;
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
                    if memory.is_readonly_data(loc) {
                        if let Some(existing) = table.get(&data).copied() {
                            let old = body.inst_results(inst)[0];
                            let new = body.inst_results(existing)[0];
                            repl.set(old, new);
                            changed = true;
                            continue;
                        }
                        let previous = table.insert(data, inst);
                        undo.push((data, previous));
                        out.push(inst);
                        continue;
                    }
                    let found = avail
                        .iter()
                        .rev()
                        .find(|entry| entry.ty == ty && entry.loc.root == loc.root && entry.loc.offset == loc.offset)
                        .copied();
                    if let Some(entry) = found {
                        let result = body.inst_results(inst)[0];
                        repl.set(result, repl.get(entry.value));
                        changed = true;
                        continue;
                    }
                    let loc_clean = !block_had_unknown
                        && !(block_had_call && memory.call_clobbers(loc))
                        && !block_writes.iter().any(|w| memory.may_alias(*w, loc));
                    if loc_clean
                        && phis_added < PHI_PROMOTE_MAX
                        && let Some((p0, p1)) = join_preds
                    {
                        let v0 = exit_state[p0.index()].as_deref().and_then(|list| find_avail(list, loc, ty));
                        let v1 = exit_state[p1.index()].as_deref().and_then(|list| find_avail(list, loc, ty));
                        let promoted = match (v0, v1) {
                            (Some(a), Some(b)) => Some((repl.get(a), repl.get(b), None)),
                            (Some(hot_v), None)
                                if !block_had_trap
                                    && body.terminator(p1).is_some_and(|t| {
                                        matches!(body.insts[t.index()], InstData::Jump { dest } if body.block_call(dest).block == block)
                                    }) =>
                            {
                                let ib = inst_block.get_or_insert_with(|| {
                                    let mut map = vec![u32::MAX; body.insts.len()];
                                    for &b in &cfg.rpo {
                                        for &i in &body.blocks[b.index()].insts {
                                            map[i.index()] = b.0;
                                        }
                                    }
                                    map
                                });
                                if value_def_block(body, ib, addr).is_some_and(|db| cfg.dominates(db, p1)) {
                                    Some((repl.get(hot_v), addr, Some(p1)))
                                } else {
                                    None
                                }
                            }
                            (None, Some(hot_v))
                                if !block_had_trap
                                    && body.terminator(p0).is_some_and(|t| {
                                        matches!(body.insts[t.index()], InstData::Jump { dest } if body.block_call(dest).block == block)
                                    }) =>
                            {
                                let ib = inst_block.get_or_insert_with(|| {
                                    let mut map = vec![u32::MAX; body.insts.len()];
                                    for &b in &cfg.rpo {
                                        for &i in &body.blocks[b.index()].insts {
                                            map[i.index()] = b.0;
                                        }
                                    }
                                    map
                                });
                                if value_def_block(body, ib, addr).is_some_and(|db| cfg.dominates(db, p0)) {
                                    Some((addr, repl.get(hot_v), Some(p0)))
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        if let Some((arg0, arg1, sink_pred)) = promoted {
                            let (final0, final1) = if let Some(cold_p) = sink_pred {
                                let jmp = body.blocks[cold_p.index()].insts.pop().expect("cold jump");
                                let load_inst = body.append_inst(cold_p, InstData::Load { ty, flags, offset, addr }, &[ty]);
                                let loaded = body.inst_results(load_inst)[0];
                                if let Some(ib) = inst_block.as_mut() {
                                    if load_inst.index() >= ib.len() {
                                        ib.resize(load_inst.index() + 1, u32::MAX);
                                    }
                                    ib[load_inst.index()] = cold_p.0;
                                }
                                body.blocks[cold_p.index()].insts.push(jmp);
                                if cold_p == p0 { (loaded, arg1) } else { (arg0, loaded) }
                            } else {
                                (arg0, arg1)
                            };
                            let phi = body.append_block_param(block, ty);
                            append_edge_arg(body, p0, block, final0);
                            append_edge_arg(body, p1, block, final1);
                            let result = body.inst_results(inst)[0];
                            repl.set(result, phi);
                            push_avail(
                                &mut avail,
                                Avail {
                                    ty,
                                    value: phi,
                                    loc,
                                    store: None,
                                },
                            );
                            phis_added += 1;
                            changed = true;
                            continue;
                        }
                    }
                    let cast_found = avail
                        .iter()
                        .rev()
                        .find(|entry| bitcast_forwardable(entry.ty, ty) && entry.loc.root == loc.root && entry.loc.offset == loc.offset)
                        .copied();
                    if let Some(entry) = cast_found {
                        let src = repl.get(entry.value);
                        if body.value_type(src) == entry.ty {
                            body.insts[inst.index()] = InstData::Cast {
                                op: CastOp::Bitcast,
                                to: ty,
                                arg: src,
                            };
                            out.push(inst);
                            push_avail(
                                &mut avail,
                                Avail {
                                    ty,
                                    value: body.inst_results(inst)[0],
                                    loc,
                                    store: None,
                                },
                            );
                            changed = true;
                            continue;
                        }
                    }
                    if ty != Type::V128
                        && let Some(ms) = memsets.iter().rev().find(|entry| {
                            entry.loc.root == loc.root
                                && entry.loc.offset <= loc.offset
                                && loc.offset + i64::from(ty.bytes()) <= entry.loc.offset + i64::from(entry.loc.size)
                        })
                    {
                        let mut val = 0u128;
                        for _ in 0..ty.bytes() {
                            val = (val << 8) | u128::from(ms.byte);
                        }
                        if ty.is_int() {
                            let imm = crate::util::iconst(body, &mut out, ty, val);
                            let result = body.inst_results(inst)[0];
                            repl.set(result, imm);
                            changed = true;
                            continue;
                        } else if ty.is_float() {
                            let nan = if ty == Type::F32 {
                                f32::from_bits(val as u32).is_nan()
                            } else {
                                f64::from_bits(val as u64).is_nan()
                            };
                            if !nan {
                                let f = crate::util::new_value(body, &mut out, InstData::Fconst { ty, bits: val as u64 }, ty);
                                let result = body.inst_results(inst)[0];
                                repl.set(result, f);
                                changed = true;
                                continue;
                            }
                        }
                    }
                    if ty.is_int()
                        && ty != Type::Ptr
                        && let Some(entry) = avail
                            .iter()
                            .rev()
                            .find(|entry| {
                                entry.ty.is_int()
                                    && entry.ty != Type::Ptr
                                    && entry.loc.root == loc.root
                                    && entry.loc.offset <= loc.offset
                                    && loc.offset + i64::from(ty.bytes()) <= entry.loc.offset + i64::from(entry.loc.size)
                                    && ty.bytes() < entry.loc.size
                            })
                            .copied()
                    {
                        let src = repl.get(entry.value);
                        if body.value_type(src) == entry.ty {
                            let delta = (loc.offset - entry.loc.offset) as u32;
                            let forwarded = if let Some(imm) = iconst_of(body, src) {
                                crate::util::iconst(body, &mut out, ty, (imm >> (delta * 8)) & ty.mask())
                            } else {
                                let shifted = if delta == 0 {
                                    src
                                } else {
                                    let sh = crate::util::iconst(body, &mut out, entry.ty, u128::from(delta * 8));
                                    crate::util::new_value(
                                        body,
                                        &mut out,
                                        InstData::Binary {
                                            op: BinaryOp::Ushr,
                                            args: [src, sh],
                                        },
                                        entry.ty,
                                    )
                                };
                                crate::util::new_value(
                                    body,
                                    &mut out,
                                    InstData::Cast {
                                        op: CastOp::Trunc,
                                        to: ty,
                                        arg: shifted,
                                    },
                                    ty,
                                )
                            };
                            let result = body.inst_results(inst)[0];
                            repl.set(result, forwarded);
                            push_avail(
                                &mut avail,
                                Avail {
                                    ty,
                                    value: forwarded,
                                    loc,
                                    store: None,
                                },
                            );
                            changed = true;
                            continue;
                        }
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
                    block_had_trap = true;
                }
                InstData::Store { flags, offset, args } if !flags.volatile => {
                    block_had_trap = true;
                    let ty = body.value_type(args[0]);
                    let (root, base) = root_of(body, args[1], i64::from(offset));
                    let loc = Loc {
                        root,
                        offset: base,
                        size: ty.bytes(),
                    };
                    if block_writes.len() < 32 {
                        block_writes.push(loc);
                    } else {
                        block_had_unknown = true;
                    }
                    memsets.retain(|entry| !memory.may_alias(entry.loc, loc));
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
                        memory.is_readonly_data(entry.loc) || !memory.may_alias(entry.loc, loc)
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
                InstData::Load { .. } => {
                    block_had_unknown = true;
                    block_had_trap = true;
                    avail.clear();
                    memsets.clear();
                }
                InstData::Store { args, offset, .. } => {
                    block_had_unknown = true;
                    block_had_trap = true;
                    let ty = body.value_type(args[0]);
                    let (root, base) = root_of(body, args[1], i64::from(offset));
                    let loc = Loc {
                        root,
                        offset: base,
                        size: ty.bytes(),
                    };
                    avail.retain(|entry| memory.is_readonly_data(entry.loc) || !memory.may_alias(entry.loc, loc));
                    memsets.retain(|entry| !memory.may_alias(entry.loc, loc));
                    for entry in avail.iter_mut() {
                        entry.store = None;
                    }
                }
                InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                    block_had_trap = true;
                    let is_set = matches!(data, InstData::Memset { .. });
                    match iconst_of(body, args[2]) {
                        Some(len) if len <= u128::from(u32::MAX) => {
                            let (root, base) = root_of(body, args[0], 0);
                            let dst = Loc {
                                root,
                                offset: base,
                                size: len as u32,
                            };
                            if block_writes.len() < 32 {
                                block_writes.push(dst);
                            } else {
                                block_had_unknown = true;
                            }
                            avail.retain(|entry| memory.is_readonly_data(entry.loc) || !memory.may_alias(entry.loc, dst));
                            memsets.retain(|entry| !memory.may_alias(entry.loc, dst));
                            if is_set
                                && len > 0
                                && let Some(byte) = iconst_of(body, args[1])
                            {
                                if memsets.len() >= MEMSET_AVAIL_MAX {
                                    memsets.remove(0);
                                }
                                memsets.push(MemsetAvail {
                                    loc: dst,
                                    byte: byte as u8,
                                });
                            }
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
                        _ => {
                            block_had_unknown = true;
                            avail.clear();
                            memsets.clear();
                        }
                    }
                }
                InstData::Call { .. } | InstData::Invoke { .. } => {
                    block_had_call = true;
                    block_had_trap = true;
                    avail.retain(|entry| !memory.call_clobbers(entry.loc));
                    memsets.retain(|entry| !memory.call_clobbers(entry.loc));
                    for entry in avail.iter_mut() {
                        entry.store = None;
                    }
                }
                InstData::AtomicLoad { .. }
                | InstData::AtomicStore { .. }
                | InstData::AtomicRmw { .. }
                | InstData::AtomicCas { .. }
                | InstData::Fence { .. } => {
                    block_had_unknown = true;
                    block_had_trap = true;
                    avail.clear();
                    memsets.clear();
                }
                InstData::Return { .. } => {}
                _ => {
                    if can_trap(body, &data) {
                        block_had_trap = true;
                    }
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
        exit_memsets[block.index()] = Some(memsets);
        stack.push((block, true));
        let mut children: Vec<Block> = cfg.children(block).to_vec();
        children.sort_unstable_by_key(|child| cfg.order[child.index()]);
        for child in children.into_iter().rev() {
            stack.push((child, false));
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

fn is_hoistable_const(data: &InstData) -> bool {
    matches!(data, InstData::Iconst { ty, .. } if *ty != Type::V128) || matches!(data, InstData::Fconst { .. })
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
            if is_hoistable_const(&body.insts[inst.index()]) {
                constants.push(*inst);
            }
        }
        if constants.len() != before {
            insts.retain(|inst| !is_hoistable_const(&body.insts[inst.index()]));
        }
    }
    if constants.is_empty() {
        return;
    }
    let insts = &mut body.blocks[entry.index()].insts;
    constants.extend(insts.iter().copied());
    *insts = constants;
}
