use crate::alias::{Root, root_of};
use crate::cfg::Cfg;
use crate::util::{Repl, iconst_of, is_pure, new_value, remove_unreachable, zero};
use nanorust_ir::{BinaryOp, Block, Body, Callee, CastOp, Inst, InstData, MemFlags, Module, ParamKind, Type, Value};
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeMap;

pub const FIELDS_PER_SLOT_MAX: usize = 64;
pub const COPY_BYTES_MAX: u64 = 512;
pub const VARS_MAX: usize = 4096;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Field {
    offset: u32,
    size: u32,
    ty: Type,
    stored: bool,
}

#[derive(Clone, Copy)]
enum MemOp {
    Copy { inst: Inst },
    Set { inst: Inst },
}

struct Analysis {
    addr: Vec<Option<(u32, i64)>>,
    escaped: Vec<bool>,
    fields: Vec<Vec<Field>>,
    memops: Vec<MemOp>,
}

fn int_of_size(size: u32) -> Option<Type> {
    Type::int_of_bytes(size)
}

fn analyze(body: &Body, order: &[Block]) -> Analysis {
    let slots = body.slots.len();
    let mut a = Analysis {
        addr: vec![None; body.values.len()],
        escaped: vec![false; slots],
        fields: vec![Vec::new(); slots],
        memops: Vec::new(),
    };
    for block in order {
        for inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::StackAddr { slot, offset } => {
                    let result = body.inst_results(*inst)[0];
                    a.addr[result.index()] = Some((slot.0, i64::from(offset)));
                }
                InstData::Binary { op: BinaryOp::Iadd, args } => {
                    let result = body.inst_results(*inst)[0];
                    match (a.addr[args[0].index()], a.addr[args[1].index()]) {
                        (Some((slot, off)), None) if iconst_of(body, args[1]).is_some() => {
                            let imm = Type::Ptr.sign_extend(iconst_of(body, args[1]).expect("checked")) as i64;
                            a.addr[result.index()] = Some((slot, off.wrapping_add(imm)));
                        }
                        (None, Some((slot, off))) if iconst_of(body, args[0]).is_some() => {
                            let imm = Type::Ptr.sign_extend(iconst_of(body, args[0]).expect("checked")) as i64;
                            a.addr[result.index()] = Some((slot, off.wrapping_add(imm)));
                        }
                        (x, y) => {
                            for (slot, _) in [x, y].into_iter().flatten() {
                                a.escaped[slot as usize] = true;
                            }
                        }
                    }
                }
                InstData::Load { ty, flags, offset, addr } => {
                    if let Some((slot, off)) = a.addr[addr.index()] {
                        a.access(body, slot, off + i64::from(offset), ty, flags.volatile, false);
                    }
                }
                InstData::Store { flags, offset, args } => {
                    if let Some((slot, _)) = a.addr[args[0].index()] {
                        a.escaped[slot as usize] = true;
                    }
                    if let Some((slot, off)) = a.addr[args[1].index()] {
                        let ty = body.value_type(args[0]);
                        a.access(body, slot, off + i64::from(offset), ty, flags.volatile, true);
                    }
                }
                InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                    let is_set = matches!(data, InstData::Memset { .. });
                    let len = iconst_of(body, args[2]).filter(|len| *len <= u128::from(COPY_BYTES_MAX));
                    let mut involved = false;
                    let pointers: &[Value] = if is_set { &args[..1] } else { &args[..2] };
                    for pointer in pointers {
                        if let Some((slot, off)) = a.addr[pointer.index()] {
                            involved = true;
                            let size = body.slots[slot as usize].size;
                            let fits = len.is_some_and(|len| off >= 0 && (off as u128) + len <= u128::from(size));
                            if !fits {
                                a.escaped[slot as usize] = true;
                            }
                        }
                    }
                    if is_set && a.addr[args[1].index()].is_some() {
                        let (slot, _) = a.addr[args[1].index()].expect("checked");
                        a.escaped[slot as usize] = true;
                    }
                    if !is_set
                        && let (Some((s1, _)), Some((s2, _))) = (a.addr[args[0].index()], a.addr[args[1].index()])
                        && s1 == s2
                    {
                        a.escaped[s1 as usize] = true;
                    }
                    if involved && len.is_some() {
                        a.memops.push(if is_set {
                            MemOp::Set { inst: *inst }
                        } else {
                            MemOp::Copy { inst: *inst }
                        });
                    }
                }
                _ => body.for_each_arg(*inst, |value| {
                    if let Some((slot, _)) = a.addr[value.index()] {
                        a.escaped[slot as usize] = true;
                    }
                }),
            }
        }
    }
    a
}

impl Analysis {
    fn access(&mut self, body: &Body, slot: u32, offset: i64, ty: Type, volatile: bool, stored: bool) {
        let size = body.slots[slot as usize].size;
        if volatile || offset < 0 || offset + i64::from(ty.bytes()) > i64::from(size) {
            self.escaped[slot as usize] = true;
            return;
        }
        self.fields[slot as usize].push(Field {
            offset: offset as u32,
            size: ty.bytes(),
            ty,
            stored,
        });
    }

    fn range(&self, body: &Body, pointer: Value, len: u128) -> Option<(u32, u32, u32)> {
        let (slot, off) = self.addr[pointer.index()]?;
        if self.escaped[slot as usize] {
            return None;
        }
        let _ = body;
        Some((slot, off as u32, len as u32))
    }
}

fn normalize(fields: &mut Vec<Field>) -> bool {
    fields.sort();
    let mut out: Vec<Field> = Vec::with_capacity(fields.len());
    for field in fields.iter() {
        if let Some(last) = out.last_mut() {
            if last.offset == field.offset && last.size == field.size {
                last.stored |= field.stored;
                continue;
            }
            if field.offset < last.offset + last.size {
                return false;
            }
        }
        out.push(*field);
    }
    *fields = out;
    true
}

fn fill(fields: &mut Vec<Field>, start: u32, len: u32) {
    let mut gaps: Vec<(u32, u32)> = Vec::new();
    let mut cursor = start;
    let end = start + len;
    for field in fields.iter() {
        if field.offset + field.size <= start || field.offset >= end {
            continue;
        }
        if field.offset > cursor {
            gaps.push((cursor, field.offset));
        }
        cursor = cursor.max(field.offset + field.size);
    }
    if cursor < end {
        gaps.push((cursor, end));
    }
    for (mut from, to) in gaps {
        while from < to {
            let mut size = 8u32;
            while size > 1 && (from % size != 0 || from + size > to) {
                size /= 2;
            }
            fields.push(Field {
                offset: from,
                size,
                ty: int_of_size(size).expect("power of two up to 8"),
                stored: false,
            });
            from += size;
        }
    }
}

fn tiles(fields: &[Field], start: u32, len: u32) -> Option<Vec<Field>> {
    let end = start + len;
    let mut out = Vec::new();
    for field in fields {
        let field_end = field.offset + field.size;
        if field_end <= start || field.offset >= end {
            continue;
        }
        if field.offset < start || field_end > end {
            return None;
        }
        out.push(Field {
            offset: field.offset - start,
            ..*field
        });
    }
    Some(out)
}

fn same_shape(a: &[Field], b: &[Field]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.offset == y.offset && x.size == y.size)
}

pub fn run(body: &mut Body) -> bool {
    if body.slots.is_empty() {
        return false;
    }
    let vec_changed = crate::vecopt::run(body);
    remove_unreachable(body);
    let cfg = Cfg::new(body);
    let mut a = analyze(body, &cfg.rpo);
    for (slot, fields) in a.fields.iter_mut().enumerate() {
        if !normalize(fields) || fields.len() > FIELDS_PER_SLOT_MAX {
            a.escaped[slot] = true;
        }
    }
    unify(body, &mut a);
    for _ in 0..FIELDS_PER_SLOT_MAX {
        let mut demoted = false;
        for memop in a.memops.clone() {
            let (inst, is_set) = match memop {
                MemOp::Copy { inst } => (inst, false),
                MemOp::Set { inst } => (inst, true),
            };
            let args = body.inst_args(inst);
            let len = iconst_of(body, args[2]).expect("memop length is constant");
            let pointers = if is_set { 1 } else { 2 };
            for pointer in &args[..pointers] {
                if let Some((slot, start, len)) = a.range(body, *pointer, len) {
                    let fields = &mut a.fields[slot as usize];
                    fill(fields, start, len);
                    if !normalize(fields) || fields.len() > FIELDS_PER_SLOT_MAX || tiles(fields, start, len).is_none() {
                        a.escaped[slot as usize] = true;
                        demoted = true;
                    }
                }
            }
            if !is_set && let (Some((s1, d, n)), Some((s2, s, _))) = (a.range(body, args[0], len), a.range(body, args[1], len)) {
                let dst = tiles(&a.fields[s1 as usize], d, n);
                let src = tiles(&a.fields[s2 as usize], s, n);
                if !matches!((&dst, &src), (Some(x), Some(y)) if same_shape(x, y)) {
                    a.escaped[s2 as usize] = true;
                    demoted = true;
                }
            }
        }
        if !demoted {
            break;
        }
    }
    let promotable: Vec<bool> = (0..body.slots.len())
        .map(|slot| !a.escaped[slot] && !a.fields[slot].is_empty())
        .collect();
    let var_count: usize = (0..body.slots.len())
        .filter(|slot| promotable[*slot])
        .map(|slot| a.fields[slot].len())
        .sum();
    if var_count == 0 || var_count > VARS_MAX {
        return vec_changed;
    }
    mark_stored(body, &mut a, &promotable);
    expand_memops(body, &a, &promotable);
    let a2 = analyze(body, &cfg.rpo);
    let mut vars: Vec<Vec<(u32, usize)>> = vec![Vec::new(); body.slots.len()];
    let mut var_types: Vec<Type> = Vec::new();
    for slot in 0..body.slots.len() {
        if !promotable[slot] {
            continue;
        }
        for field in &a.fields[slot] {
            vars[slot].push((field.offset, var_types.len()));
            var_types.push(field.ty);
        }
    }
    rename(body, &cfg, &a2, &vars, &var_types, &promotable);
    true
}

pub fn elide_sret_copies(module: &Module, body: &mut Body, sret_param: Option<Value>) -> bool {
    let Some(sret) = sret_param else {
        return false;
    };
    if body.slots.is_empty() {
        return false;
    }
    if body.value_type(sret) != Type::Ptr {
        return false;
    }
    let mut slot_of: Vec<Option<u32>> = vec![None; body.values.len()];
    let mut slot_uses: Vec<u32> = vec![0; body.slots.len()];
    let mut bad_slot: Vec<bool> = vec![false; body.slots.len()];
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            if let InstData::StackAddr { slot, offset } = body.insts[inst.index()] {
                let res = body.inst_results(inst)[0];
                if offset == 0 {
                    slot_of[res.index()] = Some(slot.0);
                } else {
                    bad_slot[slot.0 as usize] = true;
                }
            }
        }
    }
    let mut sret_derived = vec![false; body.values.len()];
    sret_derived[sret.index()] = true;
    let mut sret_escaped = false;
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            if let InstData::Binary {
                op: BinaryOp::Iadd | BinaryOp::Isub,
                args: [a, b],
            } = body.insts[inst.index()]
                && ((sret_derived[a.index()] && iconst_of(body, b).is_some()) || (sret_derived[b.index()] && iconst_of(body, a).is_some()))
            {
                for res in body.inst_results(inst) {
                    sret_derived[res.index()] = true;
                }
            }
        }
    }
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            body.for_each_arg(inst, |val| {
                if let Some(slot) = slot_of.get(val.index()).copied().flatten() {
                    slot_uses[slot as usize] = slot_uses[slot as usize].saturating_add(1);
                }
            });
            if !sret_escaped {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Load { .. } | InstData::Memcpy { .. } | InstData::Memmove { .. } | InstData::Memset { .. } => {}
                    InstData::Store { args, .. } => {
                        if sret_derived[args[0].index()] {
                            sret_escaped = true;
                        }
                    }
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args: [a, b],
                    } if (sret_derived[a.index()] && iconst_of(body, b).is_some())
                        || (sret_derived[b.index()] && iconst_of(body, a).is_some()) => {}
                    InstData::Call {
                        callee: Callee::Direct(cid),
                        args,
                    } => {
                        let list = body.list(args);
                        let first_sret = module
                            .func(cid)
                            .sig
                            .params
                            .first()
                            .is_some_and(|p| matches!(p.kind, ParamKind::Sret));
                        let start = usize::from(first_sret);
                        if list.get(start..).is_some_and(|rest| rest.iter().any(|v| sret_derived[v.index()])) {
                            sret_escaped = true;
                        }
                    }
                    _ => {
                        body.for_each_arg(inst, |val| {
                            if sret_derived.get(val.index()).copied().unwrap_or(false) {
                                sret_escaped = true;
                            }
                        });
                    }
                }
            }
        }
    }
    if sret_escaped {
        return false;
    }
    let mut changed = false;
    for block in body.layout.clone() {
        let insts = body.blocks[block.index()].insts.clone();
        let mut insertions: Vec<(Inst, Vec<Inst>)> = Vec::new();
        let mut to_remove: Vec<Inst> = Vec::new();
        for (pos, &inst) in insts.iter().enumerate() {
            let InstData::Call {
                callee: Callee::Direct(callee_id),
                args,
            } = body.insts[inst.index()]
            else {
                continue;
            };
            let Some(first_param) = module.func(callee_id).sig.params.first() else {
                continue;
            };
            if !matches!(first_param.kind, ParamKind::Sret) {
                continue;
            }
            let arg_list = body.list(args).to_vec();
            if arg_list.is_empty() {
                continue;
            }
            let Some(tmp_slot) = slot_of.get(arg_list[0].index()).copied().flatten() else {
                continue;
            };
            if bad_slot[tmp_slot as usize] || slot_uses[tmp_slot as usize] != 2 {
                continue;
            }
            if arg_list[1..]
                .iter()
                .any(|v| slot_of.get(v.index()).copied().flatten() == Some(tmp_slot))
            {
                continue;
            }
            let tmp_info = body.slots[tmp_slot as usize];
            if tmp_info.size == 0 || tmp_info.align > 8 {
                continue;
            }
            let mut found_memcpy: Option<(Inst, Value)> = None;
            for &later in &insts[pos + 1..] {
                let ldata = body.insts[later.index()];
                if let InstData::Memcpy { args: margs } = ldata
                    && slot_of.get(margs[1].index()).copied().flatten() == Some(tmp_slot)
                    && iconst_of(body, margs[2]) == Some(u128::from(tmp_info.size))
                {
                    found_memcpy = Some((later, margs[0]));
                    break;
                }
                if !is_pure(&ldata) {
                    break;
                }
            }
            let Some((memcpy_inst, dst)) = found_memcpy else {
                continue;
            };
            let (dst_root, dst_off) = root_of(body, dst, 0);
            if dst_root != Root::Value(sret) || dst_off < 0 || !(dst_off as u64).is_multiple_of(u64::from(tmp_info.align)) {
                continue;
            }
            if arg_list[1..].iter().any(|&v| root_of(body, v, 0).0 == Root::Value(sret)) {
                continue;
            }
            let mut pre: Vec<Inst> = Vec::new();
            let target_dst = if dst_off == 0 {
                sret
            } else {
                let k = crate::util::iconst(body, &mut pre, Type::Ptr, dst_off as u128);
                new_value(
                    body,
                    &mut pre,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [sret, k],
                    },
                    Type::Ptr,
                )
            };
            if !pre.is_empty() {
                insertions.push((inst, pre));
            }
            let mut new_args = arg_list;
            new_args[0] = target_dst;
            let new_list = body.make_list(&new_args);
            body.insts[inst.index()] = InstData::Call {
                callee: Callee::Direct(callee_id),
                args: new_list,
            };
            to_remove.push(memcpy_inst);
            bad_slot[tmp_slot as usize] = true;
            changed = true;
        }
        if !to_remove.is_empty() || !insertions.is_empty() {
            let old = std::mem::take(&mut body.blocks[block.index()].insts);
            let mut next = Vec::with_capacity(old.len() + insertions.len() * 2);
            for i in old {
                if to_remove.contains(&i) {
                    continue;
                }
                if let Some((_, pre)) = insertions.iter().find(|(at, _)| *at == i) {
                    next.extend_from_slice(pre);
                }
                next.push(i);
            }
            body.blocks[block.index()].insts = next;
        }
    }
    changed
}

fn expand_memops(body: &mut Body, a: &Analysis, promotable: &[bool]) {
    let mut by_inst: BTreeMap<Inst, MemOp> = BTreeMap::new();
    for memop in &a.memops {
        let inst = match memop {
            MemOp::Copy { inst } | MemOp::Set { inst } => *inst,
        };
        by_inst.insert(inst, *memop);
    }
    let promoted_range = |pointer: Value, len: u32| -> Option<Vec<Field>> {
        let (slot, off) = a.addr[pointer.index()]?;
        if !promotable[slot as usize] {
            return None;
        }
        tiles(&a.fields[slot as usize], off as u32, len)
    };
    let mut scratch: Vec<Inst> = Vec::new();
    for block in body.layout.clone() {
        let mut out = std::mem::take(&mut body.blocks[block.index()].insts);
        scratch.clear();
        scratch.extend_from_slice(&out);
        out.clear();
        for inst in scratch.iter().copied() {
            let Some(memop) = by_inst.get(&inst) else {
                out.push(inst);
                continue;
            };
            let args = body.inst_args(inst);
            let len = iconst_of(body, args[2]).expect("constant length") as u32;
            match memop {
                MemOp::Set { .. } => {
                    let Some(tiles) = promoted_range(args[0], len) else {
                        out.push(inst);
                        continue;
                    };
                    for tile in tiles {
                        let value = splat(body, &mut out, args[1], tile.ty);
                        let offset = i32::try_from(tile.offset).expect("small offset");
                        out.push(body.make_inst(
                            InstData::Store {
                                flags: MemFlags::aligned(1),
                                offset,
                                args: [value, args[0]],
                            },
                            &[],
                        ));
                    }
                }
                MemOp::Copy { .. } => {
                    let source = promoted_range(args[1], len);
                    let tiles = match promoted_range(args[0], len) {
                        Some(tiles) => tiles,
                        None => match promoted_range(args[1], len) {
                            Some(tiles) => tiles,
                            None => {
                                out.push(inst);
                                continue;
                            }
                        },
                    };
                    let keep: Vec<bool> = match &source {
                        Some(source) => source.iter().map(|tile| tile.stored != armed(Canary::OptSroaCopy)).collect(),
                        _ => vec![true; tiles.len()],
                    };
                    let tiles: Vec<Field> = tiles.iter().zip(&keep).filter(|(_, keep)| **keep).map(|(tile, _)| *tile).collect();
                    let mut loaded = Vec::with_capacity(tiles.len());
                    for tile in &tiles {
                        let offset = i32::try_from(tile.offset).expect("small offset");
                        loaded.push(new_value(
                            body,
                            &mut out,
                            InstData::Load {
                                ty: tile.ty,
                                flags: MemFlags::aligned(1),
                                offset,
                                addr: args[1],
                            },
                            tile.ty,
                        ));
                    }
                    for (tile, value) in tiles.iter().zip(loaded) {
                        let offset = i32::try_from(tile.offset).expect("small offset");
                        out.push(body.make_inst(
                            InstData::Store {
                                flags: MemFlags::aligned(1),
                                offset,
                                args: [value, args[0]],
                            },
                            &[],
                        ));
                    }
                }
            }
        }
        body.blocks[block.index()].insts = out;
    }
}

fn splat(body: &mut Body, out: &mut Vec<Inst>, byte: Value, ty: Type) -> Value {
    let int_ty = if ty.is_float() || ty == Type::Ptr || ty.is_vector() {
        int_of_size(ty.bytes()).expect("scalar size")
    } else {
        ty
    };
    let int = if let Some(imm) = iconst_of(body, byte) {
        let mut pattern: u128 = 0;
        for _ in 0..int_ty.bytes() {
            pattern = (pattern << 8) | (imm & 0xff);
        }
        crate::util::iconst(body, out, int_ty, pattern)
    } else {
        let wide = if int_ty == Type::I8 {
            byte
        } else {
            new_value(
                body,
                out,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: int_ty,
                    arg: byte,
                },
                int_ty,
            )
        };
        let mut ones: u128 = 0;
        for _ in 0..int_ty.bytes() {
            ones = (ones << 8) | 1;
        }
        let k = crate::util::iconst(body, out, int_ty, ones);
        new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Imul,
                args: [wide, k],
            },
            int_ty,
        )
    };
    if int_ty == ty {
        return int;
    }
    new_value(
        body,
        out,
        InstData::Cast {
            op: CastOp::Bitcast,
            to: ty,
            arg: int,
        },
        ty,
    )
}

fn convert(body: &mut Body, out: &mut Vec<Inst>, value: Value, to: Type) -> Value {
    let from = body.value_type(value);
    if from == to {
        return value;
    }
    assert!(from.bytes() == to.bytes(), "conversion between sizes");
    if from.is_int() && to.is_int() && from != Type::Ptr && to != Type::Ptr {
        return value;
    }
    if from.is_vector() != to.is_vector() && from != Type::I128 && to != Type::I128 {
        let wide = new_value(
            body,
            out,
            InstData::Cast {
                op: CastOp::Bitcast,
                to: Type::I128,
                arg: value,
            },
            Type::I128,
        );
        return new_value(
            body,
            out,
            InstData::Cast {
                op: CastOp::Bitcast,
                to,
                arg: wide,
            },
            to,
        );
    }
    new_value(
        body,
        out,
        InstData::Cast {
            op: CastOp::Bitcast,
            to,
            arg: value,
        },
        to,
    )
}

fn rename(body: &mut Body, cfg: &Cfg, a: &Analysis, vars: &[Vec<(u32, usize)>], var_types: &[Type], promotable: &[bool]) {
    let var_count = var_types.len();
    let lookup = |body: &Body, addr: Value, offset: i32| -> Option<usize> {
        let (slot, off) = a.addr.get(addr.index()).copied().flatten()?;
        if !promotable[slot as usize] {
            return None;
        }
        let at = off + i64::from(offset);
        let _ = body;
        let fields = &vars[slot as usize];
        let at = u32::try_from(at).ok()?;
        fields.binary_search_by_key(&at, |entry| entry.0).ok().map(|index| fields[index].1)
    };
    let mut def_blocks: Vec<Vec<Block>> = vec![Vec::new(); var_count];
    let mut global = vec![false; var_count];
    let mut stored = vec![false; var_count];
    let mut touched: Vec<usize> = Vec::new();
    for block in &cfg.rpo {
        for var in touched.drain(..) {
            stored[var] = false;
        }
        for inst in &body.blocks[block.index()].insts {
            match body.insts[inst.index()] {
                InstData::Load { addr, offset, .. } => {
                    if let Some(var) = lookup(body, addr, offset)
                        && !stored[var]
                    {
                        global[var] = true;
                    }
                }
                InstData::Store { offset, args, .. } => {
                    if let Some(var) = lookup(body, args[1], offset) {
                        if !stored[var] {
                            touched.push(var);
                        }
                        stored[var] = true;
                        if def_blocks[var].last() != Some(block) {
                            def_blocks[var].push(*block);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let frontiers = cfg.frontiers();
    let mut params_at: Vec<Vec<usize>> = vec![Vec::new(); body.blocks.len()];
    let mut placed = vec![u32::MAX; body.blocks.len()];
    let entry = body.entry();
    let mut work: Vec<Block> = Vec::new();
    let mut in_work = vec![u32::MAX; body.blocks.len()];
    for var in 0..var_count {
        if !global[var] {
            continue;
        }
        work.clear();
        work.extend_from_slice(&def_blocks[var]);
        for block in &work {
            in_work[block.index()] = var as u32;
        }
        while let Some(block) = work.pop() {
            for frontier in &frontiers[block.index()] {
                if placed[frontier.index()] == var as u32 || *frontier == entry {
                    continue;
                }
                placed[frontier.index()] = var as u32;
                params_at[frontier.index()].push(var);
                if in_work[frontier.index()] != var as u32 {
                    in_work[frontier.index()] = var as u32;
                    work.push(*frontier);
                }
            }
        }
    }
    let mut param_values: Vec<Vec<Value>> = vec![Vec::new(); body.blocks.len()];
    for block in &cfg.rpo {
        for var in &params_at[block.index()] {
            let value = body.append_block_param(*block, var_types[*var]);
            param_values[block.index()].push(value);
        }
    }
    let mut repl = Repl::new(body);
    let mut current: Vec<Value> = Vec::with_capacity(var_count);
    {
        let insts = std::mem::take(&mut body.blocks[entry.index()].insts);
        let mut out = Vec::with_capacity(insts.len() + var_count);
        for ty in var_types {
            current.push(zero(body, &mut out, *ty));
        }
        out.extend(insts);
        body.blocks[entry.index()].insts = out;
    }
    let mut scratch: Vec<Inst> = Vec::new();
    let mut stack: Vec<(Block, bool)> = vec![(entry, false)];
    let mut saved: Vec<Vec<(usize, Value)>> = Vec::new();
    while let Some((block, leaving)) = stack.pop() {
        if leaving {
            let undo = saved.pop().expect("saved state");
            for (var, value) in undo.into_iter().rev() {
                current[var] = value;
            }
            continue;
        }
        let mut undo: Vec<(usize, Value)> = Vec::new();
        for (var, value) in params_at[block.index()].iter().zip(param_values[block.index()].clone()) {
            undo.push((*var, current[*var]));
            current[*var] = value;
        }
        let mut out = std::mem::take(&mut body.blocks[block.index()].insts);
        scratch.clear();
        scratch.extend_from_slice(&out);
        out.clear();
        for inst in scratch.iter().copied() {
            repl.rewrite_inst(body, inst);
            match body.insts[inst.index()] {
                InstData::Load { addr, offset, ty, .. } => {
                    if let Some(var) = lookup(body, addr, offset) {
                        let value = convert(body, &mut out, current[var], ty);
                        let result = body.inst_results(inst)[0];
                        repl.set(result, value);
                        continue;
                    }
                }
                InstData::Store { offset, args, .. } => {
                    if let Some(var) = lookup(body, args[1], offset) {
                        let value = convert(body, &mut out, args[0], var_types[var]);
                        undo.push((var, current[var]));
                        current[var] = value;
                        if armed(Canary::OptSroa) && var_types[var].is_int() && var_types[var] != Type::Ptr {
                            let one = crate::util::iconst(body, &mut out, var_types[var], 1);
                            current[var] = new_value(
                                body,
                                &mut out,
                                InstData::Binary {
                                    op: BinaryOp::Bxor,
                                    args: [value, one],
                                },
                                var_types[var],
                            );
                        }
                        continue;
                    }
                }
                _ => {}
            }
            out.push(inst);
        }
        body.blocks[block.index()].insts = out;
        if let Some(term) = body.terminator(block) {
            for call in body.successors(term) {
                let target = body.block_calls[call.index()].block;
                if params_at[target.index()].is_empty() {
                    continue;
                }
                let mut args = body.block_call_args(call).to_vec();
                for var in &params_at[target.index()] {
                    args.push(current[*var]);
                }
                let list = body.make_list(&args);
                body.block_calls[call.index()].args = list;
            }
        }
        saved.push(undo);
        stack.push((block, true));
        for child in cfg.children(block).iter().rev() {
            stack.push((*child, false));
        }
    }
    repl.apply(body);
}

fn unify(body: &Body, a: &mut Analysis) {
    for _ in 0..FIELDS_PER_SLOT_MAX {
        let mut grew = false;
        for index in 0..a.memops.len() {
            let MemOp::Copy { inst } = a.memops[index] else {
                continue;
            };
            let args = body.inst_args(inst);
            let len = iconst_of(body, args[2]).expect("memop length is constant");
            let (Some((s1, d, n)), Some((s2, s, _))) = (a.range(body, args[0], len), a.range(body, args[1], len)) else {
                continue;
            };
            if s1 == s2 {
                continue;
            }
            grew |= adopt(body, a, s1, d, s2, s, n);
            grew |= adopt(body, a, s2, s, s1, d, n);
        }
        if !grew {
            break;
        }
    }
}

fn adopt(body: &Body, a: &mut Analysis, to: u32, at: u32, from: u32, start: u32, len: u32) -> bool {
    let fits = |slot: u32, offset: u32| u64::from(offset) + u64::from(len) <= u64::from(body.slots[slot as usize].size);
    if a.escaped[to as usize] || !fits(to, at) || !fits(from, start) {
        return false;
    }
    let end = start + len;
    let incoming: Vec<Field> = a.fields[from as usize]
        .iter()
        .filter(|field| field.offset >= start && field.offset + field.size <= end)
        .map(|field| Field {
            offset: field.offset - start + at,
            stored: false,
            ..*field
        })
        .collect();
    let fields = &mut a.fields[to as usize];
    let before = fields.len();
    for field in incoming {
        if !fields.iter().any(|known| known.offset == field.offset && known.size == field.size) {
            fields.push(field);
        }
    }
    if fields.len() == before {
        return false;
    }
    if !normalize(fields) || fields.len() > FIELDS_PER_SLOT_MAX {
        a.escaped[to as usize] = true;
    }
    true
}

fn mark_stored(body: &Body, a: &mut Analysis, promotable: &[bool]) {
    let promoted = |a: &Analysis, pointer: Value| -> Option<(u32, u32)> {
        let (slot, off) = a.addr[pointer.index()]?;
        promotable[slot as usize].then_some((slot, off as u32))
    };
    for index in 0..a.memops.len() {
        let (inst, from_memory) = match a.memops[index] {
            MemOp::Set { inst } => (inst, true),
            MemOp::Copy { inst } => (inst, promoted(a, body.inst_args(inst)[1]).is_none()),
        };
        let args = body.inst_args(inst);
        if !from_memory {
            continue;
        }
        let len = iconst_of(body, args[2]).expect("memop length is constant") as u32;
        if let Some((slot, start)) = promoted(a, args[0]) {
            for field in a.fields[slot as usize].iter_mut() {
                if field.offset >= start && field.offset + field.size <= start + len {
                    field.stored = true;
                }
            }
        }
    }
    for _ in 0..VARS_MAX {
        let mut grew = false;
        for index in 0..a.memops.len() {
            let MemOp::Copy { inst } = a.memops[index] else {
                continue;
            };
            let args = body.inst_args(inst);
            let (Some((s1, d)), Some((s2, s))) = (promoted(a, args[0]), promoted(a, args[1])) else {
                continue;
            };
            let len = iconst_of(body, args[2]).expect("memop length is constant") as u32;
            for source in a.fields[s2 as usize].clone() {
                if !source.stored || source.offset < s || source.offset + source.size > s + len {
                    continue;
                }
                let offset = source.offset - s + d;
                for field in a.fields[s1 as usize].iter_mut() {
                    if field.offset == offset && field.size == source.size && !field.stored {
                        field.stored = true;
                        grew = true;
                    }
                }
            }
        }
        if !grew {
            break;
        }
    }
}
