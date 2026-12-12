use crate::alias::{Loc, Memory, Root, root_of};
use crate::cfg::Cfg;
use crate::util::{Repl, iconst_of, is_pure, new_value, remove_unreachable, zero};
use nanorust_ir::{
    BinaryOp, Block, Body, Callee, CastOp, DataId, Inst, InstData, IntCC, Lanes, MemFlags, Module, ParamKind, StackSlot, Type, Value,
};
use nanorust_sim_core::{Canary, armed};
use std::cell::RefCell;

pub const FIELDS_PER_SLOT_MAX: usize = 96;
pub const COPY_BYTES_MAX: u64 = 512;
pub const VARS_MAX: usize = 6144;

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
    has_wide_op: bool,
    has_select_or_null_cmp: bool,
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
        has_wide_op: false,
        has_select_or_null_cmp: false,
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
                InstData::Binary { op: BinaryOp::Isub, args } => {
                    let result = body.inst_results(*inst)[0];
                    match (a.addr[args[0].index()], a.addr[args[1].index()]) {
                        (Some((slot, off)), None) if iconst_of(body, args[1]).is_some() => {
                            let imm = Type::Ptr.sign_extend(iconst_of(body, args[1]).expect("checked")) as i64;
                            a.addr[result.index()] = Some((slot, off.wrapping_sub(imm)));
                        }
                        (x, y) => {
                            for (slot, _) in [x, y].into_iter().flatten() {
                                a.escaped[slot as usize] = true;
                            }
                        }
                    }
                }
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr | Type::I64,
                    arg,
                } => {
                    if let Some(entry) = a.addr[arg.index()] {
                        let result = body.inst_results(*inst)[0];
                        a.addr[result.index()] = Some(entry);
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
                    if involved && len.is_some() {
                        a.memops.push(if is_set {
                            MemOp::Set { inst: *inst }
                        } else {
                            MemOp::Copy { inst: *inst }
                        });
                    }
                }
                InstData::Select { args: [_, p1, p2] } => {
                    let res = body.inst_results(*inst)[0];
                    if body.value_type(res) == Type::Ptr && a.addr[p1.index()].is_some() && a.addr[p2.index()].is_some() {
                        a.has_select_or_null_cmp = true;
                    }
                    body.for_each_arg(*inst, |value| {
                        if let Some((slot, _)) = a.addr[value.index()] {
                            a.escaped[slot as usize] = true;
                        }
                    });
                }
                InstData::Icmp {
                    cond: IntCC::Eq | IntCC::Ne,
                    args: [x, y],
                } => {
                    if (iconst_of(body, x) == Some(0) && a.addr[y.index()].is_some())
                        || (iconst_of(body, y) == Some(0) && a.addr[x.index()].is_some())
                    {
                        a.has_select_or_null_cmp = true;
                    }
                    body.for_each_arg(*inst, |value| {
                        if let Some((slot, _)) = a.addr[value.index()] {
                            a.escaped[slot as usize] = true;
                        }
                    });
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
        if matches!(ty, Type::I128 | Type::V128) {
            self.has_wide_op = true;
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
    let mut has_overlap = false;
    let mut prev_off = 0u32;
    let mut prev_end = 0u32;
    for (i, field) in fields.iter().enumerate() {
        if i > 0 && !(field.offset == prev_off && field.offset + field.size == prev_end) && field.offset < prev_end {
            has_overlap = true;
            break;
        }
        if i == 0 || field.offset + field.size > prev_end {
            prev_off = field.offset;
            prev_end = field.offset + field.size;
        }
    }
    if !has_overlap {
        let mut out: Vec<Field> = Vec::with_capacity(fields.len());
        for field in fields.iter() {
            if let Some(last) = out.last_mut()
                && last.offset == field.offset
                && last.size == field.size
            {
                last.stored |= field.stored;
                continue;
            }
            out.push(*field);
        }
        *fields = out;
        return true;
    }
    let mut expanded: Vec<Field> = Vec::with_capacity(fields.len());
    for field in fields.iter() {
        if field.ty == Type::I128 || field.ty == Type::V128 {
            expanded.push(Field {
                offset: field.offset,
                size: 8,
                ty: Type::I64,
                stored: field.stored,
            });
            expanded.push(Field {
                offset: field.offset + 8,
                size: 8,
                ty: Type::I64,
                stored: field.stored,
            });
        } else {
            expanded.push(*field);
        }
    }
    expanded.sort();
    let mut out: Vec<Field> = Vec::with_capacity(expanded.len());
    let mut i = 0;
    while i < expanded.len() {
        let start = expanded[i].offset;
        let mut end = start + expanded[i].size;
        let first_ty = expanded[i].ty;
        let first_size = expanded[i].size;
        let mut stored = expanded[i].stored;
        let mut overlap = false;
        let mut has_v128 = first_ty == Type::V128;
        let mut j = i + 1;
        while j < expanded.len() && expanded[j].offset < end {
            let f = expanded[j];
            if !(f.offset == start && f.size == first_size && !overlap) {
                overlap = true;
            }
            end = end.max(f.offset + f.size);
            stored |= f.stored;
            has_v128 |= f.ty == Type::V128;
            j += 1;
        }
        let span = end - start;
        let ty = if !overlap {
            first_ty
        } else {
            if has_v128 || span == 0 || span > 8 {
                return false;
            }
            if span <= 2 {
                Type::I16
            } else if span <= 4 {
                Type::I32
            } else {
                Type::I64
            }
        };
        out.push(Field {
            offset: start,
            size: span,
            ty,
            stored,
        });
        i = j;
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
            while size > 1 && from + size > to {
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

fn push_chunks(out: &mut Vec<Field>, mut from: u32, to: u32, stored: bool) {
    while from < to {
        let mut size = 8u32;
        while size > 1 && from + size > to {
            size /= 2;
        }
        out.push(Field {
            offset: from,
            size,
            ty: int_of_size(size).expect("power of two up to 8"),
            stored,
        });
        from += size;
    }
}

fn tiles(fields: &[Field], start: u32, len: u32) -> Option<Vec<Field>> {
    let end = start + len;
    let mut out = Vec::new();
    let mut subword = 0usize;
    let mut synthetic_small = 0usize;
    for field in fields {
        let field_end = field.offset + field.size;
        if field_end <= start || field.offset >= end {
            continue;
        }
        let exact_fit = field.offset >= start && field_end <= end && field.size == field.ty.bytes();
        if exact_fit {
            if !field.stored && field.size < 8 {
                synthetic_small += 1;
            }
            out.push(Field {
                offset: field.offset - start,
                ..*field
            });
            continue;
        }
        if field.ty.is_vector() || field.ty.is_float() || field.ty == Type::Ptr || field.size > 8 {
            return None;
        }
        let lo = field.offset.max(start) - start;
        let hi = field_end.min(end) - start;
        let before = out.len();
        push_chunks(&mut out, lo, hi, field.stored);
        subword += out.len() - before;
    }
    if len >= 16 && (subword > 4 || synthetic_small > 3) {
        return None;
    }
    Some(out)
}

fn refine_tiles(dst: &[Field], src: &[Field], len: u32) -> Option<Vec<Field>> {
    if same_shape(dst, src) {
        return Some(dst.iter().zip(src).map(|(d, s)| Field { stored: s.stored, ..*d }).collect());
    }
    let mut cuts: Vec<u32> = Vec::with_capacity((dst.len() + src.len()) * 2 + 2);
    cuts.push(0);
    cuts.push(len);
    for t in dst.iter().chain(src.iter()) {
        cuts.push(t.offset);
        cuts.push(t.offset + t.size);
    }
    cuts.sort_unstable();
    cuts.dedup();
    let find_in = |list: &[Field], from: u32, to: u32| -> Option<Field> {
        list.iter().find(|t| t.offset <= from && to <= t.offset + t.size).copied()
    };
    let mut out: Vec<Field> = Vec::new();
    let mut subword = 0usize;
    for pair in cuts.windows(2) {
        let (from, to) = (pair[0], pair[1]);
        if from >= to {
            continue;
        }
        let dt = find_in(dst, from, to)?;
        let st = find_in(src, from, to)?;
        let exact_dst = dt.offset == from && dt.offset + dt.size == to && dt.size == dt.ty.bytes();
        let exact_src = st.offset == from && st.offset + st.size == to && st.size == st.ty.bytes();
        if (dt.ty.is_vector() || dt.ty.is_float() || dt.ty == Type::Ptr || dt.size > 8) && !exact_dst {
            return None;
        }
        if (st.ty.is_vector() || st.ty.is_float() || st.ty == Type::Ptr || st.size > 8) && !exact_src {
            return None;
        }
        if exact_dst && exact_src {
            out.push(Field { stored: st.stored, ..dt });
        } else {
            let before = out.len();
            push_chunks(&mut out, from, to, st.stored);
            subword += out.len() - before;
        }
    }
    if len >= 12 && subword > 4 {
        return None;
    }
    Some(out)
}

fn same_shape(a: &[Field], b: &[Field]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.offset == y.offset && x.size == y.size)
}

#[derive(Clone, Copy)]
struct SelectStackAddr {
    cond: Value,
    s1: u32,
    o1: i64,
    s2: u32,
    o2: i64,
}

struct SroaPreScratch {
    addr: Vec<Option<(u32, i64)>>,
    sel_info: Vec<Option<SelectStackAddr>>,
    sel_derived: Vec<Option<(Value, i64)>>,
    sel_bad: Vec<bool>,
    sel_loads: Vec<u32>,
    slot_other_escape: Vec<bool>,
    rewrite_sel: Vec<bool>,
    scratch: Vec<Inst>,
}

impl SroaPreScratch {
    const fn new() -> Self {
        Self {
            addr: Vec::new(),
            sel_info: Vec::new(),
            sel_derived: Vec::new(),
            sel_bad: Vec::new(),
            sel_loads: Vec::new(),
            slot_other_escape: Vec::new(),
            rewrite_sel: Vec::new(),
            scratch: Vec::new(),
        }
    }
}

thread_local! {
    static SROA_PRE_SCRATCH: RefCell<SroaPreScratch> = const { RefCell::new(SroaPreScratch::new()) };
}

fn fold_select_stack_loads(body: &mut Body, rpo: &[Block]) -> bool {
    let val_count = body.values.len();
    let slot_count = body.slots.len();
    SROA_PRE_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let SroaPreScratch {
            addr,
            sel_info,
            sel_derived,
            sel_bad,
            sel_loads,
            slot_other_escape,
            rewrite_sel,
            scratch,
        } = &mut *sc;
        addr.clear();
        addr.resize(val_count, None);
        let mut has_sel = false;
        let mut has_null_cmp = false;
        for &block in rpo {
            for &inst in &body.blocks[block.index()].insts {
                match body.insts[inst.index()] {
                    InstData::StackAddr { slot, offset } => {
                        let res = body.inst_results(inst)[0];
                        addr[res.index()] = Some((slot.0, i64::from(offset)));
                    }
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [x, y],
                    } => {
                        let res = body.inst_results(inst)[0];
                        if let Some((s, o)) = addr[x.index()]
                            && let Some(k) = iconst_of(body, y)
                        {
                            addr[res.index()] = Some((s, o.wrapping_add(Type::Ptr.sign_extend(k) as i64)));
                        } else if let Some((s, o)) = addr[y.index()]
                            && let Some(k) = iconst_of(body, x)
                        {
                            addr[res.index()] = Some((s, o.wrapping_add(Type::Ptr.sign_extend(k) as i64)));
                        } else if has_sel
                            && let Some((root_sel, d)) = sel_derived[x.index()]
                            && let Some(k) = iconst_of(body, y)
                        {
                            sel_derived[res.index()] = Some((root_sel, d.wrapping_add(Type::Ptr.sign_extend(k) as i64)));
                        } else if has_sel
                            && let Some((root_sel, d)) = sel_derived[y.index()]
                            && let Some(k) = iconst_of(body, x)
                        {
                            sel_derived[res.index()] = Some((root_sel, d.wrapping_add(Type::Ptr.sign_extend(k) as i64)));
                        }
                    }
                    InstData::Binary {
                        op: BinaryOp::Isub,
                        args: [x, y],
                    } => {
                        let res = body.inst_results(inst)[0];
                        if let Some((s, o)) = addr[x.index()]
                            && let Some(k) = iconst_of(body, y)
                        {
                            addr[res.index()] = Some((s, o.wrapping_sub(Type::Ptr.sign_extend(k) as i64)));
                        } else if has_sel
                            && let Some((root_sel, d)) = sel_derived[x.index()]
                            && let Some(k) = iconst_of(body, y)
                        {
                            sel_derived[res.index()] = Some((root_sel, d.wrapping_sub(Type::Ptr.sign_extend(k) as i64)));
                        }
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr | Type::I64,
                        arg,
                    } => {
                        let res = body.inst_results(inst)[0];
                        if let Some(entry) = addr[arg.index()] {
                            addr[res.index()] = Some(entry);
                        } else if has_sel && let Some(entry) = sel_derived[arg.index()] {
                            sel_derived[res.index()] = Some(entry);
                        }
                    }
                    InstData::Select { args: [cond, p1, p2] } => {
                        let res = body.inst_results(inst)[0];
                        if body.value_type(res) == Type::Ptr
                            && let (Some((s1, o1)), Some((s2, o2))) = (addr[p1.index()], addr[p2.index()])
                        {
                            if !has_sel {
                                sel_info.clear();
                                sel_info.resize(val_count, None);
                                sel_derived.clear();
                                sel_derived.resize(val_count, None);
                                has_sel = true;
                            }
                            sel_info[res.index()] = Some(SelectStackAddr { cond, s1, o1, s2, o2 });
                            sel_derived[res.index()] = Some((res, 0));
                        }
                    }
                    InstData::Icmp {
                        cond: IntCC::Eq | IntCC::Ne,
                        args: [a, b],
                    } => {
                        let is_slot_null = |v: Value, z: Value| {
                            iconst_of(body, z) == Some(0)
                                && addr[v.index()].is_some_and(|(s, o)| o >= 0 && (o as u64) <= u64::from(body.slots[s as usize].size))
                        };
                        if is_slot_null(a, b) || is_slot_null(b, a) {
                            has_null_cmp = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        if !has_sel && !has_null_cmp {
            return false;
        }
        sel_bad.clear();
        sel_bad.resize(val_count, false);
        sel_loads.clear();
        sel_loads.resize(val_count, 0);
        slot_other_escape.clear();
        slot_other_escape.resize(slot_count, false);
        if has_sel {
            for &block in rpo {
                for &inst in &body.blocks[block.index()].insts {
                    let data = body.insts[inst.index()];
                    match data {
                        InstData::StackAddr { .. } => {}
                        InstData::Binary {
                            op: BinaryOp::Iadd | BinaryOp::Isub,
                            args: [x, y],
                        } => {
                            let res = body.inst_results(inst)[0];
                            if sel_derived[res.index()].is_none() {
                                if let Some((rs, _)) = sel_derived[x.index()] {
                                    sel_bad[rs.index()] = true;
                                }
                                if let Some((rs, _)) = sel_derived[y.index()] {
                                    sel_bad[rs.index()] = true;
                                }
                            }
                            if addr[res.index()].is_none() {
                                if let Some((s, _)) = addr[x.index()] {
                                    slot_other_escape[s as usize] = true;
                                }
                                if let Some((s, _)) = addr[y.index()] {
                                    slot_other_escape[s as usize] = true;
                                }
                            }
                        }
                        InstData::Cast {
                            op: CastOp::Bitcast,
                            to: Type::Ptr | Type::I64,
                            ..
                        } => {}
                        InstData::Select { .. } => {
                            let res = body.inst_results(inst)[0];
                            if sel_info[res.index()].is_none() {
                                body.for_each_arg(inst, |v| {
                                    if let Some((rs, _)) = sel_derived[v.index()] {
                                        sel_bad[rs.index()] = true;
                                    }
                                    if let Some((s, _)) = addr[v.index()] {
                                        slot_other_escape[s as usize] = true;
                                    }
                                });
                            }
                        }
                        InstData::Load {
                            ty,
                            flags,
                            offset,
                            addr: ptr,
                        } => {
                            if let Some((rs, delta)) = sel_derived[ptr.index()] {
                                let Some(SelectStackAddr { s1, o1, s2, o2, .. }) = sel_info[rs.index()] else {
                                    sel_bad[rs.index()] = true;
                                    continue;
                                };
                                let bytes = i64::from(ty.bytes());
                                let off1 = o1.checked_add(delta).and_then(|v| v.checked_add(i64::from(offset)));
                                let off2 = o2.checked_add(delta).and_then(|v| v.checked_add(i64::from(offset)));
                                let ok1 = off1.is_some_and(|o| {
                                    o >= 0
                                        && i32::try_from(o).is_ok()
                                        && o.checked_add(bytes).is_some_and(|e| e <= i64::from(body.slots[s1 as usize].size))
                                });
                                let ok2 = off2.is_some_and(|o| {
                                    o >= 0
                                        && i32::try_from(o).is_ok()
                                        && o.checked_add(bytes).is_some_and(|e| e <= i64::from(body.slots[s2 as usize].size))
                                });
                                if flags.volatile || !ok1 || !ok2 || sel_loads[rs.index()] >= 8 {
                                    sel_bad[rs.index()] = true;
                                } else {
                                    sel_loads[rs.index()] += 1;
                                }
                            }
                        }
                        InstData::Store { args, .. } => {
                            if let Some((rs, _)) = sel_derived[args[0].index()] {
                                sel_bad[rs.index()] = true;
                            }
                            if let Some((rs, _)) = sel_derived[args[1].index()] {
                                sel_bad[rs.index()] = true;
                            }
                            if let Some((s, _)) = addr[args[0].index()] {
                                slot_other_escape[s as usize] = true;
                            }
                        }
                        InstData::Memcpy { args } | InstData::Memmove { args } => {
                            for &p in &args[..2] {
                                if let Some((rs, _)) = sel_derived[p.index()] {
                                    sel_bad[rs.index()] = true;
                                }
                            }
                            if let Some((rs, _)) = sel_derived[args[2].index()] {
                                sel_bad[rs.index()] = true;
                            }
                            if let Some((s, _)) = addr[args[2].index()] {
                                slot_other_escape[s as usize] = true;
                            }
                        }
                        InstData::Memset { args } => {
                            for &a in &args {
                                if let Some((rs, _)) = sel_derived[a.index()] {
                                    sel_bad[rs.index()] = true;
                                }
                            }
                            if let Some((s, _)) = addr[args[1].index()] {
                                slot_other_escape[s as usize] = true;
                            }
                            if let Some((s, _)) = addr[args[2].index()] {
                                slot_other_escape[s as usize] = true;
                            }
                        }
                        InstData::Icmp {
                            cond: IntCC::Eq | IntCC::Ne,
                            args: [a, b],
                        } => {
                            let is_slot_null = |v: Value, z: Value| {
                                iconst_of(body, z) == Some(0)
                                    && addr[v.index()].is_some_and(|(s, o)| o >= 0 && (o as u64) <= u64::from(body.slots[s as usize].size))
                            };
                            if !is_slot_null(a, b) && !is_slot_null(b, a) {
                                body.for_each_arg(inst, |v| {
                                    if let Some((rs, _)) = sel_derived[v.index()] {
                                        sel_bad[rs.index()] = true;
                                    }
                                    if let Some((s, _)) = addr[v.index()] {
                                        slot_other_escape[s as usize] = true;
                                    }
                                });
                            }
                        }
                        _ => {
                            body.for_each_arg(inst, |v| {
                                if let Some((rs, _)) = sel_derived[v.index()] {
                                    sel_bad[rs.index()] = true;
                                }
                                if let Some((s, _)) = addr[v.index()] {
                                    slot_other_escape[s as usize] = true;
                                }
                            });
                        }
                    }
                }
            }
        }
        rewrite_sel.clear();
        rewrite_sel.resize(val_count, false);
        let mut any_sel_rewrite = false;
        if has_sel {
            for idx in 0..val_count {
                if let Some(SelectStackAddr { s1, s2, .. }) = sel_info[idx]
                    && !sel_bad[idx]
                    && sel_loads[idx] > 0
                    && !slot_other_escape[s1 as usize]
                    && !slot_other_escape[s2 as usize]
                {
                    rewrite_sel[idx] = true;
                    any_sel_rewrite = true;
                }
            }
        }
        if !any_sel_rewrite && !has_null_cmp {
            return false;
        }
        let mut repl = Repl::new(body);
        let mut changed = false;
        scratch.clear();
        for &block in rpo {
            let mut out = std::mem::take(&mut body.blocks[block.index()].insts);
            scratch.clear();
            scratch.extend_from_slice(&out);
            out.clear();
            for inst in scratch.iter().copied() {
                if any_sel_rewrite
                    && let Some(&res) = body.inst_results(inst).first()
                    && let Some((rs, _)) = sel_derived.get(res.index()).copied().flatten()
                    && rewrite_sel[rs.index()]
                {
                    changed = true;
                    continue;
                }
                match body.insts[inst.index()] {
                    InstData::Load {
                        ty,
                        flags,
                        offset,
                        addr: ptr,
                    } if !flags.volatile => {
                        if any_sel_rewrite
                            && let Some((rs, delta)) = sel_derived.get(ptr.index()).copied().flatten()
                            && rewrite_sel[rs.index()]
                            && let Some(SelectStackAddr { cond, s1, o1, s2, o2 }) = sel_info[rs.index()]
                        {
                            let cond = repl.get(cond);
                            let off1 = (o1 + delta + i64::from(offset)) as i32;
                            let off2 = (o2 + delta + i64::from(offset)) as i32;
                            let a1 = new_value(
                                body,
                                &mut out,
                                InstData::StackAddr {
                                    slot: StackSlot(s1),
                                    offset: off1,
                                },
                                Type::Ptr,
                            );
                            let v1 = new_value(
                                body,
                                &mut out,
                                InstData::Load {
                                    ty,
                                    flags: MemFlags::aligned(1),
                                    offset: 0,
                                    addr: a1,
                                },
                                ty,
                            );
                            let a2 = new_value(
                                body,
                                &mut out,
                                InstData::StackAddr {
                                    slot: StackSlot(s2),
                                    offset: off2,
                                },
                                Type::Ptr,
                            );
                            let v2 = new_value(
                                body,
                                &mut out,
                                InstData::Load {
                                    ty,
                                    flags: MemFlags::aligned(1),
                                    offset: 0,
                                    addr: a2,
                                },
                                ty,
                            );
                            let val = new_value(body, &mut out, InstData::Select { args: [cond, v1, v2] }, ty);
                            repl.set(body.inst_results(inst)[0], val);
                            changed = true;
                            continue;
                        }
                    }
                    InstData::Icmp {
                        cond: cc @ (IntCC::Eq | IntCC::Ne),
                        args: [a, b],
                    } => {
                        let is_slot_null = |v: Value, z: Value| {
                            iconst_of(body, z) == Some(0)
                                && addr
                                    .get(v.index())
                                    .copied()
                                    .flatten()
                                    .is_some_and(|(s, o)| o >= 0 && (o as u64) <= u64::from(body.slots[s as usize].size))
                        };
                        if is_slot_null(a, b) || is_slot_null(b, a) {
                            let imm = u128::from(cc == IntCC::Ne);
                            let c = crate::util::iconst(body, &mut out, Type::I8, imm);
                            repl.set(body.inst_results(inst)[0], c);
                            changed = true;
                            continue;
                        }
                    }
                    _ => {}
                }
                out.push(inst);
            }
            body.blocks[block.index()].insts = out;
        }
        repl.apply(body);
        changed
    })
}

pub fn run(body: &mut Body) -> bool {
    if body.slots.is_empty() {
        return false;
    }
    let vec_changed = if body.values.iter().any(|v| v.ty == Type::V128) {
        crate::vecopt::run(body)
    } else {
        false
    };
    let mut cfg = crate::cfg::borrow_cfg(body);
    if cfg.rpo.len() < body.layout.len() {
        remove_unreachable(body);
        cfg.rebuild(body);
    }
    let mut a = analyze(body, &cfg.rpo);
    let pre_changed = if a.has_select_or_null_cmp {
        if fold_select_stack_loads(body, &cfg.rpo) {
            a = analyze(body, &cfg.rpo);
            true
        } else {
            false
        }
    } else {
        false
    };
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
                let ok = matches!((&dst, &src), (Some(x), Some(y)) if refine_tiles(x, y, n).is_some());
                if !ok {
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
        return vec_changed || pre_changed;
    }
    let mut reanalyze = false;
    if a.has_wide_op {
        split_wide_ops(body, &a, &promotable);
        reanalyze = true;
    }
    if !a.memops.is_empty() {
        mark_stored(body, &mut a, &promotable);
        expand_memops(body, &a, &promotable);
        reanalyze = true;
    }
    let a2 = reanalyze.then(|| analyze(body, &cfg.rpo));
    let a_ref = a2.as_ref().unwrap_or(&a);
    let mut vars: Vec<Vec<(u32, u32, usize)>> = vec![Vec::new(); body.slots.len()];
    let mut var_types: Vec<Type> = Vec::new();
    for slot in 0..body.slots.len() {
        if !promotable[slot] {
            continue;
        }
        for field in &a.fields[slot] {
            vars[slot].push((field.offset, field.size, var_types.len()));
            var_types.push(field.ty);
        }
    }
    rename(body, &cfg, a_ref, &vars, &var_types, &promotable);
    true
}

fn split_wide_ops(body: &mut Body, a: &Analysis, promotable: &[bool]) {
    let has_split_16 =
        |slot: u32, at: u32, ty: Type| -> bool { !a.fields[slot as usize].iter().any(|f| f.offset == at && f.size == 16 && f.ty == ty) };
    let mut repl = Repl::new(body);
    let mut any = false;
    let mut scratch: Vec<Inst> = Vec::new();
    for block in body.layout.clone() {
        let mut out = std::mem::take(&mut body.blocks[block.index()].insts);
        scratch.clear();
        scratch.extend_from_slice(&out);
        out.clear();
        for inst in scratch.iter().copied() {
            match body.insts[inst.index()] {
                InstData::Load {
                    ty: Type::I128,
                    flags,
                    offset,
                    addr,
                } if !flags.volatile => {
                    if let Some((slot, off)) = a.addr.get(addr.index()).copied().flatten()
                        && promotable[slot as usize]
                        && let Ok(at) = u32::try_from(off + i64::from(offset))
                        && has_split_16(slot, at, Type::I128)
                        && let Some(hi_off) = offset.checked_add(8)
                    {
                        let lo = new_value(
                            body,
                            &mut out,
                            InstData::Load {
                                ty: Type::I64,
                                flags: MemFlags::aligned(1),
                                offset,
                                addr,
                            },
                            Type::I64,
                        );
                        let hi = new_value(
                            body,
                            &mut out,
                            InstData::Load {
                                ty: Type::I64,
                                flags: MemFlags::aligned(1),
                                offset: hi_off,
                                addr,
                            },
                            Type::I64,
                        );
                        let lo128 = new_value(
                            body,
                            &mut out,
                            InstData::Cast {
                                op: CastOp::Zext,
                                to: Type::I128,
                                arg: lo,
                            },
                            Type::I128,
                        );
                        let hi128 = new_value(
                            body,
                            &mut out,
                            InstData::Cast {
                                op: CastOp::Zext,
                                to: Type::I128,
                                arg: hi,
                            },
                            Type::I128,
                        );
                        let sh = crate::util::iconst(body, &mut out, Type::I128, 64);
                        let hi_s = new_value(
                            body,
                            &mut out,
                            InstData::Binary {
                                op: BinaryOp::Ishl,
                                args: [hi128, sh],
                            },
                            Type::I128,
                        );
                        let combined = new_value(
                            body,
                            &mut out,
                            InstData::Binary {
                                op: BinaryOp::Bor,
                                args: [lo128, hi_s],
                            },
                            Type::I128,
                        );
                        repl.set(body.inst_results(inst)[0], combined);
                        any = true;
                        continue;
                    }
                }
                InstData::Load {
                    ty: Type::V128,
                    flags,
                    offset,
                    addr,
                } if !flags.volatile => {
                    if let Some((slot, off)) = a.addr.get(addr.index()).copied().flatten()
                        && promotable[slot as usize]
                        && let Ok(at) = u32::try_from(off + i64::from(offset))
                        && has_split_16(slot, at, Type::V128)
                        && let Some(hi_off) = offset.checked_add(8)
                    {
                        let lo = new_value(
                            body,
                            &mut out,
                            InstData::Load {
                                ty: Type::I64,
                                flags: MemFlags::aligned(1),
                                offset,
                                addr,
                            },
                            Type::I64,
                        );
                        let hi = new_value(
                            body,
                            &mut out,
                            InstData::Load {
                                ty: Type::I64,
                                flags: MemFlags::aligned(1),
                                offset: hi_off,
                                addr,
                            },
                            Type::I64,
                        );
                        let v0 = new_value(
                            body,
                            &mut out,
                            InstData::Splat {
                                lanes: Lanes::I64x2,
                                arg: lo,
                            },
                            Type::V128,
                        );
                        let combined = new_value(
                            body,
                            &mut out,
                            InstData::InsertLane {
                                lanes: Lanes::I64x2,
                                lane: 1,
                                args: [v0, hi],
                            },
                            Type::V128,
                        );
                        repl.set(body.inst_results(inst)[0], combined);
                        any = true;
                        continue;
                    }
                }
                InstData::Store { flags, offset, args } if !flags.volatile && body.value_type(args[0]) == Type::V128 => {
                    if let Some((slot, off)) = a.addr.get(args[1].index()).copied().flatten()
                        && promotable[slot as usize]
                        && let Ok(at) = u32::try_from(off + i64::from(offset))
                        && has_split_16(slot, at, Type::V128)
                        && let Some(hi_off) = offset.checked_add(8)
                    {
                        let lo = new_value(
                            body,
                            &mut out,
                            InstData::ExtractLane {
                                lanes: Lanes::I64x2,
                                lane: 0,
                                arg: args[0],
                            },
                            Type::I64,
                        );
                        let hi = new_value(
                            body,
                            &mut out,
                            InstData::ExtractLane {
                                lanes: Lanes::I64x2,
                                lane: 1,
                                arg: args[0],
                            },
                            Type::I64,
                        );
                        out.push(body.make_inst(
                            InstData::Store {
                                flags: MemFlags::aligned(1),
                                offset,
                                args: [lo, args[1]],
                            },
                            &[],
                        ));
                        out.push(body.make_inst(
                            InstData::Store {
                                flags: MemFlags::aligned(1),
                                offset: hi_off,
                                args: [hi, args[1]],
                            },
                            &[],
                        ));
                        any = true;
                        continue;
                    }
                }
                InstData::Store { flags, offset, args } if !flags.volatile && body.value_type(args[0]) == Type::I128 => {
                    if let Some((slot, off)) = a.addr.get(args[1].index()).copied().flatten()
                        && promotable[slot as usize]
                        && let Ok(at) = u32::try_from(off + i64::from(offset))
                        && has_split_16(slot, at, Type::I128)
                        && let Some(hi_off) = offset.checked_add(8)
                    {
                        let lo = new_value(
                            body,
                            &mut out,
                            InstData::Cast {
                                op: CastOp::Trunc,
                                to: Type::I64,
                                arg: args[0],
                            },
                            Type::I64,
                        );
                        let sh = crate::util::iconst(body, &mut out, Type::I128, 64);
                        let shifted = new_value(
                            body,
                            &mut out,
                            InstData::Binary {
                                op: BinaryOp::Ushr,
                                args: [args[0], sh],
                            },
                            Type::I128,
                        );
                        let hi = new_value(
                            body,
                            &mut out,
                            InstData::Cast {
                                op: CastOp::Trunc,
                                to: Type::I64,
                                arg: shifted,
                            },
                            Type::I64,
                        );
                        out.push(body.make_inst(
                            InstData::Store {
                                flags: MemFlags::aligned(1),
                                offset,
                                args: [lo, args[1]],
                            },
                            &[],
                        ));
                        out.push(body.make_inst(
                            InstData::Store {
                                flags: MemFlags::aligned(1),
                                offset: hi_off,
                                args: [hi, args[1]],
                            },
                            &[],
                        ));
                        any = true;
                        continue;
                    }
                }
                _ => {}
            }
            out.push(inst);
        }
        body.blocks[block.index()].insts = out;
    }
    if any {
        repl.apply(body);
    }
}

fn cleanup_reaches_return(body: &Body, start: Block) -> bool {
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![start];
    seen[start.index()] = true;
    while let Some(b) = stack.pop() {
        if let Some(term) = body.terminator(b) {
            if matches!(body.insts[term.index()], InstData::Return { .. } | InstData::TailCall { .. }) {
                return true;
            }
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_call(call).block;
                if !seen[target.index()] {
                    seen[target.index()] = true;
                    stack.push(target);
                }
            });
        }
    }
    false
}

fn cleanup_touches_slot(body: &Body, start: Block, slot: u32) -> bool {
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![start];
    seen[start.index()] = true;
    while let Some(b) = stack.pop() {
        for &inst in &body.blocks[b.index()].insts {
            let mut touches = false;
            body.for_each_arg(inst, |val| {
                if root_of(body, val, 0).0 == Root::Slot(slot) {
                    touches = true;
                }
            });
            if touches {
                return true;
            }
        }
        if let Some(term) = body.terminator(b) {
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_call(call).block;
                if !seen[target.index()] {
                    seen[target.index()] = true;
                    stack.push(target);
                }
            });
        }
    }
    false
}

fn has_direct_sret_call(module: &Module, body: &Body) -> bool {
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            let cid = match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Direct(cid),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Direct(cid),
                    ..
                } => cid,
                _ => continue,
            };
            if module
                .func(cid)
                .sig
                .params
                .first()
                .is_some_and(|p| matches!(p.kind, ParamKind::Sret))
            {
                return true;
            }
        }
    }
    false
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
    if !has_direct_sret_call(module, body) {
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
    let mut sret_loaded = false;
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
                    InstData::Load { addr, .. } => {
                        if sret_derived[addr.index()] {
                            sret_loaded = true;
                        }
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } => {
                        if sret_derived[args[1].index()] {
                            sret_loaded = true;
                        }
                    }
                    InstData::Memset { .. } => {}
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
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(cid),
                        args,
                        ..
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
    let mut edges_in = vec![0u32; body.blocks.len()];
    for &block in &body.layout {
        if let Some(term) = body.terminator(block) {
            crate::cfg::for_each_successor(body, term, |call| {
                let t = body.block_call(call).block.index();
                edges_in[t] = edges_in[t].saturating_add(1);
            });
        }
    }
    let mut changed = false;
    let mut remove_in_block: Vec<(Block, Inst)> = Vec::new();
    for block in body.layout.clone() {
        let insts = body.blocks[block.index()].insts.clone();
        let mut insertions: Vec<(Inst, Vec<Inst>)> = Vec::new();
        let mut to_remove: Vec<Inst> = Vec::new();
        for (pos, &inst) in insts.iter().enumerate() {
            let (callee_id, args, invoke_dests) = match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Direct(callee_id),
                    args,
                } => (callee_id, args, None),
                InstData::Invoke {
                    callee: Callee::Direct(callee_id),
                    args,
                    normal,
                    cleanup,
                } => (callee_id, args, Some((normal, cleanup))),
                _ => continue,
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
            let mut found_memcpy: Option<(Block, Inst, Value)> = None;
            let mut skipped_sret_stores: Vec<(i64, u32)> = Vec::new();
            if let Some((normal, cleanup)) = invoke_dests {
                if sret_loaded {
                    continue;
                }
                let normal_block = body.block_call(normal).block;
                let cleanup_block = body.block_call(cleanup).block;
                if normal_block == block
                    || edges_in[normal_block.index()] != 1
                    || !body.blocks[normal_block.index()].params.is_empty()
                    || cleanup_reaches_return(body, cleanup_block)
                {
                    continue;
                }
                for &later in &body.blocks[normal_block.index()].insts {
                    let ldata = body.insts[later.index()];
                    if let InstData::Memcpy { args: margs } = ldata
                        && slot_of.get(margs[1].index()).copied().flatten() == Some(tmp_slot)
                        && iconst_of(body, margs[2]) == Some(u128::from(tmp_info.size))
                    {
                        found_memcpy = Some((normal_block, later, margs[0]));
                        break;
                    }
                    if is_pure(&ldata) {
                        continue;
                    }
                    if let InstData::Store { offset, args: sargs, .. } = ldata
                        && root_of(body, sargs[1], i64::from(offset)).0 == Root::Value(sret)
                        && root_of(body, sargs[0], 0).0 != Root::Slot(tmp_slot)
                    {
                        let soff = root_of(body, sargs[1], i64::from(offset)).1;
                        let ssize = body.value_type(sargs[0]).bytes();
                        skipped_sret_stores.push((soff, ssize));
                        continue;
                    }
                    break;
                }
            } else {
                for &later in &insts[pos + 1..] {
                    let ldata = body.insts[later.index()];
                    if let InstData::Memcpy { args: margs } = ldata
                        && slot_of.get(margs[1].index()).copied().flatten() == Some(tmp_slot)
                        && iconst_of(body, margs[2]) == Some(u128::from(tmp_info.size))
                    {
                        found_memcpy = Some((block, later, margs[0]));
                        break;
                    }
                    if is_pure(&ldata) {
                        continue;
                    }
                    if let InstData::Store { offset, args: sargs, .. } = ldata
                        && root_of(body, sargs[1], i64::from(offset)).0 == Root::Value(sret)
                        && root_of(body, sargs[0], 0).0 != Root::Slot(tmp_slot)
                    {
                        let soff = root_of(body, sargs[1], i64::from(offset)).1;
                        let ssize = body.value_type(sargs[0]).bytes();
                        skipped_sret_stores.push((soff, ssize));
                        continue;
                    }
                    break;
                }
            }
            let Some((memcpy_block, memcpy_inst, dst)) = found_memcpy else {
                continue;
            };
            let (dst_root, dst_off) = root_of(body, dst, 0);
            if dst_root != Root::Value(sret) || dst_off < 0 || !(dst_off as u64).is_multiple_of(u64::from(tmp_info.align)) {
                continue;
            }
            let dst_end = dst_off.saturating_add(i64::from(tmp_info.size));
            if skipped_sret_stores
                .iter()
                .any(|&(soff, ssize)| soff < dst_end && soff.saturating_add(i64::from(ssize)) > dst_off)
            {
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
            body.insts[inst.index()] = match invoke_dests {
                None => InstData::Call {
                    callee: Callee::Direct(callee_id),
                    args: new_list,
                },
                Some((normal, cleanup)) => InstData::Invoke {
                    callee: Callee::Direct(callee_id),
                    args: new_list,
                    normal,
                    cleanup,
                },
            };
            if memcpy_block == block {
                to_remove.push(memcpy_inst);
            } else {
                remove_in_block.push((memcpy_block, memcpy_inst));
            }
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
    for (blk, rm) in remove_in_block {
        body.blocks[blk.index()].insts.retain(|&i| i != rm);
    }
    changed
}

const COPY_FACTS_MAX: usize = 32;
const SPLIT_EDGE_BYTES_MAX: u64 = 16;
const SPLIT_BODY_BYTES_MIN: u64 = 32;

fn emit_small_copy(body: &mut Body, out: &mut Vec<Inst>, dst_root: Root, dst_off: i64, src_root: Root, src_off: i64, len: u64) {
    let mut off = 0u64;
    while off < len {
        let rem = len - off;
        let (ty, step) = if rem >= 8 {
            (Type::I64, 8u64)
        } else if rem >= 4 {
            (Type::I32, 4u64)
        } else if rem >= 2 {
            (Type::I16, 2u64)
        } else {
            (Type::I8, 1u64)
        };
        let s_addr = materialize_ptr(body, out, src_root, src_off + off as i64).expect("materialize src");
        let d_addr = materialize_ptr(body, out, dst_root, dst_off + off as i64).expect("materialize dst");
        let val = new_value(
            body,
            out,
            InstData::Load {
                ty,
                flags: MemFlags::aligned(1),
                offset: 0,
                addr: s_addr,
            },
            ty,
        );
        let st = body.make_inst(
            InstData::Store {
                flags: MemFlags::aligned(1),
                offset: 0,
                args: [val, d_addr],
            },
            &[],
        );
        out.push(st);
        off += step;
    }
}

#[derive(Clone, Copy)]
struct CopyFact {
    dst_root: Root,
    dst_off: i64,
    src_root: Root,
    src_off: i64,
    len: u64,
    src_ro: bool,
}

fn ranges_overlap(a_off: i64, a_len: u64, b_off: i64, b_len: u64) -> bool {
    let a0 = i128::from(a_off);
    let a1 = a0 + i128::from(a_len);
    let b0 = i128::from(b_off);
    let b1 = b0 + i128::from(b_len);
    a0 < b1 && b0 < a1
}

fn root_slot(memory: &Memory, root: Root) -> u32 {
    match root {
        Root::Slot(s) => s,
        Root::Value(v) => memory.slot_of_value(v),
        Root::Data(_) => crate::alias::NO_OWNER,
    }
}

fn may_alias_range(memory: &Memory, a_root: Root, a_off: i64, a_len: u64, b_root: Root, b_off: i64, b_len: u64) -> bool {
    if a_len == 0 || b_len == 0 {
        return false;
    }
    if a_root == b_root {
        return ranges_overlap(a_off, a_len, b_off, b_len);
    }
    let sa = root_slot(memory, a_root);
    let sb = root_slot(memory, b_root);
    if sa != crate::alias::NO_OWNER && sb != crate::alias::NO_OWNER {
        return sa == sb;
    }
    if sa != crate::alias::NO_OWNER && !memory.escaped[sa as usize] {
        return false;
    }
    if sb != crate::alias::NO_OWNER && !memory.escaped[sb as usize] {
        return false;
    }
    if let (Ok(asize), Ok(bsize)) = (u32::try_from(a_len), u32::try_from(b_len)) {
        return memory.may_alias(
            Loc {
                root: a_root,
                offset: a_off,
                size: asize,
            },
            Loc {
                root: b_root,
                offset: b_off,
                size: bsize,
            },
        );
    }
    true
}

fn may_alias_unknown(memory: &Memory, fact_root: Root, write_root: Root) -> bool {
    if fact_root == write_root {
        return true;
    }
    let sa = root_slot(memory, fact_root);
    let sb = root_slot(memory, write_root);
    if sa != crate::alias::NO_OWNER && sb != crate::alias::NO_OWNER {
        return sa == sb;
    }
    if sa != crate::alias::NO_OWNER && !memory.escaped[sa as usize] {
        return false;
    }
    if sb != crate::alias::NO_OWNER && !memory.escaped[sb as usize] {
        return false;
    }
    !matches!(
        (fact_root, write_root),
        (Root::Slot(_), Root::Data(_)) | (Root::Data(_), Root::Slot(_))
    )
}

fn invalidate_facts(facts: &mut Vec<CopyFact>, memory: &Memory, root: Root, off: i64, len: Option<u64>) {
    facts.retain(|f| {
        let dst_hit = match len {
            Some(l) => may_alias_range(memory, f.dst_root, f.dst_off, f.len, root, off, l),
            None => may_alias_unknown(memory, f.dst_root, root),
        };
        if dst_hit {
            return false;
        }
        if f.src_ro {
            return true;
        }
        let src_hit = match len {
            Some(l) => may_alias_range(memory, f.src_root, f.src_off, f.len, root, off, l),
            None => may_alias_unknown(memory, f.src_root, root),
        };
        !src_hit
    });
}

fn invalidate_facts_call(facts: &mut Vec<CopyFact>, memory: &Memory) {
    facts.retain(|f| {
        let dst_ok = matches!(f.dst_root, Root::Slot(s) if !memory.escaped[s as usize]);
        let src_ok = f.src_ro || matches!(f.src_root, Root::Slot(s) if !memory.escaped[s as usize]);
        dst_ok && src_ok
    });
}

fn invalidate_facts_call_args(facts: &mut Vec<CopyFact>, memory: &Memory, body: &Body, inst: Inst) {
    if facts.is_empty() || armed(Canary::OptCopyFactCallArg) {
        return;
    }
    let mut arg_slots: Vec<u32> = Vec::new();
    body.for_each_arg(inst, |value| {
        let slot = memory.slot_of_value(value);
        if slot != crate::alias::NO_OWNER {
            arg_slots.push(slot);
        }
    });
    if arg_slots.is_empty() {
        return;
    }
    facts.retain(|f| {
        let dst_slot = root_slot(memory, f.dst_root);
        let src_slot = root_slot(memory, f.src_root);
        let dst_ok = dst_slot == crate::alias::NO_OWNER || !arg_slots.contains(&dst_slot);
        let src_ok = f.src_ro || src_slot == crate::alias::NO_OWNER || !arg_slots.contains(&src_slot);
        dst_ok && src_ok
    });
}

fn materialize_ptr(body: &mut Body, out: &mut Vec<Inst>, root: Root, off: i64) -> Option<Value> {
    match root {
        Root::Slot(s) => {
            if let Ok(o32) = i32::try_from(off) {
                Some(new_value(
                    body,
                    out,
                    InstData::StackAddr {
                        slot: StackSlot(s),
                        offset: o32,
                    },
                    Type::Ptr,
                ))
            } else {
                let base = new_value(
                    body,
                    out,
                    InstData::StackAddr {
                        slot: StackSlot(s),
                        offset: 0,
                    },
                    Type::Ptr,
                );
                let delta = new_value(
                    body,
                    out,
                    InstData::Iconst {
                        ty: Type::Ptr,
                        imm: off as u64 as u128,
                    },
                    Type::Ptr,
                );
                Some(new_value(
                    body,
                    out,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [base, delta],
                    },
                    Type::Ptr,
                ))
            }
        }
        Root::Data(d) => {
            if let Ok(o32) = i32::try_from(off) {
                Some(new_value(
                    body,
                    out,
                    InstData::DataAddr {
                        data: DataId::new(d as usize),
                        offset: o32,
                    },
                    Type::Ptr,
                ))
            } else {
                let base = new_value(
                    body,
                    out,
                    InstData::DataAddr {
                        data: DataId::new(d as usize),
                        offset: 0,
                    },
                    Type::Ptr,
                );
                let delta = new_value(
                    body,
                    out,
                    InstData::Iconst {
                        ty: Type::Ptr,
                        imm: off as u64 as u128,
                    },
                    Type::Ptr,
                );
                Some(new_value(
                    body,
                    out,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [base, delta],
                    },
                    Type::Ptr,
                ))
            }
        }
        Root::Value(v) => {
            if off == 0 {
                Some(v)
            } else {
                let delta = new_value(
                    body,
                    out,
                    InstData::Iconst {
                        ty: Type::Ptr,
                        imm: off as u64 as u128,
                    },
                    Type::Ptr,
                );
                Some(new_value(
                    body,
                    out,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [v, delta],
                    },
                    Type::Ptr,
                ))
            }
        }
    }
}

fn safe_load_align(module: &Module, body: &Body, root: Root, off: i64, orig: u32) -> u32 {
    if orig <= 1 {
        return 1;
    }
    let off_align = if off == 0 {
        1u32 << 30
    } else {
        1u32 << (off.unsigned_abs().trailing_zeros().min(30))
    };
    let raw_base = match root {
        Root::Slot(s) => body.slots[s as usize].align.max(1),
        Root::Data(d) => {
            let resolved = module.resolve_data_alias(DataId::new(d as usize));
            module.datas[resolved.index()].align.max(1)
        }
        Root::Value(_) => 1,
    };
    let base_align = 1u32 << raw_base.trailing_zeros().min(30);
    let orig_p2 = 1u32 << orig.trailing_zeros().min(30);
    orig_p2.min(base_align).min(off_align).max(1)
}

pub fn forward_slot_copies(module: &Module, body: &mut Body, noalias: &[Option<u32>], nocapture: &[u64]) -> bool {
    if body.slots.is_empty() {
        return false;
    }
    let mut has_slot_memcpy = false;
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            if let InstData::Memcpy { args: [dst, _, len_val] } = body.insts[inst.index()]
                && iconst_of(body, len_val).is_some_and(|l| l > 0)
                && matches!(root_of(body, dst, 0).0, Root::Slot(_))
            {
                has_slot_memcpy = true;
                break;
            }
        }
        if has_slot_memcpy {
            break;
        }
    }
    if !has_slot_memcpy {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let memory = Memory::new_nc(module, body, &cfg, noalias, nocapture);
    let n_blocks = body.blocks.len();
    let entry = body.entry();
    let mut single_pred: Vec<Option<Block>> = vec![None; n_blocks];
    for &block in &cfg.rpo {
        if block == entry {
            continue;
        }
        let preds = cfg.preds(block);
        if preds.len() == 1 {
            let p = preds[0];
            if cfg.order[p.index()] < cfg.order[block.index()] {
                single_pred[block.index()] = Some(p);
            }
        }
    }
    let mut facts_out: Vec<Vec<CopyFact>> = vec![Vec::new(); n_blocks];
    let mut changed = false;
    for &block in &cfg.rpo {
        let mut facts = match single_pred[block.index()] {
            Some(p) => facts_out[p.index()].clone(),
            None => Vec::new(),
        };
        let insts = body.blocks[block.index()].insts.clone();
        let mut out: Vec<Inst> = Vec::with_capacity(insts.len());
        let mut block_changed = false;
        for &inst in &insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::Memcpy { args: [dst, src, len_val] } => {
                    let len_opt = iconst_of(body, len_val).and_then(|l| u64::try_from(l).ok());
                    let (dst_root, dst_off) = root_of(body, dst, 0);
                    let (src_root, src_off) = root_of(body, src, 0);
                    let mut eff_src_root = src_root;
                    let mut eff_src_off = src_off;
                    let mut delete_self = false;
                    let mut forwarded_full = false;
                    let mut split_hit: Option<(CopyFact, u64, u64)> = None;
                    if let Some(len) = len_opt
                        && len > 0
                    {
                        for &f in &facts {
                            if f.dst_root != src_root || src_off < f.dst_off {
                                continue;
                            }
                            let delta = (src_off - f.dst_off) as u64;
                            if delta.checked_add(len).is_none_or(|end| end > f.len) {
                                continue;
                            }
                            let Some(new_src_off) = f.src_off.checked_add(delta as i64) else {
                                continue;
                            };
                            if dst_root == f.src_root {
                                if dst_off == new_src_off {
                                    if matches!(dst_root, Root::Slot(_)) {
                                        delete_self = true;
                                    }
                                    break;
                                }
                                if dst_off.abs_diff(new_src_off) < len {
                                    continue;
                                }
                            } else if may_alias_range(&memory, dst_root, dst_off, len, f.src_root, new_src_off, len) {
                                continue;
                            }
                            if let Some(new_src) = materialize_ptr(body, &mut out, f.src_root, new_src_off) {
                                body.insts[inst.index()] = InstData::Memcpy {
                                    args: [dst, new_src, len_val],
                                };
                                eff_src_root = f.src_root;
                                eff_src_off = new_src_off;
                                forwarded_full = true;
                                block_changed = true;
                                changed = true;
                                break;
                            }
                        }
                        if !delete_self && !forwarded_full && matches!(src_root, Root::Slot(s) if !memory.escaped[s as usize]) {
                            let src_end = i128::from(src_off) + i128::from(len);
                            for &f in &facts {
                                if f.dst_root != src_root || f.len < SPLIT_BODY_BYTES_MIN || f.len >= len {
                                    continue;
                                }
                                let f_start = i128::from(f.dst_off);
                                let f_end = f_start + i128::from(f.len);
                                if f_start < i128::from(src_off) || f_end > src_end {
                                    continue;
                                }
                                let head = (f_start - i128::from(src_off)) as u64;
                                let tail = (src_end - f_end) as u64;
                                if head > SPLIT_EDGE_BYTES_MAX || tail > SPLIT_EDGE_BYTES_MAX {
                                    continue;
                                }
                                let Some(dst_mid_off) = dst_off.checked_add(head as i64) else {
                                    continue;
                                };
                                if may_alias_range(&memory, dst_root, dst_off, len, f.src_root, f.src_off, f.len) {
                                    continue;
                                }
                                if may_alias_range(&memory, dst_root, dst_mid_off, f.len, src_root, src_off, len) {
                                    continue;
                                }
                                split_hit = Some((f, head, tail));
                                break;
                            }
                        }
                    }
                    if delete_self {
                        block_changed = true;
                        changed = true;
                        continue;
                    }
                    if let (Some(len), Some((f, head, tail))) = (len_opt, split_hit) {
                        let dst_mid_off = dst_off + head as i64;
                        if head > 0 {
                            emit_small_copy(body, &mut out, dst_root, dst_off, src_root, src_off, head);
                        }
                        let new_dst = materialize_ptr(body, &mut out, dst_root, dst_mid_off).expect("materialize dst mid");
                        let new_src = materialize_ptr(body, &mut out, f.src_root, f.src_off).expect("materialize src mid");
                        let mid_len = new_value(
                            body,
                            &mut out,
                            InstData::Iconst {
                                ty: Type::Ptr,
                                imm: u128::from(f.len),
                            },
                            Type::Ptr,
                        );
                        body.insts[inst.index()] = InstData::Memcpy {
                            args: [new_dst, new_src, mid_len],
                        };
                        out.push(inst);
                        if tail > 0 {
                            let tail_off = head + f.len;
                            emit_small_copy(
                                body,
                                &mut out,
                                dst_root,
                                dst_off + tail_off as i64,
                                src_root,
                                src_off + tail_off as i64,
                                tail,
                            );
                        }
                        invalidate_facts(&mut facts, &memory, dst_root, dst_off, Some(len));
                        if matches!(dst_root, Root::Slot(_))
                            && !may_alias_range(&memory, dst_root, dst_mid_off, f.len, f.src_root, f.src_off, f.len)
                        {
                            if facts.len() >= COPY_FACTS_MAX {
                                facts.remove(0);
                            }
                            facts.push(CopyFact {
                                dst_root,
                                dst_off: dst_mid_off,
                                src_root: f.src_root,
                                src_off: f.src_off,
                                len: f.len,
                                src_ro: f.src_ro,
                            });
                        }
                        block_changed = true;
                        changed = true;
                        continue;
                    }
                    invalidate_facts(&mut facts, &memory, dst_root, dst_off, len_opt);
                    if let Some(len) = len_opt
                        && len > 0
                        && matches!(dst_root, Root::Slot(_))
                        && !may_alias_range(&memory, dst_root, dst_off, len, eff_src_root, eff_src_off, len)
                    {
                        if facts.len() >= COPY_FACTS_MAX {
                            facts.remove(0);
                        }
                        let src_ro = memory.is_readonly_data(Loc {
                            root: eff_src_root,
                            offset: eff_src_off,
                            size: 1,
                        });
                        facts.push(CopyFact {
                            dst_root,
                            dst_off,
                            src_root: eff_src_root,
                            src_off: eff_src_off,
                            len,
                            src_ro,
                        });
                    }
                    out.push(inst);
                }
                InstData::Load { ty, flags, offset, addr } if !flags.volatile => {
                    let (r, off) = root_of(body, addr, i64::from(offset));
                    let size = u64::from(ty.bytes());
                    for &f in &facts {
                        if f.dst_root != r || off < f.dst_off {
                            continue;
                        }
                        let delta = (off - f.dst_off) as u64;
                        if delta.checked_add(size).is_none_or(|end| end > f.len) {
                            continue;
                        }
                        let Some(new_off) = f.src_off.checked_add(delta as i64) else {
                            continue;
                        };
                        let new_align = safe_load_align(module, body, f.src_root, new_off, flags.align());
                        if let Some(new_addr) = materialize_ptr(body, &mut out, f.src_root, new_off) {
                            let new_flags = MemFlags::aligned(new_align);
                            body.insts[inst.index()] = InstData::Load {
                                ty,
                                flags: new_flags,
                                offset: 0,
                                addr: new_addr,
                            };
                            block_changed = true;
                            changed = true;
                            break;
                        }
                    }
                    out.push(inst);
                }
                InstData::Store { offset, args, .. } => {
                    let (r, off) = root_of(body, args[1], i64::from(offset));
                    let size = u64::from(body.value_type(args[0]).bytes());
                    invalidate_facts(&mut facts, &memory, r, off, Some(size));
                    out.push(inst);
                }
                InstData::Memset { args } => {
                    let (r, off) = root_of(body, args[0], 0);
                    let len = iconst_of(body, args[2]).and_then(|l| u64::try_from(l).ok());
                    invalidate_facts(&mut facts, &memory, r, off, len);
                    out.push(inst);
                }
                InstData::Memmove { args } => {
                    let (r, off) = root_of(body, args[0], 0);
                    let len = iconst_of(body, args[2]).and_then(|l| u64::try_from(l).ok());
                    invalidate_facts(&mut facts, &memory, r, off, len);
                    out.push(inst);
                }
                InstData::Call { .. }
                | InstData::Invoke { .. }
                | InstData::AtomicStore { .. }
                | InstData::AtomicRmw { .. }
                | InstData::AtomicCas { .. }
                | InstData::Fence { .. }
                | InstData::Arm { .. }
                | InstData::X86 { .. } => {
                    invalidate_facts_call(&mut facts, &memory);
                    invalidate_facts_call_args(&mut facts, &memory, body, inst);
                    out.push(inst);
                }
                _ => {
                    out.push(inst);
                }
            }
        }
        if block_changed {
            body.blocks[block.index()].insts = out;
        }
        facts_out[block.index()] = facts;
    }
    changed
}

pub fn elide_slot_sret_copies(module: &Module, func: nanorust_ir::FuncId, body: &mut Body) -> bool {
    if body.slots.is_empty() || !has_direct_sret_call(module, body) {
        return false;
    }
    let caller_sret: Option<Value> = module
        .func(func)
        .sig
        .params
        .first()
        .filter(|p| matches!(p.kind, ParamKind::Sret))
        .and_then(|_| body.blocks[body.entry().index()].params.first().copied());
    let mut sret_write_only = caller_sret.is_some();
    if let Some(sret_val) = caller_sret {
        'scan_sret: for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Store { args, .. } => {
                        if root_of(body, args[0], 0).0 == Root::Value(sret_val) {
                            sret_write_only = false;
                            break 'scan_sret;
                        }
                    }
                    InstData::Memcpy { args } => {
                        if root_of(body, args[1], 0).0 == Root::Value(sret_val) || root_of(body, args[2], 0).0 == Root::Value(sret_val) {
                            sret_write_only = false;
                            break 'scan_sret;
                        }
                    }
                    InstData::Memset { args } => {
                        if root_of(body, args[1], 0).0 == Root::Value(sret_val) || root_of(body, args[2], 0).0 == Root::Value(sret_val) {
                            sret_write_only = false;
                            break 'scan_sret;
                        }
                    }
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [a, b],
                    } if (root_of(body, a, 0).0 == Root::Value(sret_val) && iconst_of(body, b).is_some())
                        || (root_of(body, b, 0).0 == Root::Value(sret_val) && iconst_of(body, a).is_some()) => {}
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        ..
                    } => {}
                    InstData::Call {
                        callee: Callee::Direct(cid),
                        args,
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(cid),
                        args,
                        ..
                    } => {
                        let list = body.list(args);
                        let first_sret = module
                            .func(cid)
                            .sig
                            .params
                            .first()
                            .is_some_and(|p| matches!(p.kind, ParamKind::Sret));
                        let start = usize::from(first_sret);
                        if list
                            .get(start..)
                            .is_some_and(|rest| rest.iter().any(|&v| root_of(body, v, 0).0 == Root::Value(sret_val)))
                        {
                            sret_write_only = false;
                            break 'scan_sret;
                        }
                    }
                    _ => {
                        let mut touches = false;
                        body.for_each_arg(inst, |val| {
                            if root_of(body, val, 0).0 == Root::Value(sret_val) {
                                touches = true;
                            }
                        });
                        if touches {
                            sret_write_only = false;
                            break 'scan_sret;
                        }
                    }
                }
            }
        }
    }
    let caller_sret = if sret_write_only { caller_sret } else { None };
    let mut slot_of: Vec<Option<u32>> = vec![None; body.values.len()];
    let mut slot_uses: Vec<u32> = vec![0; body.slots.len()];
    let mut val_uses: Vec<u32> = vec![0; body.values.len()];
    let mut bad_slot: Vec<bool> = vec![false; body.slots.len()];
    let mut escaped: Vec<bool> = vec![false; body.slots.len()];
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
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            body.for_each_arg(inst, |val| {
                let resolved = body.resolve(val);
                if let Some(cnt) = val_uses.get_mut(resolved.index()) {
                    *cnt = cnt.saturating_add(1);
                }
                if let Some(slot) = slot_of.get(val.index()).copied().flatten() {
                    slot_uses[slot as usize] = slot_uses[slot as usize].saturating_add(1);
                }
            });
            let data = body.insts[inst.index()];
            match data {
                InstData::Load { .. } | InstData::Memset { .. } | InstData::Memcpy { .. } | InstData::Memmove { .. } => {}
                InstData::Store { args, .. } => {
                    if let (Root::Slot(s), _) = root_of(body, args[0], 0) {
                        escaped[s as usize] = true;
                    }
                }
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args: [a, b],
                } if (matches!(root_of(body, a, 0).0, Root::Slot(_)) && iconst_of(body, b).is_some())
                    || (matches!(root_of(body, b, 0).0, Root::Slot(_)) && iconst_of(body, a).is_some()) => {}
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr | Type::I64,
                    ..
                } => {}
                _ => {
                    body.for_each_arg(inst, |val| {
                        if let (Root::Slot(s), _) = root_of(body, val, 0) {
                            escaped[s as usize] = true;
                        }
                    });
                }
            }
        }
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let mut single_pred: Vec<Option<Block>> = vec![None; body.blocks.len()];
    for &b in &body.layout {
        let preds = cfg.preds(b);
        if preds.len() == 1 {
            single_pred[b.index()] = Some(preds[0]);
        }
    }
    drop(cfg);
    let mut changed = false;
    let mut global_remove: Vec<(Block, Inst)> = Vec::new();
    for block in body.layout.clone() {
        let insts = body.blocks[block.index()].insts.clone();
        let mut insertions: Vec<(Inst, Vec<Inst>)> = Vec::new();
        for (pos, &inst) in insts.iter().enumerate() {
            let (callee_id, args, invoke_info) = match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Direct(callee_id),
                    args,
                } => (callee_id, args, None),
                InstData::Invoke {
                    callee: Callee::Direct(callee_id),
                    args,
                    normal,
                    cleanup,
                } => (callee_id, args, Some((normal, cleanup))),
                _ => continue,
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
            if bad_slot[tmp_slot as usize] || slot_uses[tmp_slot as usize] < 2 {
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
            let (scan_block, scan_slice): (Block, Vec<Inst>) = if let Some((normal, _)) = invoke_info {
                let nb = body.block_call(normal).block;
                if single_pred.get(nb.index()).copied().flatten() != Some(block) {
                    continue;
                }
                (nb, body.blocks[nb.index()].insts.clone())
            } else {
                (block, insts[pos + 1..].to_vec())
            };
            let mut copy_insts: Vec<Inst> = Vec::new();
            let mut target_root: Option<(Root, i64)> = None;
            let mut skipped_sret_stores: Vec<(i64, u32)> = Vec::new();
            if slot_uses[tmp_slot as usize] == 2 {
                for &later in &scan_slice {
                    let ldata = body.insts[later.index()];
                    if let InstData::Memcpy { args: margs } = ldata
                        && slot_of.get(margs[1].index()).copied().flatten() == Some(tmp_slot)
                        && iconst_of(body, margs[2]) == Some(u128::from(tmp_info.size))
                    {
                        target_root = Some(root_of(body, margs[0], 0));
                        copy_insts.push(later);
                        break;
                    }
                    if is_pure(&ldata) {
                        continue;
                    }
                    if let Some(sret_val) = caller_sret
                        && let InstData::Store { offset, args: sargs, .. } = ldata
                        && root_of(body, sargs[1], i64::from(offset)).0 == Root::Value(sret_val)
                        && root_of(body, sargs[0], 0).0 != Root::Slot(tmp_slot)
                    {
                        let soff = root_of(body, sargs[1], i64::from(offset)).1;
                        let ssize = body.value_type(sargs[0]).bytes();
                        skipped_sret_stores.push((soff, ssize));
                        continue;
                    }
                    break;
                }
            } else if tmp_info.size <= 64 {
                let mut loaded: Vec<(Value, Inst, i64, u32)> = Vec::new();
                let mut ranges: Vec<(i64, u32)> = Vec::new();
                let mut matched_loads: u32 = 0;
                let mut valid = true;
                for &later in &scan_slice {
                    let ldata = body.insts[later.index()];
                    match ldata {
                        InstData::Load { ty, addr, offset, flags } => {
                            if flags.volatile || slot_of.get(addr.index()).copied().flatten() != Some(tmp_slot) {
                                break;
                            }
                            let src_off = i64::from(offset);
                            let bytes = ty.bytes();
                            if bytes == 0 || src_off < 0 || (src_off as u64) + u64::from(bytes) > u64::from(tmp_info.size) {
                                valid = false;
                                break;
                            }
                            let res = body.inst_results(later)[0];
                            if val_uses.get(res.index()).copied().unwrap_or(0) != 1 {
                                valid = false;
                                break;
                            }
                            loaded.push((res, later, src_off, bytes));
                            matched_loads += 1;
                        }
                        InstData::Store {
                            offset,
                            args: sargs,
                            flags,
                        } => {
                            if flags.volatile {
                                break;
                            }
                            let sval = body.resolve(sargs[0]);
                            if let Some(lpos) = loaded.iter().position(|&(v, _, _, _)| v == sval) {
                                let (_, load_inst, src_off, bytes) = loaded.swap_remove(lpos);
                                let (droot, doff) = root_of(body, sargs[1], i64::from(offset));
                                let base_off = doff - src_off;
                                if base_off < 0 {
                                    valid = false;
                                    break;
                                }
                                if let Some(prev) = target_root {
                                    if prev != (droot, base_off) {
                                        valid = false;
                                        break;
                                    }
                                } else {
                                    target_root = Some((droot, base_off));
                                }
                                copy_insts.push(load_inst);
                                copy_insts.push(later);
                                ranges.push((src_off, bytes));
                            } else if let Some(sret_val) = caller_sret
                                && root_of(body, sargs[1], i64::from(offset)).0 == Root::Value(sret_val)
                                && root_of(body, sargs[0], 0).0 != Root::Slot(tmp_slot)
                            {
                                let soff = root_of(body, sargs[1], i64::from(offset)).1;
                                let ssize = body.value_type(sargs[0]).bytes();
                                skipped_sret_stores.push((soff, ssize));
                            } else {
                                break;
                            }
                        }
                        _ if is_pure(&ldata) => {}
                        _ => break,
                    }
                }
                if valid && loaded.is_empty() && !ranges.is_empty() && matched_loads + 1 == slot_uses[tmp_slot as usize] {
                    ranges.sort_unstable_by_key(|&(off, _)| off);
                    let mut cursor = 0i64;
                    for (off, bytes) in ranges {
                        if off != cursor {
                            target_root = None;
                            break;
                        }
                        cursor += i64::from(bytes);
                    }
                    if cursor != i64::from(tmp_info.size) {
                        target_root = None;
                    }
                } else {
                    target_root = None;
                }
            }
            let Some((dst_root, dst_off)) = target_root else {
                continue;
            };
            match (dst_root, dst_off) {
                (Root::Slot(dst_slot), dst_off) => {
                    if !skipped_sret_stores.is_empty() || dst_slot == tmp_slot || escaped[dst_slot as usize] {
                        continue;
                    }
                    if let Some((_, cleanup)) = invoke_info
                        && cleanup_touches_slot(body, body.block_call(cleanup).block, dst_slot)
                    {
                        continue;
                    }
                    let dst_info = body.slots[dst_slot as usize];
                    if dst_off < 0
                        || dst_info.align < tmp_info.align
                        || !(dst_off as u64).is_multiple_of(u64::from(tmp_info.align))
                        || (dst_off as u64)
                            .checked_add(u64::from(tmp_info.size))
                            .is_none_or(|end| end > u64::from(dst_info.size))
                    {
                        continue;
                    }
                    let Ok(off_i32) = i32::try_from(dst_off) else {
                        continue;
                    };
                    if arg_list[1..].iter().any(|&v| root_of(body, v, 0).0 == Root::Slot(dst_slot)) {
                        continue;
                    }
                    let mut pre: Vec<Inst> = Vec::new();
                    let target_dst = new_value(
                        body,
                        &mut pre,
                        InstData::StackAddr {
                            slot: StackSlot(dst_slot),
                            offset: off_i32,
                        },
                        Type::Ptr,
                    );
                    insertions.push((inst, pre));
                    let mut new_args = arg_list;
                    new_args[0] = target_dst;
                    let new_list = body.make_list(&new_args);
                    body.insts[inst.index()] = match invoke_info {
                        Some((normal, cleanup)) => InstData::Invoke {
                            callee: Callee::Direct(callee_id),
                            args: new_list,
                            normal,
                            cleanup,
                        },
                        None => InstData::Call {
                            callee: Callee::Direct(callee_id),
                            args: new_list,
                        },
                    };
                    for ci in copy_insts {
                        global_remove.push((scan_block, ci));
                    }
                    bad_slot[tmp_slot as usize] = true;
                    escaped[dst_slot as usize] = true;
                    changed = true;
                }
                (Root::Value(sret_val), dst_off) if Some(sret_val) == caller_sret => {
                    if dst_off < 0
                        || !(dst_off as u64).is_multiple_of(u64::from(tmp_info.align.max(1)))
                        || arg_list[1..].iter().any(|&v| root_of(body, v, 0).0 == Root::Value(sret_val))
                    {
                        continue;
                    }
                    if let Some((_, cleanup)) = invoke_info
                        && cleanup_reaches_return(body, body.block_call(cleanup).block)
                    {
                        continue;
                    }
                    let dst_end = dst_off.saturating_add(i64::from(tmp_info.size));
                    if skipped_sret_stores
                        .iter()
                        .any(|&(soff, ssize)| soff < dst_end && soff.saturating_add(i64::from(ssize)) > dst_off)
                    {
                        continue;
                    }
                    let mut pre: Vec<Inst> = Vec::new();
                    let target_dst = if dst_off == 0 {
                        sret_val
                    } else {
                        let c = new_value(
                            body,
                            &mut pre,
                            InstData::Iconst {
                                ty: Type::Ptr,
                                imm: dst_off as u128,
                            },
                            Type::Ptr,
                        );
                        new_value(
                            body,
                            &mut pre,
                            InstData::Binary {
                                op: BinaryOp::Iadd,
                                args: [sret_val, c],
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
                    body.insts[inst.index()] = match invoke_info {
                        Some((normal, cleanup)) => InstData::Invoke {
                            callee: Callee::Direct(callee_id),
                            args: new_list,
                            normal,
                            cleanup,
                        },
                        None => InstData::Call {
                            callee: Callee::Direct(callee_id),
                            args: new_list,
                        },
                    };
                    for ci in copy_insts {
                        global_remove.push((scan_block, ci));
                    }
                    bad_slot[tmp_slot as usize] = true;
                    changed = true;
                }
                _ => {}
            }
        }
        if !insertions.is_empty() {
            let old = std::mem::take(&mut body.blocks[block.index()].insts);
            let mut next = Vec::with_capacity(old.len() + insertions.len());
            for i in old {
                if let Some((_, pre)) = insertions.iter().find(|(at, _)| *at == i) {
                    next.extend_from_slice(pre);
                }
                next.push(i);
            }
            body.blocks[block.index()].insts = next;
        }
    }
    for (rem_block, rem_inst) in global_remove {
        body.blocks[rem_block.index()].insts.retain(|&i| i != rem_inst);
    }
    changed
}

fn expand_memops(body: &mut Body, a: &Analysis, promotable: &[bool]) {
    let mut memop_idx = vec![u32::MAX; body.insts.len()];
    for (idx, memop) in a.memops.iter().enumerate() {
        let inst = match memop {
            MemOp::Copy { inst } | MemOp::Set { inst } => *inst,
        };
        memop_idx[inst.index()] = idx as u32;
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
            let mi = memop_idx.get(inst.index()).copied().unwrap_or(u32::MAX);
            if mi == u32::MAX {
                out.push(inst);
                continue;
            }
            let memop = &a.memops[mi as usize];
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
                    let dest = promoted_range(args[0], len);
                    let tiles = match (&dest, &source) {
                        (Some(d), Some(s)) => match refine_tiles(d, s, len) {
                            Some(r) => r,
                            None => {
                                out.push(inst);
                                continue;
                            }
                        },
                        (Some(d), None) => d.clone(),
                        (None, Some(s)) => s.clone(),
                        (None, None) => {
                            out.push(inst);
                            continue;
                        }
                    };
                    let tiles: Vec<Field> = if source.is_some() {
                        tiles.into_iter().filter(|tile| tile.stored != armed(Canary::OptSroaCopy)).collect()
                    } else {
                        tiles
                    };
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

fn rename(body: &mut Body, cfg: &Cfg, a: &Analysis, vars: &[Vec<(u32, u32, usize)>], var_types: &[Type], promotable: &[bool]) {
    let var_count = var_types.len();
    let lookup = |body: &Body, addr: Value, offset: i32, access_size: u32| -> Option<(usize, u32)> {
        let (slot, off) = a.addr.get(addr.index()).copied().flatten()?;
        if !promotable[slot as usize] {
            return None;
        }
        let at = off + i64::from(offset);
        let _ = body;
        let fields = &vars[slot as usize];
        let at = u32::try_from(at).ok()?;
        let idx = fields.partition_point(|entry| entry.0 <= at);
        if idx == 0 {
            return None;
        }
        let (f_off, f_size, var) = fields[idx - 1];
        if at + access_size <= f_off + f_size {
            Some((var, at - f_off))
        } else {
            None
        }
    };
    let mut def_blocks: Vec<Vec<Block>> = vec![Vec::new(); var_count];
    let mut global = vec![false; var_count];
    let mut stored = vec![false; var_count];
    let mut block_has_promoted = vec![false; body.blocks.len()];
    let mut touched: Vec<usize> = Vec::new();
    for block in &cfg.rpo {
        let bi = block.index();
        for var in touched.drain(..) {
            stored[var] = false;
        }
        for inst in &body.blocks[bi].insts {
            match body.insts[inst.index()] {
                InstData::Load { addr, offset, ty, .. } => {
                    if let Some((var, _)) = lookup(body, addr, offset, ty.bytes()) {
                        block_has_promoted[bi] = true;
                        if !stored[var] {
                            global[var] = true;
                        }
                    }
                }
                InstData::Store { offset, args, .. } => {
                    let sz = body.value_type(args[0]).bytes();
                    if let Some((var, rel)) = lookup(body, args[1], offset, sz) {
                        block_has_promoted[bi] = true;
                        let full_overwrite = rel == 0 && sz == var_types[var].bytes();
                        if !full_overwrite && !stored[var] {
                            global[var] = true;
                        }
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
    let mut params_at: Vec<Vec<usize>> = vec![Vec::new(); body.blocks.len()];
    let entry = body.entry();
    let mut has_any_params = false;
    if cfg.rpo.len() > 1 && global.iter().any(|&g| g) {
        let frontiers = cfg.frontiers();
        let mut placed = vec![u32::MAX; body.blocks.len()];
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
                    has_any_params = true;
                    if in_work[frontier.index()] != var as u32 {
                        in_work[frontier.index()] = var as u32;
                        work.push(*frontier);
                    }
                }
            }
        }
    }
    let param_values: Vec<Vec<Value>> = if has_any_params {
        let mut pv = vec![Vec::new(); body.blocks.len()];
        for block in &cfg.rpo {
            for var in &params_at[block.index()] {
                let value = body.append_block_param(*block, var_types[*var]);
                pv[block.index()].push(value);
            }
        }
        pv
    } else {
        Vec::new()
    };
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
    let mut succ_calls: Vec<nanorust_ir::BlockCall> = Vec::new();
    let mut call_args_buf: Vec<Value> = Vec::new();
    let mut stack: Vec<(Block, bool)> = Vec::with_capacity(cfg.rpo.len() * 2);
    stack.push((entry, false));
    let mut undo_log: Vec<(usize, Value)> = Vec::new();
    let mut undo_marks: Vec<usize> = Vec::with_capacity(cfg.rpo.len());
    let mut has_repl = false;
    while let Some((block, leaving)) = stack.pop() {
        if leaving {
            let mark = undo_marks.pop().expect("saved mark");
            while undo_log.len() > mark {
                let (var, value) = undo_log.pop().expect("undo entry");
                current[var] = value;
            }
            continue;
        }
        let bi = block.index();
        undo_marks.push(undo_log.len());
        if has_any_params {
            for (&var, &value) in params_at[bi].iter().zip(&param_values[bi]) {
                undo_log.push((var, current[var]));
                current[var] = value;
            }
        }
        if !block_has_promoted[bi] {
            if has_repl {
                let len = body.blocks[bi].insts.len();
                for i in 0..len {
                    let inst = body.blocks[bi].insts[i];
                    repl.rewrite_inst(body, inst);
                }
            }
        } else {
            let mut out = std::mem::take(&mut body.blocks[bi].insts);
            scratch.clear();
            scratch.extend_from_slice(&out);
            out.clear();
            for inst in scratch.iter().copied() {
                if has_repl {
                    repl.rewrite_inst(body, inst);
                }
                match body.insts[inst.index()] {
                    InstData::Load { addr, offset, ty, .. } => {
                        if let Some((var, rel)) = lookup(body, addr, offset, ty.bytes()) {
                            let var_ty = var_types[var];
                            let value = if rel == 0 && ty.bytes() == var_ty.bytes() {
                                convert(body, &mut out, current[var], ty)
                            } else {
                                let shifted = if rel == 0 {
                                    current[var]
                                } else {
                                    let sh = crate::util::iconst(body, &mut out, var_ty, u128::from(rel * 8));
                                    new_value(
                                        body,
                                        &mut out,
                                        InstData::Binary {
                                            op: BinaryOp::Ushr,
                                            args: [current[var], sh],
                                        },
                                        var_ty,
                                    )
                                };
                                let int_ty = int_of_size(ty.bytes()).expect("scalar size");
                                let narrow = if int_ty == var_ty {
                                    shifted
                                } else {
                                    new_value(
                                        body,
                                        &mut out,
                                        InstData::Cast {
                                            op: CastOp::Trunc,
                                            to: int_ty,
                                            arg: shifted,
                                        },
                                        int_ty,
                                    )
                                };
                                convert(body, &mut out, narrow, ty)
                            };
                            let result = body.inst_results(inst)[0];
                            repl.set(result, value);
                            has_repl = true;
                            continue;
                        }
                    }
                    InstData::Store { offset, args, .. } => {
                        let ty = body.value_type(args[0]);
                        if let Some((var, rel)) = lookup(body, args[1], offset, ty.bytes()) {
                            let var_ty = var_types[var];
                            let value = if rel == 0 && ty.bytes() == var_ty.bytes() {
                                convert(body, &mut out, args[0], var_ty)
                            } else {
                                let int_ty = int_of_size(ty.bytes()).expect("scalar size");
                                let as_int = convert(body, &mut out, args[0], int_ty);
                                let wide = if int_ty == var_ty {
                                    as_int
                                } else {
                                    new_value(
                                        body,
                                        &mut out,
                                        InstData::Cast {
                                            op: CastOp::Zext,
                                            to: var_ty,
                                            arg: as_int,
                                        },
                                        var_ty,
                                    )
                                };
                                let shifted = if rel == 0 {
                                    wide
                                } else {
                                    let sh = crate::util::iconst(body, &mut out, var_ty, u128::from(rel * 8));
                                    new_value(
                                        body,
                                        &mut out,
                                        InstData::Binary {
                                            op: BinaryOp::Ishl,
                                            args: [wide, sh],
                                        },
                                        var_ty,
                                    )
                                };
                                let field_mask = int_ty.mask() << (rel * 8);
                                let clear_mask = var_ty.mask() ^ field_mask;
                                let cm = crate::util::iconst(body, &mut out, var_ty, clear_mask);
                                let cleared = new_value(
                                    body,
                                    &mut out,
                                    InstData::Binary {
                                        op: BinaryOp::Band,
                                        args: [current[var], cm],
                                    },
                                    var_ty,
                                );
                                new_value(
                                    body,
                                    &mut out,
                                    InstData::Binary {
                                        op: BinaryOp::Bor,
                                        args: [cleared, shifted],
                                    },
                                    var_ty,
                                )
                            };
                            undo_log.push((var, current[var]));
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
            body.blocks[bi].insts = out;
        }
        if has_any_params && let Some(term) = body.terminator(block) {
            succ_calls.clear();
            crate::cfg::for_each_successor(body, term, |call| succ_calls.push(call));
            succ_calls.sort_unstable_by_key(|c| c.0);
            succ_calls.dedup();
            for &call in &succ_calls {
                let target = body.block_calls[call.index()].block;
                let target_params = &params_at[target.index()];
                if target_params.is_empty() {
                    continue;
                }
                call_args_buf.clear();
                call_args_buf.extend_from_slice(body.block_call_args(call));
                for &var in target_params {
                    call_args_buf.push(current[var]);
                }
                let list = body.make_list(&call_args_buf);
                body.block_calls[call.index()].args = list;
            }
        }
        stack.push((block, true));
        for child in cfg.children(block).iter().rev() {
            stack.push((*child, false));
        }
    }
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
                if field.offset < start + len && field.offset + field.size > start {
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
                if !source.stored || source.offset + source.size <= s || source.offset >= s + len {
                    continue;
                }
                let rel_lo = source.offset.max(s) - s;
                let rel_hi = (source.offset + source.size).min(s + len) - s;
                let dst_lo = d + rel_lo;
                let dst_hi = d + rel_hi;
                for field in a.fields[s1 as usize].iter_mut() {
                    if field.offset < dst_hi && field.offset + field.size > dst_lo && !field.stored {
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

pub fn coalesce_large_copy_slots(module: &Module, func: nanorust_ir::FuncId, body: &mut Body) -> bool {
    const MIN_BYTES: u32 = 64;

    if body.slots.is_empty() {
        return false;
    }

    let caller_sret: Option<Value> = module
        .func(func)
        .sig
        .params
        .first()
        .filter(|p| matches!(p.kind, ParamKind::Sret))
        .and_then(|_| body.blocks[body.entry().index()].params.first().copied())
        .filter(|&v| body.value_type(v) == Type::Ptr);

    let mut changed = false;
    let mut iteration = 0usize;
    let mut scratch_resolved: Vec<Value> = Vec::new();

    loop {
        iteration += 1;
        if iteration > body.slots.len() + 1 {
            break;
        }

        let slot_count = body.slots.len();
        let resolved_sret = caller_sret.map(|v| body.resolve(v));

        let mut escaped = vec![false; slot_count];
        let mut sret_escaped = false;
        let mut mark_escaped = |body: &Body, val: Value| match root_of(body, val, 0).0 {
            Root::Slot(s) => escaped[s as usize] = true,
            Root::Value(v) if resolved_sret == Some(body.resolve(v)) => sret_escaped = true,
            _ => {}
        };

        for blk_i in 0..body.layout.len() {
            let block = body.layout[blk_i];
            for inst_i in 0..body.blocks[block.index()].insts.len() {
                let inst = body.blocks[block.index()].insts[inst_i];
                let data = body.insts[inst.index()];
                match data {
                    InstData::StackAddr { .. } | InstData::Load { .. } => {}
                    InstData::Store { args, .. } => {
                        mark_escaped(body, args[0]);
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } => {
                        mark_escaped(body, args[2]);
                    }
                    InstData::Memset { args } => {
                        mark_escaped(body, args[1]);
                        mark_escaped(body, args[2]);
                    }
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [a, b],
                    } => {
                        let a_const = iconst_of(body, a).is_some();
                        let b_const = iconst_of(body, b).is_some();
                        let res = body.inst_results(inst).first().copied();
                        let ok = if b_const && !a_const {
                            res.is_some_and(|r| root_of(body, r, 0).0 == root_of(body, a, 0).0)
                        } else if a_const && !b_const {
                            res.is_some_and(|r| root_of(body, r, 0).0 == root_of(body, b, 0).0)
                        } else {
                            a_const && b_const
                        };
                        if !ok {
                            mark_escaped(body, a);
                            mark_escaped(body, b);
                        }
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        arg,
                        to: Type::Ptr | Type::I64,
                    } => {
                        let res = body.inst_results(inst).first().copied();
                        if !res.is_some_and(|r| root_of(body, r, 0).0 == root_of(body, arg, 0).0) {
                            mark_escaped(body, arg);
                        }
                    }
                    InstData::Call {
                        callee: Callee::Direct(cid),
                        args,
                    } => {
                        let params = &module.func(cid).sig.params;
                        for (idx, &arg) in body.list(args).iter().enumerate() {
                            let is_sret_param = params.get(idx).is_some_and(|p| matches!(p.kind, ParamKind::Sret));
                            let (_, off) = root_of(body, arg, 0);
                            if !(is_sret_param && off == 0) {
                                mark_escaped(body, arg);
                            }
                        }
                    }
                    InstData::Invoke {
                        callee: Callee::Direct(cid),
                        args,
                        normal,
                        cleanup,
                    } => {
                        let params = &module.func(cid).sig.params;
                        for (idx, &arg) in body.list(args).iter().enumerate() {
                            let is_sret_param = params.get(idx).is_some_and(|p| matches!(p.kind, ParamKind::Sret));
                            let (_, off) = root_of(body, arg, 0);
                            if !(is_sret_param && off == 0) {
                                mark_escaped(body, arg);
                            }
                        }
                        for bc in [normal, cleanup] {
                            for &v in body.list(body.block_call(bc).args) {
                                mark_escaped(body, v);
                            }
                        }
                    }
                    _ => {
                        body.for_each_arg(inst, |arg| {
                            mark_escaped(body, arg);
                        });
                    }
                }
            }
        }

        let usable_sret = if sret_escaped { None } else { resolved_sret };

        let n_blocks = body.blocks.len();
        let mut succ_lists: Vec<Vec<usize>> = vec![Vec::new(); n_blocks];
        let mut pred_lists: Vec<Vec<usize>> = vec![Vec::new(); n_blocks];
        for &block in &body.layout {
            for succ in body.successor_blocks(block) {
                succ_lists[block.index()].push(succ.index());
                pred_lists[succ.index()].push(block.index());
            }
        }

        let matches_root = |r: Root, target: Root| -> bool {
            match (r, target) {
                (Root::Slot(a), Root::Slot(b)) => a == b,
                (Root::Value(a), Root::Value(b)) => body.resolve(a) == b,
                _ => false,
            }
        };

        let inst_mem_uses_root = |inst: Inst, target: Root| -> bool {
            match body.insts[inst.index()] {
                InstData::StackAddr { .. }
                | InstData::Binary { op: BinaryOp::Iadd, .. }
                | InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr | Type::I64,
                    ..
                } => return false,
                _ => {}
            }
            let mut found = false;
            body.for_each_arg(inst, |arg| {
                if !found && matches_root(root_of(body, arg, 0).0, target) {
                    found = true;
                }
            });
            found
        };

        struct Candidate {
            memcpy_block: Block,
            memcpy_inst: Inst,
            src_slot: u32,
            src_align: u32,
            is_slot_dst: bool,
            dst_slot: u32,
        }

        let mut candidate: Option<Candidate> = None;

        'scan: for &block in &body.layout {
            let insts_len = body.blocks[block.index()].insts.len();
            for inst_pos in 0..insts_len {
                let inst = body.blocks[block.index()].insts[inst_pos];
                let InstData::Memcpy {
                    args: [dst_ptr, src_ptr, len_val],
                } = body.insts[inst.index()]
                else {
                    continue;
                };

                let Some(len) = iconst_of(body, len_val) else {
                    continue;
                };
                let Ok(len_u32) = u32::try_from(len) else {
                    continue;
                };
                if len_u32 < MIN_BYTES {
                    continue;
                }

                let (src_root, src_off) = root_of(body, src_ptr, 0);
                let Root::Slot(src_slot) = src_root else {
                    continue;
                };
                if src_off != 0 || escaped[src_slot as usize] {
                    continue;
                }

                let src_info = body.slots[src_slot as usize];
                if src_info.size != len_u32 {
                    continue;
                }

                let (dst_root, dst_off) = root_of(body, dst_ptr, 0);
                if dst_off != 0 {
                    continue;
                }

                let (is_slot_dst, dst_slot_id) = match dst_root {
                    Root::Slot(ds) if ds != src_slot => {
                        if escaped[ds as usize] {
                            continue;
                        }
                        if body.slots[ds as usize].size < src_info.size {
                            continue;
                        }
                        (true, ds)
                    }
                    Root::Value(v) if usable_sret == Some(body.resolve(v)) && src_info.align <= 8 => (false, u32::MAX),
                    _ => continue,
                };

                if !is_slot_dst {
                    let mut bad_offset = false;
                    for &b in &body.layout {
                        for &ij in &body.blocks[b.index()].insts {
                            if let InstData::StackAddr { slot: ss, offset } = body.insts[ij.index()] {
                                if ss.0 == src_slot && offset < 0 {
                                    bad_offset = true;
                                }
                            }
                        }
                    }
                    if bad_offset {
                        continue;
                    }
                }

                let bi = block.index();
                let mut fwd_reachable = vec![false; n_blocks];
                {
                    let mut stack: Vec<usize> = Vec::new();
                    for &s in &succ_lists[bi] {
                        if !fwd_reachable[s] {
                            fwd_reachable[s] = true;
                            stack.push(s);
                        }
                    }
                    while let Some(b) = stack.pop() {
                        for &s in &succ_lists[b] {
                            if !fwd_reachable[s] {
                                fwd_reachable[s] = true;
                                stack.push(s);
                            }
                        }
                    }
                }
                if fwd_reachable[bi] {
                    continue;
                }

                let mut bwd_reachable = vec![false; n_blocks];
                {
                    let mut stack: Vec<usize> = Vec::new();
                    for &p in &pred_lists[bi] {
                        if !bwd_reachable[p] {
                            bwd_reachable[p] = true;
                            stack.push(p);
                        }
                    }
                    while let Some(b) = stack.pop() {
                        for &p in &pred_lists[b] {
                            if !bwd_reachable[p] {
                                bwd_reachable[p] = true;
                                stack.push(p);
                            }
                        }
                    }
                }

                let src_target = Root::Slot(src_slot);
                let mut src_safe = true;
                'src_check: for &b in &body.layout {
                    let b_insts = &body.blocks[b.index()].insts;
                    for (p, &ij) in b_insts.iter().enumerate() {
                        if ij == inst {
                            continue;
                        }
                        if !inst_mem_uses_root(ij, src_target) {
                            continue;
                        }
                        if !is_slot_dst {
                            if let InstData::Invoke { cleanup, .. } = body.insts[ij.index()] {
                                if cleanup_reaches_return(body, body.block_call(cleanup).block) {
                                    src_safe = false;
                                    break 'src_check;
                                }
                            }
                        }
                        if b == block {
                            if p > inst_pos {
                                src_safe = false;
                                break 'src_check;
                            }
                        } else if !bwd_reachable[b.index()] || fwd_reachable[b.index()] {
                            src_safe = false;
                            break 'src_check;
                        }
                    }
                }
                if !src_safe {
                    continue;
                }

                let dst_target = if is_slot_dst {
                    Root::Slot(dst_slot_id)
                } else {
                    Root::Value(usable_sret.unwrap())
                };
                let mut dst_safe = true;
                'dst_check: for &b in &body.layout {
                    let b_insts = &body.blocks[b.index()].insts;
                    for (p, &ij) in b_insts.iter().enumerate() {
                        if ij == inst {
                            continue;
                        }
                        if !inst_mem_uses_root(ij, dst_target) {
                            continue;
                        }
                        if b == block {
                            if p < inst_pos {
                                dst_safe = false;
                                break 'dst_check;
                            }
                        } else if !fwd_reachable[b.index()] || bwd_reachable[b.index()] {
                            dst_safe = false;
                            break 'dst_check;
                        }
                    }
                }
                if !dst_safe {
                    continue;
                }

                candidate = Some(Candidate {
                    memcpy_block: block,
                    memcpy_inst: inst,
                    src_slot,
                    src_align: src_info.align,
                    is_slot_dst,
                    dst_slot: dst_slot_id,
                });
                break 'scan;
            }
        }

        let Some(cand) = candidate else {
            break;
        };

        if cand.is_slot_dst {
            for &blk in &body.layout {
                for &i in &body.blocks[blk.index()].insts {
                    if let InstData::StackAddr { slot: ref mut ss, .. } = body.insts[i.index()] {
                        if ss.0 == cand.src_slot {
                            *ss = StackSlot(cand.dst_slot);
                        }
                    }
                }
            }
            body.slots[cand.dst_slot as usize].align = body.slots[cand.dst_slot as usize].align.max(cand.src_align);
        } else if let Some(sret_val) = usable_sret {
            let mut sret_rewrites: Vec<(Block, Inst, i32)> = Vec::new();
            for &blk in &body.layout {
                for &i in &body.blocks[blk.index()].insts {
                    if let InstData::StackAddr { slot: ss, offset: soff } = body.insts[i.index()] {
                        if ss.0 == cand.src_slot {
                            sret_rewrites.push((blk, i, soff));
                        }
                    }
                }
            }
            let mut replacements: Vec<(Block, Inst, Vec<Inst>)> = Vec::new();
            for (blk, inst_id, soff) in sret_rewrites {
                let res = body.inst_results(inst_id)[0];
                if soff == 0 {
                    body.values[res.index()].def = nanorust_ir::ValueDef::Alias(sret_val);
                    replacements.push((blk, inst_id, Vec::new()));
                } else {
                    let mut pre: Vec<Inst> = Vec::new();
                    let off_val = crate::util::iconst(body, &mut pre, Type::Ptr, soff as u128);
                    let new_ptr = new_value(
                        body,
                        &mut pre,
                        InstData::Binary {
                            op: BinaryOp::Iadd,
                            args: [sret_val, off_val],
                        },
                        Type::Ptr,
                    );
                    body.values[res.index()].def = nanorust_ir::ValueDef::Alias(new_ptr);
                    replacements.push((blk, inst_id, pre));
                }
            }
            for (blk, old_inst, pre_insts) in replacements {
                let old = std::mem::take(&mut body.blocks[blk.index()].insts);
                let mut next = Vec::with_capacity(old.len() + pre_insts.len());
                for oi in old {
                    if oi == old_inst {
                        next.extend_from_slice(&pre_insts);
                    } else {
                        next.push(oi);
                    }
                }
                body.blocks[blk.index()].insts = next;
            }
            body.resolve_aliases_with_scratch(&mut scratch_resolved);
        }

        body.blocks[cand.memcpy_block.index()].insts.retain(|&i| i != cand.memcpy_inst);
        changed = true;
    }

    changed
}
