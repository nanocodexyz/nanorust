use crate::alias::{Loc, Memory, Root, borrow_memory, root_of};
use crate::cfg::Cfg;
use crate::util::{Repl, borrow_repl, iconst_of, is_pure, new_value, remove_unreachable, zero};
use nanorust_ir::{
    BinaryOp, Block, Body, Callee, CastOp, DataId, IndexVec, Inst, InstData, IntCC, Lanes, MemFlags, Module, ParamKind, StackSlot, Type,
    Value,
};
use nanorust_sim_core::{Canary, armed};
use std::cell::RefCell;

pub const FIELDS_PER_SLOT_MAX: usize = 96;
pub const COPY_BYTES_MAX: u64 = 512;
pub const VARS_MAX: usize = 6144;
const COPY_SLOT_BYTES_MIN: u32 = 256;
const COPY_SLOT_SCALAR_DIVISOR: u32 = 8;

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
    addr_gen: Vec<u32>,
    addr_val: Vec<(u32, i64)>,
    addr_epoch: u32,
    addr_len: usize,
    escaped: Vec<bool>,
    fields: Vec<Vec<Field>>,
    memops: Vec<MemOp>,
    has_wide_op: bool,
    has_select_or_null_cmp: bool,
}

impl Analysis {
    const fn new() -> Self {
        Self {
            addr_gen: Vec::new(),
            addr_val: Vec::new(),
            addr_epoch: 0,
            addr_len: 0,
            escaped: Vec::new(),
            fields: Vec::new(),
            memops: Vec::new(),
            has_wide_op: false,
            has_select_or_null_cmp: false,
        }
    }

    fn reset(&mut self, values: usize, slots: usize) {
        self.addr_len = values;
        if self.addr_gen.len() < values {
            self.addr_gen.resize(values, 0);
            self.addr_val.resize(values, (0, 0));
        }
        self.addr_epoch = self.addr_epoch.wrapping_add(1);
        if self.addr_epoch == 0 {
            self.addr_gen.fill(0);
            self.addr_epoch = 1;
        }
        self.escaped.clear();
        self.escaped.resize(slots, false);
        if self.fields.len() < slots {
            self.fields.resize_with(slots, Vec::new);
        }
        for f in &mut self.fields[..slots] {
            f.clear();
        }
        self.memops.clear();
        self.has_wide_op = false;
        self.has_select_or_null_cmp = false;
    }

    #[inline(always)]
    fn addr_of(&self, value: Value) -> Option<(u32, i64)> {
        let idx = value.index();
        if idx < self.addr_len && self.addr_gen[idx] == self.addr_epoch {
            Some(self.addr_val[idx])
        } else {
            None
        }
    }

    #[inline(always)]
    fn set_addr(&mut self, value: Value, entry: (u32, i64)) {
        let idx = value.index();
        assert!(idx < self.addr_len, "value out of analysis bounds");
        self.addr_gen[idx] = self.addr_epoch;
        self.addr_val[idx] = entry;
    }
}

fn copy_slot(size: u32, scalar_bytes: u32) -> bool {
    size >= COPY_SLOT_BYTES_MIN && scalar_bytes <= size / COPY_SLOT_SCALAR_DIVISOR
}

fn int_of_size(size: u32) -> Option<Type> {
    Type::int_of_bytes(size)
}

fn analyze_into(body: &Body, order: &[Block], a: &mut Analysis) {
    let slots = body.slots.len();
    a.reset(body.values.len(), slots);
    for block in order {
        for inst in &body.blocks[*block].insts {
            let data = body.insts[*inst];
            match data {
                InstData::StackAddr { slot, offset } => {
                    let result = body.inst_results(*inst)[0];
                    a.set_addr(result, (slot.0, i64::from(offset)));
                }
                InstData::Binary { op: BinaryOp::Iadd, args } => {
                    let result = body.inst_results(*inst)[0];
                    match (a.addr_of(args[0]), a.addr_of(args[1])) {
                        (Some((slot, off)), None) if iconst_of(body, args[1]).is_some() => {
                            let imm = Type::Ptr.sign_extend(iconst_of(body, args[1]).expect("checked")) as i64;
                            a.set_addr(result, (slot, off.wrapping_add(imm)));
                        }
                        (None, Some((slot, off))) if iconst_of(body, args[0]).is_some() => {
                            let imm = Type::Ptr.sign_extend(iconst_of(body, args[0]).expect("checked")) as i64;
                            a.set_addr(result, (slot, off.wrapping_add(imm)));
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
                    match (a.addr_of(args[0]), a.addr_of(args[1])) {
                        (Some((slot, off)), None) if iconst_of(body, args[1]).is_some() => {
                            let imm = Type::Ptr.sign_extend(iconst_of(body, args[1]).expect("checked")) as i64;
                            a.set_addr(result, (slot, off.wrapping_sub(imm)));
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
                    if let Some(entry) = a.addr_of(arg) {
                        let result = body.inst_results(*inst)[0];
                        a.set_addr(result, entry);
                    }
                }
                InstData::Load { ty, flags, offset, addr } => {
                    if let Some((slot, off)) = a.addr_of(addr) {
                        a.access(body, slot, off + i64::from(offset), ty, flags.volatile, false);
                    }
                }
                InstData::Store { flags, offset, args } => {
                    if let Some((slot, _)) = a.addr_of(args[0]) {
                        a.escaped[slot as usize] = true;
                    }
                    if let Some((slot, off)) = a.addr_of(args[1]) {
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
                        if let Some((slot, off)) = a.addr_of(*pointer) {
                            involved = true;
                            let size = body.slots[StackSlot::new(slot as usize)].size;
                            let fits = len.is_some_and(|len| off >= 0 && (off as u128) + len <= u128::from(size));
                            if !fits {
                                a.escaped[slot as usize] = true;
                            }
                        }
                    }
                    if is_set && let Some((slot, _)) = a.addr_of(args[1]) {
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
                    if body.value_type(res) == Type::Ptr && a.addr_of(p1).is_some() && a.addr_of(p2).is_some() {
                        a.has_select_or_null_cmp = true;
                    }
                    body.for_each_arg(*inst, |value| {
                        if let Some((slot, _)) = a.addr_of(value) {
                            a.escaped[slot as usize] = true;
                        }
                    });
                }
                InstData::Icmp {
                    cond: IntCC::Eq | IntCC::Ne,
                    args: [x, y],
                } => {
                    if (iconst_of(body, x) == Some(0) && a.addr_of(y).is_some())
                        || (iconst_of(body, y) == Some(0) && a.addr_of(x).is_some())
                    {
                        a.has_select_or_null_cmp = true;
                    }
                    body.for_each_arg(*inst, |value| {
                        if let Some((slot, _)) = a.addr_of(value) {
                            a.escaped[slot as usize] = true;
                        }
                    });
                }
                _ => body.for_each_arg(*inst, |value| {
                    if let Some((slot, _)) = a.addr_of(value) {
                        a.escaped[slot as usize] = true;
                    }
                }),
            }
        }
    }
}

impl Analysis {
    fn access(&mut self, body: &Body, slot: u32, offset: i64, ty: Type, volatile: bool, stored: bool) {
        let size = body.slots[StackSlot::new(slot as usize)].size;
        if volatile || offset < 0 || offset + i64::from(ty.bytes()) > i64::from(size) {
            self.escaped[slot as usize] = true;
            return;
        }
        if matches!(ty, Type::I64 | Type::Ptr | Type::F64 | Type::I128 | Type::V128) {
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
        let (slot, off) = self.addr_of(pointer)?;
        if self.escaped[slot as usize] {
            return None;
        }
        let _ = body;
        Some((slot, off as u32, len as u32))
    }
}

fn normalize(fields: &mut Vec<Field>) -> bool {
    if fields.len() <= 1 {
        return true;
    }
    fields.sort_unstable();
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
        let mut write = 0usize;
        for read in 0..fields.len() {
            let field = fields[read];
            if write > 0 && fields[write - 1].offset == field.offset && fields[write - 1].size == field.size {
                fields[write - 1].stored |= field.stored;
                if field.ty == Type::Ptr {
                    fields[write - 1].ty = Type::Ptr;
                }
            } else {
                fields[write] = field;
                write += 1;
            }
        }
        fields.truncate(write);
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
        if overlap && !has_v128 && span == 8 {
            let mut has_4 = false;
            let mut can_split_4 = true;
            let mut lo_f32 = false;
            let mut hi_f32 = false;
            for f in &expanded[i..j] {
                if f.ty == Type::Ptr {
                    can_split_4 = false;
                    break;
                }
                if f.offset == start && f.size == 8 {
                    continue;
                }
                if f.offset == start && f.size == 4 {
                    has_4 = true;
                    if f.ty == Type::F32 {
                        lo_f32 = true;
                    }
                    continue;
                }
                if f.offset == start + 4 && f.size == 4 {
                    has_4 = true;
                    if f.ty == Type::F32 {
                        hi_f32 = true;
                    }
                    continue;
                }
                can_split_4 = false;
                break;
            }
            if can_split_4 && has_4 {
                out.push(Field {
                    offset: start,
                    size: 4,
                    ty: if lo_f32 { Type::F32 } else { Type::I32 },
                    stored,
                });
                out.push(Field {
                    offset: start + 4,
                    size: 4,
                    ty: if hi_f32 { Type::F32 } else { Type::I32 },
                    stored,
                });
                i = j;
                continue;
            }
        }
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

fn chunk_count(mut from: u32, to: u32) -> usize {
    let mut count = 0usize;
    while from < to {
        let mut size = 8u32;
        while size > 1 && from + size > to {
            size /= 2;
        }
        from += size;
        count += 1;
    }
    count
}

fn has_tiles(fields: &[Field], start: u32, len: u32) -> bool {
    let end = start + len;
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
            continue;
        }
        if field.ty.is_vector() || field.ty.is_float() || field.ty == Type::Ptr || field.size > 8 {
            return false;
        }
        let lo = field.offset.max(start) - start;
        let hi = field_end.min(end) - start;
        subword += chunk_count(lo, hi);
    }
    !(len >= 16 && (subword > 4 || synthetic_small > 3))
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
            for &inst in &body.blocks[block].insts {
                match body.insts[inst] {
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
                                && addr[v.index()]
                                    .is_some_and(|(s, o)| o >= 0 && (o as u64) <= u64::from(body.slots[StackSlot::new(s as usize)].size))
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
                for &inst in &body.blocks[block].insts {
                    let data = body.insts[inst];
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
                                        && o.checked_add(bytes)
                                            .is_some_and(|e| e <= i64::from(body.slots[StackSlot::new(s1 as usize)].size))
                                });
                                let ok2 = off2.is_some_and(|o| {
                                    o >= 0
                                        && i32::try_from(o).is_ok()
                                        && o.checked_add(bytes)
                                            .is_some_and(|e| e <= i64::from(body.slots[StackSlot::new(s2 as usize)].size))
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
                                    && addr[v.index()].is_some_and(|(s, o)| {
                                        o >= 0 && (o as u64) <= u64::from(body.slots[StackSlot::new(s as usize)].size)
                                    })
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
        let mut repl = borrow_repl(body);
        let mut changed = false;
        scratch.clear();
        for &block in rpo {
            let mut out = std::mem::take(&mut body.blocks[block].insts);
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
                match body.insts[inst] {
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
                        let is_slot_null =
                            |v: Value, z: Value| {
                                iconst_of(body, z) == Some(0)
                                    && addr.get(v.index()).copied().flatten().is_some_and(|(s, o)| {
                                        o >= 0 && (o as u64) <= u64::from(body.slots[StackSlot::new(s as usize)].size)
                                    })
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
            body.blocks[block].insts = out;
        }
        repl.apply(body);
        changed
    })
}

fn split_disjoint_escaped_slots(body: &mut Body, cfg: &Cfg, a: &Analysis) -> bool {
    const SPLIT_BLOCKS_MAX: usize = 256;
    const SPLIT_SLOTS_MAX: usize = 256;
    if body.blocks.len() > SPLIT_BLOCKS_MAX || body.slots.len() > SPLIT_SLOTS_MAX {
        return false;
    }
    let slot_count = body.slots.len();
    let mut has_memop = vec![false; slot_count];
    for memop in &a.memops {
        let (inst, is_set) = match *memop {
            MemOp::Copy { inst } => (inst, false),
            MemOp::Set { inst } => (inst, true),
        };
        let args = body.inst_args(inst);
        let pointers = if is_set { 1 } else { 2 };
        for &ptr in &args[..pointers] {
            if let Some((slot, _)) = a.addr_of(ptr) {
                has_memop[slot as usize] = true;
            }
        }
    }
    let mut candidates: Vec<u32> = Vec::new();
    for slot in 0..slot_count {
        if a.escaped[slot] && (!a.fields[slot].is_empty() || has_memop[slot]) {
            candidates.push(slot as u32);
        }
    }
    if candidates.is_empty() {
        return false;
    }
    let mut cand_idx = vec![u32::MAX; slot_count];
    for (i, &s) in candidates.iter().enumerate() {
        cand_idx[s as usize] = i as u32;
    }
    let nc = candidates.len();
    let block_count = body.blocks.len();
    let mut used_mask = vec![vec![false; block_count]; nc];
    let mut esc_mask = vec![vec![false; block_count]; nc];
    let mut disqualified = vec![false; nc];
    for &block in &cfg.rpo {
        let bi = block.index();
        for &inst in &body.blocks[Block::new(bi)].insts {
            let data = body.insts[inst];
            let is_addr_calc = match data {
                InstData::StackAddr { .. } => true,
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    ..
                }
                | InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr | Type::I64,
                    ..
                } => a.addr_of(body.inst_results(inst)[0]).is_some(),
                _ => false,
            };
            if is_addr_calc {
                continue;
            }
            let mut touched_slots: Vec<(usize, bool)> = Vec::new();
            let mut record = |v: Value, escaping: bool| {
                if let Some((slot, off)) = a.addr_of(v) {
                    let ci = cand_idx[slot as usize];
                    if ci != u32::MAX {
                        let ci = ci as usize;
                        if body.value_type(v) != Type::Ptr || i32::try_from(off).is_err() {
                            disqualified[ci] = true;
                        }
                        touched_slots.push((ci, escaping));
                    }
                }
            };
            match data {
                InstData::Load { ty, flags, offset, addr } => {
                    if let Some((slot, off)) = a.addr_of(addr) {
                        let total = off + i64::from(offset);
                        let ok = !flags.volatile
                            && total >= 0
                            && total + i64::from(ty.bytes()) <= i64::from(body.slots[StackSlot::new(slot as usize)].size);
                        record(addr, !ok);
                    }
                }
                InstData::Store { flags, offset, args } => {
                    record(args[0], true);
                    if let Some((slot, off)) = a.addr_of(args[1]) {
                        let ty = body.value_type(args[0]);
                        let total = off + i64::from(offset);
                        let ok = !flags.volatile
                            && total >= 0
                            && total + i64::from(ty.bytes()) <= i64::from(body.slots[StackSlot::new(slot as usize)].size);
                        record(args[1], !ok);
                    }
                }
                InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                    let is_set = matches!(data, InstData::Memset { .. });
                    let len = iconst_of(body, args[2]).filter(|len| *len <= u128::from(COPY_BYTES_MAX));
                    let pointers: &[Value] = if is_set { &args[..1] } else { &args[..2] };
                    for &ptr in pointers {
                        if let Some((slot, off)) = a.addr_of(ptr) {
                            let size = body.slots[StackSlot::new(slot as usize)].size;
                            let ok = len.is_some_and(|l| off >= 0 && (off as u128) + l <= u128::from(size));
                            record(ptr, !ok);
                        }
                    }
                    if is_set {
                        record(args[1], true);
                    }
                    record(args[2], true);
                }
                _ => {
                    body.for_each_arg(inst, |v| {
                        record(v, true);
                    });
                }
            }
            body.for_each_successor(inst, |call| {
                for &arg in body.block_call_args(call) {
                    if let Some((slot, _)) = a.addr_of(arg) {
                        let ci = cand_idx[slot as usize];
                        if ci != u32::MAX {
                            disqualified[ci as usize] = true;
                        }
                    }
                }
            });
            for (ci, escaping) in touched_slots {
                used_mask[ci][bi] = true;
                if escaping {
                    esc_mask[ci][bi] = true;
                }
            }
        }
    }
    let mut rewrite_plan: Vec<(u32, Vec<Vec<Block>>)> = Vec::new();
    let mut visited = vec![false; block_count];
    let mut queue: Vec<Block> = Vec::new();
    for ci in 0..nc {
        if disqualified[ci] {
            continue;
        }
        let mut used_blocks: Vec<Block> = Vec::new();
        let mut esc_count = 0usize;
        for &b in &cfg.rpo {
            if used_mask[ci][b.index()] {
                used_blocks.push(b);
                if esc_mask[ci][b.index()] {
                    esc_count += 1;
                }
            }
        }
        if esc_count == 0 || esc_count == used_blocks.len() {
            continue;
        }
        let mut pos_of = vec![u32::MAX; block_count];
        for (i, &b) in used_blocks.iter().enumerate() {
            pos_of[b.index()] = i as u32;
        }
        let mut parent: Vec<usize> = (0..used_blocks.len()).collect();
        let find = |parent: &mut [usize], mut x: usize| -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        };
        for (ui, &start) in used_blocks.iter().enumerate() {
            visited.fill(false);
            queue.clear();
            visited[start.index()] = true;
            queue.push(start);
            let mut head = 0usize;
            while head < queue.len() {
                let cur = queue[head];
                head += 1;
                body.for_each_successor_block(cur, |succ| {
                    if !visited[succ.index()] {
                        visited[succ.index()] = true;
                        queue.push(succ);
                        let vi = pos_of[succ.index()];
                        if vi != u32::MAX {
                            let ru = find(&mut parent, ui);
                            let rv = find(&mut parent, vi as usize);
                            if ru != rv {
                                parent[rv] = ru;
                            }
                        }
                    }
                });
            }
        }
        let mut comp_blocks: Vec<Vec<Block>> = vec![Vec::new(); used_blocks.len()];
        let mut comp_esc = vec![false; used_blocks.len()];
        for (i, &b) in used_blocks.iter().enumerate() {
            let root = find(&mut parent, i);
            comp_blocks[root].push(b);
            if esc_mask[ci][b.index()] {
                comp_esc[root] = true;
            }
        }
        let mut has_clean = false;
        let mut esc_comps: Vec<Vec<Block>> = Vec::new();
        for root in 0..used_blocks.len() {
            if comp_blocks[root].is_empty() {
                continue;
            }
            if comp_esc[root] {
                esc_comps.push(std::mem::take(&mut comp_blocks[root]));
            } else {
                has_clean = true;
            }
        }
        if has_clean && !esc_comps.is_empty() {
            rewrite_plan.push((candidates[ci], esc_comps));
        }
    }
    if rewrite_plan.is_empty() {
        return false;
    }
    let addr_len = a.addr_len;
    for (old_slot, esc_comps) in rewrite_plan {
        let slot_size = body.slots[StackSlot::new(old_slot as usize)].size;
        let slot_align = body.slots[StackSlot::new(old_slot as usize)].align;
        for comp in esc_comps {
            let new_slot = body.make_slot(slot_size, slot_align);
            for block in comp {
                let old_insts = std::mem::take(&mut body.blocks[block].insts);
                let mut new_insts = Vec::with_capacity(old_insts.len() + 2);
                let mut cache: Vec<(i32, Value)> = Vec::new();
                for inst in old_insts {
                    let mut data = body.insts[inst];
                    let is_addr_calc = match data {
                        InstData::StackAddr { .. } => true,
                        InstData::Binary {
                            op: BinaryOp::Iadd | BinaryOp::Isub,
                            ..
                        }
                        | InstData::Cast {
                            op: CastOp::Bitcast,
                            to: Type::Ptr | Type::I64,
                            ..
                        } => {
                            let res = body.inst_results(inst)[0];
                            res.index() < addr_len && a.addr_of(res).is_some_and(|(s, _)| s == old_slot)
                        }
                        _ => false,
                    };
                    if is_addr_calc {
                        new_insts.push(inst);
                        continue;
                    }
                    let mut materialize = |body: &mut Body, v: Value| -> Value {
                        if v.index() < addr_len
                            && let Some((s, off)) = a.addr_of(v)
                            && s == old_slot
                        {
                            let off32 = i32::try_from(off).expect("checked i32 offset");
                            if let Some(&(_, cached)) = cache.iter().find(|&&(co, _)| co == off32) {
                                return cached;
                            }
                            let created = new_value(
                                body,
                                &mut new_insts,
                                InstData::StackAddr {
                                    slot: new_slot,
                                    offset: off32,
                                },
                                Type::Ptr,
                            );
                            cache.push((off32, created));
                            created
                        } else {
                            v
                        }
                    };
                    Body::map_direct_args(&mut data, |v| materialize(body, v));
                    body.insts[inst] = data;
                    let list_range = match data {
                        InstData::Call { args, .. }
                        | InstData::TailCall { args, .. }
                        | InstData::Invoke { args, .. }
                        | InstData::Return { args }
                        | InstData::X86 { args, .. }
                        | InstData::Arm { args, .. } => Some(args.range()),
                        _ => None,
                    };
                    if let Some(range) = list_range {
                        for idx in range {
                            let v = body.pool[idx];
                            let nv = materialize(body, v);
                            body.pool[idx] = nv;
                        }
                    }
                    new_insts.push(inst);
                }
                body.blocks[block].insts = new_insts;
            }
        }
    }
    true
}

struct RenameScratch {
    def_head: Vec<u32>,
    def_last: Vec<Block>,
    def_next: Vec<u32>,
    def_blk: Vec<Block>,
    global: Vec<bool>,
    stored: Vec<bool>,
    block_has_promoted: Vec<bool>,
    touched: Vec<usize>,
    params_at: Vec<Vec<usize>>,
    param_values: Vec<Vec<Value>>,
    touched_param_blocks: Vec<usize>,
    placed: Vec<u32>,
    in_work: Vec<u32>,
    work: Vec<Block>,
    repl: Repl,
    current: Vec<Value>,
    scratch: Vec<Inst>,
    succ_calls: Vec<nanorust_ir::BlockCall>,
    call_args_buf: Vec<Value>,
    stack: Vec<(Block, bool)>,
    undo_log: Vec<(usize, Value)>,
    undo_marks: Vec<usize>,
}

impl RenameScratch {
    const fn new() -> Self {
        Self {
            def_head: Vec::new(),
            def_last: Vec::new(),
            def_next: Vec::new(),
            def_blk: Vec::new(),
            global: Vec::new(),
            stored: Vec::new(),
            block_has_promoted: Vec::new(),
            touched: Vec::new(),
            params_at: Vec::new(),
            param_values: Vec::new(),
            touched_param_blocks: Vec::new(),
            placed: Vec::new(),
            in_work: Vec::new(),
            work: Vec::new(),
            repl: Repl::empty(),
            current: Vec::new(),
            scratch: Vec::new(),
            succ_calls: Vec::new(),
            call_args_buf: Vec::new(),
            stack: Vec::new(),
            undo_log: Vec::new(),
            undo_marks: Vec::new(),
        }
    }
}

struct SroaRunScratch {
    a: Analysis,
    a2: Analysis,
    promotable: Vec<bool>,
    var_entries: Vec<(u32, u32, usize)>,
    slot_var_start: Vec<u32>,
    slot_var_end: Vec<u32>,
    var_types: Vec<Type>,
    field_buf: Vec<Field>,
    inst_scratch: Vec<Inst>,
    memop_idx: Vec<u32>,
    split_repl: Repl,
    rename: RenameScratch,
}

impl SroaRunScratch {
    const fn new() -> Self {
        Self {
            a: Analysis::new(),
            a2: Analysis::new(),
            promotable: Vec::new(),
            var_entries: Vec::new(),
            slot_var_start: Vec::new(),
            slot_var_end: Vec::new(),
            var_types: Vec::new(),
            field_buf: Vec::new(),
            inst_scratch: Vec::new(),
            memop_idx: Vec::new(),
            split_repl: Repl::empty(),
            rename: RenameScratch::new(),
        }
    }
}

thread_local! {
    static SROA_RUN_SCRATCH: RefCell<SroaRunScratch> = const { RefCell::new(SroaRunScratch::new()) };
}

fn eliminate_write_only_slots(body: &mut Body, rpo: &[Block]) -> bool {
    let slot_count = body.slots.len();
    if slot_count == 0 {
        return false;
    }
    const UNSET_S: u32 = u32::MAX;
    const NONE_S: u32 = u32::MAX - 2;
    const MIXED_S: u32 = u32::MAX - 1;
    let join = |dst: u32, src: u32| -> u32 {
        if src == UNSET_S {
            dst
        } else if dst == UNSET_S || dst == src {
            src
        } else {
            MIXED_S
        }
    };
    let mut owner: Vec<u32> = vec![NONE_S; body.values.len()];
    let mut const_off: Vec<Option<i64>> = vec![None; body.values.len()];
    let entry = body.entry();
    for &b in rpo {
        if b != entry {
            for &p in &body.blocks[b].params {
                owner[p.index()] = UNSET_S;
            }
        }
    }
    let mut converged = false;
    for _ in 0..8 {
        let mut changed = false;
        for &b in rpo {
            for &inst in &body.blocks[b].insts {
                let data = body.insts[inst];
                match data {
                    InstData::StackAddr { slot, offset } => {
                        let r = body.inst_results(inst)[0].index();
                        owner[r] = slot.0;
                        const_off[r] = Some(i64::from(offset));
                    }
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args: [x, y],
                    } => {
                        let res = body.inst_results(inst)[0];
                        if matches!(body.value_type(res), Type::Ptr | Type::I64) {
                            let is_add = matches!(data, InstData::Binary { op: BinaryOp::Iadd, .. });
                            let (ox, oy) = (owner[x.index()], owner[y.index()]);
                            let (no, nco) = if ox < NONE_S && oy == NONE_S {
                                let co = const_off[x.index()].and_then(|o| {
                                    iconst_of(body, y).and_then(|k| {
                                        let d = Type::Ptr.sign_extend(k) as i64;
                                        if is_add { o.checked_add(d) } else { o.checked_sub(d) }
                                    })
                                });
                                (ox, co)
                            } else if is_add && oy < NONE_S && ox == NONE_S {
                                let co = const_off[y.index()]
                                    .and_then(|o| iconst_of(body, x).and_then(|k| o.checked_add(Type::Ptr.sign_extend(k) as i64)));
                                (oy, co)
                            } else if ox == NONE_S && oy == NONE_S {
                                (NONE_S, None)
                            } else if (ox == UNSET_S && (oy == NONE_S || oy == UNSET_S)) || (is_add && ox == NONE_S && oy == UNSET_S) {
                                (UNSET_S, None)
                            } else {
                                (MIXED_S, None)
                            };
                            owner[res.index()] = no;
                            const_off[res.index()] = nco;
                        }
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr | Type::I64,
                        arg,
                    } if matches!(body.value_type(arg), Type::Ptr | Type::I64) => {
                        let r = body.inst_results(inst)[0].index();
                        owner[r] = owner[arg.index()];
                        const_off[r] = const_off[arg.index()];
                    }
                    InstData::Select { args: [_, t, f] } => {
                        let res = body.inst_results(inst)[0];
                        if matches!(body.value_type(res), Type::Ptr | Type::I64) {
                            owner[res.index()] = join(owner[t.index()], owner[f.index()]);
                            const_off[res.index()] = None;
                        }
                    }
                    _ => {}
                }
                if data.is_terminator() {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let tb = body.block_call(call).block;
                        let tparams = &body.blocks[tb].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(tparams) {
                            if matches!(body.value_type(param), Type::Ptr | Type::I64) {
                                let next = join(owner[param.index()], owner[arg.index()]);
                                if owner[param.index()] != next {
                                    owner[param.index()] = next;
                                    changed = true;
                                }
                            }
                        }
                    });
                }
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        return false;
    }
    let mut dead_ok = vec![true; slot_count];
    let mut has_write = vec![false; slot_count];
    let mark_bad = |v: Value, owner: &[u32], dead_ok: &mut [bool]| {
        let o = owner[v.index()];
        if o < NONE_S {
            dead_ok[o as usize] = false;
        } else if o == MIXED_S {
            dead_ok.fill(false);
        }
    };
    for &b in rpo {
        for &inst in &body.blocks[b].insts {
            let data = body.insts[inst];
            match data {
                InstData::StackAddr { .. } => {}
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args: [x, y],
                } => {
                    let res = body.inst_results(inst)[0];
                    if !matches!(body.value_type(res), Type::Ptr | Type::I64) || owner[res.index()] == MIXED_S {
                        mark_bad(x, &owner, &mut dead_ok);
                        mark_bad(y, &owner, &mut dead_ok);
                    }
                }
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr | Type::I64,
                    arg,
                } if matches!(body.value_type(arg), Type::Ptr | Type::I64) => {}
                InstData::Select { args: [c, t, f] } => {
                    mark_bad(c, &owner, &mut dead_ok);
                    let res = body.inst_results(inst)[0];
                    if !matches!(body.value_type(res), Type::Ptr | Type::I64) || owner[res.index()] == MIXED_S {
                        mark_bad(t, &owner, &mut dead_ok);
                        mark_bad(f, &owner, &mut dead_ok);
                    }
                }
                InstData::Jump { .. } => {}
                InstData::Brif { cond, .. } => {
                    mark_bad(cond, &owner, &mut dead_ok);
                }
                InstData::Switch { arg, .. } => {
                    mark_bad(arg, &owner, &mut dead_ok);
                }
                InstData::Store {
                    flags,
                    offset,
                    args: [val, addr],
                } => {
                    mark_bad(val, &owner, &mut dead_ok);
                    let o = owner[addr.index()];
                    if o < NONE_S {
                        let s = o as usize;
                        let sz = i64::from(body.slots[nanorust_ir::StackSlot(o)].size);
                        let bytes = i64::from(body.value_type(val).bytes());
                        let in_bounds = const_off[addr.index()]
                            .and_then(|co| co.checked_add(i64::from(offset)))
                            .is_some_and(|st| st >= 0 && st.checked_add(bytes).is_some_and(|e| e <= sz));
                        if flags.volatile || !in_bounds {
                            dead_ok[s] = false;
                        } else {
                            has_write[s] = true;
                        }
                    } else if o == MIXED_S {
                        dead_ok.fill(false);
                    }
                }
                InstData::Memset { args: [dst, val, len] } => {
                    mark_bad(val, &owner, &mut dead_ok);
                    mark_bad(len, &owner, &mut dead_ok);
                    let o = owner[dst.index()];
                    if o < NONE_S {
                        let s = o as usize;
                        let sz = u128::from(body.slots[nanorust_ir::StackSlot(o)].size);
                        let in_bounds = const_off[dst.index()].is_some_and(|co| {
                            co >= 0 && iconst_of(body, len).is_some_and(|l| (co as u128).checked_add(l).is_some_and(|e| e <= sz))
                        });
                        if !in_bounds {
                            dead_ok[s] = false;
                        } else {
                            has_write[s] = true;
                        }
                    } else if o == MIXED_S {
                        dead_ok.fill(false);
                    }
                }
                _ => {
                    body.for_each_arg(inst, |v| mark_bad(v, &owner, &mut dead_ok));
                }
            }
        }
    }
    if !(0..slot_count).any(|s| dead_ok[s] && has_write[s]) {
        return false;
    }
    let mut removed = false;
    for &b in rpo {
        body.blocks[b].insts.retain(|&inst| match body.insts[inst] {
            InstData::Store { args: [_, addr], .. } | InstData::Memset { args: [addr, ..] } => {
                let o = owner[addr.index()];
                if o < NONE_S && dead_ok[o as usize] && has_write[o as usize] {
                    removed = true;
                    false
                } else {
                    true
                }
            }
            _ => true,
        });
    }
    removed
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
    let wo_changed = eliminate_write_only_slots(body, &cfg.rpo);
    SROA_RUN_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        analyze_into(body, &cfg.rpo, &mut sc.a);
        let mut pre_changed = if sc.a.has_select_or_null_cmp {
            if fold_select_stack_loads(body, &cfg.rpo) {
                analyze_into(body, &cfg.rpo, &mut sc.a);
                true
            } else {
                false
            }
        } else {
            false
        };
        if sc.a.escaped.iter().any(|&e| e) && split_disjoint_escaped_slots(body, &cfg, &sc.a) {
            analyze_into(body, &cfg.rpo, &mut sc.a);
            pre_changed = true;
        }
        let slot_count = body.slots.len();
        let scalar_bytes: Option<IndexVec<StackSlot, u32>> = (!sc.a.memops.is_empty()).then(|| {
            sc.a.fields[..slot_count]
                .iter()
                .map(|fields| fields.iter().map(|field| field.size).sum())
                .collect()
        });
        for slot in 0..slot_count {
            let fields = &mut sc.a.fields[slot];
            if !normalize(fields) || fields.len() > FIELDS_PER_SLOT_MAX {
                sc.a.escaped[slot] = true;
            }
        }
        if let Some(scalar_bytes) = &scalar_bytes {
            let a = &mut sc.a;
            for mi in 0..a.memops.len() {
                let MemOp::Copy { inst } = a.memops[mi] else { continue };
                if let Some((slot, _)) = a.addr_of(body.inst_args(inst)[1])
                    && let slot = StackSlot::new(slot as usize)
                    && copy_slot(body.slots[slot].size, scalar_bytes[slot])
                {
                    a.escaped[slot.index()] = true;
                }
            }
        }
        {
            let SroaRunScratch { a, field_buf, .. } = &mut *sc;
            unify(body, a, field_buf);
        }
        for _ in 0..FIELDS_PER_SLOT_MAX {
            let mut demoted = false;
            let memop_count = sc.a.memops.len();
            for mi in 0..memop_count {
                let memop = sc.a.memops[mi];
                let (inst, is_set) = match memop {
                    MemOp::Copy { inst } => (inst, false),
                    MemOp::Set { inst } => (inst, true),
                };
                let args = body.inst_args(inst);
                let len = iconst_of(body, args[2]).expect("memop length is constant");
                let pointers = if is_set { 1 } else { 2 };
                for pointer in &args[..pointers] {
                    if let Some((slot, start, len)) = sc.a.range(body, *pointer, len) {
                        let fields = &mut sc.a.fields[slot as usize];
                        fill(fields, start, len);
                        if !normalize(fields) || fields.len() > FIELDS_PER_SLOT_MAX || !has_tiles(fields, start, len) {
                            sc.a.escaped[slot as usize] = true;
                            demoted = true;
                        }
                    }
                }
                if !is_set && let (Some((s1, d, n)), Some((s2, s, _))) = (sc.a.range(body, args[0], len), sc.a.range(body, args[1], len)) {
                    let dst = tiles(&sc.a.fields[s1 as usize], d, n);
                    let src = tiles(&sc.a.fields[s2 as usize], s, n);
                    let ok = matches!((&dst, &src), (Some(x), Some(y)) if refine_tiles(x, y, n).is_some());
                    if !ok {
                        sc.a.escaped[s2 as usize] = true;
                        demoted = true;
                    }
                }
            }
            if !demoted {
                break;
            }
        }
        sc.promotable.clear();
        let mut var_count: usize = 0;
        for slot in 0..slot_count {
            let ok = !sc.a.escaped[slot] && !sc.a.fields[slot].is_empty();
            sc.promotable.push(ok);
            if ok {
                var_count += sc.a.fields[slot].len();
            }
        }
        if var_count == 0 || var_count > VARS_MAX {
            return vec_changed || pre_changed || wo_changed;
        }
        let mut reanalyze = false;
        if sc.a.has_wide_op {
            let SroaRunScratch {
                a,
                promotable,
                inst_scratch,
                split_repl,
                ..
            } = &mut *sc;
            split_wide_ops(body, a, promotable, inst_scratch, split_repl);
            reanalyze = true;
        }
        if !sc.a.memops.is_empty() {
            let SroaRunScratch {
                a,
                promotable,
                field_buf,
                inst_scratch,
                memop_idx,
                ..
            } = &mut *sc;
            mark_stored(body, a, promotable, field_buf);
            expand_memops(body, a, promotable, inst_scratch, memop_idx);
            reanalyze = true;
        }
        if reanalyze {
            analyze_into(body, &cfg.rpo, &mut sc.a2);
        }
        sc.var_entries.clear();
        sc.slot_var_start.clear();
        sc.slot_var_start.resize(slot_count, 0);
        sc.slot_var_end.clear();
        sc.slot_var_end.resize(slot_count, 0);
        sc.var_types.clear();
        let SroaRunScratch {
            a,
            a2,
            promotable,
            var_entries,
            slot_var_start,
            slot_var_end,
            var_types,
            rename: rsc,
            ..
        } = &mut *sc;
        for slot in 0..slot_count {
            let start = var_entries.len() as u32;
            slot_var_start[slot] = start;
            if promotable[slot] {
                for field in &a.fields[slot] {
                    var_entries.push((field.offset, field.size, var_types.len()));
                    var_types.push(field.ty);
                }
            }
            slot_var_end[slot] = var_entries.len() as u32;
        }
        let a_ref = if reanalyze { &*a2 } else { &*a };
        rename(
            body,
            &cfg,
            a_ref,
            var_entries,
            slot_var_start,
            slot_var_end,
            var_types,
            promotable,
            false,
            rsc,
        );
        true
    })
}

pub(crate) fn promote_slots_from(body: &mut Body, first_slot: usize) -> bool {
    let slot_count = body.slots.len();
    if first_slot >= slot_count {
        return false;
    }
    let mut cfg = crate::cfg::borrow_cfg(body);
    if cfg.rpo.len() < body.layout.len() {
        remove_unreachable(body);
        cfg.rebuild(body);
    }
    SROA_RUN_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        sc.a.reset(body.values.len(), slot_count);
        sc.a.escaped[..first_slot].fill(true);
        sc.promotable.clear();
        sc.promotable.resize(slot_count, false);
        sc.var_entries.clear();
        sc.slot_var_start.clear();
        sc.slot_var_start.resize(slot_count, 0);
        sc.slot_var_end.clear();
        sc.slot_var_end.resize(slot_count, 0);
        sc.var_types.clear();
        for &block in &cfg.rpo {
            for &inst in &body.blocks[block].insts {
                let data = body.insts[inst];
                match data {
                    InstData::StackAddr { slot, offset } if (slot.0 as usize) >= first_slot && offset == 0 => {
                        let res = body.inst_results(inst)[0];
                        sc.a.set_addr(res, (slot.0, 0));
                    }
                    InstData::Store { offset: 0, args, .. } => {
                        if let Some((slot, 0)) = sc.a.addr_of(args[1]) {
                            let s = slot as usize;
                            let ty = body.value_type(args[0]);
                            let fields = &mut sc.a.fields[s];
                            if fields.is_empty() {
                                fields.push(Field {
                                    offset: 0,
                                    size: ty.bytes(),
                                    ty,
                                    stored: true,
                                });
                            } else if fields[0].ty != ty {
                                sc.a.escaped[s] = true;
                            }
                        }
                    }
                    InstData::Load { ty, offset: 0, addr, .. } => {
                        if let Some((slot, 0)) = sc.a.addr_of(addr) {
                            let s = slot as usize;
                            let fields = &mut sc.a.fields[s];
                            if fields.is_empty() {
                                fields.push(Field {
                                    offset: 0,
                                    size: ty.bytes(),
                                    ty,
                                    stored: false,
                                });
                            } else if fields[0].ty != ty {
                                sc.a.escaped[s] = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut var_count = 0usize;
        for slot in first_slot..slot_count {
            let start = sc.var_entries.len() as u32;
            sc.slot_var_start[slot] = start;
            if !sc.a.escaped[slot] && sc.a.fields[slot].len() == 1 {
                let field = sc.a.fields[slot][0];
                sc.promotable[slot] = true;
                let var_idx = sc.var_types.len();
                sc.var_entries.push((field.offset, field.size, var_idx));
                sc.var_types.push(field.ty);
                var_count += 1;
            }
            sc.slot_var_end[slot] = sc.var_entries.len() as u32;
        }
        if var_count == 0 {
            return false;
        }
        let SroaRunScratch {
            a,
            promotable,
            var_entries,
            slot_var_start,
            slot_var_end,
            var_types,
            rename: rsc,
            ..
        } = &mut *sc;
        rename(
            body,
            &cfg,
            a,
            var_entries,
            slot_var_start,
            slot_var_end,
            var_types,
            promotable,
            true,
            rsc,
        );
        true
    })
}

fn split_wide_ops(body: &mut Body, a: &Analysis, promotable: &[bool], scratch: &mut Vec<Inst>, repl: &mut Repl) {
    let has_split_16 =
        |slot: u32, at: u32, ty: Type| -> bool { !a.fields[slot as usize].iter().any(|f| f.offset == at && f.size == 16 && f.ty == ty) };
    repl.reset(body);
    let mut any = false;
    for li in 0..body.layout.len() {
        let block = body.layout[li];
        let mut out = std::mem::take(&mut body.blocks[block].insts);
        scratch.clear();
        scratch.extend_from_slice(&out);
        out.clear();
        for inst in scratch.iter().copied() {
            match body.insts[inst] {
                InstData::Load {
                    ty: Type::I128,
                    flags,
                    offset,
                    addr,
                } if !flags.volatile => {
                    if let Some((slot, off)) = a.addr_of(addr)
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
                    if let Some((slot, off)) = a.addr_of(addr)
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
                    if let Some((slot, off)) = a.addr_of(args[1])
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
                    if let Some((slot, off)) = a.addr_of(args[1])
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
        body.blocks[block].insts = out;
    }
    if any {
        repl.apply(body);
    }
    let has_split_8 = |slot: u32, at: u32| -> bool {
        !a.fields[slot as usize].iter().any(|f| f.offset == at && f.size == 8)
            && a.fields[slot as usize].iter().any(|f| f.offset == at && f.size == 4)
            && a.fields[slot as usize].iter().any(|f| f.offset == at + 4 && f.size == 4)
    };
    repl.reset(body);
    let mut any8 = false;
    for li in 0..body.layout.len() {
        let block = body.layout[li];
        let mut out = std::mem::take(&mut body.blocks[block].insts);
        scratch.clear();
        scratch.extend_from_slice(&out);
        out.clear();
        for inst in scratch.iter().copied() {
            match body.insts[inst] {
                InstData::Load {
                    ty: ty @ (Type::I64 | Type::Ptr | Type::F64),
                    flags,
                    offset,
                    addr,
                } if !flags.volatile => {
                    if let Some((slot, off)) = a.addr_of(addr)
                        && promotable[slot as usize]
                        && let Ok(at) = u32::try_from(off + i64::from(offset))
                        && has_split_8(slot, at)
                        && let Some(hi_off) = offset.checked_add(4)
                    {
                        let lo = new_value(
                            body,
                            &mut out,
                            InstData::Load {
                                ty: Type::I32,
                                flags: MemFlags::aligned(1),
                                offset,
                                addr,
                            },
                            Type::I32,
                        );
                        let hi = new_value(
                            body,
                            &mut out,
                            InstData::Load {
                                ty: Type::I32,
                                flags: MemFlags::aligned(1),
                                offset: hi_off,
                                addr,
                            },
                            Type::I32,
                        );
                        let lo64 = new_value(
                            body,
                            &mut out,
                            InstData::Cast {
                                op: CastOp::Zext,
                                to: Type::I64,
                                arg: lo,
                            },
                            Type::I64,
                        );
                        let hi64 = new_value(
                            body,
                            &mut out,
                            InstData::Cast {
                                op: CastOp::Zext,
                                to: Type::I64,
                                arg: hi,
                            },
                            Type::I64,
                        );
                        let sh = crate::util::iconst(body, &mut out, Type::I64, 32);
                        let hi_s = new_value(
                            body,
                            &mut out,
                            InstData::Binary {
                                op: BinaryOp::Ishl,
                                args: [hi64, sh],
                            },
                            Type::I64,
                        );
                        let combined = new_value(
                            body,
                            &mut out,
                            InstData::Binary {
                                op: BinaryOp::Bor,
                                args: [lo64, hi_s],
                            },
                            Type::I64,
                        );
                        let final_val = if ty == Type::I64 {
                            combined
                        } else {
                            new_value(
                                body,
                                &mut out,
                                InstData::Cast {
                                    op: CastOp::Bitcast,
                                    to: ty,
                                    arg: combined,
                                },
                                ty,
                            )
                        };
                        repl.set(body.inst_results(inst)[0], final_val);
                        any8 = true;
                        continue;
                    }
                }
                InstData::Store { flags, offset, args }
                    if !flags.volatile && matches!(body.value_type(args[0]), Type::I64 | Type::Ptr | Type::F64) =>
                {
                    if let Some((slot, off)) = a.addr_of(args[1])
                        && promotable[slot as usize]
                        && let Ok(at) = u32::try_from(off + i64::from(offset))
                        && has_split_8(slot, at)
                        && let Some(hi_off) = offset.checked_add(4)
                    {
                        let val64 = if body.value_type(args[0]) == Type::I64 {
                            args[0]
                        } else {
                            new_value(
                                body,
                                &mut out,
                                InstData::Cast {
                                    op: CastOp::Bitcast,
                                    to: Type::I64,
                                    arg: args[0],
                                },
                                Type::I64,
                            )
                        };
                        let lo = new_value(
                            body,
                            &mut out,
                            InstData::Cast {
                                op: CastOp::Trunc,
                                to: Type::I32,
                                arg: val64,
                            },
                            Type::I32,
                        );
                        let sh = crate::util::iconst(body, &mut out, Type::I64, 32);
                        let shifted = new_value(
                            body,
                            &mut out,
                            InstData::Binary {
                                op: BinaryOp::Ushr,
                                args: [val64, sh],
                            },
                            Type::I64,
                        );
                        let hi = new_value(
                            body,
                            &mut out,
                            InstData::Cast {
                                op: CastOp::Trunc,
                                to: Type::I32,
                                arg: shifted,
                            },
                            Type::I32,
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
                        any8 = true;
                        continue;
                    }
                }
                _ => {}
            }
            out.push(inst);
        }
        body.blocks[block].insts = out;
    }
    if any8 {
        repl.apply(body);
    }
}

fn cleanup_reaches_return(body: &Body, start: Block) -> bool {
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![start];
    seen[start.index()] = true;
    while let Some(b) = stack.pop() {
        if let Some(term) = body.terminator(b) {
            if matches!(body.insts[term], InstData::Return { .. } | InstData::TailCall { .. }) {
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
        for &inst in &body.blocks[b].insts {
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
        for &inst in &body.blocks[block].insts {
            let cid = match body.insts[inst] {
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
        for &inst in &body.blocks[block].insts {
            if let InstData::StackAddr { slot, offset } = body.insts[inst] {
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
        for &inst in &body.blocks[block].insts {
            if let InstData::Binary {
                op: BinaryOp::Iadd | BinaryOp::Isub,
                args: [a, b],
            } = body.insts[inst]
                && ((sret_derived[a.index()] && iconst_of(body, b).is_some()) || (sret_derived[b.index()] && iconst_of(body, a).is_some()))
            {
                for res in body.inst_results(inst) {
                    sret_derived[res.index()] = true;
                }
            }
        }
    }
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            body.for_each_arg(inst, |val| {
                if let Some(slot) = slot_of.get(val.index()).copied().flatten() {
                    slot_uses[slot as usize] = slot_uses[slot as usize].saturating_add(1);
                }
            });
            if !sret_escaped {
                let data = body.insts[inst];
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
        let insts = body.blocks[block].insts.clone();
        let mut insertions: Vec<(Inst, Vec<Inst>)> = Vec::new();
        let mut to_remove: Vec<Inst> = Vec::new();
        for (pos, &inst) in insts.iter().enumerate() {
            let (callee_id, args, invoke_dests) = match body.insts[inst] {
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
            let tmp_info = body.slots[StackSlot::new(tmp_slot as usize)];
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
                    || !body.blocks[normal_block].params.is_empty()
                    || cleanup_reaches_return(body, cleanup_block)
                {
                    continue;
                }
                for &later in &body.blocks[normal_block].insts {
                    let ldata = body.insts[later];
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
                    let ldata = body.insts[later];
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
            body.insts[inst] = match invoke_dests {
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
            let old = std::mem::take(&mut body.blocks[block].insts);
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
            body.blocks[block].insts = next;
        }
    }
    for (blk, rm) in remove_in_block {
        body.blocks[blk].insts.retain(|&i| i != rm);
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
        Root::Value(value) => {
            let v = if body.value_type(value) == Type::Ptr {
                value
            } else {
                new_value(
                    body,
                    out,
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg: value,
                    },
                    Type::Ptr,
                )
            };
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
        Root::Slot(s) => body.slots[StackSlot::new(s as usize)].align.max(1),
        Root::Data(d) => {
            let resolved = module.resolve_data_alias(DataId::new(d as usize));
            module.datas[resolved].align.max(1)
        }
        Root::Value(_) => 1,
    };
    let base_align = 1u32 << raw_base.trailing_zeros().min(30);
    let orig_p2 = 1u32 << orig.trailing_zeros().min(30);
    orig_p2.min(base_align).min(off_align).max(1)
}

fn promote_const_data_slots(module: &Module, body: &mut Body) -> bool {
    let nslots = body.slots.len();
    if nslots == 0 {
        return false;
    }
    let mut init_copy: Vec<Option<(Block, Inst, DataId)>> = vec![None; nslots];
    let mut bad: Vec<bool> = vec![false; nslots];
    let mut load_blocks: Vec<Vec<Block>> = vec![Vec::new(); nslots];
    for &blk in &body.layout {
        for &inst in &body.blocks[blk].insts {
            let data = body.insts[inst];
            match data {
                InstData::StackAddr { .. } => {}
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    ..
                }
                | InstData::Cast { op: CastOp::Bitcast, .. } => {}
                InstData::Load { addr, flags, .. } => {
                    if let (Root::Slot(s), _) = root_of(body, addr, 0) {
                        let si = s as usize;
                        if flags.volatile {
                            bad[si] = true;
                        } else if si < nslots && !bad[si] && !load_blocks[si].contains(&blk) {
                            load_blocks[si].push(blk);
                        }
                    }
                }
                InstData::Memcpy { args: [dst, src, len_v] } => {
                    if let (Root::Slot(ds), doff) = root_of(body, dst, 0) {
                        let di = ds as usize;
                        let valid_const = doff == 0
                            && init_copy[di].is_none()
                            && iconst_of(body, len_v) == Some(u128::from(body.slots.raw[di].size))
                            && match root_of(body, src, 0) {
                                (Root::Data(did), 0) => {
                                    let d = module.data(DataId::new(did as usize));
                                    let dlen = match &d.init {
                                        Some(nanorust_ir::DataInit::Bytes { bytes, .. }) => bytes.len(),
                                        Some(nanorust_ir::DataInit::Zeros(z)) => *z as usize,
                                        _ => 0,
                                    };
                                    !d.mutable && !d.tls && d.align >= body.slots.raw[di].align && dlen >= body.slots.raw[di].size as usize
                                }
                                _ => false,
                            };
                        if valid_const {
                            if let (Root::Data(did), 0) = root_of(body, src, 0) {
                                init_copy[di] = Some((blk, inst, DataId::new(did as usize)));
                            }
                        } else {
                            bad[di] = true;
                        }
                    }
                    if let (Root::Slot(ss), _) = root_of(body, src, 0) {
                        bad[ss as usize] = true;
                    }
                }
                _ => {
                    body.for_each_arg(inst, |v| {
                        if let (Root::Slot(s), _) = root_of(body, v, 0) {
                            bad[s as usize] = true;
                        }
                    });
                }
            }
        }
    }
    let any_cand = (0..nslots).any(|s| !bad[s] && init_copy[s].is_some());
    if !any_cand {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let mut promote: Vec<Option<(Inst, DataId)>> = vec![None; nslots];
    let mut changed = false;
    for s in 0..nslots {
        if bad[s] {
            continue;
        }
        let Some((mblk, minst, did)) = init_copy[s] else {
            continue;
        };
        let mut dom_ok = true;
        for &lb in &load_blocks[s] {
            if lb == mblk {
                let insts = &body.blocks[mblk].insts;
                let mpos = insts.iter().position(|&x| x == minst).unwrap_or(usize::MAX);
                let has_before = insts[..mpos].iter().any(|&x| {
                    matches!(body.insts[x], InstData::Load { addr, .. } if matches!(root_of(body, addr, 0).0, Root::Slot(rs) if rs as usize == s))
                });
                if has_before {
                    dom_ok = false;
                    break;
                }
            } else if !cfg.dominates(mblk, lb) {
                dom_ok = false;
                break;
            }
        }
        if dom_ok {
            promote[s] = Some((minst, did));
            changed = true;
        }
    }
    drop(cfg);
    if !changed {
        return false;
    }
    for &blk in &body.layout {
        let insts = &mut body.blocks[blk].insts;
        insts.retain(|&inst| {
            for p in promote.iter().flatten() {
                if p.0 == inst {
                    return false;
                }
            }
            if let InstData::StackAddr { slot, offset } = body.insts[inst]
                && let Some((_, did)) = promote[slot.0 as usize]
            {
                body.insts[inst] = InstData::DataAddr { data: did, offset };
            }
            true
        });
    }
    true
}

pub fn forward_slot_copies(module: &Module, body: &mut Body, noalias: &[Option<u32>], nocapture: &[u64]) -> bool {
    if body.slots.is_empty() {
        return false;
    }
    let promoted_const = promote_const_data_slots(module, body);
    let mut has_slot_memcpy = false;
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            if let InstData::Memcpy { args: [dst, _, len_val] } = body.insts[inst]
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
        return promoted_const;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let memory = borrow_memory(module, body, &cfg, noalias, nocapture);
    struct SroaForwardScratch {
        single_pred: Vec<Option<Block>>,
        facts_out: Vec<Vec<CopyFact>>,
        facts: Vec<CopyFact>,
        insts: Vec<Inst>,
        out: Vec<Inst>,
    }
    impl SroaForwardScratch {
        const fn new() -> Self {
            Self {
                single_pred: Vec::new(),
                facts_out: Vec::new(),
                facts: Vec::new(),
                insts: Vec::new(),
                out: Vec::new(),
            }
        }
    }
    thread_local! {
        static FORWARD_SCRATCH: RefCell<SroaForwardScratch> = const { RefCell::new(SroaForwardScratch::new()) };
    }
    let n_blocks = body.blocks.len();
    let entry = body.entry();
    FORWARD_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        sc.single_pred.clear();
        sc.single_pred.resize(n_blocks, None);
        for &block in &cfg.rpo {
            if block == entry {
                continue;
            }
            let preds = cfg.preds(block);
            if preds.len() == 1 {
                let p = preds[0];
                if cfg.order[p] < cfg.order[block] {
                    sc.single_pred[block.index()] = Some(p);
                }
            }
        }
        if sc.facts_out.len() < n_blocks {
            sc.facts_out.resize_with(n_blocks, Vec::new);
        }
        for f in &mut sc.facts_out[..n_blocks] {
            f.clear();
        }
        let SroaForwardScratch {
            single_pred,
            facts_out,
            facts,
            insts,
            out,
        } = &mut *sc;
        let mut changed = promoted_const;
        for &block in &cfg.rpo {
            facts.clear();
            if let Some(p) = single_pred[block.index()] {
                facts.extend_from_slice(&facts_out[p.index()]);
            }
            insts.clear();
            insts.extend_from_slice(&body.blocks[block].insts);
            out.clear();
            let mut block_changed = false;
            for &inst in insts.iter() {
                let data = body.insts[inst];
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
                            for &f in facts.iter() {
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
                                if let Some(new_src) = materialize_ptr(body, out, f.src_root, new_src_off) {
                                    body.insts[inst] = InstData::Memcpy {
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
                                for &f in facts.iter() {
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
                                emit_small_copy(body, out, dst_root, dst_off, src_root, src_off, head);
                            }
                            let new_dst = materialize_ptr(body, out, dst_root, dst_mid_off).expect("materialize dst mid");
                            let new_src = materialize_ptr(body, out, f.src_root, f.src_off).expect("materialize src mid");
                            let mid_len = new_value(
                                body,
                                out,
                                InstData::Iconst {
                                    ty: Type::Ptr,
                                    imm: u128::from(f.len),
                                },
                                Type::Ptr,
                            );
                            body.insts[inst] = InstData::Memcpy {
                                args: [new_dst, new_src, mid_len],
                            };
                            out.push(inst);
                            if tail > 0 {
                                let tail_off = head + f.len;
                                emit_small_copy(
                                    body,
                                    out,
                                    dst_root,
                                    dst_off + tail_off as i64,
                                    src_root,
                                    src_off + tail_off as i64,
                                    tail,
                                );
                            }
                            invalidate_facts(facts, &memory, dst_root, dst_off, Some(len));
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
                        invalidate_facts(facts, &memory, dst_root, dst_off, len_opt);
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
                        for &f in facts.iter() {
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
                            if let Some(new_addr) = materialize_ptr(body, out, f.src_root, new_off) {
                                let new_flags = MemFlags::aligned(new_align);
                                body.insts[inst] = InstData::Load {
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
                        invalidate_facts(facts, &memory, r, off, Some(size));
                        out.push(inst);
                    }
                    InstData::Memset { args } => {
                        let (r, off) = root_of(body, args[0], 0);
                        let len = iconst_of(body, args[2]).and_then(|l| u64::try_from(l).ok());
                        invalidate_facts(facts, &memory, r, off, len);
                        out.push(inst);
                    }
                    InstData::Memmove { args } => {
                        let (r, off) = root_of(body, args[0], 0);
                        let len = iconst_of(body, args[2]).and_then(|l| u64::try_from(l).ok());
                        invalidate_facts(facts, &memory, r, off, len);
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
                        invalidate_facts_call(facts, &memory);
                        invalidate_facts_call_args(facts, &memory, body, inst);
                        out.push(inst);
                    }
                    _ => {
                        out.push(inst);
                    }
                }
            }
            if block_changed {
                body.blocks[block].insts.clear();
                body.blocks[block].insts.extend_from_slice(out);
            }
            facts_out[block.index()].clear();
            facts_out[block.index()].extend_from_slice(facts);
        }
        changed
    })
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
        .and_then(|_| body.blocks[body.entry()].params.first().copied());
    let mut sret_write_only = caller_sret.is_some();
    if let Some(sret_val) = caller_sret {
        'scan_sret: for &block in &body.layout {
            for &inst in &body.blocks[block].insts {
                let data = body.insts[inst];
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
        for &inst in &body.blocks[block].insts {
            if let InstData::StackAddr { slot, offset } = body.insts[inst] {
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
        for &inst in &body.blocks[block].insts {
            body.for_each_arg(inst, |val| {
                let resolved = body.resolve(val);
                if let Some(cnt) = val_uses.get_mut(resolved.index()) {
                    *cnt = cnt.saturating_add(1);
                }
                if let Some(slot) = slot_of.get(val.index()).copied().flatten() {
                    slot_uses[slot as usize] = slot_uses[slot as usize].saturating_add(1);
                }
            });
            let data = body.insts[inst];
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
        let insts = body.blocks[block].insts.clone();
        let mut insertions: Vec<(Inst, Vec<Inst>)> = Vec::new();
        for (pos, &inst) in insts.iter().enumerate() {
            let (callee_id, args, invoke_info) = match body.insts[inst] {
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
            let tmp_info = body.slots[StackSlot::new(tmp_slot as usize)];
            if tmp_info.size == 0 || tmp_info.align > 8 {
                continue;
            }
            let (scan_block, scan_slice): (Block, Vec<Inst>) = if let Some((normal, _)) = invoke_info {
                let nb = body.block_call(normal).block;
                if single_pred.get(nb.index()).copied().flatten() != Some(block) {
                    continue;
                }
                (nb, body.blocks[nb].insts.clone())
            } else {
                (block, insts[pos + 1..].to_vec())
            };
            let mut copy_insts: Vec<Inst> = Vec::new();
            let mut target_root: Option<(Root, i64)> = None;
            let mut skipped_sret_stores: Vec<(i64, u32)> = Vec::new();
            if slot_uses[tmp_slot as usize] == 2 {
                for &later in &scan_slice {
                    let ldata = body.insts[later];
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
                    let ldata = body.insts[later];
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
                    let dst_info = body.slots[StackSlot::new(dst_slot as usize)];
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
                    body.insts[inst] = match invoke_info {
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
                    body.insts[inst] = match invoke_info {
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
            let old = std::mem::take(&mut body.blocks[block].insts);
            let mut next = Vec::with_capacity(old.len() + insertions.len());
            for i in old {
                if let Some((_, pre)) = insertions.iter().find(|(at, _)| *at == i) {
                    next.extend_from_slice(pre);
                }
                next.push(i);
            }
            body.blocks[block].insts = next;
        }
    }
    for (rem_block, rem_inst) in global_remove {
        body.blocks[rem_block].insts.retain(|&i| i != rem_inst);
    }
    changed
}

fn expand_memops(body: &mut Body, a: &Analysis, promotable: &[bool], scratch: &mut Vec<Inst>, memop_idx: &mut Vec<u32>) {
    memop_idx.clear();
    memop_idx.resize(body.insts.len(), u32::MAX);
    for (idx, memop) in a.memops.iter().enumerate() {
        let inst = match memop {
            MemOp::Copy { inst } | MemOp::Set { inst } => *inst,
        };
        memop_idx[inst.index()] = idx as u32;
    }
    let promoted_range = |pointer: Value, len: u32| -> Option<Vec<Field>> {
        let (slot, off) = a.addr_of(pointer)?;
        if !promotable[slot as usize] {
            return None;
        }
        tiles(&a.fields[slot as usize], off as u32, len)
    };
    for li in 0..body.layout.len() {
        let block = body.layout[li];
        let mut out = std::mem::take(&mut body.blocks[block].insts);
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
        body.blocks[block].insts = out;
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

#[allow(clippy::too_many_arguments)]
fn rename(
    body: &mut Body,
    cfg: &Cfg,
    a: &Analysis,
    var_entries: &[(u32, u32, usize)],
    slot_var_start: &[u32],
    slot_var_end: &[u32],
    var_types: &[Type],
    promotable: &[bool],
    drop_stack_addr: bool,
    sc: &mut RenameScratch,
) {
    let var_count = var_types.len();
    let block_count = body.blocks.len();
    let lookup = |body: &Body, addr: Value, offset: i32, access_size: u32| -> Option<(usize, u32)> {
        let (slot, off) = a.addr_of(addr)?;
        if !promotable[slot as usize] {
            return None;
        }
        let at = off + i64::from(offset);
        let _ = body;
        let s = slot as usize;
        let fields = &var_entries[slot_var_start[s] as usize..slot_var_end[s] as usize];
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
    sc.def_head.clear();
    sc.def_head.resize(var_count, u32::MAX);
    sc.def_last.clear();
    sc.def_last.resize(var_count, Block(u32::MAX));
    sc.def_next.clear();
    sc.def_blk.clear();
    sc.global.clear();
    sc.global.resize(var_count, false);
    sc.stored.clear();
    sc.stored.resize(var_count, false);
    sc.block_has_promoted.clear();
    sc.block_has_promoted.resize(block_count, false);
    sc.touched.clear();
    for block in &cfg.rpo {
        let bi = block.index();
        for var in sc.touched.drain(..) {
            sc.stored[var] = false;
        }
        for inst in &body.blocks[Block::new(bi)].insts {
            match body.insts[*inst] {
                InstData::Load { addr, offset, ty, .. } => {
                    if let Some((var, _)) = lookup(body, addr, offset, ty.bytes()) {
                        sc.block_has_promoted[bi] = true;
                        if !sc.stored[var] {
                            sc.global[var] = true;
                        }
                    }
                }
                InstData::Store { offset, args, .. } => {
                    let sz = body.value_type(args[0]).bytes();
                    if let Some((var, rel)) = lookup(body, args[1], offset, sz) {
                        sc.block_has_promoted[bi] = true;
                        let full_overwrite = rel == 0 && sz == var_types[var].bytes();
                        if !full_overwrite && !sc.stored[var] {
                            sc.global[var] = true;
                        }
                        if !sc.stored[var] {
                            sc.touched.push(var);
                        }
                        sc.stored[var] = true;
                        if sc.def_last[var] != *block {
                            sc.def_last[var] = *block;
                            let node = sc.def_blk.len() as u32;
                            sc.def_blk.push(*block);
                            sc.def_next.push(sc.def_head[var]);
                            sc.def_head[var] = node;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    if sc.params_at.len() < block_count {
        sc.params_at.resize_with(block_count, Vec::new);
        sc.param_values.resize_with(block_count, Vec::new);
    }
    for bi in sc.touched_param_blocks.drain(..) {
        sc.params_at[bi].clear();
        sc.param_values[bi].clear();
    }
    let entry = body.entry();
    let mut has_any_params = false;
    if cfg.rpo.len() > 1 && sc.global.iter().any(|&g| g) {
        let frontiers = cfg.frontiers();
        sc.placed.clear();
        sc.placed.resize(block_count, u32::MAX);
        sc.in_work.clear();
        sc.in_work.resize(block_count, u32::MAX);
        for var in 0..var_count {
            if !sc.global[var] {
                continue;
            }
            sc.work.clear();
            let mut cur = sc.def_head[var];
            while cur != u32::MAX {
                let b = sc.def_blk[cur as usize];
                sc.work.push(b);
                sc.in_work[b.index()] = var as u32;
                cur = sc.def_next[cur as usize];
            }
            while let Some(block) = sc.work.pop() {
                for frontier in &frontiers[block] {
                    let fi = frontier.index();
                    if sc.placed[fi] == var as u32 || *frontier == entry {
                        continue;
                    }
                    sc.placed[fi] = var as u32;
                    if sc.params_at[fi].is_empty() {
                        sc.touched_param_blocks.push(fi);
                    }
                    sc.params_at[fi].push(var);
                    has_any_params = true;
                    if sc.in_work[fi] != var as u32 {
                        sc.in_work[fi] = var as u32;
                        sc.work.push(*frontier);
                    }
                }
            }
        }
    }
    if has_any_params {
        for block in &cfg.rpo {
            let bi = block.index();
            for &var in &sc.params_at[bi] {
                let value = body.append_block_param(*block, var_types[var]);
                sc.param_values[bi].push(value);
            }
        }
    }
    let RenameScratch {
        block_has_promoted,
        params_at,
        param_values,
        repl,
        current,
        scratch,
        succ_calls,
        call_args_buf,
        stack,
        undo_log,
        undo_marks,
        ..
    } = sc;
    repl.reset(body);
    current.clear();
    {
        let insts = std::mem::take(&mut body.blocks[entry].insts);
        let mut out = Vec::with_capacity(insts.len() + var_count);
        for ty in var_types {
            current.push(zero(body, &mut out, *ty));
        }
        out.extend(insts);
        body.blocks[entry].insts = out;
    }
    stack.clear();
    stack.push((entry, false));
    undo_log.clear();
    undo_marks.clear();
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
                let len = body.blocks[Block::new(bi)].insts.len();
                for i in 0..len {
                    let inst = body.blocks[Block::new(bi)].insts[i];
                    repl.rewrite_inst(body, inst);
                }
            }
        } else {
            let mut out = std::mem::take(&mut body.blocks[Block::new(bi)].insts);
            scratch.clear();
            scratch.extend_from_slice(&out);
            out.clear();
            for inst in scratch.iter().copied() {
                if has_repl {
                    repl.rewrite_inst(body, inst);
                }
                match body.insts[inst] {
                    InstData::StackAddr { slot, .. } if drop_stack_addr && promotable[slot.0 as usize] => {
                        continue;
                    }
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
            body.blocks[Block::new(bi)].insts = out;
        }
        if has_any_params && let Some(term) = body.terminator(block) {
            succ_calls.clear();
            crate::cfg::for_each_successor(body, term, |call| succ_calls.push(call));
            succ_calls.sort_unstable_by_key(|c| c.0);
            succ_calls.dedup();
            for &call in succ_calls.iter() {
                let target = body.block_calls[call].block;
                let target_params = &params_at[target.index()];
                if target_params.is_empty() {
                    continue;
                }
                call_args_buf.clear();
                call_args_buf.extend_from_slice(body.block_call_args(call));
                for &var in target_params {
                    call_args_buf.push(current[var]);
                }
                let list = body.make_list(call_args_buf);
                body.block_calls[call].args = list;
            }
        }
        stack.push((block, true));
        for child in cfg.children(block).iter().rev() {
            stack.push((*child, false));
        }
    }
}

fn unify(body: &Body, a: &mut Analysis, field_buf: &mut Vec<Field>) {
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
            grew |= adopt(body, a, s1, d, s2, s, n, field_buf);
            grew |= adopt(body, a, s2, s, s1, d, n, field_buf);
        }
        if !grew {
            break;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn adopt(body: &Body, a: &mut Analysis, to: u32, at: u32, from: u32, start: u32, len: u32, incoming: &mut Vec<Field>) -> bool {
    let fits = |slot: u32, offset: u32| u64::from(offset) + u64::from(len) <= u64::from(body.slots[StackSlot::new(slot as usize)].size);
    if a.escaped[to as usize] || !fits(to, at) || !fits(from, start) {
        return false;
    }
    let end = start + len;
    incoming.clear();
    for field in &a.fields[from as usize] {
        if field.offset >= start && field.offset + field.size <= end {
            incoming.push(Field {
                offset: field.offset - start + at,
                stored: false,
                ..*field
            });
        }
    }
    let fields = &mut a.fields[to as usize];
    let before = fields.len();
    for &field in incoming.iter() {
        if let Some(known) = fields
            .iter_mut()
            .find(|known| known.offset == field.offset && known.size == field.size)
        {
            if field.ty == Type::Ptr {
                known.ty = Type::Ptr;
            }
        } else {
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

fn mark_stored(body: &Body, a: &mut Analysis, promotable: &[bool], field_buf: &mut Vec<Field>) {
    let promoted = |a: &Analysis, pointer: Value| -> Option<(u32, u32)> {
        let (slot, off) = a.addr_of(pointer)?;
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
            field_buf.clear();
            field_buf.extend_from_slice(&a.fields[s2 as usize]);
            for &source in field_buf.iter() {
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

    if !body.slots.iter().any(|s| s.size >= MIN_BYTES) {
        return false;
    }
    let mut has_large_memcpy = false;
    'scan_mc: for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            if let InstData::Memcpy { args: [_, _, len_val] } = body.insts[inst]
                && iconst_of(body, len_val).is_some_and(|l| l >= u128::from(MIN_BYTES))
            {
                has_large_memcpy = true;
                break 'scan_mc;
            }
        }
    }
    if !has_large_memcpy {
        return false;
    }

    let caller_sret: Option<Value> = module
        .func(func)
        .sig
        .params
        .first()
        .filter(|p| matches!(p.kind, ParamKind::Sret))
        .and_then(|_| body.blocks[body.entry()].params.first().copied())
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
            for inst_i in 0..body.blocks[block].insts.len() {
                let inst = body.blocks[block].insts[inst_i];
                let data = body.insts[inst];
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
            match body.insts[inst] {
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
            dst_off: i32,
        }

        let mut candidate: Option<Candidate> = None;

        'scan: for &block in &body.layout {
            let insts_len = body.blocks[block].insts.len();
            for inst_pos in 0..insts_len {
                let inst = body.blocks[block].insts[inst_pos];
                let InstData::Memcpy {
                    args: [dst_ptr, src_ptr, len_val],
                } = body.insts[inst]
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

                let src_info = body.slots[StackSlot::new(src_slot as usize)];
                if src_info.size != len_u32 {
                    continue;
                }

                let (dst_root, dst_off) = root_of(body, dst_ptr, 0);
                let Ok(dst_off) = i32::try_from(dst_off) else {
                    continue;
                };
                if dst_off < 0 || dst_off.unsigned_abs() % src_info.align.max(1) != 0 {
                    continue;
                }

                let (is_slot_dst, dst_slot_id) = match dst_root {
                    Root::Slot(ds) if ds != src_slot => {
                        if escaped[ds as usize] {
                            continue;
                        }
                        if u64::from(body.slots[StackSlot::new(ds as usize)].size)
                            < u64::from(src_info.size) + u64::from(dst_off.unsigned_abs())
                        {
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
                        for &ij in &body.blocks[b].insts {
                            if let InstData::StackAddr { slot: ss, offset } = body.insts[ij]
                                && ss.0 == src_slot
                                && offset < 0
                            {
                                bad_offset = true;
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
                let mut src_reach = vec![false; n_blocks];
                let mut src_stack: Vec<usize> = Vec::new();
                'src_check: for &b in &body.layout {
                    let b_insts = &body.blocks[b].insts;
                    for (p, &ij) in b_insts.iter().enumerate() {
                        if ij == inst {
                            continue;
                        }
                        if !inst_mem_uses_root(ij, src_target) {
                            continue;
                        }
                        for &s in &succ_lists[b.index()] {
                            if !src_reach[s] {
                                src_reach[s] = true;
                                src_stack.push(s);
                            }
                        }
                        if !is_slot_dst
                            && let InstData::Invoke { cleanup, .. } = body.insts[ij]
                            && cleanup_reaches_return(body, body.block_call(cleanup).block)
                        {
                            src_safe = false;
                            break 'src_check;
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
                while let Some(b) = src_stack.pop() {
                    for &s in &succ_lists[b] {
                        if !src_reach[s] {
                            src_reach[s] = true;
                            src_stack.push(s);
                        }
                    }
                }
                let sibling_ok = |b: usize| !src_reach[b] || armed(Canary::OptCoalesceIgnoresSourceReach);

                let dst_target = if is_slot_dst {
                    Root::Slot(dst_slot_id)
                } else {
                    Root::Value(usable_sret.unwrap())
                };
                let mut dst_safe = true;
                'dst_check: for &b in &body.layout {
                    let b_insts = &body.blocks[b].insts;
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
                        } else if bwd_reachable[b.index()] || (!fwd_reachable[b.index()] && !sibling_ok(b.index())) {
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
                    dst_off: if armed(Canary::OptCoalesceDropsDestOffset) { 0 } else { dst_off },
                });
                break 'scan;
            }
        }

        let Some(cand) = candidate else {
            break;
        };

        if cand.is_slot_dst {
            for &blk in &body.layout {
                for &i in &body.blocks[blk].insts {
                    if let InstData::StackAddr {
                        slot: ref mut ss,
                        ref mut offset,
                    } = body.insts[i]
                        && ss.0 == cand.src_slot
                    {
                        *ss = StackSlot(cand.dst_slot);
                        *offset += cand.dst_off;
                    }
                }
            }
            body.slots[StackSlot(cand.dst_slot)].align = body.slots[StackSlot(cand.dst_slot)].align.max(cand.src_align);
        } else if let Some(sret_val) = usable_sret {
            let mut sret_rewrites: Vec<(Block, Inst, i32)> = Vec::new();
            for &blk in &body.layout {
                for &i in &body.blocks[blk].insts {
                    if let InstData::StackAddr { slot: ss, offset: soff } = body.insts[i]
                        && ss.0 == cand.src_slot
                    {
                        sret_rewrites.push((blk, i, soff + cand.dst_off));
                    }
                }
            }
            let mut replacements: Vec<(Block, Inst, Vec<Inst>)> = Vec::new();
            for (blk, inst_id, soff) in sret_rewrites {
                let res = body.inst_results(inst_id)[0];
                if soff == 0 {
                    body.values[res].def = nanorust_ir::ValueDef::Alias(sret_val);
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
                    body.values[res].def = nanorust_ir::ValueDef::Alias(new_ptr);
                    replacements.push((blk, inst_id, pre));
                }
            }
            for (blk, old_inst, pre_insts) in replacements {
                let old = std::mem::take(&mut body.blocks[blk].insts);
                let mut next = Vec::with_capacity(old.len() + pre_insts.len());
                for oi in old {
                    if oi == old_inst {
                        next.extend_from_slice(&pre_insts);
                    } else {
                        next.push(oi);
                    }
                }
                body.blocks[blk].insts = next;
            }
            body.resolve_aliases_with_scratch(&mut scratch_resolved);
        }

        body.blocks[cand.memcpy_block].insts.retain(|&i| i != cand.memcpy_inst);
        changed = true;
    }

    changed
}
