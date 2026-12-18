use crate::cfg::Cfg;
use crate::fold::{eval_icmp, invert_cond, swap_cond};
use crate::util::{Repl, def_data, iconst, iconst_of, remove_unreachable};
use nanorust_ir::{BinaryOp, Block, BlockCall, Body, CastOp, Inst, InstData, IntCC, OverflowOp, Type, UnaryOp, Value, ValueDef};
use nanorust_sim_core::{Canary, armed};
use std::cell::RefCell;

const FACTS_MAX: usize = 384;
const TRANSITIVE_FACTS_MAX: usize = 320;
const DIFF_HOPS_MAX: usize = 16;

fn mask_covering(value: u128) -> u128 {
    if value == 0 {
        return 0;
    }
    let bits = 128 - value.leading_zeros();
    if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 }
}

#[derive(Clone, Copy)]
struct Fact {
    a: Value,
    b: Value,
    cond: IntCC,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Range {
    lo: u128,
    hi: u128,
}

impl Range {
    fn full(ty: Type) -> Self {
        Self {
            lo: 0,
            hi: if ty.is_int() { ty.mask() } else { u128::MAX },
        }
    }

    fn intersect(self, other: Self) -> Self {
        Self {
            lo: self.lo.max(other.lo),
            hi: self.hi.min(other.hi),
        }
    }

    fn is_valid(self) -> bool {
        self.lo <= self.hi
    }
}

fn implies(known: IntCC, query: IntCC) -> Option<bool> {
    use IntCC::*;
    let holds = |k: IntCC, q: IntCC| -> bool {
        matches!(
            (k, q),
            (Eq, Eq | Sle | Sge | Ule | Uge)
                | (Ne, Ne)
                | (Slt, Slt | Sle | Ne)
                | (Sle, Sle)
                | (Sgt, Sgt | Sge | Ne)
                | (Sge, Sge)
                | (Ult, Ult | Ule | Ne)
                | (Ule, Ule)
                | (Ugt, Ugt | Uge | Ne)
                | (Uge, Uge)
        )
    };
    if holds(known, query) {
        return Some(true);
    }
    if holds(known, invert_cond(query)) {
        return Some(false);
    }
    None
}

fn eval_range_icmp(ty: Type, cond: IntCC, a: Range, b: Range) -> Option<bool> {
    if !a.is_valid() || !b.is_valid() || !ty.is_int() {
        return None;
    }
    match cond {
        IntCC::Ult => {
            if a.hi < b.lo {
                return Some(true);
            }
            if a.lo >= b.hi {
                return Some(false);
            }
        }
        IntCC::Ule => {
            if a.hi <= b.lo {
                return Some(true);
            }
            if a.lo > b.hi {
                return Some(false);
            }
        }
        IntCC::Ugt => {
            if a.lo > b.hi {
                return Some(true);
            }
            if a.hi <= b.lo {
                return Some(false);
            }
        }
        IntCC::Uge => {
            if a.lo >= b.hi {
                return Some(true);
            }
            if a.hi < b.lo {
                return Some(false);
            }
        }
        IntCC::Eq => {
            if a.hi < b.lo || b.hi < a.lo {
                return Some(false);
            }
            if a.lo == a.hi && b.lo == b.hi && a.lo == b.lo {
                return Some(true);
            }
        }
        IntCC::Ne => {
            if a.hi < b.lo || b.hi < a.lo {
                return Some(true);
            }
            if a.lo == a.hi && b.lo == b.hi && a.lo == b.lo {
                return Some(false);
            }
        }
        IntCC::Slt | IntCC::Sle | IntCC::Sgt | IntCC::Sge => {
            let smax = ty.mask() >> 1;
            if a.hi <= smax && b.hi <= smax {
                let ucond = match cond {
                    IntCC::Slt => IntCC::Ult,
                    IntCC::Sle => IntCC::Ule,
                    IntCC::Sgt => IntCC::Ugt,
                    IntCC::Sge => IntCC::Uge,
                    _ => unreachable!(),
                };
                return eval_range_icmp(ty, ucond, a, b);
            }
            if a.hi <= smax && b.lo > smax {
                return Some(matches!(cond, IntCC::Sgt | IntCC::Sge));
            }
            if b.hi <= smax && a.lo > smax {
                return Some(matches!(cond, IntCC::Slt | IntCC::Sle));
            }
        }
    }
    None
}

struct Facts {
    list: Vec<Fact>,
    sub_facts: usize,
    add_eq: Vec<(Value, Value, u128)>,
    gap_le: Vec<(Value, Value, u128)>,
    flags: Vec<Option<bool>>,
    flag_trail: Vec<(usize, Option<bool>)>,
    nonzero: Vec<bool>,
    nonzero_trail: Vec<usize>,
    ranges: Vec<Option<Range>>,
    range_trail: Vec<(usize, Option<Range>)>,
}

impl Facts {
    fn new(values_len: usize) -> Self {
        Self {
            list: Vec::new(),
            sub_facts: 0,
            add_eq: Vec::new(),
            gap_le: Vec::new(),
            flags: vec![None; values_len],
            flag_trail: Vec::new(),
            nonzero: vec![false; values_len],
            nonzero_trail: Vec::new(),
            ranges: vec![None; values_len],
            range_trail: Vec::new(),
        }
    }

    fn reset(&mut self, values_len: usize) {
        self.list.clear();
        self.sub_facts = 0;
        self.add_eq.clear();
        self.gap_le.clear();
        self.flags.clear();
        self.flags.resize(values_len, None);
        self.flag_trail.clear();
        self.nonzero.clear();
        self.nonzero.resize(values_len, false);
        self.nonzero_trail.clear();
        self.ranges.clear();
        self.ranges.resize(values_len, None);
        self.range_trail.clear();
    }

    fn mark(&self) -> (usize, usize, usize, usize, usize, usize, usize) {
        (
            self.list.len(),
            self.sub_facts,
            self.add_eq.len(),
            self.gap_le.len(),
            self.flag_trail.len(),
            self.nonzero_trail.len(),
            self.range_trail.len(),
        )
    }

    fn restore(&mut self, mark: (usize, usize, usize, usize, usize, usize, usize)) {
        let (list, sub_facts, add_eq, gap_le, flags, nonzero, trail) = mark;
        self.list.truncate(list);
        self.sub_facts = sub_facts;
        self.add_eq.truncate(add_eq);
        self.gap_le.truncate(gap_le);
        while self.flag_trail.len() > flags {
            let (idx, prev) = self.flag_trail.pop().expect("flag trail");
            self.flags[idx] = prev;
        }
        while self.nonzero_trail.len() > nonzero {
            let idx = self.nonzero_trail.pop().expect("nonzero trail");
            self.nonzero[idx] = false;
        }
        while self.range_trail.len() > trail {
            let (idx, prev) = self.range_trail.pop().expect("trail");
            self.ranges[idx] = prev;
        }
    }

    fn is_add_eq(&self, sum: Value, base: Value, step: u128) -> bool {
        self.add_eq.iter().rev().any(|&(s, b, k)| s == sum && b == base && k == step)
    }

    fn push_gap_le(&mut self, a: Value, b: Value, k: u128) {
        if k > 0 && self.gap_le.len() < FACTS_MAX {
            self.gap_le.push((a, b, k));
        }
    }

    fn known_ule_direct(&self, x: Value, y: Value) -> bool {
        if x == y {
            return true;
        }
        for fact in self.list.iter().rev() {
            if (fact.a == x && fact.b == y && matches!(fact.cond, IntCC::Ule | IntCC::Ult | IntCC::Eq))
                || (fact.b == x && fact.a == y && matches!(fact.cond, IntCC::Uge | IntCC::Ugt | IntCC::Eq))
            {
                return true;
            }
        }
        false
    }

    fn push_fact(&mut self, body: &Body, fact: Fact) {
        if self.list.len() >= FACTS_MAX {
            return;
        }
        if matches!(def_data(body, fact.a), Some(InstData::Binary { op: BinaryOp::Isub, .. }))
            || matches!(def_data(body, fact.b), Some(InstData::Binary { op: BinaryOp::Isub, .. }))
        {
            self.sub_facts += 1;
        }
        self.list.push(fact);
    }

    fn set_flag(&mut self, value: Value, truth: bool) {
        let idx = value.index();
        if idx < self.flags.len() {
            let prev = self.flags[idx];
            if prev != Some(truth) {
                self.flag_trail.push((idx, prev));
                self.flags[idx] = Some(truth);
            }
        }
    }

    fn ruled_out_const(&self, body: &Body, value: Value, k: u128) -> bool {
        if k == 0 && self.is_nonzero(value) {
            return true;
        }
        for fact in self.list.iter().rev() {
            if fact.cond == IntCC::Ne {
                if fact.a == value && iconst_of(body, fact.b) == Some(k) {
                    return true;
                }
                if fact.b == value && iconst_of(body, fact.a) == Some(k) {
                    return true;
                }
            }
        }
        false
    }

    fn mark_nonzero(&mut self, value: Value) {
        let idx = value.index();
        if idx < self.nonzero.len() && !self.nonzero[idx] {
            self.nonzero[idx] = true;
            self.nonzero_trail.push(idx);
        }
    }

    fn mark_nonzero_deep(&mut self, body: &Body, mut value: Value) {
        for _ in 0..4 {
            value = body.resolve(value);
            self.mark_nonzero(value);
            match def_data(body, value) {
                Some(InstData::Cast { op: CastOp::Zext, arg, .. }) => {
                    value = arg;
                }
                Some(InstData::Cast {
                    op: CastOp::Bitcast,
                    to,
                    arg,
                }) if to.bits() == body.value_type(arg).bits() && to.is_int() && body.value_type(arg).is_int() => {
                    value = arg;
                }
                _ => break,
            }
        }
    }

    fn stored_range(&self, body: &Body, value: Value) -> Range {
        let ty = body.value_type(value);
        let full = Range::full(ty);
        match self.ranges.get(value.index()).copied().flatten() {
            Some(r) => r.intersect(full),
            None => full,
        }
    }

    fn narrow(&mut self, body: &Body, value: Value, bound: Range) {
        let ty = body.value_type(value);
        if !ty.is_int() {
            return;
        }
        let idx = value.index();
        if idx >= self.ranges.len() {
            self.ranges.resize(idx + 1, None);
        }
        let prev = self.ranges[idx];
        let base = prev.unwrap_or_else(|| Range::full(ty));
        let next = base.intersect(bound);
        if next != base {
            self.range_trail.push((idx, prev));
            self.ranges[idx] = Some(next);
        }
    }

    fn narrow_cmp(&mut self, body: &Body, value: Value, cond: IntCC, k: u128) {
        let ty = body.value_type(value);
        if !ty.is_int() {
            return;
        }
        let mask = ty.mask();
        let k = k & mask;
        let cur = self.stored_range(body, value);
        let smax = mask >> 1;
        let next = match cond {
            IntCC::Eq => Range { lo: k, hi: k },
            IntCC::Ne => {
                let mut r = cur;
                if r.lo == k && k < mask {
                    r.lo = k + 1;
                }
                if r.hi == k && k > 0 {
                    r.hi = k - 1;
                }
                r
            }
            IntCC::Ult => {
                if k == 0 {
                    Range { lo: 1, hi: 0 }
                } else {
                    Range { lo: 0, hi: k - 1 }
                }
            }
            IntCC::Ule => Range { lo: 0, hi: k },
            IntCC::Ugt => {
                if k == mask {
                    Range { lo: 1, hi: 0 }
                } else {
                    Range { lo: k + 1, hi: mask }
                }
            }
            IntCC::Uge => Range { lo: k, hi: mask },
            IntCC::Sge if k == 0 => Range { lo: 0, hi: smax },
            IntCC::Sgt if k == 0 => Range { lo: 1, hi: smax },
            IntCC::Slt if cur.hi <= smax && k <= smax => {
                if k == 0 {
                    Range { lo: 1, hi: 0 }
                } else {
                    Range { lo: 0, hi: k - 1 }
                }
            }
            IntCC::Sle if cur.hi <= smax && k <= smax => Range { lo: 0, hi: k },
            IntCC::Sgt if cur.hi <= smax && k < smax => Range { lo: k + 1, hi: smax },
            IntCC::Sge if cur.hi <= smax && k <= smax => Range { lo: k, hi: smax },
            _ => return,
        };
        self.narrow(body, value, next);
        if let Some(InstData::Cast {
            op: CastOp::Bitcast,
            to: cty,
            arg: inner,
        }) = def_data(body, value)
            && cty.bits() == body.value_type(inner).bits()
            && cty.is_int()
            && body.value_type(inner).is_int()
            && next.is_valid()
        {
            self.narrow(body, inner, next);
        } else if let Some(InstData::Cast {
            op: CastOp::Zext,
            arg: inner,
            ..
        }) = def_data(body, value)
        {
            let inner_ty = body.value_type(inner);
            if inner_ty.is_int() {
                let imask = inner_ty.mask();
                let lo = next.lo.min(imask);
                let hi = next.hi.min(imask);
                if next.lo <= imask && next.is_valid() {
                    self.narrow(body, inner, Range { lo, hi });
                }
            }
        } else if next.is_valid() {
            match def_data(body, value) {
                Some(InstData::Binary { op: BinaryOp::Iadd, args }) => {
                    let pair = if let Some(c) = iconst_of(body, args[1]) {
                        Some((args[0], c & mask))
                    } else {
                        iconst_of(body, args[0]).map(|c| (args[1], c & mask))
                    };
                    if let Some((x, c)) = pair {
                        let x_lo = next.lo.wrapping_sub(c) & mask;
                        let x_hi = next.hi.wrapping_sub(c) & mask;
                        if x_lo <= x_hi {
                            self.narrow(body, x, Range { lo: x_lo, hi: x_hi });
                        }
                    }
                }
                Some(InstData::Binary { op: BinaryOp::Isub, args }) => {
                    if let Some(c) = iconst_of(body, args[1]) {
                        let c = c & mask;
                        let x_lo = next.lo.wrapping_add(c) & mask;
                        let x_hi = next.hi.wrapping_add(c) & mask;
                        if x_lo <= x_hi {
                            self.narrow(body, args[0], Range { lo: x_lo, hi: x_hi });
                        }
                    } else if let Some(c) = iconst_of(body, args[0]) {
                        let c = c & mask;
                        let x_lo = c.wrapping_sub(next.hi) & mask;
                        let x_hi = c.wrapping_sub(next.lo) & mask;
                        if x_lo <= x_hi {
                            self.narrow(body, args[1], Range { lo: x_lo, hi: x_hi });
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn exact_const(&self, body: &Body, value: Value) -> Option<u128> {
        if let Some(imm) = iconst_of(body, value) {
            return Some(imm);
        }
        let ty = body.value_type(value);
        if !ty.is_int() || ty == Type::Ptr {
            return None;
        }
        let r = self.eval_range(body, value, 0);
        if r.is_valid() && r.lo == r.hi { Some(r.lo) } else { None }
    }

    fn eval_range(&self, body: &Body, value: Value, depth: u32) -> Range {
        let value = body.resolve(value);
        let ty = body.value_type(value);
        if !ty.is_int() {
            return Range::full(ty);
        }
        let mask = ty.mask();
        if let Some(imm) = iconst_of(body, value) {
            let v = imm & mask;
            return Range { lo: v, hi: v };
        }
        let mut r = self.stored_range(body, value);
        if self.is_nonzero(value) && r.lo == 0 {
            r.lo = 1;
        }
        if depth >= 6 || !r.is_valid() {
            return r;
        }
        let Some(data) = def_data(body, value) else {
            return r;
        };
        let derived = match data {
            InstData::Icmp { .. } | InstData::Fcmp { .. } => Range { lo: 0, hi: 1 },
            InstData::Unary {
                op: UnaryOp::Clz | UnaryOp::Ctz | UnaryOp::Popcnt,
                ..
            } => Range {
                lo: 0,
                hi: u128::from(ty.bits()),
            },
            InstData::Cast { op: CastOp::Zext, arg, .. } => {
                let from = body.value_type(arg);
                if from.is_int() {
                    let inner = self.eval_range(body, arg, depth + 1);
                    let fm = from.mask();
                    Range {
                        lo: inner.lo.min(fm),
                        hi: inner.hi.min(fm),
                    }
                } else {
                    Range::full(ty)
                }
            }
            InstData::Cast {
                op: CastOp::Bitcast, arg, ..
            } if body.value_type(arg).is_int() => self.eval_range(body, arg, depth + 1),
            InstData::Cast {
                op: CastOp::Trunc, arg, ..
            } if body.value_type(arg).is_int() => {
                let inner = self.eval_range(body, arg, depth + 1);
                if inner.hi <= mask { inner } else { Range::full(ty) }
            }
            InstData::Binary { op: BinaryOp::Band, args } => {
                let ra = self.eval_range(body, args[0], depth + 1);
                let rb = self.eval_range(body, args[1], depth + 1);
                let mut lo = 0u128;
                if self.is_nonzero(value)
                    && let Some(m) = iconst_of(body, args[1]).or_else(|| iconst_of(body, args[0]))
                {
                    let km = m & mask;
                    if km != 0 {
                        let tz = km.trailing_zeros();
                        if tz < ty.bits() {
                            lo = 1u128 << tz;
                        }
                    }
                }
                Range { lo, hi: ra.hi.min(rb.hi) }
            }
            InstData::Binary { op: BinaryOp::Bor, args } => {
                let ra = self.eval_range(body, args[0], depth + 1);
                let rb = self.eval_range(body, args[1], depth + 1);
                Range {
                    lo: ra.lo.max(rb.lo),
                    hi: mask_covering(ra.hi | rb.hi) & mask,
                }
            }
            InstData::Binary { op: BinaryOp::Bxor, args } => {
                let ra = self.eval_range(body, args[0], depth + 1);
                let rb = self.eval_range(body, args[1], depth + 1);
                Range {
                    lo: 0,
                    hi: mask_covering(ra.hi | rb.hi) & mask,
                }
            }
            InstData::Binary { op: BinaryOp::Ushr, args } => {
                if let Some(k) = iconst_of(body, args[1]) {
                    let shift = ((k & body.value_type(args[1]).mask()) % u128::from(ty.bits())) as u32;
                    let ra = self.eval_range(body, args[0], depth + 1);
                    Range {
                        lo: ra.lo >> shift,
                        hi: ra.hi >> shift,
                    }
                } else {
                    Range::full(ty)
                }
            }
            InstData::Binary { op: BinaryOp::Ishl, args } => {
                if let Some(k) = iconst_of(body, args[1]) {
                    let shift = ((k & body.value_type(args[1]).mask()) % u128::from(ty.bits())) as u32;
                    let ra = self.eval_range(body, args[0], depth + 1);
                    if ra.is_valid() && ra.hi <= (mask >> shift) {
                        Range {
                            lo: (ra.lo << shift) & mask,
                            hi: (ra.hi << shift) & mask,
                        }
                    } else {
                        Range::full(ty)
                    }
                } else {
                    Range::full(ty)
                }
            }
            InstData::Binary { op: BinaryOp::Imul, args } => {
                let (other, k) = if let Some(k) = iconst_of(body, args[1]) {
                    (args[0], Some(k & mask))
                } else if let Some(k) = iconst_of(body, args[0]) {
                    (args[1], Some(k & mask))
                } else {
                    (args[0], None)
                };
                if let Some(k) = k {
                    if let Some(limit) = mask.checked_div(k) {
                        let ra = self.eval_range(body, other, depth + 1);
                        if ra.is_valid() && ra.hi <= limit {
                            Range {
                                lo: ra.lo * k,
                                hi: ra.hi * k,
                            }
                        } else {
                            Range::full(ty)
                        }
                    } else {
                        Range { lo: 0, hi: 0 }
                    }
                } else {
                    Range::full(ty)
                }
            }
            InstData::Binary { op: BinaryOp::Udiv, args } => {
                let ra = self.eval_range(body, args[0], depth + 1);
                let rb = self.eval_range(body, args[1], depth + 1);
                if rb.is_valid() && rb.lo > 0 {
                    Range {
                        lo: ra.lo / rb.hi.max(1),
                        hi: ra.hi / rb.lo,
                    }
                } else {
                    Range { lo: 0, hi: ra.hi }
                }
            }
            InstData::Binary { op: BinaryOp::Urem, args } => {
                let ra = self.eval_range(body, args[0], depth + 1);
                let rb = self.eval_range(body, args[1], depth + 1);
                if rb.hi > 0 {
                    Range {
                        lo: 0,
                        hi: ra.hi.min(rb.hi - 1),
                    }
                } else {
                    Range::full(ty)
                }
            }
            InstData::Binary { op: BinaryOp::Iadd, args } => {
                if let Some(k) = iconst_of(body, args[1]) {
                    let ra = self.eval_range(body, args[0], depth + 1);
                    let k = k & mask;
                    let neg_k = 0u128.wrapping_sub(k) & mask;
                    if ra.is_valid() && ra.hi <= mask - k {
                        Range {
                            lo: ra.lo + k,
                            hi: ra.hi + k,
                        }
                    } else if ra.is_valid() && neg_k > 0 && ra.lo >= neg_k {
                        Range {
                            lo: ra.lo - neg_k,
                            hi: ra.hi - neg_k,
                        }
                    } else {
                        Range::full(ty)
                    }
                } else {
                    let ra = self.eval_range(body, args[0], depth + 1);
                    let rb = self.eval_range(body, args[1], depth + 1);
                    if ra.is_valid() && rb.is_valid() && ra.hi <= mask.saturating_sub(rb.hi) {
                        Range {
                            lo: ra.lo + rb.lo,
                            hi: ra.hi + rb.hi,
                        }
                    } else {
                        Range::full(ty)
                    }
                }
            }
            InstData::Binary { op: BinaryOp::Isub, args } => {
                let ra = self.eval_range(body, args[0], depth + 1);
                let rb = self.eval_range(body, args[1], depth + 1);
                let mut out = if ra.is_valid() && rb.is_valid() && ra.lo >= rb.hi {
                    Range {
                        lo: ra.lo - rb.hi,
                        hi: ra.hi - rb.lo,
                    }
                } else {
                    Range::full(ty)
                };
                if !self.gap_le.is_empty() {
                    let a0 = body.resolve(args[0]);
                    let a1 = body.resolve(args[1]);
                    let mut lo = out.lo;
                    for &(gx, glimit, gk) in self.gap_le.iter().rev() {
                        if gx == a1 && (glimit == a0 || self.known_ule_direct(glimit, a0)) {
                            lo = lo.max(gk);
                        }
                    }
                    if lo <= out.hi {
                        out.lo = lo;
                    }
                }
                out
            }
            InstData::Select { args } => {
                let rt = self.eval_range(body, args[1], depth + 1);
                let rf = self.eval_range(body, args[2], depth + 1);
                if rt.is_valid() && rf.is_valid() {
                    if let Some(InstData::Icmp { cond: cc, args: cmp }) = def_data(body, args[0]) {
                        let (t, f) = (args[1], args[2]);
                        let is_umin = (matches!(cc, IntCC::Ult | IntCC::Ule) && cmp[0] == t && cmp[1] == f)
                            || (matches!(cc, IntCC::Ugt | IntCC::Uge) && cmp[0] == f && cmp[1] == t);
                        let is_umax = (matches!(cc, IntCC::Ugt | IntCC::Uge) && cmp[0] == t && cmp[1] == f)
                            || (matches!(cc, IntCC::Ult | IntCC::Ule) && cmp[0] == f && cmp[1] == t);
                        if is_umin {
                            Range {
                                lo: rt.lo.min(rf.lo),
                                hi: rt.hi.min(rf.hi),
                            }
                        } else if is_umax {
                            Range {
                                lo: rt.lo.max(rf.lo),
                                hi: rt.hi.max(rf.hi),
                            }
                        } else {
                            Range {
                                lo: rt.lo.min(rf.lo),
                                hi: rt.hi.max(rf.hi),
                            }
                        }
                    } else {
                        Range {
                            lo: rt.lo.min(rf.lo),
                            hi: rt.hi.max(rf.hi),
                        }
                    }
                } else {
                    Range::full(ty)
                }
            }
            _ => Range::full(ty),
        };
        r.intersect(derived)
    }

    fn is_nonzero(&self, value: Value) -> bool {
        self.nonzero.get(value.index()).copied().unwrap_or(false)
    }

    fn stack_base_offset(body: &Body, mut v: Value) -> Option<(u32, i128)> {
        let mut const_off = 0i128;
        for _ in 0..4 {
            v = body.resolve(v);
            match def_data(body, v)? {
                InstData::StackAddr { slot, offset } => {
                    return Some((slot.0, const_off.checked_add(i128::from(offset))?));
                }
                InstData::Cast {
                    op: CastOp::Bitcast, arg, ..
                } => {
                    v = arg;
                }
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [x, y],
                } => {
                    if let Some(k) = iconst_of(body, y) {
                        const_off = const_off.checked_add(i128::from(k as i64))?;
                        v = x;
                    } else {
                        let k = iconst_of(body, x)?;
                        const_off = const_off.checked_add(i128::from(k as i64))?;
                        v = y;
                    }
                }
                _ => return None,
            }
        }
        None
    }

    fn is_nonnull_stack_ptr(&self, body: &Body, v: Value) -> bool {
        let mut cur = body.resolve(v);
        for _ in 0..2 {
            if let Some(InstData::Cast {
                op: CastOp::Bitcast, arg, ..
            }) = def_data(body, cur)
            {
                cur = body.resolve(arg);
            } else {
                break;
            }
        }
        if let Some(InstData::Select { args }) = def_data(body, cur) {
            let t_ok = self.is_nonzero(args[1]) || Self::stack_base_offset(body, args[1]).is_some();
            let f_ok = self.is_nonzero(args[2]) || Self::stack_base_offset(body, args[2]).is_some();
            if t_ok && f_ok {
                return true;
            }
        }
        if let Some((slot, off)) = Self::stack_base_offset(body, cur) {
            let sz = body.slots[slot as usize].size;
            return sz > 0 && off >= 0 && (off as u128) <= u128::from(sz);
        }
        if let Some(InstData::Binary {
            op: BinaryOp::Iadd,
            args: [x, y],
        }) = def_data(body, cur)
        {
            for (base_cand, off_cand) in [(x, y), (y, x)] {
                if let Some((slot, base_off)) = Self::stack_base_offset(body, base_cand) {
                    let sz = body.slots[slot as usize].size;
                    if sz > 0 && base_off >= 0 {
                        let r = self.eval_range(body, off_cand, 0);
                        if r.is_valid()
                            && let Some(end) = (base_off as u128).checked_add(r.hi)
                            && end <= u128::from(sz)
                        {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    fn bfs_le(&self, start: Value, target: Value) -> Option<bool> {
        const BFS_MAX_NODES: usize = 48;
        const BFS_MAX_DEPTH: u8 = 16;
        let step_from = |f: &Fact, src: Value| -> Option<(Value, bool)> {
            match f.cond {
                IntCC::Ult if f.a == src => Some((f.b, true)),
                IntCC::Ule if f.a == src => Some((f.b, false)),
                IntCC::Ugt if f.b == src => Some((f.a, true)),
                IntCC::Uge if f.b == src => Some((f.a, false)),
                IntCC::Eq if f.a == src => Some((f.b, false)),
                IntCC::Eq if f.b == src => Some((f.a, false)),
                _ => None,
            }
        };
        let mut nodes: [(Value, bool, u8); BFS_MAX_NODES] = [(start, false, 0); BFS_MAX_NODES];
        let mut len = 1usize;
        let mut head = 0usize;
        let mut found: Option<bool> = None;
        while head < len {
            let (cur, cur_strict, depth) = nodes[head];
            head += 1;
            if depth >= BFS_MAX_DEPTH {
                continue;
            }
            for f in self.list.iter().rev() {
                let Some((next, edge_strict)) = step_from(f, cur) else {
                    continue;
                };
                if next == start {
                    continue;
                }
                let strict = cur_strict || edge_strict;
                if next == target {
                    if strict {
                        return Some(true);
                    }
                    found = Some(false);
                    continue;
                }
                let mut existed = false;
                for slot in &mut nodes[..len] {
                    if slot.0 == next {
                        existed = true;
                        if strict && !slot.1 {
                            slot.1 = true;
                            if len < BFS_MAX_NODES {
                                nodes[len] = (next, true, depth + 1);
                                len += 1;
                            }
                        }
                        break;
                    }
                }
                if !existed && len < BFS_MAX_NODES {
                    nodes[len] = (next, strict, depth + 1);
                    len += 1;
                }
            }
        }
        found
    }

    fn propagate_umin(&mut self, body: &Body, res: Value, t: Value, f: Value) {
        self.push_fact(
            body,
            Fact {
                a: res,
                b: t,
                cond: IntCC::Ule,
            },
        );
        self.push_fact(
            body,
            Fact {
                a: res,
                b: f,
                cond: IntCC::Ule,
            },
        );
        let mut extra: [(Value, bool); 32] = [(res, false); 32];
        let mut extra_len = 0usize;
        let mut record_bound = |u: Value, strict: bool| {
            if u == res || u == t || u == f {
                return;
            }
            for item in &mut extra[..extra_len] {
                if item.0 == u {
                    item.1 |= strict;
                    return;
                }
            }
            if extra_len < extra.len() {
                extra[extra_len] = (u, strict);
                extra_len += 1;
            }
        };
        for fact in self.list.iter().rev() {
            let bound = if fact.a == t || fact.a == f {
                match fact.cond {
                    IntCC::Ule | IntCC::Eq => Some((fact.b, false)),
                    IntCC::Ult => Some((fact.b, true)),
                    _ => None,
                }
            } else if fact.b == t || fact.b == f {
                match fact.cond {
                    IntCC::Uge | IntCC::Eq => Some((fact.a, false)),
                    IntCC::Ugt => Some((fact.a, true)),
                    _ => None,
                }
            } else {
                None
            };
            if let Some((u, strict)) = bound {
                record_bound(u, strict);
            }
        }
        let mut stack: [(Value, u8); 32] = [(res, 0); 32];
        stack[0] = (t, 0);
        stack[1] = (f, 0);
        let mut sp = 2usize;
        while sp > 0 {
            sp -= 1;
            let (cur, depth) = stack[sp];
            if depth >= 24 {
                continue;
            }
            if let Some(InstData::Select { args: sargs }) = def_data(body, cur)
                && let Some(InstData::Icmp { cond: scc, args: scmp }) = def_data(body, sargs[0])
            {
                let (st, sf) = (sargs[1], sargs[2]);
                let sub_umin = (matches!(scc, IntCC::Ult | IntCC::Ule) && scmp[0] == st && scmp[1] == sf)
                    || (matches!(scc, IntCC::Ugt | IntCC::Uge) && scmp[0] == sf && scmp[1] == st);
                if sub_umin {
                    record_bound(st, false);
                    record_bound(sf, false);
                    if sp + 2 <= stack.len() {
                        stack[sp] = (st, depth + 1);
                        stack[sp + 1] = (sf, depth + 1);
                        sp += 2;
                    }
                }
            }
        }
        for &(u, strict) in &extra[..extra_len] {
            if !strict && self.known_ule_direct(res, u) {
                continue;
            }
            let cond = if strict { IntCC::Ult } else { IntCC::Ule };
            self.push_fact(body, Fact { a: res, b: u, cond });
        }
    }

    fn propagate_umax(&mut self, body: &Body, res: Value, t: Value, f: Value) {
        self.push_fact(
            body,
            Fact {
                a: t,
                b: res,
                cond: IntCC::Ule,
            },
        );
        self.push_fact(
            body,
            Fact {
                a: f,
                b: res,
                cond: IntCC::Ule,
            },
        );
        let mut extra: [(Value, bool); 32] = [(res, false); 32];
        let mut extra_len = 0usize;
        let mut record_bound = |l: Value, strict: bool| {
            if l == res || l == t || l == f {
                return;
            }
            for item in &mut extra[..extra_len] {
                if item.0 == l {
                    item.1 |= strict;
                    return;
                }
            }
            if extra_len < extra.len() {
                extra[extra_len] = (l, strict);
                extra_len += 1;
            }
        };
        for fact in self.list.iter().rev() {
            let bound = if fact.b == t || fact.b == f {
                match fact.cond {
                    IntCC::Ule | IntCC::Eq => Some((fact.a, false)),
                    IntCC::Ult => Some((fact.a, true)),
                    _ => None,
                }
            } else if fact.a == t || fact.a == f {
                match fact.cond {
                    IntCC::Uge | IntCC::Eq => Some((fact.b, false)),
                    IntCC::Ugt => Some((fact.b, true)),
                    _ => None,
                }
            } else {
                None
            };
            if let Some((l, strict)) = bound {
                record_bound(l, strict);
            }
        }
        for &(l, strict) in &extra[..extra_len] {
            let cond = if strict { IntCC::Ult } else { IntCC::Ule };
            self.push_fact(body, Fact { a: l, b: res, cond });
        }
    }

    fn query_transitive(&self, cond: IntCC, a: Value, b: Value) -> Option<bool> {
        if self.list.len() > TRANSITIVE_FACTS_MAX {
            return None;
        }
        let a_lt_b = self.bfs_le(a, b);
        let b_lt_a = if a_lt_b == Some(true) { None } else { self.bfs_le(b, a) };
        if a_lt_b == Some(false) && b_lt_a == Some(false) {
            return match cond {
                IntCC::Eq | IntCC::Ule | IntCC::Uge | IntCC::Sle | IntCC::Sge => Some(true),
                IntCC::Ne | IntCC::Ult | IntCC::Ugt | IntCC::Slt | IntCC::Sgt => Some(false),
            };
        }
        if let Some(strict) = a_lt_b {
            let known = if strict { IntCC::Ult } else { IntCC::Ule };
            if let Some(ans) = implies(known, cond) {
                return Some(ans);
            }
        }
        if let Some(strict) = b_lt_a {
            let known = if strict { IntCC::Ugt } else { IntCC::Uge };
            if let Some(ans) = implies(known, cond) {
                return Some(ans);
            }
        }
        None
    }

    fn midpoint_of(body: &Body, v: Value) -> Option<(Value, Value)> {
        let InstData::Binary {
            op: BinaryOp::Iadd,
            args: [x, y],
        } = def_data(body, v)?
        else {
            return None;
        };
        for (lo, half) in [(x, y), (y, x)] {
            let lo = body.resolve(lo);
            if let Some(InstData::Binary {
                op: BinaryOp::Ushr,
                args: [diff, sh],
            }) = def_data(body, half)
                && iconst_of(body, sh) == Some(1)
                && let Some(InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [hi, sub_lo],
                }) = def_data(body, diff)
                && body.resolve(sub_lo) == lo
            {
                return Some((lo, body.resolve(hi)));
            }
        }
        None
    }

    fn query_midpoint_bound(&self, body: &Body, cond: IntCC, a: Value, b: Value) -> Option<bool> {
        let check_lt = |mid: Value, bound: Value| -> bool {
            if let Some((lo, hi)) = Self::midpoint_of(body, mid)
                && (hi == bound || self.known_ule(hi, bound))
            {
                for fact in self.list.iter().rev() {
                    if (fact.a == lo && fact.b == hi && implies(fact.cond, IntCC::Ult) == Some(true))
                        || (fact.a == hi && fact.b == lo && implies(fact.cond, IntCC::Ugt) == Some(true))
                    {
                        return true;
                    }
                }
            }
            false
        };
        match cond {
            IntCC::Ult => check_lt(a, b).then_some(true),
            IntCC::Uge => check_lt(a, b).then_some(false),
            IntCC::Ugt => check_lt(b, a).then_some(true),
            IntCC::Ule => check_lt(b, a).then_some(false),
            _ => None,
        }
    }

    fn query(&self, body: &Body, cond: IntCC, a: Value, b: Value) -> Option<bool> {
        let a_imm = iconst_of(body, a);
        let b_imm = iconst_of(body, b);
        if b_imm == Some(0) && self.is_nonzero(a) {
            match cond {
                IntCC::Eq | IntCC::Ule => return Some(false),
                IntCC::Ne | IntCC::Ugt => return Some(true),
                _ => {}
            }
        }
        if a_imm == Some(0) && self.is_nonzero(b) {
            match cond {
                IntCC::Eq | IntCC::Uge => return Some(false),
                IntCC::Ne | IntCC::Ult => return Some(true),
                _ => {}
            }
        }
        for fact in self.list.iter().rev() {
            if fact.a == a && fact.b == b {
                if let Some(answer) = implies(fact.cond, cond) {
                    return Some(answer);
                }
            } else if fact.a == b
                && fact.b == a
                && let Some(answer) = implies(fact.cond, swap_cond(cond))
            {
                return Some(answer);
            }
            if let Some(imm) = b_imm {
                let ty = body.value_type(a);
                if fact.a == a
                    && let Some(k) = iconst_of(body, fact.b)
                {
                    if k == imm
                        && let Some(answer) = implies(fact.cond, cond)
                    {
                        return Some(answer);
                    }
                    if fact.cond == IntCC::Eq {
                        return Some(eval_icmp(ty, cond, k, imm));
                    }
                } else if fact.b == a
                    && let Some(k) = iconst_of(body, fact.a)
                {
                    let swapped = swap_cond(fact.cond);
                    if k == imm
                        && let Some(answer) = implies(swapped, cond)
                    {
                        return Some(answer);
                    }
                    if fact.cond == IntCC::Eq {
                        return Some(eval_icmp(ty, cond, k, imm));
                    }
                }
            } else if let Some(imm) = a_imm {
                let ty = body.value_type(b);
                let q = swap_cond(cond);
                if fact.a == b
                    && let Some(k) = iconst_of(body, fact.b)
                {
                    if k == imm
                        && let Some(answer) = implies(fact.cond, q)
                    {
                        return Some(answer);
                    }
                    if fact.cond == IntCC::Eq {
                        return Some(eval_icmp(ty, q, k, imm));
                    }
                } else if fact.b == b
                    && let Some(k) = iconst_of(body, fact.a)
                {
                    let swapped = swap_cond(fact.cond);
                    if k == imm
                        && let Some(answer) = implies(swapped, q)
                    {
                        return Some(answer);
                    }
                    if fact.cond == IntCC::Eq {
                        return Some(eval_icmp(ty, q, k, imm));
                    }
                }
            }
        }
        if matches!(cond, IntCC::Eq | IntCC::Ne) {
            if b_imm == Some(0) && self.is_nonnull_stack_ptr(body, a) {
                return Some(cond == IntCC::Ne);
            }
            if a_imm == Some(0) && self.is_nonnull_stack_ptr(body, b) {
                return Some(cond == IntCC::Ne);
            }
        }
        let ty = body.value_type(a);
        if ty.is_int() {
            let ra = self.eval_range(body, a, 0);
            let rb = self.eval_range(body, b, 0);
            if let Some(ans) = eval_range_icmp(ty, cond, ra, rb) {
                return Some(ans);
            }
        }
        if a_imm.is_none() && b_imm.is_none() && self.list.len() <= TRANSITIVE_FACTS_MAX {
            if let Some(ans) = self.query_transitive(cond, a, b) {
                return Some(ans);
            }
            if !self.gap_le.is_empty() && matches!(cond, IntCC::Ult | IntCC::Ule | IntCC::Ugt | IntCC::Uge) {
                let (qcc, qa, qb) = if matches!(cond, IntCC::Ugt | IntCC::Uge) {
                    (swap_cond(cond), b, a)
                } else {
                    (cond, a, b)
                };
                let (base_x, j_off) = match def_data(body, qa) {
                    Some(InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: iargs,
                    }) => match iconst_of(body, iargs[1]) {
                        Some(k) => (body.resolve(iargs[0]), k),
                        None => match iconst_of(body, iargs[0]) {
                            Some(k) => (body.resolve(iargs[1]), k),
                            None => (qa, 0),
                        },
                    },
                    _ => (qa, 0),
                };
                for &(gx, glimit, gk) in self.gap_le.iter().rev() {
                    if gx == base_x
                        && ((qcc == IntCC::Ult && j_off < gk) || (qcc == IntCC::Ule && j_off <= gk))
                        && (self.known_ule_direct(glimit, qb) || self.query_transitive(IntCC::Ule, glimit, qb) == Some(true))
                    {
                        return Some(true);
                    }
                }
            }
            if let Some(ans) = self.query_diff_bound(body, cond, a, b) {
                return Some(ans);
            }
        }
        if let Some(ans) = self.query_bitwise_bound(body, cond, a, b) {
            return Some(ans);
        }
        if let Some(ans) = self.query_midpoint_bound(body, cond, a, b) {
            return Some(ans);
        }
        None
    }

    fn bitwise_rel(&self, body: &Body, lhs: Value, rhs: Value) -> Option<IntCC> {
        let ty = body.value_type(lhs);
        if !ty.is_int() {
            return None;
        }
        match def_data(body, lhs) {
            Some(InstData::Binary {
                op: BinaryOp::Band,
                args: [x, y],
            }) => {
                if x == rhs || y == rhs {
                    return Some(IntCC::Ule);
                }
                for m in [x, y] {
                    let is_minus_one = match def_data(body, m) {
                        Some(InstData::Binary {
                            op: BinaryOp::Isub,
                            args: [base, one],
                        }) => base == rhs && iconst_of(body, one) == Some(1),
                        Some(InstData::Binary {
                            op: BinaryOp::Iadd,
                            args: [base, neg1],
                        }) => {
                            (base == rhs && iconst_of(body, neg1) == Some(ty.mask()))
                                || (neg1 == rhs && iconst_of(body, base) == Some(ty.mask()))
                        }
                        _ => false,
                    };
                    if is_minus_one && (self.is_nonzero(rhs) || self.eval_range(body, rhs, 0).lo >= 1) {
                        return Some(IntCC::Ult);
                    }
                }
                let r = self.eval_range(body, rhs, 0);
                if r.lo > 0 {
                    let rx = self.eval_range(body, x, 0);
                    let ry = self.eval_range(body, y, 0);
                    if rx.hi < r.lo || ry.hi < r.lo {
                        return Some(IntCC::Ult);
                    }
                }
                None
            }
            Some(InstData::Binary {
                op: BinaryOp::Urem,
                args: [_, denom],
            }) if denom == rhs => {
                if self.is_nonzero(rhs) || self.eval_range(body, rhs, 0).lo >= 1 {
                    Some(IntCC::Ult)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn query_bitwise_bound(&self, body: &Body, cond: IntCC, a: Value, b: Value) -> Option<bool> {
        if let Some(rel) = self.bitwise_rel(body, a, b)
            && let Some(ans) = implies(rel, cond)
        {
            return Some(ans);
        }
        if let Some(rel) = self.bitwise_rel(body, b, a)
            && let Some(ans) = implies(rel, swap_cond(cond))
        {
            return Some(ans);
        }
        None
    }

    fn known_ule(&self, a: Value, b: Value) -> bool {
        if a == b {
            return true;
        }
        let mut reached = [a; DIFF_HOPS_MAX];
        let mut reached_len = 0usize;
        for f in self.list.iter().rev() {
            let (lhs, rhs) = match f.cond {
                IntCC::Ult | IntCC::Ule | IntCC::Eq => (f.a, f.b),
                IntCC::Ugt | IntCC::Uge => (f.b, f.a),
                _ => continue,
            };
            if lhs == a {
                if rhs == b {
                    return true;
                }
                if reached_len < DIFF_HOPS_MAX && !reached[..reached_len].contains(&rhs) {
                    reached[reached_len] = rhs;
                    reached_len += 1;
                }
            }
            if f.cond == IntCC::Eq && f.b == a {
                if f.a == b {
                    return true;
                }
                if reached_len < DIFF_HOPS_MAX && !reached[..reached_len].contains(&f.a) {
                    reached[reached_len] = f.a;
                    reached_len += 1;
                }
            }
        }
        let mut start = 0usize;
        for _ in 0..2 {
            let end = reached_len;
            if start == end {
                break;
            }
            for f in self.list.iter().rev() {
                let (lhs, rhs) = match f.cond {
                    IntCC::Ult | IntCC::Ule | IntCC::Eq => (f.a, f.b),
                    IntCC::Ugt | IntCC::Uge => (f.b, f.a),
                    _ => continue,
                };
                if reached[start..end].contains(&lhs) {
                    if rhs == b {
                        return true;
                    }
                    if reached_len < DIFF_HOPS_MAX && !reached[..reached_len].contains(&rhs) {
                        reached[reached_len] = rhs;
                        reached_len += 1;
                    }
                }
                if f.cond == IntCC::Eq && reached[start..end].contains(&f.b) {
                    if f.a == b {
                        return true;
                    }
                    if reached_len < DIFF_HOPS_MAX && !reached[..reached_len].contains(&f.a) {
                        reached[reached_len] = f.a;
                        reached_len += 1;
                    }
                }
            }
            start = end;
        }
        false
    }

    fn query_diff_bound(&self, body: &Body, cond: IntCC, a: Value, b: Value) -> Option<bool> {
        if self.sub_facts == 0 {
            return None;
        }
        let ty = body.value_type(a);
        if !ty.is_int() || ty == Type::Ptr {
            return None;
        }
        let mask = ty.mask();
        let check_add_le = |base: Value, n: Value, k: u128, limit: Value| -> Option<bool> {
            let rn = self.eval_range(body, n, 0);
            if !rn.is_valid() || rn.hi > mask.saturating_sub(k) {
                return None;
            }
            if !self.known_ule(base, limit) {
                return None;
            }
            let diff_ok = |d: Value| -> bool {
                matches!(
                    def_data(body, d),
                    Some(InstData::Binary { op: BinaryOp::Isub, args })
                        if args[1] == base && (args[0] == limit || (self.known_ule(args[0], limit) && self.known_ule(base, args[0])))
                )
            };
            if k == 0 && diff_ok(n) {
                return Some(false);
            }
            let mut reached = [(base, false); DIFF_HOPS_MAX];
            let mut reached_len = 0usize;
            let mut best: Option<bool> = None;
            for f in self.list.iter().rev() {
                let (lhs, rhs, hop_strict) = match f.cond {
                    IntCC::Ult => (f.a, f.b, true),
                    IntCC::Ule | IntCC::Eq => (f.a, f.b, false),
                    IntCC::Ugt => (f.b, f.a, true),
                    IntCC::Uge => (f.b, f.a, false),
                    _ => continue,
                };
                let matches_nk = if k == 0 {
                    lhs == n
                } else {
                    self.is_add_eq(lhs, n, k)
                        || matches!(
                            def_data(body, lhs),
                            Some(InstData::Binary { op: BinaryOp::Iadd, args })
                                if (args[0] == n && iconst_of(body, args[1]) == Some(k))
                                    || (args[1] == n && iconst_of(body, args[0]) == Some(k))
                        )
                };
                if !matches_nk {
                    continue;
                }
                if diff_ok(rhs) {
                    if hop_strict {
                        return Some(true);
                    }
                    best = Some(false);
                }
                if let Some(pos) = reached[..reached_len].iter().position(|&(v, _)| v == rhs) {
                    if hop_strict {
                        reached[pos].1 = true;
                    }
                } else if reached_len < DIFF_HOPS_MAX {
                    reached[reached_len] = (rhs, hop_strict);
                    reached_len += 1;
                }
            }
            let mut start = 0usize;
            for _ in 0..2 {
                let end = reached_len;
                if start == end {
                    break;
                }
                for f in self.list.iter().rev() {
                    let (lhs, rhs, hop_strict) = match f.cond {
                        IntCC::Ult => (f.a, f.b, true),
                        IntCC::Ule | IntCC::Eq => (f.a, f.b, false),
                        IntCC::Ugt => (f.b, f.a, true),
                        IntCC::Uge => (f.b, f.a, false),
                        _ => continue,
                    };
                    let mut matched_strict: Option<bool> = None;
                    for &(rv, rstrict) in &reached[start..end] {
                        if rv == lhs {
                            let s = rstrict || hop_strict;
                            matched_strict = Some(matched_strict.unwrap_or(false) || s);
                        }
                    }
                    if let Some(strict) = matched_strict {
                        if diff_ok(rhs) {
                            if strict {
                                return Some(true);
                            }
                            best = Some(false);
                        }
                        if let Some(pos) = reached[..reached_len].iter().position(|&(v, _)| v == rhs) {
                            if strict && !reached[pos].1 {
                                reached[pos].1 = true;
                                if pos < end && reached_len < DIFF_HOPS_MAX {
                                    reached[reached_len] = (rhs, true);
                                    reached_len += 1;
                                }
                            }
                        } else if reached_len < DIFF_HOPS_MAX {
                            reached[reached_len] = (rhs, strict);
                            reached_len += 1;
                        }
                    }
                }
                start = end;
            }
            best
        };
        let check_const_diff = |base: Value, k: u128, limit_opt: Option<Value>| -> bool {
            if k == 0 {
                return limit_opt.is_none_or(|lim| base == lim || self.known_ule(base, lim));
            }
            for f in self.list.iter().rev() {
                for cand in [f.a, f.b] {
                    let Some(InstData::Binary {
                        op: BinaryOp::Isub,
                        args: sub_args,
                    }) = def_data(body, cand)
                    else {
                        continue;
                    };
                    if sub_args[1] != base {
                        continue;
                    }
                    let end = sub_args[0];
                    if !self.known_ule(base, end) {
                        continue;
                    }
                    if let Some(lim) = limit_opt
                        && end != lim
                        && !self.known_ule(end, lim)
                    {
                        continue;
                    }
                    let rd = self.eval_range(body, cand, 0);
                    if rd.is_valid() && rd.lo >= k {
                        return true;
                    }
                    for g in self.list.iter().rev() {
                        let smaller = match g.cond {
                            IntCC::Ule | IntCC::Ult | IntCC::Eq if g.b == cand => Some(g.a),
                            IntCC::Uge | IntCC::Ugt if g.a == cand => Some(g.b),
                            _ => None,
                        };
                        if let Some(m) = smaller {
                            let rm = self.eval_range(body, m, 0);
                            if rm.is_valid() && rm.lo >= k {
                                return true;
                            }
                        }
                    }
                }
            }
            false
        };
        if let Some(InstData::Binary { op: BinaryOp::Iadd, args }) = def_data(body, a)
            && let Some(k) = iconst_of(body, args[1])
            && check_const_diff(args[0], k, Some(b))
            && let Some(ans) = implies(IntCC::Ule, cond)
        {
            return Some(ans);
        }
        if let Some(InstData::Binary { op: BinaryOp::Iadd, args }) = def_data(body, b)
            && let Some(k) = iconst_of(body, args[1])
            && check_const_diff(args[0], k, Some(a))
            && let Some(ans) = implies(IntCC::Uge, cond)
        {
            return Some(ans);
        }
        if let Some(InstData::Binary { op: BinaryOp::Iadd, args }) = def_data(body, b)
            && let Some(k) = iconst_of(body, args[1])
            && args[0] == a
        {
            let ra = self.eval_range(body, a, 0);
            if (ra.is_valid() && ra.hi <= mask.saturating_sub(k)) || check_const_diff(a, k, None) {
                let known = if k > 0 { IntCC::Ult } else { IntCC::Eq };
                if let Some(ans) = implies(known, cond) {
                    return Some(ans);
                }
            }
            if let Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: inner,
            }) = def_data(body, a)
            {
                for (base, n) in [(inner[0], inner[1]), (inner[1], inner[0])] {
                    for f in self.list.iter().rev() {
                        for cand in [f.a, f.b] {
                            if let Some(InstData::Binary {
                                op: BinaryOp::Isub,
                                args: sub_args,
                            }) = def_data(body, cand)
                                && sub_args[1] == base
                                && check_add_le(base, n, k, sub_args[0]).is_some()
                            {
                                let known = if k > 0 { IntCC::Ult } else { IntCC::Eq };
                                if let Some(ans) = implies(known, cond) {
                                    return Some(ans);
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some(InstData::Binary { op: BinaryOp::Iadd, args }) = def_data(body, a)
            && let Some(k) = iconst_of(body, args[1])
            && args[0] == b
        {
            let rb = self.eval_range(body, b, 0);
            if rb.is_valid() && rb.hi <= mask.saturating_sub(k) {
                let known = if k > 0 { IntCC::Ugt } else { IntCC::Eq };
                if let Some(ans) = implies(known, cond) {
                    return Some(ans);
                }
            }
            if let Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: inner,
            }) = def_data(body, b)
            {
                for (base, n) in [(inner[0], inner[1]), (inner[1], inner[0])] {
                    for f in self.list.iter().rev() {
                        for cand in [f.a, f.b] {
                            if let Some(InstData::Binary {
                                op: BinaryOp::Isub,
                                args: sub_args,
                            }) = def_data(body, cand)
                                && sub_args[1] == base
                                && check_add_le(base, n, k, sub_args[0]).is_some()
                            {
                                let known = if k > 0 { IntCC::Ugt } else { IntCC::Eq };
                                if let Some(ans) = implies(known, cond) {
                                    return Some(ans);
                                }
                            }
                        }
                    }
                }
            }
        }
        for (sum_val, limit_val, swapped) in [(a, b, false), (b, a, true)] {
            if let Some(InstData::Binary { op: BinaryOp::Iadd, args }) = def_data(body, sum_val) {
                if let Some(k) = iconst_of(body, args[1])
                    && let Some(InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: inner,
                    }) = def_data(body, args[0])
                {
                    for (base, n) in [(inner[0], inner[1]), (inner[1], inner[0])] {
                        if let Some(strict) = check_add_le(base, n, k, limit_val) {
                            let known = match (swapped, strict) {
                                (false, true) => IntCC::Ult,
                                (false, false) => IntCC::Ule,
                                (true, true) => IntCC::Ugt,
                                (true, false) => IntCC::Uge,
                            };
                            if let Some(ans) = implies(known, cond) {
                                return Some(ans);
                            }
                        }
                    }
                }
                for (base, n) in [(args[0], args[1]), (args[1], args[0])] {
                    if let Some(strict) = check_add_le(base, n, 0, limit_val) {
                        let known = match (swapped, strict) {
                            (false, true) => IntCC::Ult,
                            (false, false) => IntCC::Ule,
                            (true, true) => IntCC::Ugt,
                            (true, false) => IntCC::Uge,
                        };
                        if let Some(ans) = implies(known, cond) {
                            return Some(ans);
                        }
                    }
                }
            }
        }
        None
    }

    fn flag(&self, value: Value) -> Option<bool> {
        self.flags.get(value.index()).copied().flatten()
    }

    fn below_some(&self, value: Value, signed: bool) -> bool {
        let wanted = if signed { IntCC::Slt } else { IntCC::Ult };
        let reversed = if signed { IntCC::Sgt } else { IntCC::Ugt };
        self.list
            .iter()
            .any(|fact| (fact.a == value && fact.cond == wanted) || (fact.b == value && fact.cond == reversed))
    }

    fn above_some(&self, value: Value, signed: bool) -> bool {
        let wanted = if signed { IntCC::Sgt } else { IntCC::Ugt };
        let reversed = if signed { IntCC::Slt } else { IntCC::Ult };
        self.list
            .iter()
            .any(|fact| (fact.a == value && fact.cond == wanted) || (fact.b == value && fact.cond == reversed))
    }
}

fn eval_bool_fact(body: &Body, facts: &Facts, value: Value, depth: u8) -> Option<bool> {
    if depth >= 6 {
        return None;
    }
    let v = body.resolve(value);
    if let Some(f) = facts.flag(v) {
        return Some(f);
    }
    if let Some(k) = facts.exact_const(body, v) {
        return Some(k != 0);
    }
    match def_data(body, v)? {
        InstData::Icmp { cond, args } => {
            let a = body.resolve(args[0]);
            let b = body.resolve(args[1]);
            if cond == IntCC::Ne
                && iconst_of(body, b) == Some(0)
                && let Some(inner) = eval_bool_fact(body, facts, a, depth + 1)
            {
                return Some(inner);
            }
            if cond == IntCC::Eq
                && iconst_of(body, b) == Some(0)
                && let Some(inner) = eval_bool_fact(body, facts, a, depth + 1)
            {
                return Some(!inner);
            }
            facts.query(body, cond, a, b)
        }
        InstData::Binary {
            op: BinaryOp::Band,
            args: [a, b],
        } if body.value_type(v) == Type::I8 && facts.eval_range(body, a, 0).hi <= 1 && facts.eval_range(body, b, 0).hi <= 1 => {
            match (eval_bool_fact(body, facts, a, depth + 1), eval_bool_fact(body, facts, b, depth + 1)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            }
        }
        InstData::Binary {
            op: BinaryOp::Bor,
            args: [a, b],
        } if body.value_type(v) == Type::I8 && facts.eval_range(body, a, 0).hi <= 1 && facts.eval_range(body, b, 0).hi <= 1 => {
            match (eval_bool_fact(body, facts, a, depth + 1), eval_bool_fact(body, facts, b, depth + 1)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_bool_under(body: &Body, facts: &mut Facts, assumption: Value, assume_truth: bool, query: Value) -> Option<bool> {
    let mark = facts.mark();
    learn_depth(body, facts, assumption, assume_truth, 0);
    let ans = eval_bool_fact(body, facts, query, 0);
    facts.restore(mark);
    ans
}

fn learn(body: &Body, facts: &mut Facts, cond: Value, truth: bool) {
    learn_depth(body, facts, cond, truth, 0);
}

fn learn_depth(body: &Body, facts: &mut Facts, cond: Value, truth: bool, depth: u8) {
    if depth >= 6 {
        return;
    }
    let cond = body.resolve(cond);
    facts.set_flag(cond, truth);
    if truth {
        facts.mark_nonzero(cond);
        facts.narrow(
            body,
            cond,
            Range {
                lo: 1,
                hi: body.value_type(cond).mask(),
            },
        );
    } else {
        facts.narrow(body, cond, Range { lo: 0, hi: 0 });
    }
    if !truth
        && let ValueDef::Result(ovf_inst, 1) = body.values[cond.index()].def
        && let InstData::Overflow { op, args } = body.insts[ovf_inst.index()]
    {
        let res = body.inst_results(ovf_inst)[0];
        let ty = body.value_type(res);
        if ty.is_int() && ty != Type::Ptr {
            let mask = ty.mask();
            let smax = mask >> 1;
            let a = args[0];
            let b = args[1];
            let ra = facts.eval_range(body, a, 0);
            let rb = facts.eval_range(body, b, 0);
            match op {
                OverflowOp::Uadd => {
                    facts.push_fact(
                        body,
                        Fact {
                            a,
                            b: res,
                            cond: IntCC::Ule,
                        },
                    );
                    facts.push_fact(
                        body,
                        Fact {
                            a: b,
                            b: res,
                            cond: IntCC::Ule,
                        },
                    );
                    if facts.is_nonzero(b) || (rb.is_valid() && rb.lo >= 1) {
                        facts.push_fact(
                            body,
                            Fact {
                                a,
                                b: res,
                                cond: IntCC::Ult,
                            },
                        );
                        facts.mark_nonzero(res);
                    }
                    if facts.is_nonzero(a) || (ra.is_valid() && ra.lo >= 1) {
                        facts.push_fact(
                            body,
                            Fact {
                                a: b,
                                b: res,
                                cond: IntCC::Ult,
                            },
                        );
                        facts.mark_nonzero(res);
                    }
                    if ra.is_valid() && rb.is_valid() {
                        facts.narrow(
                            body,
                            res,
                            Range {
                                lo: ra.lo.saturating_add(rb.lo).min(mask),
                                hi: ra.hi.saturating_add(rb.hi).min(mask),
                            },
                        );
                        facts.narrow(
                            body,
                            a,
                            Range {
                                lo: ra.lo,
                                hi: mask.saturating_sub(rb.lo),
                            },
                        );
                        facts.narrow(
                            body,
                            b,
                            Range {
                                lo: rb.lo,
                                hi: mask.saturating_sub(ra.lo),
                            },
                        );
                    }
                    if facts.add_eq.len() < 128 {
                        if let Some(k) = iconst_of(body, b) {
                            facts.add_eq.push((res, a, k & mask));
                        } else if let Some(k) = iconst_of(body, a) {
                            facts.add_eq.push((res, b, k & mask));
                        }
                    }
                }
                OverflowOp::Usub => {
                    facts.push_fact(body, Fact { a, b, cond: IntCC::Uge });
                    facts.push_fact(
                        body,
                        Fact {
                            a: res,
                            b: a,
                            cond: IntCC::Ule,
                        },
                    );
                    if facts.is_nonzero(b) || (rb.is_valid() && rb.lo >= 1) {
                        facts.push_fact(
                            body,
                            Fact {
                                a: res,
                                b: a,
                                cond: IntCC::Ult,
                            },
                        );
                        facts.mark_nonzero(a);
                    }
                    if ra.is_valid() && rb.is_valid() {
                        facts.narrow(body, a, Range { lo: rb.lo, hi: mask });
                        facts.narrow(body, b, Range { lo: 0, hi: ra.hi });
                        facts.narrow(
                            body,
                            res,
                            Range {
                                lo: ra.lo.saturating_sub(rb.hi),
                                hi: ra.hi.saturating_sub(rb.lo),
                            },
                        );
                    }
                }
                OverflowOp::Sadd => {
                    if let Some(k) = iconst_of(body, b)
                        && k > 0
                        && k <= smax
                    {
                        facts.push_fact(
                            body,
                            Fact {
                                a,
                                b: res,
                                cond: IntCC::Slt,
                            },
                        );
                    } else if let Some(k) = iconst_of(body, a)
                        && k > 0
                        && k <= smax
                    {
                        facts.push_fact(
                            body,
                            Fact {
                                a: b,
                                b: res,
                                cond: IntCC::Slt,
                            },
                        );
                    }
                }
                OverflowOp::Ssub => {
                    if let Some(k) = iconst_of(body, b)
                        && k > 0
                        && k <= smax
                    {
                        facts.push_fact(
                            body,
                            Fact {
                                a: res,
                                b: a,
                                cond: IntCC::Slt,
                            },
                        );
                    }
                }
                _ => {}
            }
        }
    }
    match def_data(body, cond) {
        Some(InstData::Binary {
            op: BinaryOp::Band,
            args: [a, b],
        }) if truth
            && body.value_type(cond) == Type::I8
            && facts.eval_range(body, a, 0).hi <= 1
            && facts.eval_range(body, b, 0).hi <= 1 =>
        {
            learn_depth(body, facts, a, true, depth + 1);
            learn_depth(body, facts, b, true, depth + 1);
        }
        Some(InstData::Binary {
            op: BinaryOp::Bor,
            args: [a, b],
        }) if !truth => {
            learn_depth(body, facts, a, false, depth + 1);
            learn_depth(body, facts, b, false, depth + 1);
        }
        _ => {}
    }
    if let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) {
        let cc = if truth { cc } else { invert_cond(cc) };
        if cc == IntCC::Ne {
            if iconst_of(body, args[1]) == Some(0) && facts.eval_range(body, args[0], 0).hi <= 1 {
                learn_depth(body, facts, args[0], true, depth + 1);
            } else if iconst_of(body, args[0]) == Some(0) && facts.eval_range(body, args[1], 0).hi <= 1 {
                learn_depth(body, facts, args[1], true, depth + 1);
            }
        } else if cc == IntCC::Eq {
            if iconst_of(body, args[1]) == Some(0) {
                learn_depth(body, facts, args[0], false, depth + 1);
            } else if iconst_of(body, args[0]) == Some(0) {
                learn_depth(body, facts, args[1], false, depth + 1);
            }
        }
        if cc == IntCC::Ne {
            if iconst_of(body, args[1]) == Some(0) {
                facts.mark_nonzero_deep(body, args[0]);
            } else if iconst_of(body, args[0]) == Some(0) {
                facts.mark_nonzero_deep(body, args[1]);
            }
        }
        if matches!(cc, IntCC::Ule | IntCC::Ult | IntCC::Uge | IntCC::Ugt) {
            let (lcc, lhs, rhs) = if matches!(cc, IntCC::Uge | IntCC::Ugt) {
                (swap_cond(cc), args[1], args[0])
            } else {
                (cc, args[0], args[1])
            };
            let ty = body.value_type(lhs);
            if ty.is_int() {
                let mask = ty.mask();
                if let Some(InstData::Binary {
                    op: BinaryOp::Isub,
                    args: sargs,
                }) = def_data(body, lhs)
                    && let Some(lo_raw) = iconst_of(body, sargs[1])
                    && let Some(span_raw) = iconst_of(body, rhs)
                {
                    let base_x = body.resolve(sargs[0]);
                    let lo = lo_raw & mask;
                    let span = span_raw & mask;
                    let max_off = if lcc == IntCC::Ult {
                        if span == 0 { None } else { Some(span - 1) }
                    } else {
                        Some(span)
                    };
                    if let Some(mo) = max_off
                        && lo <= mask.saturating_sub(mo)
                    {
                        let hi = lo + mo;
                        facts.narrow(body, base_x, Range { lo, hi });
                        if lo >= 1 {
                            facts.mark_nonzero(base_x);
                        }
                    }
                }
                if let Some(InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: iargs,
                }) = def_data(body, lhs)
                    && let Some((base_x, k)) = iconst_of(body, iargs[1])
                        .map(|k| (body.resolve(iargs[0]), k))
                        .or_else(|| iconst_of(body, iargs[0]).map(|k| (body.resolve(iargs[1]), k)))
                    && k > 0
                    && k <= mask
                {
                    let rx = facts.eval_range(body, base_x, 0);
                    if rx.is_valid() && rx.hi <= mask - k {
                        let gap = if lcc == IntCC::Ult { k.saturating_add(1) } else { k };
                        facts.push_gap_le(base_x, rhs, gap);
                        facts.push_fact(
                            body,
                            Fact {
                                a: base_x,
                                b: rhs,
                                cond: IntCC::Ult,
                            },
                        );
                    }
                }
            }
        }
        match cc {
            IntCC::Ne => {
                if facts.query(body, IntCC::Ule, args[0], args[1]) == Some(true) {
                    facts.push_fact(
                        body,
                        Fact {
                            a: args[0],
                            b: args[1],
                            cond: IntCC::Ult,
                        },
                    );
                } else if facts.query(body, IntCC::Uge, args[0], args[1]) == Some(true) {
                    facts.push_fact(
                        body,
                        Fact {
                            a: args[0],
                            b: args[1],
                            cond: IntCC::Ugt,
                        },
                    );
                }
            }
            IntCC::Ule if facts.query(body, IntCC::Ne, args[0], args[1]) == Some(true) => {
                facts.push_fact(
                    body,
                    Fact {
                        a: args[0],
                        b: args[1],
                        cond: IntCC::Ult,
                    },
                );
            }
            IntCC::Uge if facts.query(body, IntCC::Ne, args[0], args[1]) == Some(true) => {
                facts.push_fact(
                    body,
                    Fact {
                        a: args[0],
                        b: args[1],
                        cond: IntCC::Ugt,
                    },
                );
            }
            _ => {}
        }
        facts.push_fact(
            body,
            Fact {
                a: args[0],
                b: args[1],
                cond: cc,
            },
        );
        if matches!(cc, IntCC::Ne | IntCC::Ugt) && iconst_of(body, args[1]) == Some(0) {
            facts.mark_nonzero(args[0]);
        } else if matches!(cc, IntCC::Ne | IntCC::Ult) && iconst_of(body, args[0]) == Some(0) {
            facts.mark_nonzero(args[1]);
        }
        if let Some(InstData::Cast {
            op: CastOp::Zext, arg: xa, ..
        }) = def_data(body, args[0])
            && let Some(InstData::Cast {
                op: CastOp::Zext, arg: xb, ..
            }) = def_data(body, args[1])
        {
            let txa = body.value_type(xa);
            let txb = body.value_type(xb);
            let outer_ty = body.value_type(args[0]);
            if txa == txb && txa.is_int() && txa != Type::Ptr && txa.bits() < outer_ty.bits() {
                let ux = match cc {
                    IntCC::Slt => IntCC::Ult,
                    IntCC::Sle => IntCC::Ule,
                    IntCC::Sgt => IntCC::Ugt,
                    IntCC::Sge => IntCC::Uge,
                    other => other,
                };
                facts.push_fact(body, Fact { a: xa, b: xb, cond: ux });
            }
        }
        if let Some(k) = iconst_of(body, args[1]) {
            facts.narrow_cmp(body, args[0], cc, k);
        } else if let Some(k) = iconst_of(body, args[0]) {
            facts.narrow_cmp(body, args[1], swap_cond(cc), k);
        } else {
            let ra = facts.eval_range(body, args[0], 0);
            let rb = facts.eval_range(body, args[1], 0);
            let ty = body.value_type(args[0]);
            if ty.is_int() && ra.is_valid() && rb.is_valid() {
                match cc {
                    IntCC::Ult => {
                        facts.mark_nonzero(args[1]);
                        facts.narrow(
                            body,
                            args[1],
                            Range {
                                lo: ra.lo.saturating_add(1).min(ty.mask()),
                                hi: ty.mask(),
                            },
                        );
                        if rb.hi > 0 {
                            facts.narrow(body, args[0], Range { lo: 0, hi: rb.hi - 1 });
                        }
                    }
                    IntCC::Ule => {
                        facts.narrow(body, args[0], Range { lo: 0, hi: rb.hi });
                        facts.narrow(body, args[1], Range { lo: ra.lo, hi: ty.mask() });
                    }
                    IntCC::Ugt => {
                        facts.mark_nonzero(args[0]);
                        facts.narrow(
                            body,
                            args[0],
                            Range {
                                lo: rb.lo.saturating_add(1).min(ty.mask()),
                                hi: ty.mask(),
                            },
                        );
                        if ra.hi > 0 {
                            facts.narrow(body, args[1], Range { lo: 0, hi: ra.hi - 1 });
                        }
                    }
                    IntCC::Uge => {
                        facts.narrow(body, args[1], Range { lo: 0, hi: ra.hi });
                        facts.narrow(body, args[0], Range { lo: rb.lo, hi: ty.mask() });
                    }
                    IntCC::Eq => {
                        let both = ra.intersect(rb);
                        if both.is_valid() {
                            facts.narrow(body, args[0], both);
                            facts.narrow(body, args[1], both);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

fn edge_fact(body: &Body, cfg: &Cfg, block: Block) -> Option<(Value, bool)> {
    if cfg.edges_in[block.index()] != 1 {
        return None;
    }
    let pred = cfg.preds(block)[0];
    let term = body.terminator(pred)?;
    match body.insts[term.index()] {
        InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } => {
            let then_block = body.block_call(then_dest).block;
            let else_block = body.block_call(else_dest).block;
            if then_block == else_block {
                return None;
            }
            Some((cond, then_block == block))
        }
        _ => None,
    }
}

fn switch_edge_fact(body: &Body, cfg: &Cfg, block: Block) -> Option<(Value, u128)> {
    if cfg.edges_in[block.index()] != 1 {
        return None;
    }
    let pred = cfg.preds(block)[0];
    let term = body.terminator(pred)?;
    let InstData::Switch { arg, table } = body.insts[term.index()] else {
        return None;
    };
    let data = &body.jump_tables[table.index()];
    if body.block_call(data.default).block == block {
        return None;
    }
    let mut found: Option<u128> = None;
    for &(key, call) in &data.cases {
        if body.block_call(call).block == block {
            if found.is_some() {
                return None;
            }
            found = Some(key);
        }
    }
    found.map(|k| (arg, k))
}

fn switch_default_edge(body: &Body, cfg: &Cfg, block: Block) -> Option<(Value, nanorust_ir::JumpTable)> {
    if cfg.edges_in[block.index()] != 1 {
        return None;
    }
    let pred = cfg.preds(block)[0];
    let term = body.terminator(pred)?;
    let InstData::Switch { arg, table } = body.insts[term.index()] else {
        return None;
    };
    let data = &body.jump_tables[table.index()];
    if body.block_call(data.default).block != block {
        return None;
    }
    if data.cases.iter().any(|&(_, call)| body.block_call(call).block == block) {
        return None;
    }
    Some((arg, table))
}

fn block_calls_equal(body: &Body, a: BlockCall, b: BlockCall) -> bool {
    if a == b {
        return true;
    }
    let ca = body.block_call(a);
    let cb = body.block_call(b);
    ca.block == cb.block && body.list(ca.args) == body.list(cb.args)
}

fn learn_inc_one_bounds(body: &Body, facts: &mut Facts, base: Value, res: Value) {
    facts.push_fact(
        body,
        Fact {
            a: base,
            b: res,
            cond: IntCC::Ult,
        },
    );
    facts.mark_nonzero(res);
    let mut upper: [Option<Value>; 4] = [None; 4];
    let mut count = 0usize;
    for f in &facts.list {
        let lim = match f.cond {
            IntCC::Ult if f.a == base => Some(f.b),
            IntCC::Ugt if f.b == base => Some(f.a),
            _ => None,
        };
        if let Some(lim) = lim
            && !upper[..count].contains(&Some(lim))
        {
            upper[count] = Some(lim);
            count += 1;
            if count == upper.len() {
                break;
            }
        }
    }
    for lim in upper.into_iter().take(count).flatten() {
        facts.push_fact(
            body,
            Fact {
                a: res,
                b: lim,
                cond: IntCC::Ule,
            },
        );
    }
}

fn unique_edge(body: &Body, from: Block, to: Block) -> Option<nanorust_ir::BlockCall> {
    let term = body.terminator(from)?;
    if matches!(body.insts[term.index()], InstData::Invoke { .. }) {
        return None;
    }
    let mut found = None;
    let mut count = 0;
    crate::cfg::for_each_successor(body, term, |call| {
        if body.block_call(call).block == to {
            found = Some(call);
            count += 1;
        }
    });
    (count == 1).then_some(found?)
}

fn iv_add_step(body: &Body, iv: Value, next: Value) -> Option<u128> {
    match body.values[next.index()].def {
        ValueDef::Result(inst, 0) => match body.insts[inst.index()] {
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            }
            | InstData::Overflow {
                op: OverflowOp::Uadd,
                args: [a, b],
            } => {
                if a == iv {
                    iconst_of(body, b)
                } else if b == iv {
                    iconst_of(body, a)
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn is_iv_sub_one(body: &Body, iv: Value, next: Value, mask: u128) -> bool {
    match body.values[next.index()].def {
        ValueDef::Result(inst, 0) => match body.insts[inst.index()] {
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [a, b],
            } => a == iv && iconst_of(body, b) == Some(1),
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            } => (a == iv && iconst_of(body, b) == Some(mask)) || (b == iv && iconst_of(body, a) == Some(mask)),
            _ => false,
        },
        _ => false,
    }
}

fn is_nonzero_branch(body: &Body, from: Block, to: Block, v: Value) -> bool {
    let Some(term) = body.terminator(from) else {
        return false;
    };
    let InstData::Brif {
        cond,
        then_dest,
        else_dest,
    } = body.insts[term.index()]
    else {
        return false;
    };
    let tb = body.block_call(then_dest).block;
    let eb = body.block_call(else_dest).block;
    if tb == eb || (to != tb && to != eb) {
        return false;
    }
    let taken = to == tb;
    if cond == v {
        return taken;
    }
    let Some(InstData::Icmp { cond: cc, args: [a, b] }) = def_data(body, cond) else {
        return false;
    };
    let eff = if taken { cc } else { invert_cond(cc) };
    let (rhs, norm) = if a == v {
        (b, eff)
    } else if b == v {
        (a, swap_cond(eff))
    } else {
        return false;
    };
    matches!(
        (norm, iconst_of(body, rhs)),
        (IntCC::Ne | IntCC::Ugt, Some(0)) | (IntCC::Uge, Some(1))
    )
}

fn is_nonzero_backedge(body: &Body, latch: Block, header: Block, next_val: Value) -> bool {
    is_nonzero_branch(body, latch, header, next_val)
}

fn loop_body_entry(cfg: &Cfg, header: Block, latch: Block, tb: Block, eb: Block) -> Option<Block> {
    let entry = match (cfg.dominates(tb, latch), cfg.dominates(eb, latch)) {
        (true, false) => tb,
        (false, true) => eb,
        _ => return None,
    };
    (cfg.preds(entry) == [header]).then_some(entry)
}

fn is_nonzero_header_guard(body: &Body, cfg: &Cfg, header: Block, latch: Block, iv: Value) -> bool {
    let Some(term) = body.terminator(header) else {
        return false;
    };
    let InstData::Brif { then_dest, else_dest, .. } = body.insts[term.index()] else {
        return false;
    };
    let tb = body.block_call(then_dest).block;
    let eb = body.block_call(else_dest).block;
    loop_body_entry(cfg, header, latch, tb, eb).is_some_and(|entry| is_nonzero_branch(body, header, entry, iv))
}

fn branch_upper_bound(body: &Body, cfg: &Cfg, facts: &Facts, from: Block, to: Block, target_val: Value) -> Option<(Option<u128>, bool)> {
    let mut src = from;
    let mut dst = to;
    let term = body.terminator(src)?;
    if matches!(body.insts[term.index()], InstData::Jump { .. }) && cfg.edges_in[src.index()] == 1 {
        dst = src;
        src = cfg.preds(src)[0];
    }
    let term = body.terminator(src)?;
    let InstData::Brif {
        cond,
        then_dest,
        else_dest,
    } = body.insts[term.index()]
    else {
        return None;
    };
    let then_b = body.block_call(then_dest).block;
    let else_b = body.block_call(else_dest).block;
    if then_b == else_b || (then_b != dst && else_b != dst) {
        return None;
    }
    let truth = then_b == dst;
    let InstData::Icmp { cond: cc, args } = def_data(body, cond)? else {
        return None;
    };
    let cc = if truth { cc } else { invert_cond(cc) };
    let (lhs, rhs, cc) = if args[0] == target_val {
        (args[0], args[1], cc)
    } else if args[1] == target_val {
        (args[1], args[0], swap_cond(cc))
    } else {
        return None;
    };
    let _ = lhs;
    let rhs_hi = iconst_of(body, rhs).or_else(|| {
        let r = facts.eval_range(body, rhs, 0);
        (r.is_valid() && r.hi < body.value_type(rhs).mask()).then_some(r.hi)
    });
    match cc {
        IntCC::Ult => {
            if let Some(k) = rhs_hi {
                k.checked_sub(1).map(|hi| (Some(hi), true))
            } else {
                Some((None, true))
            }
        }
        IntCC::Ule => rhs_hi.map(|k| (Some(k), false)),
        _ => None,
    }
}

fn collect_cond_icmps(body: &Body, cond: Value, truth: bool, depth: u8, out: &mut Vec<(Value, Value, IntCC)>) {
    if depth == 0 || out.len() >= 8 {
        return;
    }
    match def_data(body, cond) {
        Some(InstData::Icmp { cond: cc, args }) => {
            let cc = if truth { cc } else { invert_cond(cc) };
            out.push((args[0], args[1], cc));
        }
        Some(InstData::Binary { op: BinaryOp::Band, args }) if truth => {
            collect_cond_icmps(body, args[0], true, depth - 1, out);
            collect_cond_icmps(body, args[1], true, depth - 1, out);
        }
        Some(InstData::Binary { op: BinaryOp::Bor, args }) if !truth => {
            collect_cond_icmps(body, args[0], false, depth - 1, out);
            collect_cond_icmps(body, args[1], false, depth - 1, out);
        }
        _ => {}
    }
}

fn edge_icmps(body: &Body, cfg: &Cfg, from: Block, to: Block) -> Vec<(Value, Value, IntCC)> {
    let mut out = Vec::new();
    let mut src = from;
    let mut dst = to;
    let Some(term) = body.terminator(src) else {
        return out;
    };
    if matches!(body.insts[term.index()], InstData::Jump { .. }) && cfg.edges_in[src.index()] == 1 {
        dst = src;
        src = cfg.preds(src)[0];
    }
    let Some(term) = body.terminator(src) else {
        return out;
    };
    let InstData::Brif {
        cond,
        then_dest,
        else_dest,
    } = body.insts[term.index()]
    else {
        return out;
    };
    let tb = body.block_call(then_dest).block;
    let eb = body.block_call(else_dest).block;
    if tb == eb || (tb != dst && eb != dst) {
        return out;
    }
    collect_cond_icmps(body, cond, tb == dst, 4, &mut out);
    out
}

fn edge_icmp(body: &Body, cfg: &Cfg, from: Block, to: Block) -> Option<(Value, Value, IntCC)> {
    edge_icmps(body, cfg, from, to).into_iter().next()
}

fn value_dominates(body: &Body, cfg: &Cfg, inst_block: &[u32], val: Value, block: Block) -> bool {
    match body.values[val.index()].def {
        ValueDef::Param(b, _) => b != block && cfg.dominates(b, block),
        ValueDef::Result(inst, _) => {
            if matches!(body.insts[inst.index()], InstData::Iconst { .. }) {
                return true;
            }
            let b = inst_block.get(inst.index()).copied().unwrap_or(u32::MAX);
            if b != u32::MAX {
                let def_b = Block(b);
                return def_b != block && cfg.dominates(def_b, block);
            }
            false
        }
        _ => false,
    }
}

fn edge_rel_for(body: &Body, cmp: (Value, Value, IntCC), val: Value) -> Option<(IntCC, Value)> {
    let (la, lb, cc) = cmp;
    let same = |u: Value, v: Value| -> bool { u == v || (iconst_of(body, u).is_some() && iconst_of(body, u) == iconst_of(body, v)) };
    if same(la, val) {
        Some((cc, lb))
    } else if same(lb, val) {
        Some((swap_cond(cc), la))
    } else {
        None
    }
}

fn merge_edge_cc(a: IntCC, b: IntCC) -> Option<IntCC> {
    match (a, b) {
        (x, y) if x == y => Some(x),
        (IntCC::Ult, IntCC::Ule)
        | (IntCC::Ule, IntCC::Ult)
        | (IntCC::Eq, IntCC::Ule)
        | (IntCC::Ule, IntCC::Eq)
        | (IntCC::Eq, IntCC::Ult)
        | (IntCC::Ult, IntCC::Eq) => Some(IntCC::Ule),
        (IntCC::Ugt, IntCC::Uge)
        | (IntCC::Uge, IntCC::Ugt)
        | (IntCC::Eq, IntCC::Uge)
        | (IntCC::Uge, IntCC::Eq)
        | (IntCC::Eq, IntCC::Ugt)
        | (IntCC::Ugt, IntCC::Eq) => Some(IntCC::Uge),
        (IntCC::Slt, IntCC::Sle)
        | (IntCC::Sle, IntCC::Slt)
        | (IntCC::Eq, IntCC::Sle)
        | (IntCC::Sle, IntCC::Eq)
        | (IntCC::Eq, IntCC::Slt)
        | (IntCC::Slt, IntCC::Eq) => Some(IntCC::Sle),
        (IntCC::Sgt, IntCC::Sge)
        | (IntCC::Sge, IntCC::Sgt)
        | (IntCC::Eq, IntCC::Sge)
        | (IntCC::Sge, IntCC::Eq)
        | (IntCC::Eq, IntCC::Sgt)
        | (IntCC::Sgt, IntCC::Eq) => Some(IntCC::Sge),
        _ => None,
    }
}

fn edge_add_step(body: &Body, va: Value, vb: Value, mask: u128) -> Option<u128> {
    if let (Some(ka), Some(kb)) = (iconst_of(body, va), iconst_of(body, vb)) {
        let diff = kb.wrapping_sub(ka) & mask;
        return (diff != 0).then_some(diff);
    }
    iv_add_step(body, va, vb).filter(|&step| (step & mask) != 0)
}

fn learn_common_edge_facts(body: &Body, cfg: &Cfg, inst_block: &[u32], repl: &Repl, facts: &mut Facts, block: Block) {
    if block == body.entry() {
        return;
    }
    let params = &body.blocks[block.index()].params;
    if params.is_empty() {
        return;
    }
    let preds = cfg.preds(block);
    if preds.len() < 2 || preds.len() > 8 {
        return;
    }
    let np = preds.len();
    let mut calls = [nanorust_ir::BlockCall(0); 8];
    let mut cmps_flat: [(Value, Value, IntCC); 64] = [(Value(0), Value(0), IntCC::Eq); 64];
    let mut cmps_start = [0usize; 9];
    let mut cmps_len = 0usize;
    for (p_i, &pred) in preds.iter().enumerate() {
        let Some(call) = unique_edge(body, pred, block) else {
            return;
        };
        calls[p_i] = call;
        cmps_start[p_i] = cmps_len;
        for (a, b, cc) in edge_icmps(body, cfg, pred, block) {
            if cmps_len < 64 {
                cmps_flat[cmps_len] = (repl.get(a), repl.get(b), cc);
                cmps_len += 1;
            }
        }
        cmps_start[p_i + 1] = cmps_len;
    }
    for (idx, &param) in params.iter().enumerate() {
        let ty = body.value_type(param);
        if !ty.is_int() || ty == Type::Ptr {
            continue;
        }
        let mut vals = [Value(0); 8];
        for p_i in 0..np {
            vals[p_i] = repl.get(body.block_call_args(calls[p_i])[idx]);
        }
        let mut common: Option<(IntCC, Value)> = None;
        let mut ok = true;
        let mut deferred = [0usize; 8];
        let mut def_len = 0usize;
        let mut has_entry = false;
        for p_i in 0..np {
            let v = vals[p_i];
            let p_cmps = &cmps_flat[cmps_start[p_i]..cmps_start[p_i + 1]];
            let is_back = cfg.dominates(block, preds[p_i]);
            if !is_back {
                has_entry = true;
            }
            if is_back && v == param {
                deferred[def_len] = p_i;
                def_len += 1;
                continue;
            }
            if is_back
                && p_cmps
                    .iter()
                    .any(|&cmp| edge_rel_for(body, cmp, v).is_some_and(|(_, rhs)| rhs == param))
            {
                deferred[def_len] = p_i;
                def_len += 1;
                continue;
            }
            if let Some((prev_cc, prev_rhs)) = common {
                let matched = p_cmps.iter().find_map(|&cmp| {
                    let (cc, rhs) = edge_rel_for(body, cmp, v)?;
                    let same_rhs =
                        prev_rhs == rhs || (iconst_of(body, prev_rhs).is_some() && iconst_of(body, prev_rhs) == iconst_of(body, rhs));
                    same_rhs.then(|| merge_edge_cc(prev_cc, cc)).flatten()
                });
                if let Some(merged) = matched {
                    common = Some((merged, prev_rhs));
                } else if cfg.dominates(preds[p_i], block) {
                    deferred[def_len] = p_i;
                    def_len += 1;
                } else {
                    ok = false;
                    break;
                }
            } else {
                let first = p_cmps
                    .iter()
                    .find_map(|&cmp| edge_rel_for(body, cmp, v).filter(|&(_, rhs)| !is_back || rhs != param));
                if let Some((cc, rhs)) = first {
                    common = Some((cc, rhs));
                } else if cfg.dominates(preds[p_i], block) {
                    deferred[def_len] = p_i;
                    def_len += 1;
                } else {
                    ok = false;
                    break;
                }
            }
        }
        if ok && !has_entry {
            ok = false;
        }
        if ok && def_len > 0 {
            if let Some((mut cc, rhs)) = common {
                for &p_i in &deferred[..def_len] {
                    let v = vals[p_i];
                    let p_cmps = &cmps_flat[cmps_start[p_i]..cmps_start[p_i + 1]];
                    if cfg.dominates(block, preds[p_i]) {
                        let preserves = if v == param {
                            true
                        } else {
                            p_cmps.iter().any(|&cmp| {
                                edge_rel_for(body, cmp, v).is_some_and(|(back_cc, back_rhs)| {
                                    back_rhs == param
                                        && match cc {
                                            IntCC::Ult | IntCC::Ule => matches!(back_cc, IntCC::Ult | IntCC::Ule | IntCC::Eq),
                                            IntCC::Ugt | IntCC::Uge => matches!(back_cc, IntCC::Ugt | IntCC::Uge | IntCC::Eq),
                                            IntCC::Slt | IntCC::Sle => matches!(back_cc, IntCC::Slt | IntCC::Sle | IntCC::Eq),
                                            IntCC::Sgt | IntCC::Sge => matches!(back_cc, IntCC::Sgt | IntCC::Sge | IntCC::Eq),
                                            IntCC::Eq => back_cc == IntCC::Eq,
                                            IntCC::Ne => back_cc == IntCC::Eq,
                                        }
                                })
                            })
                        };
                        if !preserves {
                            ok = false;
                            break;
                        }
                    } else if cfg.dominates(preds[p_i], block) {
                        if facts.query(body, cc, v, rhs) == Some(true) {
                            continue;
                        }
                        let weak = match cc {
                            IntCC::Ult => Some(IntCC::Ule),
                            IntCC::Ugt => Some(IntCC::Uge),
                            IntCC::Slt => Some(IntCC::Sle),
                            IntCC::Sgt => Some(IntCC::Sge),
                            _ => None,
                        };
                        if let Some(wcc) = weak
                            && facts.query(body, wcc, v, rhs) == Some(true)
                        {
                            cc = wcc;
                        } else {
                            ok = false;
                            break;
                        }
                    } else {
                        ok = false;
                        break;
                    }
                }
                common = Some((cc, rhs));
            } else {
                ok = false;
            }
        }
        if ok
            && let Some((cc, rhs)) = common
            && value_dominates(body, cfg, inst_block, rhs, block)
        {
            facts.push_fact(
                body,
                Fact {
                    a: param,
                    b: rhs,
                    cond: cc,
                },
            );
            let r_rhs = facts.eval_range(body, rhs, 0);
            if r_rhs.is_valid() {
                match cc {
                    IntCC::Ule => {
                        facts.narrow(body, param, Range { lo: 0, hi: r_rhs.hi });
                    }
                    IntCC::Ult => {
                        if r_rhs.hi > 0 {
                            facts.narrow(body, param, Range { lo: 0, hi: r_rhs.hi - 1 });
                        }
                    }
                    IntCC::Uge => {
                        facts.narrow(
                            body,
                            param,
                            Range {
                                lo: r_rhs.lo,
                                hi: ty.mask(),
                            },
                        );
                        if r_rhs.lo > 0 {
                            facts.mark_nonzero(param);
                        }
                    }
                    IntCC::Ugt => {
                        let lo = r_rhs.lo.saturating_add(1).min(ty.mask());
                        facts.narrow(body, param, Range { lo, hi: ty.mask() });
                        facts.mark_nonzero(param);
                    }
                    _ => {}
                }
            }
        }
    }
    if params.len() <= 16 {
        for (ilo, &plo) in params.iter().enumerate() {
            let ty = body.value_type(plo);
            if !ty.is_int() || ty == Type::Ptr {
                continue;
            }
            for (ihi, &phi) in params.iter().enumerate() {
                if ilo == ihi || body.value_type(phi) != ty {
                    continue;
                }
                let mut all_lt = true;
                let mut entry_hi_bound: Option<Value> = None;
                let mut hi_bounded = true;
                let mut has_entry_edge = false;
                for p_i in 0..np {
                    let vlo = repl.get(body.block_call_args(calls[p_i])[ilo]);
                    let vhi = repl.get(body.block_call_args(calls[p_i])[ihi]);
                    let p_cmps = &cmps_flat[cmps_start[p_i]..cmps_start[p_i + 1]];
                    let is_back = cfg.dominates(block, preds[p_i]);
                    let edge_lt = p_cmps.iter().any(|&cmp| {
                        edge_rel_for(body, cmp, vlo).is_some_and(|(cc, rhs)| rhs == vhi && cc == IntCC::Ult)
                            || (iconst_of(body, vlo) == Some(0)
                                && edge_rel_for(body, cmp, vhi)
                                    .is_some_and(|(cc, rhs)| iconst_of(body, rhs) == Some(0) && matches!(cc, IntCC::Ne | IntCC::Ugt)))
                    }) || (iconst_of(body, vlo) == Some(0) && is_nonzero_branch(body, preds[p_i], block, vhi))
                        || (!is_back && facts.query(body, IntCC::Ult, vlo, vhi) == Some(true));
                    if !edge_lt {
                        all_lt = false;
                        break;
                    }
                    if !is_back {
                        has_entry_edge = true;
                        let bnd = if value_dominates(body, cfg, inst_block, vhi, block) {
                            Some(vhi)
                        } else {
                            None
                        };
                        match (entry_hi_bound, bnd) {
                            (None, Some(b)) => entry_hi_bound = Some(b),
                            (Some(prev), Some(b)) if prev == b => {}
                            _ => hi_bounded = false,
                        }
                    } else if vhi != phi {
                        let preserves_hi = match def_data(body, vhi) {
                            Some(InstData::Select { args: [_, t, f] }) => {
                                let t = repl.get(t);
                                let f = repl.get(f);
                                (t == phi && Facts::midpoint_of(body, f) == Some((plo, phi)))
                                    || (f == phi && Facts::midpoint_of(body, t) == Some((plo, phi)))
                            }
                            _ => Facts::midpoint_of(body, vhi) == Some((plo, phi)),
                        };
                        if !preserves_hi {
                            hi_bounded = false;
                        }
                    }
                }
                if all_lt && has_entry_edge {
                    facts.push_fact(
                        body,
                        Fact {
                            a: plo,
                            b: phi,
                            cond: IntCC::Ult,
                        },
                    );
                    if hi_bounded && let Some(bnd) = entry_hi_bound {
                        facts.push_fact(
                            body,
                            Fact {
                                a: phi,
                                b: bnd,
                                cond: IntCC::Ule,
                            },
                        );
                    }
                }
            }
        }
        for (ia, &pa) in params.iter().enumerate() {
            let ty = body.value_type(pa);
            if !ty.is_int() || ty == Type::Ptr {
                continue;
            }
            let mask = ty.mask();
            for (ib, &pb) in params.iter().enumerate() {
                if ia == ib || body.value_type(pb) != ty {
                    continue;
                }
                let mut step_opt: Option<u128> = None;
                let mut all_match = true;
                for &call in &calls[..np] {
                    let va = repl.get(body.block_call_args(call)[ia]);
                    let vb = repl.get(body.block_call_args(call)[ib]);
                    let Some(s) = edge_add_step(body, va, vb, mask) else {
                        all_match = false;
                        break;
                    };
                    if let Some(prev) = step_opt {
                        if prev != s {
                            all_match = false;
                            break;
                        }
                    } else {
                        step_opt = Some(s);
                    }
                }
                if all_match && let Some(step) = step_opt {
                    if facts.add_eq.len() < FACTS_MAX {
                        facts.add_eq.push((pb, pa, step));
                    }
                    let rb = facts.eval_range(body, pb, 0);
                    if rb.is_valid() && rb.hi <= mask.saturating_sub(step) && rb.hi >= step {
                        let mut a_bounded = true;
                        for &call in &calls[..np] {
                            let va = repl.get(body.block_call_args(call)[ia]);
                            if va == pb {
                                continue;
                            }
                            if let Some(ka) = iconst_of(body, va)
                                && (ka & mask) <= rb.hi - step
                            {
                                continue;
                            }
                            let rva = facts.eval_range(body, va, 0);
                            if rva.is_valid() && rva.hi <= rb.hi - step {
                                continue;
                            }
                            a_bounded = false;
                            break;
                        }
                        if a_bounded {
                            facts.narrow(body, pa, Range { lo: 0, hi: rb.hi - step });
                        }
                    }
                }
            }
        }
    }
}

fn simplify_truthy_cond(body: &Body, facts: &Facts, repl: &Repl, mut cond: Value) -> (Value, bool) {
    let mut inverted = false;
    for _ in 0..4 {
        let cur = repl.get(cond);
        match def_data(body, cur) {
            Some(InstData::Cast {
                op: CastOp::Bitcast,
                to,
                arg,
            }) if to.is_int() && body.value_type(arg).is_int() && to.bytes() == body.value_type(arg).bytes() => {
                cond = arg;
            }
            Some(InstData::Cast {
                op: CastOp::Zext | CastOp::Sext,
                to,
                arg,
            }) if to.is_int() && body.value_type(arg).is_int() => {
                cond = arg;
            }
            Some(InstData::Select { args: [sc, t, f] }) => {
                let sc = repl.get(sc);
                let t = repl.get(t);
                let f = repl.get(f);
                if !body.value_type(sc).is_int() {
                    return (cur, inverted);
                }
                let t_zero = facts.exact_const(body, t) == Some(0);
                let f_zero = facts.exact_const(body, f) == Some(0);
                let t_nz = facts.is_nonzero(t) || facts.is_nonnull_stack_ptr(body, t) || {
                    let r = facts.eval_range(body, t, 0);
                    r.is_valid() && r.lo >= 1
                };
                let f_nz = facts.is_nonzero(f) || facts.is_nonnull_stack_ptr(body, f) || {
                    let r = facts.eval_range(body, f, 0);
                    r.is_valid() && r.lo >= 1
                };
                if t_nz && f_zero {
                    cond = sc;
                } else if t_zero && f_nz {
                    cond = sc;
                    inverted = !inverted;
                } else {
                    return (cur, inverted);
                }
            }
            _ => return (cur, inverted),
        }
    }
    (repl.get(cond), inverted)
}

fn resolve_known_select(body: &Body, facts: &Facts, repl: &Repl, mut v: Value) -> Value {
    for _ in 0..4 {
        let cur = repl.get(v);
        let Some(InstData::Select { args: [sc, t, f] }) = def_data(body, cur) else {
            return cur;
        };
        let sc = repl.get(sc);
        let truth = facts
            .flag(sc)
            .or_else(|| facts.is_nonzero(sc).then_some(true))
            .or_else(|| facts.exact_const(body, sc).map(|k| k != 0))
            .or_else(|| {
                if let Some(InstData::Icmp { cond, args }) = def_data(body, sc) {
                    facts.query(body, cond, repl.get(args[0]), repl.get(args[1]))
                } else {
                    None
                }
            });
        match truth {
            Some(true) => v = t,
            Some(false) => v = f,
            None => return cur,
        }
    }
    repl.get(v)
}

fn rewrite_select_list(body: &mut Body, facts: &Facts, repl: &Repl, range: std::ops::Range<usize>) -> bool {
    let mut updated = false;
    for index in range {
        let cur = body.pool[index];
        let next = resolve_known_select(body, facts, repl, cur);
        if next != cur {
            body.pool[index] = next;
            updated = true;
        }
    }
    updated
}

fn rewrite_select_call(body: &mut Body, facts: &Facts, repl: &Repl, call: BlockCall) -> bool {
    let range = body.block_calls[call.index()].args.range();
    rewrite_select_list(body, facts, repl, range)
}

fn rewrite_inst_selects(body: &mut Body, inst: Inst, facts: &Facts, repl: &Repl) -> bool {
    let mut updated = false;
    let mut data = body.insts[inst.index()];
    Body::map_direct_args(&mut data, |value| {
        let next = resolve_known_select(body, facts, repl, value);
        if next != value {
            updated = true;
        }
        next
    });
    if updated {
        body.insts[inst.index()] = data;
    }
    match data {
        InstData::Call { args, .. } | InstData::TailCall { args, .. } | InstData::Return { args } => {
            updated |= rewrite_select_list(body, facts, repl, args.range());
        }
        InstData::Invoke { args, .. } | InstData::X86 { args, .. } | InstData::Arm { args, .. } => {
            updated |= rewrite_select_list(body, facts, repl, args.range());
        }
        _ => {}
    }
    match data {
        InstData::Jump { dest } => {
            updated |= rewrite_select_call(body, facts, repl, dest);
        }
        InstData::Brif { then_dest, else_dest, .. } => {
            updated |= rewrite_select_call(body, facts, repl, then_dest);
            updated |= rewrite_select_call(body, facts, repl, else_dest);
        }
        InstData::Invoke { normal, cleanup, .. } => {
            updated |= rewrite_select_call(body, facts, repl, normal);
            updated |= rewrite_select_call(body, facts, repl, cleanup);
        }
        InstData::Switch { table, .. } => {
            let count = body.jump_tables[table.index()].cases.len();
            for index in 0..count {
                let call = body.jump_tables[table.index()].cases[index].1;
                updated |= rewrite_select_call(body, facts, repl, call);
            }
            let default = body.jump_tables[table.index()].default;
            updated |= rewrite_select_call(body, facts, repl, default);
        }
        _ => {}
    }
    updated
}

fn simplify_brif_select_args(body: &mut Body, repl: &Repl, cond: Value, dest: BlockCall, truth: bool) -> bool {
    let target_cond = repl.get(cond);
    let data = body.block_call(dest);
    let args = body.list(data.args).to_vec();
    let mut updated = false;
    let mut new_args = args.clone();
    for (i, &arg) in args.iter().enumerate() {
        let cur = repl.get(arg);
        let Some(InstData::Select { args: [sc, t, f] }) = def_data(body, cur) else {
            continue;
        };
        let sc_res = repl.get(sc);
        let known = if sc_res == target_cond {
            Some(truth)
        } else if let Some(InstData::Icmp { cond: cc, args: [a, b] }) = def_data(body, sc_res) {
            let ra = repl.get(a);
            let rb = repl.get(b);
            let a0 = iconst_of(body, ra) == Some(0);
            let b0 = iconst_of(body, rb) == Some(0);
            match cc {
                IntCC::Ne if (ra == target_cond && b0) || (rb == target_cond && a0) => Some(truth),
                IntCC::Eq if (ra == target_cond && b0) || (rb == target_cond && a0) => Some(!truth),
                _ => None,
            }
        } else {
            None
        };
        if let Some(take_true) = known {
            new_args[i] = if take_true { repl.get(t) } else { repl.get(f) };
            updated = true;
        }
    }
    if updated {
        let block = body.block_call(dest).block;
        crate::util::set_call(body, dest, block, &new_args);
    }
    updated
}

fn learn_merge_facts(body: &Body, cfg: &Cfg, repl: &Repl, facts: &mut Facts, block: Block) {
    if block == body.entry() || cfg.edges_in[block.index()] != 2 {
        return;
    }
    let preds = cfg.preds(block);
    if preds.len() != 2 || cfg.dominates(block, preds[0]) || cfg.dominates(block, preds[1]) {
        return;
    }
    let (Some(c0), Some(c1)) = (unique_edge(body, preds[0], block), unique_edge(body, preds[1], block)) else {
        return;
    };
    let a0 = body.block_call_args(c0);
    let a1 = body.block_call_args(c1);
    let cmp0 = edge_icmp(body, cfg, preds[0], block);
    let cmp1 = edge_icmp(body, cfg, preds[1], block);
    for (idx, &param) in body.blocks[block.index()].params.iter().enumerate() {
        let ty = body.value_type(param);
        if !ty.is_int() || ty == Type::Ptr {
            continue;
        }
        let v0 = repl.get(a0[idx]);
        let v1 = repl.get(a1[idx]);
        let r0 = facts.eval_range(body, v0, 0);
        let r1 = facts.eval_range(body, v1, 0);
        let implies_le = |cmp: Option<(Value, Value, IntCC)>, x: Value, y: Value| -> bool {
            let Some((la, lb, cc)) = cmp else {
                return false;
            };
            let la = repl.get(la);
            let lb = repl.get(lb);
            let same =
                |u: Value, v: Value| -> bool { u == v || (iconst_of(body, u).is_some() && iconst_of(body, u) == iconst_of(body, v)) };
            (same(la, x) && same(lb, y) && matches!(cc, IntCC::Ult | IntCC::Ule | IntCC::Eq))
                || (same(la, y) && same(lb, x) && matches!(cc, IntCC::Ugt | IntCC::Uge | IntCC::Eq))
        };
        if implies_le(cmp0, v0, v1) && implies_le(cmp1, v1, v0) {
            facts.push_fact(
                body,
                Fact {
                    a: param,
                    b: v0,
                    cond: IntCC::Ule,
                },
            );
            facts.push_fact(
                body,
                Fact {
                    a: param,
                    b: v1,
                    cond: IntCC::Ule,
                },
            );
            if r0.is_valid() && r1.is_valid() {
                facts.narrow(
                    body,
                    param,
                    Range {
                        lo: r0.lo.min(r1.lo),
                        hi: r0.hi.min(r1.hi),
                    },
                );
            }
        } else if implies_le(cmp0, v1, v0) && implies_le(cmp1, v0, v1) {
            facts.push_fact(
                body,
                Fact {
                    a: v0,
                    b: param,
                    cond: IntCC::Ule,
                },
            );
            facts.push_fact(
                body,
                Fact {
                    a: v1,
                    b: param,
                    cond: IntCC::Ule,
                },
            );
            if r0.is_valid() && r1.is_valid() {
                facts.narrow(
                    body,
                    param,
                    Range {
                        lo: r0.lo.max(r1.lo),
                        hi: r0.hi.max(r1.hi),
                    },
                );
            }
        } else if r0.is_valid() && r1.is_valid() {
            facts.narrow(
                body,
                param,
                Range {
                    lo: r0.lo.min(r1.lo),
                    hi: r0.hi.max(r1.hi),
                },
            );
        }
    }
}

fn collect_nonzero_leaves(body: &Body, cond: Value, depth: u8, out: &mut Vec<Value>) {
    if depth == 0 || out.len() >= 8 {
        return;
    }
    let v = body.resolve(cond);
    if let Some(InstData::Binary { op: BinaryOp::Band, args }) = def_data(body, v) {
        collect_nonzero_leaves(body, args[0], depth - 1, out);
        collect_nonzero_leaves(body, args[1], depth - 1, out);
    } else {
        out.push(v);
    }
}

fn collect_latch_path_guards(
    body: &Body,
    cfg: &Cfg,
    header: Block,
    from: Block,
    call: BlockCall,
    out_cmps: &mut Vec<(Value, Value, IntCC)>,
    out_nz: &mut Vec<Value>,
) {
    if let Some(term) = body.terminator(from)
        && let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[term.index()]
        && then_dest != else_dest
    {
        if call == then_dest {
            collect_cond_icmps(body, cond, true, 4, out_cmps);
            collect_nonzero_leaves(body, cond, 4, out_nz);
        } else if call == else_dest {
            collect_cond_icmps(body, cond, false, 4, out_cmps);
        }
    }
    let mut cur = from;
    for _ in 0..4 {
        if cur == header || cfg.edges_in[cur.index()] != 1 {
            break;
        }
        let pred = cfg.preds(cur)[0];
        if let Some(term) = body.terminator(pred)
            && let InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } = body.insts[term.index()]
        {
            let tb = body.block_call(then_dest).block;
            let eb = body.block_call(else_dest).block;
            if tb != eb && (tb == cur || eb == cur) {
                let truth = tb == cur;
                collect_cond_icmps(body, cond, truth, 4, out_cmps);
                if truth {
                    collect_nonzero_leaves(body, cond, 4, out_nz);
                }
            }
        }
        cur = pred;
    }
}

fn guards_upper_bound(body: &Body, facts: &Facts, repl: &Repl, cmps: &[(Value, Value, IntCC)], target: Value) -> Option<u128> {
    let mut best: Option<u128> = None;
    for &(a, b, cc) in cmps {
        let ra = repl.get(body.resolve(a));
        let rb = repl.get(body.resolve(b));
        let (other, norm_cc) = if ra == target {
            (rb, cc)
        } else if rb == target {
            (ra, swap_cond(cc))
        } else {
            continue;
        };
        let other_hi = iconst_of(body, other).or_else(|| {
            let r = facts.eval_range(body, other, 0);
            (r.is_valid() && r.hi < body.value_type(other).mask()).then_some(r.hi)
        });
        let cand = match norm_cc {
            IntCC::Ult => other_hi.and_then(|k| k.checked_sub(1)),
            IntCC::Ule => other_hi,
            _ => None,
        };
        if let Some(hi) = cand {
            best = Some(match best {
                Some(prev) => prev.min(hi),
                None => hi,
            });
        }
    }
    best
}

fn guards_nonzero(body: &Body, repl: &Repl, cmps: &[(Value, Value, IntCC)], nz: &[Value], target: Value) -> bool {
    if nz.iter().any(|&v| repl.get(body.resolve(v)) == target) {
        return true;
    }
    for &(a, b, cc) in cmps {
        let ra = repl.get(body.resolve(a));
        let rb = repl.get(body.resolve(b));
        let (other, norm_cc) = if ra == target {
            (rb, cc)
        } else if rb == target {
            (ra, swap_cond(cc))
        } else {
            continue;
        };
        match norm_cc {
            IntCC::Ne if iconst_of(body, other) == Some(0) => return true,
            IntCC::Ugt => return true,
            IntCC::Uge if iconst_of(body, other).is_some_and(|k| k >= 1) => return true,
            _ => {}
        }
    }
    false
}

fn learn_multi_latch_iv_ranges(body: &Body, cfg: &Cfg, repl: &Repl, facts: &mut Facts, block: Block) {
    if body.blocks[block.index()].params.is_empty() {
        return;
    }
    let mut entries: Vec<BlockCall> = Vec::new();
    let mut latches: Vec<(Block, BlockCall)> = Vec::new();
    for &pred in cfg.preds(block) {
        let Some(term) = body.terminator(pred) else {
            continue;
        };
        let is_latch = cfg.dominates(block, pred);
        crate::cfg::for_each_successor(body, term, |call| {
            if body.block_call(call).block == block {
                if is_latch {
                    latches.push((pred, call));
                } else {
                    entries.push(call);
                }
            }
        });
    }
    if entries.is_empty() || latches.is_empty() {
        return;
    }
    type LatchGuard = (Vec<(Value, Value, IntCC)>, Vec<Value>);
    let latch_guards: Vec<LatchGuard> = latches
        .iter()
        .map(|&(pred, call)| {
            let mut cmps = Vec::new();
            let mut nz = Vec::new();
            collect_latch_path_guards(body, cfg, block, pred, call, &mut cmps, &mut nz);
            (cmps, nz)
        })
        .collect();
    for (idx, &iv) in body.blocks[block.index()].params.iter().enumerate() {
        let ty = body.value_type(iv);
        if !ty.is_int() || ty == Type::Ptr {
            continue;
        }
        let mask = ty.mask();
        let mut init_hi = 0u128;
        let mut init_ok = true;
        for &ec in &entries {
            let v = repl.get(body.block_call_args(ec)[idx]);
            let r = facts.eval_range(body, v, 0);
            if !r.is_valid() || r.hi >= mask {
                init_ok = false;
                break;
            }
            init_hi = init_hi.max(r.hi);
        }
        if !init_ok {
            continue;
        }
        let mut bound = init_hi;
        let mut ok = true;
        for (&(_, lcall), (cmps, nz)) in latches.iter().zip(latch_guards.iter()) {
            let next_val = repl.get(body.block_call_args(lcall)[idx]);
            if next_val == iv {
                continue;
            }
            if is_iv_sub_one(body, iv, next_val, mask) {
                if !guards_nonzero(body, repl, cmps, nz, iv) {
                    ok = false;
                    break;
                }
                continue;
            }
            if let Some(step) = iv_add_step(body, iv, next_val)
                && step > 0
                && step < mask
            {
                if let Some(hi_iv) = guards_upper_bound(body, facts, repl, cmps, iv)
                    && hi_iv <= mask - step
                {
                    bound = bound.max(hi_iv + step);
                    continue;
                }
                if let Some(hi_nx) = guards_upper_bound(body, facts, repl, cmps, next_val)
                    && hi_nx < mask
                {
                    bound = bound.max(hi_nx);
                    continue;
                }
                ok = false;
                break;
            }
            if let Some(hi_nx) = guards_upper_bound(body, facts, repl, cmps, next_val)
                && hi_nx < mask
            {
                bound = bound.max(hi_nx);
                continue;
            }
            let nr = facts.eval_range(body, next_val, 0);
            if nr.is_valid() && nr.hi < mask {
                bound = bound.max(nr.hi);
                continue;
            }
            ok = false;
            break;
        }
        if ok && bound < mask {
            facts.narrow(body, iv, Range { lo: 0, hi: bound });
        }
    }
}

fn learn_loop_iv_ranges(body: &Body, cfg: &Cfg, inst_block: &[u32], repl: &Repl, facts: &mut Facts, block: Block) {
    if block == body.entry() {
        return;
    }
    if cfg.edges_in[block.index()] > 2 {
        learn_multi_latch_iv_ranges(body, cfg, repl, facts, block);
        return;
    }
    if cfg.edges_in[block.index()] != 2 {
        return;
    }
    let preds = cfg.preds(block);
    if preds.len() != 2 {
        return;
    }
    let (pre, latch) = match (cfg.dominates(block, preds[0]), cfg.dominates(block, preds[1])) {
        (false, true) => (preds[0], preds[1]),
        (true, false) => (preds[1], preds[0]),
        _ => return,
    };
    let (Some(pre_call), Some(latch_call)) = (unique_edge(body, pre, block), unique_edge(body, latch, block)) else {
        return;
    };
    let pre_args = body.block_call_args(pre_call);
    let latch_args = body.block_call_args(latch_call);
    for (idx, &iv) in body.blocks[block.index()].params.iter().enumerate() {
        let ty = body.value_type(iv);
        if !ty.is_int() || ty == Type::Ptr {
            continue;
        }
        let mask = ty.mask();
        let init_val = repl.get(pre_args[idx]);
        let next_val = repl.get(latch_args[idx]);
        if is_iv_sub_one(body, iv, next_val, mask) {
            let init_r = facts.eval_range(body, init_val, 0);
            let latch_stops_zero = is_nonzero_backedge(body, latch, block, next_val);
            let header_stops_zero = is_nonzero_header_guard(body, cfg, block, latch, iv);
            if header_stops_zero || (latch_stops_zero && (facts.is_nonzero(init_val) || (init_r.is_valid() && init_r.lo >= 1))) {
                facts.push_fact(
                    body,
                    Fact {
                        a: iv,
                        b: init_val,
                        cond: IntCC::Ule,
                    },
                );
                if init_r.is_valid() {
                    let lo = if latch_stops_zero && !header_stops_zero { 1 } else { 0 };
                    facts.narrow(body, iv, Range { lo, hi: init_r.hi });
                    if lo >= 1 {
                        facts.mark_nonzero(iv);
                    }
                }
                if latch_stops_zero && !header_stops_zero {
                    facts.push_fact(
                        body,
                        Fact {
                            a: next_val,
                            b: init_val,
                            cond: IntCC::Ult,
                        },
                    );
                }
            }
            continue;
        }
        let Some(step) = iv_add_step(body, iv, next_val) else {
            continue;
        };
        if step == 0 || step >= mask {
            continue;
        }
        let init_r = facts.eval_range(body, init_val, 0);
        if !init_r.is_valid() {
            continue;
        }
        if let Some((Some(hi_bound), _)) = branch_upper_bound(body, cfg, facts, latch, block, next_val)
            && init_r.hi <= hi_bound
            && hi_bound <= mask - step
        {
            facts.narrow(
                body,
                iv,
                Range {
                    lo: init_r.lo,
                    hi: hi_bound,
                },
            );
            if init_r.lo > 0 {
                facts.mark_nonzero(iv);
            }
            continue;
        }
        if let Some((Some(hi_iv), _)) = branch_upper_bound(body, cfg, facts, latch, block, iv)
            && hi_iv <= mask - step
            && init_r.hi <= hi_iv + step
        {
            facts.narrow(
                body,
                iv,
                Range {
                    lo: init_r.lo,
                    hi: hi_iv + step,
                },
            );
            if init_r.lo > 0 {
                facts.mark_nonzero(iv);
            }
            continue;
        }
        if let Some(latch_term) = body.terminator(latch)
            && let InstData::Brif {
                cond: lcond,
                then_dest,
                else_dest,
            } = body.insts[latch_term.index()]
        {
            let tb = body.block_call(then_dest).block;
            let eb = body.block_call(else_dest).block;
            let truth_opt = if tb == block && eb != block {
                Some(true)
            } else if eb == block && tb != block {
                Some(false)
            } else {
                None
            };
            if let Some(truth) = truth_opt
                && let Some(InstData::Icmp { cond: cc, args }) = def_data(body, repl.get(lcond))
            {
                let eff = if truth { cc } else { invert_cond(cc) };
                let (lcc, lhs, rhs) = if matches!(eff, IntCC::Uge | IntCC::Ugt) {
                    (swap_cond(eff), args[1], args[0])
                } else {
                    (eff, args[0], args[1])
                };
                if matches!(lcc, IntCC::Ule | IntCC::Ult)
                    && let Some(InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: iargs,
                    }) = def_data(body, body.resolve(lhs))
                {
                    let kv = if body.resolve(iargs[0]) == next_val {
                        iconst_of(body, iargs[1])
                    } else if body.resolve(iargs[1]) == next_val {
                        iconst_of(body, iargs[0])
                    } else if body.resolve(iargs[0]) == iv {
                        iconst_of(body, iargs[1]).filter(|&c| c <= mask).and_then(|c| c.checked_sub(step))
                    } else if body.resolve(iargs[1]) == iv {
                        iconst_of(body, iargs[0]).filter(|&c| c <= mask).and_then(|c| c.checked_sub(step))
                    } else {
                        None
                    };
                    if let Some(k) = kv
                        && k >= step
                        && k <= mask
                    {
                        let bound = body.resolve(rhs);
                        let bound_dom = match body.values[bound.index()].def {
                            ValueDef::Param(b, _) => b != block && cfg.dominates(b, block),
                            ValueDef::Result(i, _) => {
                                let b = inst_block.get(i.index()).copied().unwrap_or(u32::MAX);
                                b != u32::MAX && b != block.0 && cfg.dominates(Block(b), block)
                            }
                            ValueDef::Unused | ValueDef::Alias(_) => false,
                        };
                        let bound_r = facts.eval_range(body, bound, 0);
                        let gap = if lcc == IntCC::Ult { k.saturating_add(1) } else { k };
                        if bound_dom
                            && bound_r.is_valid()
                            && bound_r.hi <= mask - k
                            && init_r.hi == 0
                            && let Some(pre) = preds.iter().copied().find(|&p| p != latch)
                            && let Some(pre_term) = body.terminator(pre)
                            && let InstData::Brif {
                                cond: pcond,
                                then_dest: ptd,
                                else_dest: ped,
                            } = body.insts[pre_term.index()]
                        {
                            let ptb = body.block_call(ptd).block;
                            let peb = body.block_call(ped).block;
                            let p_truth = if ptb == block && peb != block {
                                Some(true)
                            } else if peb == block && ptb != block {
                                Some(false)
                            } else {
                                None
                            };
                            if let Some(pt) = p_truth
                                && let Some(InstData::Icmp { cond: pcc, args: pargs }) = def_data(body, repl.get(pcond))
                            {
                                let peff = if pt { pcc } else { invert_cond(pcc) };
                                let (plcc, plhs, prhs) = if matches!(peff, IntCC::Uge | IntCC::Ugt) {
                                    (swap_cond(peff), pargs[1], pargs[0])
                                } else {
                                    (peff, pargs[0], pargs[1])
                                };
                                let pre_ok = body.resolve(prhs) == bound
                                    && ((plcc == IntCC::Ule && iconst_of(body, plhs).is_some_and(|pk| pk >= gap))
                                        || (plcc == IntCC::Ult && iconst_of(body, plhs).is_some_and(|pk| pk.saturating_add(1) >= gap)));
                                if pre_ok {
                                    facts.narrow(
                                        body,
                                        iv,
                                        Range {
                                            lo: 0,
                                            hi: bound_r.hi.saturating_sub(gap),
                                        },
                                    );
                                    facts.push_gap_le(iv, bound, gap);
                                    facts.push_fact(
                                        body,
                                        Fact {
                                            a: iv,
                                            b: bound,
                                            cond: IntCC::Ult,
                                        },
                                    );
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some(term) = body.terminator(block)
            && let InstData::Brif { then_dest, else_dest, .. } = body.insts[term.index()]
        {
            let tb = body.block_call(then_dest).block;
            let eb = body.block_call(else_dest).block;
            if let Some(entry) = loop_body_entry(cfg, block, latch, tb, eb) {
                let direct_bound = branch_upper_bound(body, cfg, facts, block, entry, iv);
                let next_bound = if direct_bound.is_none() {
                    branch_upper_bound(body, cfg, facts, block, entry, next_val)
                        .and_then(|(hi, _)| hi.filter(|&h| h >= step).map(|h| (Some(h - step), false)))
                } else {
                    None
                };
                let from_next = direct_bound.is_none() && next_bound.is_some();
                if let Some((opt_hi, strict_lt)) = direct_bound.or(next_bound) {
                    let guard_margin = if from_next { step.saturating_mul(2) } else { step };
                    if let Some(hi_in_body) = opt_hi
                        && hi_in_body <= mask.saturating_sub(guard_margin)
                        && init_r.hi <= hi_in_body + step
                    {
                        facts.narrow(
                            body,
                            iv,
                            Range {
                                lo: init_r.lo,
                                hi: hi_in_body + step,
                            },
                        );
                        if init_r.lo > 0 {
                            facts.mark_nonzero(iv);
                        }
                    } else if strict_lt && step == 1 && init_r.lo > 0 {
                        facts.narrow(body, iv, Range { lo: init_r.lo, hi: mask });
                        facts.mark_nonzero(iv);
                    }
                }
                if step == 1
                    && let InstData::Brif { cond: br_cond, .. } = body.insts[term.index()]
                    && let Some(InstData::Icmp { cond: cc, args }) = def_data(body, repl.get(br_cond))
                {
                    let enter_cc = if entry == tb { cc } else { invert_cond(cc) };
                    let pair = if args[0] == iv {
                        Some((enter_cc, args[1]))
                    } else if args[1] == iv {
                        Some((swap_cond(enter_cc), args[0]))
                    } else {
                        None
                    };
                    if let Some((norm_cc, raw_bound)) = pair {
                        let bound = body.resolve(raw_bound);
                        let bound_dom = match body.values[bound.index()].def {
                            ValueDef::Param(b, _) => b != block && cfg.dominates(b, block),
                            ValueDef::Result(i, _) => {
                                let b = inst_block.get(i.index()).copied().unwrap_or(u32::MAX);
                                b != u32::MAX && b != block.0 && cfg.dominates(Block(b), block)
                            }
                            ValueDef::Unused | ValueDef::Alias(_) => false,
                        };
                        let smax = mask >> 1;
                        if norm_cc == IntCC::Ne {
                            if bound_dom && (init_r.hi == 0 || facts.query(body, IntCC::Ule, init_val, bound) == Some(true)) {
                                facts.push_fact(
                                    body,
                                    Fact {
                                        a: iv,
                                        b: bound,
                                        cond: IntCC::Ule,
                                    },
                                );
                                let bound_r = facts.eval_range(body, bound, 0);
                                if bound_r.is_valid() {
                                    facts.narrow(
                                        body,
                                        iv,
                                        Range {
                                            lo: init_r.lo,
                                            hi: bound_r.hi,
                                        },
                                    );
                                }
                            }
                        } else if norm_cc == IntCC::Ult {
                            facts.narrow(body, iv, Range { lo: init_r.lo, hi: mask });
                            if init_r.lo > 0 {
                                facts.mark_nonzero(iv);
                            }
                            if bound_dom && (init_r.hi == 0 || facts.query(body, IntCC::Ule, init_val, bound) == Some(true)) {
                                facts.push_fact(
                                    body,
                                    Fact {
                                        a: iv,
                                        b: bound,
                                        cond: IntCC::Ule,
                                    },
                                );
                                let bound_r = facts.eval_range(body, bound, 0);
                                if bound_r.is_valid() {
                                    facts.narrow(
                                        body,
                                        iv,
                                        Range {
                                            lo: init_r.lo,
                                            hi: bound_r.hi,
                                        },
                                    );
                                }
                            }
                        } else if norm_cc == IntCC::Slt && init_r.hi <= smax {
                            facts.narrow(body, iv, Range { lo: init_r.lo, hi: smax });
                            if init_r.lo > 0 {
                                facts.mark_nonzero(iv);
                            }
                            if bound_dom {
                                let bound_r = facts.eval_range(body, bound, 0);
                                let init_sle_bound = (init_r.hi == 0 && bound_r.is_valid() && bound_r.hi <= smax)
                                    || facts.query(body, IntCC::Sle, init_val, bound) == Some(true);
                                if init_sle_bound {
                                    facts.push_fact(
                                        body,
                                        Fact {
                                            a: iv,
                                            b: bound,
                                            cond: IntCC::Sle,
                                        },
                                    );
                                    if bound_r.is_valid() && bound_r.hi <= smax {
                                        facts.push_fact(
                                            body,
                                            Fact {
                                                a: iv,
                                                b: bound,
                                                cond: IntCC::Ule,
                                            },
                                        );
                                        facts.narrow(
                                            body,
                                            iv,
                                            Range {
                                                lo: init_r.lo,
                                                hi: bound_r.hi,
                                            },
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

enum StaticRange {
    SelfLoop,
    Bounded(Range),
    Unknown,
}

#[allow(clippy::too_many_arguments)]
fn eval_static_phi_range(
    body: &Body,
    cfg: &Cfg,
    inst_block: &[u32],
    repl: &Repl,
    facts: &Facts,
    target_block: Block,
    self_param: Value,
    v: Value,
    depth: u8,
) -> StaticRange {
    if depth > 6 {
        return StaticRange::Unknown;
    }
    let v = repl.get(v);
    if v == self_param {
        return StaticRange::SelfLoop;
    }
    let ty = body.value_type(v);
    if !ty.is_int() || ty == Type::Ptr {
        return StaticRange::Unknown;
    }
    if let Some(imm) = iconst_of(body, v) {
        return StaticRange::Bounded(Range { lo: imm, hi: imm });
    }
    if let Some(data) = def_data(body, v) {
        match data {
            InstData::Icmp { .. } | InstData::Fcmp { .. } => {
                return StaticRange::Bounded(Range { lo: 0, hi: 1 });
            }
            InstData::Select { args } => {
                let rt = eval_static_phi_range(body, cfg, inst_block, repl, facts, target_block, self_param, args[1], depth + 1);
                let rf = eval_static_phi_range(body, cfg, inst_block, repl, facts, target_block, self_param, args[2], depth + 1);
                return match (rt, rf) {
                    (StaticRange::SelfLoop, other) | (other, StaticRange::SelfLoop) => other,
                    (StaticRange::Bounded(a), StaticRange::Bounded(b)) => StaticRange::Bounded(Range {
                        lo: a.lo.min(b.lo),
                        hi: a.hi.max(b.hi),
                    }),
                    _ => StaticRange::Unknown,
                };
            }
            InstData::Cast { op: CastOp::Zext, arg, .. } => {
                let inner = eval_static_phi_range(body, cfg, inst_block, repl, facts, target_block, self_param, arg, depth + 1);
                return match inner {
                    StaticRange::Bounded(r) => StaticRange::Bounded(r),
                    _ => {
                        let ft = body.value_type(repl.get(arg));
                        if ft.is_int() && ft.bytes() < ty.bytes() {
                            StaticRange::Bounded(Range { lo: 0, hi: ft.mask() })
                        } else {
                            StaticRange::Unknown
                        }
                    }
                };
            }
            InstData::Binary { op: BinaryOp::Band, args } => {
                if let Some(mask) = iconst_of(body, repl.get(args[1])).or_else(|| iconst_of(body, repl.get(args[0]))) {
                    return StaticRange::Bounded(Range { lo: 0, hi: mask });
                }
            }
            InstData::Binary { op: BinaryOp::Iadd, args } => {
                if let (StaticRange::Bounded(a), StaticRange::Bounded(b)) = (
                    eval_static_phi_range(body, cfg, inst_block, repl, facts, target_block, self_param, args[0], depth + 1),
                    eval_static_phi_range(body, cfg, inst_block, repl, facts, target_block, self_param, args[1], depth + 1),
                ) && let Some(hi) = a.hi.checked_add(b.hi)
                    && hi <= ty.mask()
                {
                    return StaticRange::Bounded(Range { lo: a.lo + b.lo, hi });
                }
            }
            _ => {}
        }
    }
    if value_dominates(body, cfg, inst_block, v, target_block) {
        let r = facts.eval_range(body, v, 0);
        if r.is_valid() && (r.lo > 0 || r.hi < ty.mask()) {
            return StaticRange::Bounded(r);
        }
    }
    StaticRange::Unknown
}

#[allow(clippy::too_many_arguments)]
fn learn_phi_static_ranges(
    body: &Body,
    cfg: &Cfg,
    inst_block: &[u32],
    repl: &Repl,
    facts: &mut Facts,
    block: Block,
    incoming_calls: &mut Vec<BlockCall>,
) {
    if block == body.entry() || body.blocks[block.index()].catch || body.blocks[block.index()].params.is_empty() {
        return;
    }
    let preds = cfg.preds(block);
    if preds.len() < 2 || preds.len() > 16 {
        return;
    }
    let n_params = body.blocks[block.index()].params.len();
    incoming_calls.clear();
    for &pred in preds {
        let Some(term) = body.terminator(pred) else { return };
        let mut bad = false;
        crate::cfg::for_each_successor(body, term, |call| {
            if body.block_calls[call.index()].block == block {
                if body.block_call_args(call).len() != n_params {
                    bad = true;
                } else {
                    incoming_calls.push(call);
                }
            }
        });
        if bad {
            return;
        }
    }
    if incoming_calls.len() < 2 {
        return;
    }
    for (idx, &param) in body.blocks[block.index()].params.iter().enumerate() {
        let ty = body.value_type(param);
        if !ty.is_int() || ty == Type::Ptr {
            continue;
        }
        let mut hull: Option<Range> = None;
        let mut ok = true;
        for &call in incoming_calls.iter() {
            let arg = body.block_call_args(call)[idx];
            match eval_static_phi_range(body, cfg, inst_block, repl, facts, block, param, arg, 0) {
                StaticRange::SelfLoop => {}
                StaticRange::Bounded(r) if r.is_valid() => {
                    hull = Some(match hull {
                        Some(h) => Range {
                            lo: h.lo.min(r.lo),
                            hi: h.hi.max(r.hi),
                        },
                        None => r,
                    });
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok
            && let Some(h) = hull
            && (h.lo > 0 || h.hi < ty.mask())
        {
            facts.narrow(body, param, h);
            if h.lo > 0 {
                facts.mark_nonzero(param);
            }
        }
    }
}

struct CondScratch {
    inst_block: Vec<u32>,
    facts: Facts,
    marks: Vec<(usize, usize, usize, usize, usize, usize, usize)>,
    scratch: Vec<Inst>,
    stack: Vec<(Block, bool)>,
    phi_calls: Vec<BlockCall>,
    eq_peers: Vec<Value>,
}

impl CondScratch {
    fn new() -> Self {
        Self {
            inst_block: Vec::new(),
            facts: Facts::new(0),
            marks: Vec::new(),
            scratch: Vec::new(),
            stack: Vec::new(),
            phi_calls: Vec::new(),
            eq_peers: Vec::new(),
        }
    }
}

thread_local! {
    static COND_SCRATCH: RefCell<CondScratch> = RefCell::new(CondScratch::new());
}

pub fn run_with_noalias(body: &mut Body, _noalias: &[Option<u32>]) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let mut cfg = crate::cfg::borrow_cfg(body);
    if cfg.rpo.len() < body.layout.len() {
        remove_unreachable(body);
        cfg.rebuild(body);
    }
    let mut repl = crate::util::borrow_repl(body);
    let mut changed = false;
    COND_SCRATCH.with(|cell| {
        let mut st = cell.borrow_mut();
        st.inst_block.clear();
        st.inst_block.resize(body.insts.len(), u32::MAX);
        for &b in &body.layout {
            for &i in &body.blocks[b.index()].insts {
                st.inst_block[i.index()] = b.0;
            }
        }
        st.facts.reset(body.values.len());
        st.marks.clear();
        st.scratch.clear();
        st.stack.clear();
        st.stack.push((body.entry(), false));
        let CondScratch {
            inst_block,
            facts,
            marks,
            scratch,
            stack,
            phi_calls,
            eq_peers,
        } = &mut *st;
        while let Some((block, leaving)) = stack.pop() {
            if leaving {
                let (list, sub_facts, add_eq, gap_le, flags, nonzero, trail) = marks.pop().expect("scope mark");
                facts.list.truncate(list);
                facts.sub_facts = sub_facts;
                facts.add_eq.truncate(add_eq);
                facts.gap_le.truncate(gap_le);
                while facts.flag_trail.len() > flags {
                    let (idx, prev) = facts.flag_trail.pop().expect("flag trail");
                    facts.flags[idx] = prev;
                }
                while facts.nonzero_trail.len() > nonzero {
                    let idx = facts.nonzero_trail.pop().expect("nonzero trail");
                    facts.nonzero[idx] = false;
                }
                while facts.range_trail.len() > trail {
                    let (idx, prev) = facts.range_trail.pop().expect("trail");
                    facts.ranges[idx] = prev;
                }
                continue;
            }
            marks.push((
                facts.list.len(),
                facts.sub_facts,
                facts.add_eq.len(),
                facts.gap_le.len(),
                facts.flag_trail.len(),
                facts.nonzero_trail.len(),
                facts.range_trail.len(),
            ));
            if let Some((cond, truth)) = edge_fact(body, &cfg, block) {
                let cond = repl.get(cond);
                learn(body, facts, cond, truth);
            } else if let Some((arg, key)) = switch_edge_fact(body, &cfg, block) {
                let mut cur = repl.get(arg);
                let mut cur_key = key;
                loop {
                    facts.narrow(body, cur, Range { lo: cur_key, hi: cur_key });
                    if cur_key != 0 {
                        facts.mark_nonzero(cur);
                    }
                    eq_peers.clear();
                    for fact in &facts.list {
                        if fact.cond == IntCC::Eq {
                            if fact.a == cur && fact.b != cur {
                                eq_peers.push(fact.b);
                            } else if fact.b == cur && fact.a != cur {
                                eq_peers.push(fact.a);
                            }
                        }
                    }
                    for &peer in eq_peers.iter() {
                        if body.value_type(peer) == body.value_type(cur) {
                            facts.narrow(body, peer, Range { lo: cur_key, hi: cur_key });
                            if cur_key != 0 {
                                facts.mark_nonzero(peer);
                            }
                        }
                    }
                    match def_data(body, cur) {
                        Some(InstData::Cast {
                            op: CastOp::Zext,
                            arg: inner,
                            ..
                        }) => {
                            let inner = repl.get(inner);
                            let inner_mask = body.value_type(inner).mask();
                            if cur_key > inner_mask {
                                break;
                            }
                            cur = inner;
                        }
                        Some(InstData::Cast {
                            op: CastOp::Sext,
                            arg: inner,
                            ..
                        }) => {
                            let inner = repl.get(inner);
                            let inner_ty = body.value_type(inner);
                            let masked = cur_key & inner_ty.mask();
                            if (inner_ty.sign_extend(masked) as u128 & body.value_type(cur).mask()) != cur_key {
                                break;
                            }
                            cur = inner;
                            cur_key = masked;
                        }
                        _ => break,
                    }
                }
            } else if let Some((arg, table)) = switch_default_edge(body, &cfg, block) {
                let arg = repl.get(arg);
                let r = facts.eval_range(body, arg, 0);
                if r.is_valid() && r.hi - r.lo < 64 {
                    let cases = &body.jump_tables[table.index()].cases;
                    let mut new_lo: Option<u128> = None;
                    let mut new_hi: u128 = 0;
                    for k in r.lo..=r.hi {
                        if !cases.iter().any(|&(ck, _)| ck == k) {
                            if new_lo.is_none() {
                                new_lo = Some(k);
                            }
                            new_hi = k;
                        }
                    }
                    if let Some(lo) = new_lo {
                        facts.narrow(body, arg, Range { lo, hi: new_hi });
                        if lo > 0 {
                            facts.mark_nonzero(arg);
                        }
                    }
                }
            }
            learn_merge_facts(body, &cfg, &repl, facts, block);
            learn_common_edge_facts(body, &cfg, inst_block, &repl, facts, block);
            learn_loop_iv_ranges(body, &cfg, inst_block, &repl, facts, block);
            learn_phi_static_ranges(body, &cfg, inst_block, &repl, facts, block, phi_calls);
            let mut out = std::mem::take(&mut body.blocks[block.index()].insts);
            scratch.clear();
            scratch.extend_from_slice(&out);
            out.clear();
            for inst in scratch.iter().copied() {
                repl.rewrite_inst(body, inst);
                if rewrite_inst_selects(body, inst, facts, &repl) {
                    changed = true;
                }
                match body.insts[inst.index()] {
                    InstData::StackAddr { .. } | InstData::DataAddr { .. } | InstData::FuncAddr { .. } => {
                        facts.mark_nonzero(body.inst_results(inst)[0]);
                    }
                    InstData::Load {
                        addr, offset: 0, flags, ..
                    } if !flags.volatile => {
                        facts.mark_nonzero(addr);
                    }
                    InstData::Store { mut args, offset, flags } => {
                        if offset == 0 && !flags.volatile {
                            facts.mark_nonzero(args[1]);
                        }
                        let val_ty = body.value_type(args[0]);
                        if val_ty.is_int()
                            && val_ty != Type::Ptr
                            && iconst_of(body, args[0]).is_none()
                            && let Some(k) = facts.exact_const(body, args[0])
                            && fits_imm32(val_ty, k)
                        {
                            args[0] = iconst(body, &mut out, val_ty, k);
                            body.insts[inst.index()] = InstData::Store { args, offset, flags };
                            changed = true;
                        }
                    }
                    InstData::Memcpy { mut args } => {
                        if iconst_of(body, args[2]).is_none()
                            && let Some(k) = facts.exact_const(body, args[2])
                        {
                            args[2] = iconst(body, &mut out, body.value_type(args[2]), k);
                            body.insts[inst.index()] = InstData::Memcpy { args };
                            changed = true;
                        }
                    }
                    InstData::Memmove { mut args } => {
                        if iconst_of(body, args[2]).is_none()
                            && let Some(k) = facts.exact_const(body, args[2])
                        {
                            args[2] = iconst(body, &mut out, body.value_type(args[2]), k);
                            body.insts[inst.index()] = InstData::Memmove { args };
                            changed = true;
                        }
                    }
                    InstData::Memset { mut args } => {
                        let mut updated = false;
                        if iconst_of(body, args[1]).is_none()
                            && let Some(k) = facts.exact_const(body, args[1])
                        {
                            args[1] = iconst(body, &mut out, body.value_type(args[1]), k);
                            updated = true;
                        }
                        if iconst_of(body, args[2]).is_none()
                            && let Some(k) = facts.exact_const(body, args[2])
                        {
                            args[2] = iconst(body, &mut out, body.value_type(args[2]), k);
                            updated = true;
                        }
                        if updated {
                            body.insts[inst.index()] = InstData::Memset { args };
                            changed = true;
                        }
                    }
                    InstData::Call { args, .. }
                    | InstData::TailCall { args, .. }
                    | InstData::Invoke { args, .. }
                    | InstData::Return { args } => {
                        for idx in args.range() {
                            let arg = body.pool[idx];
                            let ty = body.value_type(arg);
                            if ty.is_int()
                                && ty != Type::Ptr
                                && iconst_of(body, arg).is_none()
                                && let Some(k) = facts.exact_const(body, arg)
                                && fits_imm32(ty, k)
                            {
                                body.pool[idx] = iconst(body, &mut out, ty, k);
                                changed = true;
                            } else if ty == Type::Ptr
                                && let Some(InstData::Cast {
                                    op: CastOp::Bitcast,
                                    to: Type::Ptr,
                                    arg: inner,
                                }) = def_data(body, arg)
                            {
                                let inner_ty = body.value_type(inner);
                                if inner_ty.is_int()
                                    && inner_ty != Type::Ptr
                                    && iconst_of(body, inner).is_none()
                                    && let Some(k) = facts.exact_const(body, inner)
                                    && fits_imm32(inner_ty, k)
                                {
                                    let c = iconst(body, &mut out, inner_ty, k);
                                    let bc = body.make_inst(
                                        InstData::Cast {
                                            op: CastOp::Bitcast,
                                            to: Type::Ptr,
                                            arg: c,
                                        },
                                        &[Type::Ptr],
                                    );
                                    out.push(bc);
                                    body.pool[idx] = body.inst_results(bc)[0];
                                    changed = true;
                                }
                            }
                        }
                    }
                    InstData::Binary { op, args } => {
                        let res = body.inst_results(inst)[0];
                        let ty = body.value_type(res);
                        if ty.is_int() && ty != Type::Ptr {
                            let ac = facts.exact_const(body, args[0]);
                            let bc = facts.exact_const(body, args[1]);
                            if let (Some(a), Some(b)) = (ac, bc)
                                && let Some(val) = crate::fold::eval_binary(ty, body.value_type(args[1]), op, a, b)
                            {
                                let v = iconst(body, &mut out, ty, val);
                                repl.set(res, v);
                                changed = true;
                                continue;
                            }
                            let mask = ty.mask();
                            let simplified = match (op, ac, bc) {
                                (BinaryOp::Imul | BinaryOp::Band, Some(0), _) | (BinaryOp::Imul | BinaryOp::Band, _, Some(0)) => {
                                    Some(Ok(0u128))
                                }
                                (BinaryOp::Imul, Some(1), _) => Some(Err(args[1])),
                                (BinaryOp::Imul, _, Some(1)) => Some(Err(args[0])),
                                (BinaryOp::Iadd | BinaryOp::Bor | BinaryOp::Bxor, Some(0), _) => Some(Err(args[1])),
                                (BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Bor | BinaryOp::Bxor, _, Some(0)) => Some(Err(args[0])),
                                (BinaryOp::Band, Some(k), _)
                                    if k == mask
                                        || (k > 0 && (k & (k + 1)) == 0 && {
                                            let r = facts.eval_range(body, args[1], 0);
                                            r.is_valid() && r.hi <= k
                                        }) =>
                                {
                                    Some(Err(args[1]))
                                }
                                (BinaryOp::Band, _, Some(k))
                                    if k == mask
                                        || (k > 0 && (k & (k + 1)) == 0 && {
                                            let r = facts.eval_range(body, args[0], 0);
                                            r.is_valid() && r.hi <= k
                                        }) =>
                                {
                                    Some(Err(args[0]))
                                }
                                (BinaryOp::Bor, Some(k), _) if k == mask => Some(Ok(mask)),
                                (BinaryOp::Bor, _, Some(k)) if k == mask => Some(Ok(mask)),
                                (BinaryOp::Bor, Some(1), _)
                                    if {
                                        let r = facts.eval_range(body, args[1], 0);
                                        r.is_valid() && r.hi <= 1
                                    } =>
                                {
                                    Some(Ok(1u128))
                                }
                                (BinaryOp::Bor, _, Some(1))
                                    if {
                                        let r = facts.eval_range(body, args[0], 0);
                                        r.is_valid() && r.hi <= 1
                                    } =>
                                {
                                    Some(Ok(1u128))
                                }
                                (BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr, Some(0), _) => Some(Ok(0u128)),
                                (BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr, _, Some(0)) => Some(Err(args[0])),
                                (BinaryOp::Udiv | BinaryOp::Sdiv, _, Some(1)) => Some(Err(args[0])),
                                (BinaryOp::Urem | BinaryOp::Srem, _, Some(1)) => Some(Ok(0u128)),
                                _ => None,
                            };
                            let simplified = simplified.or_else(|| {
                                if args[0] != args[1]
                                    && matches!(op, BinaryOp::Isub | BinaryOp::Bxor | BinaryOp::Band | BinaryOp::Bor)
                                    && facts.query(body, IntCC::Eq, args[0], args[1]) == Some(true)
                                {
                                    match op {
                                        BinaryOp::Isub | BinaryOp::Bxor => Some(Ok(0u128)),
                                        BinaryOp::Band | BinaryOp::Bor => Some(Err(args[0])),
                                        _ => None,
                                    }
                                } else {
                                    None
                                }
                            });
                            let simplified = simplified.or_else(|| {
                                if ty == Type::I8
                                    && matches!(op, BinaryOp::Band | BinaryOp::Bor)
                                    && args[0] != args[1]
                                    && facts.eval_range(body, args[0], 0).hi <= 1
                                    && facts.eval_range(body, args[1], 0).hi <= 1
                                {
                                    if op == BinaryOp::Band {
                                        if let Some(b_val) = eval_bool_under(body, facts, args[0], true, args[1]) {
                                            return Some(if b_val { Err(args[0]) } else { Ok(0u128) });
                                        }
                                        if let Some(a_val) = eval_bool_under(body, facts, args[1], true, args[0]) {
                                            return Some(if a_val { Err(args[1]) } else { Ok(0u128) });
                                        }
                                    } else {
                                        if let Some(b_val) = eval_bool_under(body, facts, args[0], false, args[1]) {
                                            return Some(if b_val { Ok(1u128) } else { Err(args[0]) });
                                        }
                                        if let Some(a_val) = eval_bool_under(body, facts, args[1], false, args[0]) {
                                            return Some(if a_val { Ok(1u128) } else { Err(args[1]) });
                                        }
                                    }
                                }
                                None
                            });
                            if let Some(sim) = simplified {
                                let v = match sim {
                                    Ok(imm) => iconst(body, &mut out, ty, imm),
                                    Err(other) => other,
                                };
                                repl.set(res, v);
                                changed = true;
                                continue;
                            }
                            match op {
                                BinaryOp::Band => {
                                    facts.push_fact(
                                        body,
                                        Fact {
                                            a: res,
                                            b: args[0],
                                            cond: IntCC::Ule,
                                        },
                                    );
                                    facts.push_fact(
                                        body,
                                        Fact {
                                            a: res,
                                            b: args[1],
                                            cond: IntCC::Ule,
                                        },
                                    );
                                    for side in [args[0], args[1]] {
                                        let base_opt = match def_data(body, side) {
                                            Some(InstData::Binary {
                                                op: BinaryOp::Isub,
                                                args: sub,
                                            }) if iconst_of(body, sub[1]) == Some(1) => Some(sub[0]),
                                            Some(InstData::Binary {
                                                op: BinaryOp::Iadd,
                                                args: add,
                                            }) if iconst_of(body, add[1]) == Some(mask) => Some(add[0]),
                                            _ => None,
                                        };
                                        if let Some(base) = base_opt
                                            && (facts.is_nonzero(base) || facts.eval_range(body, base, 0).lo >= 1)
                                        {
                                            facts.push_fact(
                                                body,
                                                Fact {
                                                    a: res,
                                                    b: base,
                                                    cond: IntCC::Ult,
                                                },
                                            );
                                        }
                                    }
                                }
                                BinaryOp::Isub if iconst_of(body, args[1]) == Some(1) => {
                                    if facts.is_nonzero(args[0]) || facts.eval_range(body, args[0], 0).lo >= 1 {
                                        facts.push_fact(
                                            body,
                                            Fact {
                                                a: res,
                                                b: args[0],
                                                cond: IntCC::Ult,
                                            },
                                        );
                                    }
                                }
                                BinaryOp::Iadd if iconst_of(body, args[1]) == Some(mask) => {
                                    if facts.is_nonzero(args[0]) || facts.eval_range(body, args[0], 0).lo >= 1 {
                                        facts.push_fact(
                                            body,
                                            Fact {
                                                a: res,
                                                b: args[0],
                                                cond: IntCC::Ult,
                                            },
                                        );
                                    }
                                }
                                BinaryOp::Iadd if iconst_of(body, args[1]) == Some(1) && facts.below_some(args[0], false) => {
                                    learn_inc_one_bounds(body, facts, args[0], res);
                                }
                                BinaryOp::Iadd if iconst_of(body, args[0]) == Some(1) && facts.below_some(args[1], false) => {
                                    learn_inc_one_bounds(body, facts, args[1], res);
                                }
                                BinaryOp::Iadd => {
                                    for (lo, half) in [(args[0], args[1]), (args[1], args[0])] {
                                        if let Some(InstData::Binary {
                                            op: BinaryOp::Ushr,
                                            args: [diff, sh],
                                        }) = def_data(body, half)
                                            && iconst_of(body, sh) == Some(1)
                                            && let Some(InstData::Binary {
                                                op: BinaryOp::Isub,
                                                args: [hi, sub_lo],
                                            }) = def_data(body, diff)
                                            && repl.get(sub_lo) == lo
                                        {
                                            let hi = repl.get(hi);
                                            if facts.query(body, IntCC::Ult, lo, hi) == Some(true) {
                                                facts.push_fact(
                                                    body,
                                                    Fact {
                                                        a: lo,
                                                        b: res,
                                                        cond: IntCC::Ule,
                                                    },
                                                );
                                                facts.push_fact(
                                                    body,
                                                    Fact {
                                                        a: res,
                                                        b: hi,
                                                        cond: IntCC::Ult,
                                                    },
                                                );
                                                let mut upper: [Option<Value>; 4] = [None; 4];
                                                let mut ucnt = 0usize;
                                                for f in &facts.list {
                                                    let lim = match f.cond {
                                                        IntCC::Ule | IntCC::Ult if f.a == hi => Some(f.b),
                                                        IntCC::Uge | IntCC::Ugt if f.b == hi => Some(f.a),
                                                        _ => None,
                                                    };
                                                    if let Some(lim) = lim
                                                        && !upper[..ucnt].contains(&Some(lim))
                                                    {
                                                        upper[ucnt] = Some(lim);
                                                        ucnt += 1;
                                                        if ucnt == upper.len() {
                                                            break;
                                                        }
                                                    }
                                                }
                                                for lim in upper.into_iter().take(ucnt).flatten() {
                                                    facts.push_fact(
                                                        body,
                                                        Fact {
                                                            a: res,
                                                            b: lim,
                                                            cond: IntCC::Ult,
                                                        },
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                                BinaryOp::Urem => {
                                    facts.push_fact(
                                        body,
                                        Fact {
                                            a: res,
                                            b: args[1],
                                            cond: IntCC::Ult,
                                        },
                                    );
                                }
                                _ => {}
                            }
                        }
                    }
                    InstData::Unary { op, arg } => {
                        let res = body.inst_results(inst)[0];
                        let ty = body.value_type(res);
                        if ty.is_int()
                            && ty != Type::Ptr
                            && let Some(a) = facts.exact_const(body, arg)
                            && let Some(val) = crate::fold::eval_unary(ty, op, a)
                        {
                            let v = iconst(body, &mut out, ty, val);
                            repl.set(res, v);
                            changed = true;
                            continue;
                        }
                    }
                    InstData::Select { mut args } => {
                        let (sc, inv) = simplify_truthy_cond(body, facts, &repl, args[0]);
                        if sc != args[0] || inv {
                            args = if inv { [sc, args[2], args[1]] } else { [sc, args[1], args[2]] };
                            body.insts[inst.index()] = InstData::Select { args };
                            changed = true;
                        }
                        if let Some(InstData::Select { args: inner }) = def_data(body, args[1])
                            && repl.get(inner[0]) == args[0]
                        {
                            let it = repl.get(inner[1]);
                            let iff = repl.get(inner[2]);
                            if iff == args[2] {
                                repl.set(body.inst_results(inst)[0], args[1]);
                                changed = true;
                                continue;
                            }
                            args[1] = it;
                            body.insts[inst.index()] = InstData::Select { args };
                            changed = true;
                        }
                        if let Some(InstData::Select { args: inner }) = def_data(body, args[2])
                            && repl.get(inner[0]) == args[0]
                        {
                            let it = repl.get(inner[1]);
                            let iff = repl.get(inner[2]);
                            if it == args[1] {
                                repl.set(body.inst_results(inst)[0], args[2]);
                                changed = true;
                                continue;
                            }
                            args[2] = iff;
                            body.insts[inst.index()] = InstData::Select { args };
                            changed = true;
                        }
                        let truth = facts
                            .flag(args[0])
                            .or_else(|| facts.is_nonzero(args[0]).then_some(true))
                            .or_else(|| facts.exact_const(body, args[0]).map(|v| v != 0));
                        if let Some(truth) = truth {
                            repl.set(body.inst_results(inst)[0], if truth { args[1] } else { args[2] });
                            changed = true;
                            continue;
                        }
                        if let Some(InstData::Icmp { cond: cc, args: cmp }) = def_data(body, args[0]) {
                            let res = body.inst_results(inst)[0];
                            let (t, f) = (args[1], args[2]);
                            let is_umin = (matches!(cc, IntCC::Ult | IntCC::Ule) && cmp[0] == t && cmp[1] == f)
                                || (matches!(cc, IntCC::Ugt | IntCC::Uge) && cmp[0] == f && cmp[1] == t);
                            let is_umax = (matches!(cc, IntCC::Ugt | IntCC::Uge) && cmp[0] == t && cmp[1] == f)
                                || (matches!(cc, IntCC::Ult | IntCC::Ule) && cmp[0] == f && cmp[1] == t);
                            if is_umin {
                                facts.propagate_umin(body, res, t, f);
                                let rt = facts.eval_range(body, t, 0);
                                let rf = facts.eval_range(body, f, 0);
                                if rt.is_valid() && rf.is_valid() {
                                    facts.narrow(
                                        body,
                                        res,
                                        Range {
                                            lo: rt.lo.min(rf.lo),
                                            hi: rt.hi.min(rf.hi),
                                        },
                                    );
                                }
                            } else if is_umax {
                                facts.propagate_umax(body, res, t, f);
                                let rt = facts.eval_range(body, t, 0);
                                let rf = facts.eval_range(body, f, 0);
                                if rt.is_valid() && rf.is_valid() {
                                    facts.narrow(
                                        body,
                                        res,
                                        Range {
                                            lo: rt.lo.max(rf.lo),
                                            hi: rt.hi.max(rf.hi),
                                        },
                                    );
                                }
                            }
                        }
                    }
                    InstData::Icmp { cond, args } => {
                        if let Some(answer) = facts.query(body, cond, args[0], args[1]) {
                            let answer = if armed(Canary::OptCond) { !answer } else { answer };
                            let value = iconst(body, &mut out, Type::I8, u128::from(answer));
                            repl.set(body.inst_results(inst)[0], value);
                            changed = true;
                            continue;
                        }
                        if matches!(cond, IntCC::Eq | IntCC::Ne) {
                            let target = if facts.exact_const(body, args[1]) == Some(0) {
                                Some(args[0])
                            } else if facts.exact_const(body, args[0]) == Some(0) {
                                Some(args[1])
                            } else {
                                None
                            };
                            if let Some(tv) = target {
                                let (sc, inv) = simplify_truthy_cond(body, facts, &repl, tv);
                                if sc != tv || inv {
                                    let same = (cond == IntCC::Ne) ^ inv;
                                    let sc_ty = body.value_type(sc);
                                    let sc_bool = sc_ty == Type::I8 && {
                                        let r = facts.eval_range(body, sc, 0);
                                        r.is_valid() && r.hi <= 1
                                    };
                                    let res = body.inst_results(inst)[0];
                                    if same && sc_bool {
                                        repl.set(res, sc);
                                        changed = true;
                                        continue;
                                    }
                                    if same {
                                        let zero = iconst(body, &mut out, sc_ty, 0);
                                        body.insts[inst.index()] = InstData::Icmp {
                                            cond: IntCC::Ne,
                                            args: [sc, zero],
                                        };
                                        changed = true;
                                    } else if sc_bool && let Some(InstData::Icmp { cond: icc, args: iargs }) = def_data(body, sc) {
                                        body.insts[inst.index()] = InstData::Icmp {
                                            cond: crate::fold::invert_cond(icc),
                                            args: [repl.get(iargs[0]), repl.get(iargs[1])],
                                        };
                                        changed = true;
                                    } else if sc_bool {
                                        let one = iconst(body, &mut out, Type::I8, 1);
                                        body.insts[inst.index()] = InstData::Binary {
                                            op: BinaryOp::Bxor,
                                            args: [sc, one],
                                        };
                                        changed = true;
                                    } else {
                                        let zero = iconst(body, &mut out, sc_ty, 0);
                                        body.insts[inst.index()] = InstData::Icmp {
                                            cond: IntCC::Eq,
                                            args: [sc, zero],
                                        };
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                    InstData::Brif {
                        mut cond,
                        mut then_dest,
                        mut else_dest,
                    } => {
                        let (sc, inv) = simplify_truthy_cond(body, facts, &repl, cond);
                        if sc != cond || inv {
                            cond = sc;
                            if inv {
                                std::mem::swap(&mut then_dest, &mut else_dest);
                            }
                            body.insts[inst.index()] = InstData::Brif {
                                cond,
                                then_dest,
                                else_dest,
                            };
                            changed = true;
                        }
                        let truth = facts
                            .flag(cond)
                            .or_else(|| facts.is_nonzero(cond).then_some(true))
                            .or_else(|| facts.exact_const(body, cond).map(|v| v != 0));
                        if let Some(truth) = truth {
                            let truth = if armed(Canary::OptCond) { !truth } else { truth };
                            let dest = if truth { then_dest } else { else_dest };
                            body.insts[inst.index()] = InstData::Jump { dest };
                            changed = true;
                        } else {
                            if simplify_brif_select_args(body, &repl, cond, then_dest, true) {
                                changed = true;
                            }
                            if simplify_brif_select_args(body, &repl, cond, else_dest, false) {
                                changed = true;
                            }
                        }
                    }
                    InstData::Cast { op, to, arg } => {
                        let from = body.value_type(arg);
                        if from.is_int() && from != Type::Ptr && to.is_int() && to != Type::Ptr {
                            if let Some(v) = facts.exact_const(body, arg) {
                                let folded = match op {
                                    CastOp::Zext => Some(v & from.mask()),
                                    CastOp::Trunc => Some(v & to.mask()),
                                    CastOp::Sext => Some((from.sign_extend(v) as u128) & to.mask()),
                                    CastOp::Bitcast if from.bytes() == to.bytes() => Some(v & to.mask()),
                                    _ => None,
                                };
                                if let Some(imm) = folded {
                                    let res = body.inst_results(inst)[0];
                                    let c = iconst(body, &mut out, to, imm);
                                    repl.set(res, c);
                                    changed = true;
                                    continue;
                                }
                            } else if op == CastOp::Sext {
                                let ra = facts.eval_range(body, arg, 0);
                                if ra.is_valid() && ra.hi <= (from.mask() >> 1) {
                                    body.insts[inst.index()] = InstData::Cast { op: CastOp::Zext, to, arg };
                                    changed = true;
                                }
                            }
                        } else if op == CastOp::Bitcast
                            && to == Type::Ptr
                            && from.is_int()
                            && from != Type::Ptr
                            && iconst_of(body, arg).is_none()
                            && let Some(v) = facts.exact_const(body, arg)
                            && fits_imm32(from, v)
                        {
                            let c = iconst(body, &mut out, from, v);
                            body.insts[inst.index()] = InstData::Cast { op, to, arg: c };
                            changed = true;
                        }
                    }
                    InstData::Switch { arg, table } => {
                        if let Some(key) = facts.exact_const(body, arg) {
                            let data = &body.jump_tables[table.index()];
                            let dest = match data.cases.binary_search_by_key(&key, |case| case.0) {
                                Ok(index) => data.cases[index].1,
                                Err(_) => data.default,
                            };
                            body.insts[inst.index()] = InstData::Jump { dest };
                            changed = true;
                        } else {
                            let r = facts.eval_range(body, arg, 0);
                            if r.is_valid() {
                                let data = &body.jump_tables[table.index()];
                                let any_in_range = data.cases.iter().any(|&(k, _)| k >= r.lo && k <= r.hi);
                                if !any_in_range {
                                    body.insts[inst.index()] = InstData::Jump { dest: data.default };
                                    changed = true;
                                } else if r.hi - r.lo < 64 {
                                    let lookup = |val: u128| match data.cases.binary_search_by_key(&val, |case| case.0) {
                                        Ok(index) => data.cases[index].1,
                                        Err(_) => data.default,
                                    };
                                    let first = lookup(r.lo);
                                    let mut all_same = true;
                                    for val in (r.lo + 1)..=r.hi {
                                        if !block_calls_equal(body, first, lookup(val)) {
                                            all_same = false;
                                            break;
                                        }
                                    }
                                    if all_same {
                                        body.insts[inst.index()] = InstData::Jump { dest: first };
                                        changed = true;
                                    }
                                }
                            }
                            if matches!(body.insts[inst.index()], InstData::Switch { .. }) {
                                let (mut default_dest, mut feasible, orig_len) = {
                                    let data = &body.jump_tables[table.index()];
                                    let mut keep = Vec::with_capacity(data.cases.len());
                                    for &(k, dest) in &data.cases {
                                        let in_r = !r.is_valid() || (k >= r.lo && k <= r.hi);
                                        if in_r && !facts.ruled_out_const(body, arg, k) {
                                            keep.push((k, dest));
                                        }
                                    }
                                    (data.default, keep, data.cases.len())
                                };
                                let mut default_dead = false;
                                if !feasible.is_empty() && r.is_valid() && r.hi - r.lo < 64 {
                                    let mut all_covered = true;
                                    for v in r.lo..=r.hi {
                                        if feasible.binary_search_by_key(&v, |c| c.0).is_err() && !facts.ruled_out_const(body, arg, v) {
                                            all_covered = false;
                                            break;
                                        }
                                    }
                                    if all_covered {
                                        let (_, promoted) = feasible.pop().expect("non-empty feasible");
                                        default_dest = promoted;
                                        default_dead = true;
                                    }
                                }
                                if default_dead || feasible.len() < orig_len {
                                    if feasible.is_empty() {
                                        body.insts[inst.index()] = InstData::Jump { dest: default_dest };
                                        changed = true;
                                    } else if feasible.len() == 1 {
                                        let (k, case_dest) = feasible[0];
                                        let arg_ty = body.value_type(arg);
                                        let kval = iconst(body, &mut out, arg_ty, k);
                                        let cmp_inst = body.make_inst(
                                            InstData::Icmp {
                                                cond: IntCC::Eq,
                                                args: [arg, kval],
                                            },
                                            &[Type::I8],
                                        );
                                        let cmp_val = body.inst_results(cmp_inst)[0];
                                        out.push(cmp_inst);
                                        body.insts[inst.index()] = InstData::Brif {
                                            cond: cmp_val,
                                            then_dest: case_dest,
                                            else_dest: default_dest,
                                        };
                                        changed = true;
                                    } else {
                                        let new_table = body.make_jump_table(feasible, default_dest);
                                        body.insts[inst.index()] = InstData::Switch { arg, table: new_table };
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                    InstData::Overflow { op, args } => {
                        let one = iconst_of(body, args[1]) == Some(1);
                        let one_lhs = iconst_of(body, args[0]) == Some(1);
                        let ty = body.value_type(args[0]);
                        let ra = facts.eval_range(body, args[0], 0);
                        let rb = facts.eval_range(body, args[1], 0);
                        let smax = ty.mask() >> 1;
                        let both_nonneg = ra.is_valid() && rb.is_valid() && ra.hi <= smax && rb.hi <= smax;
                        let safe = match op {
                            OverflowOp::Sadd => {
                                (one && facts.below_some(args[0], true))
                                    || (one_lhs && facts.below_some(args[1], true))
                                    || (both_nonneg && ra.hi.checked_add(rb.hi).is_some_and(|s| s <= smax))
                            }
                            OverflowOp::Uadd => {
                                (one && facts.below_some(args[0], false))
                                    || (one_lhs && facts.below_some(args[1], false))
                                    || (ra.is_valid() && rb.is_valid() && ra.hi.checked_add(rb.hi).is_some_and(|s| s <= ty.mask()))
                            }
                            OverflowOp::Ssub => (one && facts.above_some(args[0], true)) || both_nonneg,
                            OverflowOp::Usub => {
                                facts.query(body, IntCC::Uge, args[0], args[1]) == Some(true)
                                    || (one && facts.above_some(args[0], false))
                                    || (ra.is_valid() && rb.is_valid() && ra.lo >= rb.hi)
                            }
                            OverflowOp::Umul => ra.is_valid() && rb.is_valid() && ra.hi.checked_mul(rb.hi).is_some_and(|p| p <= ty.mask()),
                            OverflowOp::Smul => both_nonneg && ra.hi.checked_mul(rb.hi).is_some_and(|p| p <= smax),
                        };
                        let safe = safe || (armed(Canary::OptCond) && one);
                        if safe {
                            let r0 = body.inst_results(inst)[0];
                            let r1 = body.inst_results(inst)[1];
                            let binary = match op {
                                OverflowOp::Sadd | OverflowOp::Uadd => BinaryOp::Iadd,
                                OverflowOp::Ssub | OverflowOp::Usub => BinaryOp::Isub,
                                OverflowOp::Umul | OverflowOp::Smul => BinaryOp::Imul,
                            };
                            let sum = crate::util::new_value(body, &mut out, InstData::Binary { op: binary, args }, ty);
                            let zero = iconst(body, &mut out, Type::I8, 0);
                            repl.set(r0, sum);
                            repl.set(r1, zero);
                            if op == OverflowOp::Uadd && !armed(Canary::OptCond) {
                                if one && facts.below_some(args[0], false) {
                                    learn_inc_one_bounds(body, facts, args[0], sum);
                                } else if one_lhs && facts.below_some(args[1], false) {
                                    learn_inc_one_bounds(body, facts, args[1], sum);
                                }
                            }
                            changed = true;
                            continue;
                        }
                    }
                    _ => {}
                }
                out.push(inst);
            }
            body.blocks[block.index()].insts = out;
            stack.push((block, true));
            for child in cfg.children(block).iter().rev() {
                stack.push((*child, false));
            }
        }
    });
    repl.apply(body);
    changed
}

fn fits_imm32(ty: Type, k: u128) -> bool {
    let masked = k & ty.mask();
    masked <= u32::MAX as u128 || i32::try_from(ty.sign_extend(masked)).is_ok()
}
