use crate::codec::{Reader, Writer};
use crate::image::ShellFunc;
use crate::{DataTable, FxBuild};
use nanorust_backend::OptLevel;
use nanorust_ir::{
    BinaryOp, Block, BlockCall, BlockCallData, Body, CallConv, Callee, CastOp, Data, DataId, DataInit, FuncId, Function, InlineHint, Inst,
    InstData, IntCC, JumpTable, JumpTableData, Linkage, Module, OverflowOp, ParamKind, SigId, Signature, StackSlot, StackSlotData,
    SymbolRef, Type, UnaryOp, Value, ValueDef, ValueList, Visibility,
};
use std::collections::HashMap;
use std::hash::BuildHasher;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

pub const THIN_FLAG_HAS_INDIRECT_CALL: u8 = 1 << 0;
pub const THIN_FLAG_HAS_CONST_BRANCH: u8 = 1 << 1;
pub const THIN_FLAG_IS_SMALL: u8 = 1 << 2;
pub const THIN_FLAG_IS_PANIC: u8 = 1 << 3;
pub const THIN_FLAG_IS_PURE: u8 = 1 << 4;
pub const THIN_FLAG_HAS_BODY: u8 = 1 << 5;
pub const THIN_FLAG_IS_LEAF: u8 = 1 << 6;
pub const THIN_FLAG_IS_WRAPPER: u8 = 1 << 7;

pub const THIN_ATTR_READONLY: u8 = 1 << 0;
pub const THIN_ATTR_NOUNWIND: u8 = 1 << 1;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum ThinProfile {
    #[default]
    Speed,
    Size,
    SizeMin,
    Auto,
}

impl ThinProfile {
    pub const fn is_size(self) -> bool {
        matches!(self, Self::Size | Self::SizeMin)
    }

    pub const fn is_auto(self) -> bool {
        matches!(self, Self::Auto)
    }

    pub const fn from_opt(opt: OptLevel) -> Self {
        match opt {
            OptLevel::Size => Self::Size,
            OptLevel::SizeMin => Self::SizeMin,
            _ => Self::Speed,
        }
    }

    pub const fn opt_level(self) -> OptLevel {
        match self {
            Self::Speed | Self::Auto => OptLevel::Speed,
            Self::Size => OptLevel::Size,
            Self::SizeMin => OptLevel::SizeMin,
        }
    }
}

const THIN_COST_NORMAL_MAX: u32 = 160;
const THIN_COST_HINT_MAX: u32 = 300;
const THIN_OWN_COST_NORMAL_MAX: u32 = 140;
const THIN_OWN_COST_HINT_MAX: u32 = 280;
const THIN_COST_ALWAYS_MAX: u32 = 4_000;
const THIN_COST_SPEC_MAX: u32 = 240;
const THIN_SMALL_INSTS_MAX: u32 = 24;
const THIN_WRAPPER_COST_MAX: u32 = 24;
const THIN_COLD_INSTS_MAX: u32 = 8;
const THIN_COLD_BLOCK_COST_MAX: u32 = 2;
const THIN_INVOKE_NONLEAF_PENALTY: u32 = 16;
const THIN_SLOTS_BYTES_MAX: u32 = 512;
const THIN_ALWAYS_SLOTS_BYTES_MAX: u32 = 4_096;
const THIN_CALLER_GROWTH_MAX: u32 = 1_600;
const THIN_CALLER_TOTAL_MAX: u32 = 3_200;
const THIN_CALLER_TINY_TOTAL_MAX: u32 = 3_200;
const THIN_CALLER_ALWAYS_TOTAL_MAX: u32 = 10_000;
const THIN_CALLER_ROUNDS_MAX: usize = 6;
const THIN_SPEC_CLONES_MAX: usize = 128;
const THIN_DEVIRT_SPLITS_MAX: usize = 8;
const THIN_INLINE_CHUNK: usize = 16;
const THIN_EXTRACT_CHUNK: usize = 128;
const NO_SUMMARY: u32 = u32::MAX;

const BONUS_CONST_ARG: u32 = 32;
const BONUS_CONST_BRANCH_ARG: u32 = 72;
const BONUS_FUNC_ARG: u32 = 64;
const BONUS_DATA_ARG: u32 = 28;
const BONUS_CONST_ARGS_CAP: u32 = 160;
const BONUS_LOOP_SITE: u32 = 80;
const BONUS_SINGLE_CALLER: u32 = 72;
const BONUS_LEAF: u32 = 36;
const BONUS_WRAPPER: u32 = 48;
const BONUS_SRET_SLOT: u32 = 36;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RetInfo {
    None,
    ConstInt(Type, u128),
    ConstFunc(FuncId),
    ConstData(DataId, i32),
    Param(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ThinSummary {
    pub func: u32,
    pub cost: u32,
    pub flags: u8,
    pub attrs: u8,
    pub nocapture_mask: u64,
    pub const_param_mask: u64,
    pub unused_param_mask: u64,
    pub ret_info: RetInfo,
    pub body_start: u32,
    pub body_end: u32,
}

struct UpstreamBodyCache<'a> {
    summaries: &'a [ThinSummary],
    body_bytes: &'a [u8],
    decoded: Vec<OnceLock<Box<Body>>>,
}

impl<'a> UpstreamBodyCache<'a> {
    fn new(summaries: &'a [ThinSummary], body_bytes: &'a [u8]) -> Self {
        let mut decoded = Vec::with_capacity(summaries.len());
        decoded.resize_with(summaries.len(), OnceLock::new);
        Self {
            summaries,
            body_bytes,
            decoded,
        }
    }

    #[inline]
    fn get(&self, slot: usize) -> &Body {
        self.decoded[slot]
            .get_or_init(|| {
                let summary = &self.summaries[slot];
                assert!((summary.flags & THIN_FLAG_HAS_BODY) != 0, "summary has no body");
                let start = summary.body_start as usize;
                let end = summary.body_end as usize;
                let mut reader = Reader {
                    bytes: &self.body_bytes[start..end],
                    pos: 0,
                };
                let body = reader.body().expect("encoded thin summary body decodes");
                assert_eq!(reader.pos, reader.bytes.len(), "trailing bytes in thin summary body");
                Box::new(body)
            })
            .as_ref()
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct ThinStats {
    pub inlined: usize,
    pub devirtualized: usize,
    pub specialized: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum KnownVal {
    Unknown,
    Int(Type, u128),
    Func(FuncId),
    Data(DataId, i64),
    Stack(StackSlot, i64),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PhiLat {
    Unset,
    Known(KnownVal),
    Overdefined,
}

impl PhiLat {
    #[inline(always)]
    fn meet(self, val: KnownVal) -> PhiLat {
        if matches!(val, KnownVal::Unknown) {
            return PhiLat::Overdefined;
        }
        match self {
            PhiLat::Unset => PhiLat::Known(val),
            PhiLat::Known(prev) if prev == val => PhiLat::Known(prev),
            _ => PhiLat::Overdefined,
        }
    }
}

#[inline(always)]
fn inst_cost(inst: &InstData) -> u32 {
    match inst {
        InstData::Iconst { .. } | InstData::Fconst { .. } | InstData::StackAddr { .. } => 0,
        InstData::Jump { .. } | InstData::Return { .. } | InstData::Unreachable | InstData::Trap => 0,
        InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. } => 6,
        InstData::Memcpy { .. } | InstData::Memmove { .. } | InstData::Memset { .. } => 5,
        InstData::AtomicLoad { .. }
        | InstData::AtomicStore { .. }
        | InstData::AtomicRmw { .. }
        | InstData::AtomicCas { .. }
        | InstData::Fence { .. } => 4,
        InstData::Switch { .. } => 4,
        _ => 1,
    }
}

#[inline(always)]
fn mask_int(ty: Type, v: u128) -> u128 {
    let bits = ty.bits();
    if bits >= 128 { v } else { v & ((1u128 << bits) - 1) }
}

#[inline(always)]
fn sext_int(from_bits: u32, to: Type, v: u128) -> u128 {
    let shift = 128u32.saturating_sub(from_bits);
    let signed = ((v << shift) as i128) >> shift;
    mask_int(to, signed as u128)
}

#[inline(always)]
fn fold_unary_int(op: UnaryOp, ty: Type, a: u128) -> Option<u128> {
    if !ty.is_int() && ty != Type::Ptr {
        return None;
    }
    let bits = ty.bits();
    let v = mask_int(ty, a);
    let out = match op {
        UnaryOp::Ineg => v.wrapping_neg(),
        UnaryOp::Bnot => !v,
        UnaryOp::Clz => u128::from((v.leading_zeros()).saturating_sub(128 - bits)),
        UnaryOp::Ctz => {
            if v == 0 {
                u128::from(bits)
            } else {
                u128::from(v.trailing_zeros())
            }
        }
        UnaryOp::Popcnt => u128::from(v.count_ones()),
        _ => return None,
    };
    Some(mask_int(ty, out))
}

fn fold_overflow_int(op: OverflowOp, ty: Type, a: u128, b: u128) -> Option<(u128, bool)> {
    let bits = ty.bits();
    let av = mask_int(ty, a);
    let bv = mask_int(ty, b);
    let (res, ovf) = match (op, bits) {
        (OverflowOp::Uadd, 8) => {
            let (r, o) = (av as u8).overflowing_add(bv as u8);
            (u128::from(r), o)
        }
        (OverflowOp::Uadd, 16) => {
            let (r, o) = (av as u16).overflowing_add(bv as u16);
            (u128::from(r), o)
        }
        (OverflowOp::Uadd, 32) => {
            let (r, o) = (av as u32).overflowing_add(bv as u32);
            (u128::from(r), o)
        }
        (OverflowOp::Uadd, 64) => {
            let (r, o) = (av as u64).overflowing_add(bv as u64);
            (u128::from(r), o)
        }
        (OverflowOp::Uadd, 128) => av.overflowing_add(bv),
        (OverflowOp::Sadd, 8) => {
            let (r, o) = (av as i8).overflowing_add(bv as i8);
            (u128::from(r as u8), o)
        }
        (OverflowOp::Sadd, 16) => {
            let (r, o) = (av as i16).overflowing_add(bv as i16);
            (u128::from(r as u16), o)
        }
        (OverflowOp::Sadd, 32) => {
            let (r, o) = (av as i32).overflowing_add(bv as i32);
            (u128::from(r as u32), o)
        }
        (OverflowOp::Sadd, 64) => {
            let (r, o) = (av as i64).overflowing_add(bv as i64);
            (u128::from(r as u64), o)
        }
        (OverflowOp::Sadd, 128) => {
            let (r, o) = (av as i128).overflowing_add(bv as i128);
            (r as u128, o)
        }
        (OverflowOp::Usub, 8) => {
            let (r, o) = (av as u8).overflowing_sub(bv as u8);
            (u128::from(r), o)
        }
        (OverflowOp::Usub, 16) => {
            let (r, o) = (av as u16).overflowing_sub(bv as u16);
            (u128::from(r), o)
        }
        (OverflowOp::Usub, 32) => {
            let (r, o) = (av as u32).overflowing_sub(bv as u32);
            (u128::from(r), o)
        }
        (OverflowOp::Usub, 64) => {
            let (r, o) = (av as u64).overflowing_sub(bv as u64);
            (u128::from(r), o)
        }
        (OverflowOp::Usub, 128) => av.overflowing_sub(bv),
        (OverflowOp::Ssub, 8) => {
            let (r, o) = (av as i8).overflowing_sub(bv as i8);
            (u128::from(r as u8), o)
        }
        (OverflowOp::Ssub, 16) => {
            let (r, o) = (av as i16).overflowing_sub(bv as i16);
            (u128::from(r as u16), o)
        }
        (OverflowOp::Ssub, 32) => {
            let (r, o) = (av as i32).overflowing_sub(bv as i32);
            (u128::from(r as u32), o)
        }
        (OverflowOp::Ssub, 64) => {
            let (r, o) = (av as i64).overflowing_sub(bv as i64);
            (u128::from(r as u64), o)
        }
        (OverflowOp::Ssub, 128) => {
            let (r, o) = (av as i128).overflowing_sub(bv as i128);
            (r as u128, o)
        }
        (OverflowOp::Umul, 8) => {
            let (r, o) = (av as u8).overflowing_mul(bv as u8);
            (u128::from(r), o)
        }
        (OverflowOp::Umul, 16) => {
            let (r, o) = (av as u16).overflowing_mul(bv as u16);
            (u128::from(r), o)
        }
        (OverflowOp::Umul, 32) => {
            let (r, o) = (av as u32).overflowing_mul(bv as u32);
            (u128::from(r), o)
        }
        (OverflowOp::Umul, 64) => {
            let (r, o) = (av as u64).overflowing_mul(bv as u64);
            (u128::from(r), o)
        }
        (OverflowOp::Umul, 128) => av.overflowing_mul(bv),
        (OverflowOp::Smul, 8) => {
            let (r, o) = (av as i8).overflowing_mul(bv as i8);
            (u128::from(r as u8), o)
        }
        (OverflowOp::Smul, 16) => {
            let (r, o) = (av as i16).overflowing_mul(bv as i16);
            (u128::from(r as u16), o)
        }
        (OverflowOp::Smul, 32) => {
            let (r, o) = (av as i32).overflowing_mul(bv as i32);
            (u128::from(r as u32), o)
        }
        (OverflowOp::Smul, 64) => {
            let (r, o) = (av as i64).overflowing_mul(bv as i64);
            (u128::from(r as u64), o)
        }
        (OverflowOp::Smul, 128) => {
            let (r, o) = (av as i128).overflowing_mul(bv as i128);
            (r as u128, o)
        }
        _ => return None,
    };
    Some((mask_int(ty, res), ovf))
}

fn fold_binary_int(op: BinaryOp, ty: Type, a: u128, b: u128) -> Option<u128> {
    let bits = ty.bits();
    if bits == 0 || !ty.is_int() {
        return None;
    }
    let a = mask_int(ty, a);
    let b = mask_int(ty, b);
    let out = match op {
        BinaryOp::Iadd => a.wrapping_add(b),
        BinaryOp::Isub => a.wrapping_sub(b),
        BinaryOp::Imul => a.wrapping_mul(b),
        BinaryOp::Band => a & b,
        BinaryOp::Bor => a | b,
        BinaryOp::Bxor => a ^ b,
        BinaryOp::Ishl => {
            let sh = (b as u32) & (bits - 1);
            a.wrapping_shl(sh)
        }
        BinaryOp::Ushr => {
            let sh = (b as u32) & (bits - 1);
            a.wrapping_shr(sh)
        }
        BinaryOp::Sshr => {
            let sh = (b as u32) & (bits - 1);
            let shift = 128u32.saturating_sub(bits);
            let sa = ((a << shift) as i128) >> shift;
            (sa >> sh) as u128
        }
        _ => return None,
    };
    Some(mask_int(ty, out))
}

#[inline(always)]
fn fold_icmp(cond: IntCC, ty: Type, a: u128, b: u128) -> Option<u128> {
    let bits = ty.bits();
    if bits == 0 || !ty.is_int() {
        return None;
    }
    let ua = mask_int(ty, a);
    let ub = mask_int(ty, b);
    let shift = 128u32.saturating_sub(bits);
    let sa = ((ua << shift) as i128) >> shift;
    let sb = ((ub << shift) as i128) >> shift;
    let res = match cond {
        IntCC::Eq => ua == ub,
        IntCC::Ne => ua != ub,
        IntCC::Slt => sa < sb,
        IntCC::Sle => sa <= sb,
        IntCC::Sgt => sa > sb,
        IntCC::Sge => sa >= sb,
        IntCC::Ult => ua < ub,
        IntCC::Ule => ua <= ub,
        IntCC::Ugt => ua > ub,
        IntCC::Uge => ua >= ub,
    };
    Some(u128::from(res))
}

fn func_name<'a>(funcs: &'a [Function], upstream_funcs: Option<&'a [ShellFunc]>, idx: usize) -> &'a str {
    if idx < funcs.len() && !funcs[idx].name.is_empty() {
        funcs[idx].name.as_str()
    } else if let Some(up) = upstream_funcs
        && idx < up.len()
    {
        up[idx].name.as_str()
    } else {
        ""
    }
}

fn is_cold_symbol_name(name: &str) -> bool {
    name == "_Unwind_Resume"
        || name == "abort"
        || name == "rust_panic"
        || name.contains("panicking")
        || name.contains("panic_bounds_check")
        || name.contains("panic_fmt")
        || name.contains("panic_str")
        || name.contains("panic_explicit")
        || name.contains("panic_nounwind")
        || name.contains("panic_cold")
        || name.contains("panic_const")
        || name.contains("panic_in_cleanup")
        || name.contains("panic_cannot_unwind")
        || name.contains("begin_panic")
        || name.contains("rust_begin_unwind")
        || name.contains("__rust_start_panic")
        || name.contains("assert_failed")
        || name.contains("assert_matches_failed")
        || name.contains("abort_internal")
        || name.contains("__front_fmt_")
        || name.contains("__front_drop_glue_")
        || name.contains("slice_index_fail")
        || name.contains("slice_start_index_len_fail")
        || name.contains("slice_end_index_len_fail")
        || name.contains("slice_index_order_fail")
        || name.contains("slice_error_fail")
        || name.contains("unwrap_failed")
        || name.contains("expect_failed")
        || name.contains("capacity_overflow")
        || name.contains("handle_alloc_error")
        || name.contains("handle_error")
        || name.contains("panic_misaligned")
        || name.contains("panic_null")
        || name.contains("panic_invalid")
        || name.contains("panic_in_drop")
        || name.contains("grow_amortized")
        || name.contains("grow_one")
        || name.contains("finish_grow")
        || name.contains("do_reserve_and_handle")
        || name.contains("reserve_rehash")
        || name.contains("cold_path")
        || name.contains("lock_contended")
        || name.contains("is_zero_slow_path")
        || name.contains("precondition_check")
        || (name.contains("RangeError") && name.contains("report"))
}

fn is_drop_caller_name(name: &str) -> bool {
    name.contains("drop_in_place") || name.contains("drop_glue") || name.contains("Dying") || name.contains("Drop")
}

fn is_drop_callee_name(name: &str) -> bool {
    name.contains("drop_in_place") || name.contains("drop_glue") || name.contains("4Drop4drop") || name.contains("Dying")
}

fn is_slow_helper_name(name: &str) -> bool {
    name.contains("small_sort")
        || name.contains("smallsort")
        || name.contains("driftsort")
        || name.contains("do_reserve_and_handle")
        || name.contains("grow_one")
        || name.contains("grow_amortized")
        || name.contains("finish_grow")
        || name.contains("reserve_rehash")
        || name.contains("handle_error")
        || name.contains("handle_alloc_error")
        || name.contains("lock_contended")
        || name.contains("is_zero_slow_path")
        || name.contains("invalid_type")
        || name.contains("invalid_length")
        || name.contains("peek_error")
        || name.contains("parse_escape")
}

fn body_summary_budget(func: &Function) -> u32 {
    if (func.cold || is_cold_symbol_name(&func.name)) && func.inline != InlineHint::Always {
        return THIN_COLD_INSTS_MAX;
    }
    match func.inline {
        InlineHint::Never => 0,
        InlineHint::Always => THIN_COST_ALWAYS_MAX,
        InlineHint::Hint => THIN_COST_HINT_MAX,
        InlineHint::None => THIN_COST_NORMAL_MAX,
    }
}

fn summary_export_budget(func: &Function, base_budget: u32, flags: u8, const_param_mask: u64) -> u32 {
    if base_budget == 0 || func.inline == InlineHint::Always || func.cold {
        return base_budget;
    }
    let mut budget = base_budget.saturating_add(BONUS_LOOP_SITE);
    if (flags & THIN_FLAG_IS_LEAF) != 0 {
        budget = budget.saturating_add(BONUS_LEAF);
    }
    if (flags & THIN_FLAG_IS_WRAPPER) != 0 {
        budget = budget.saturating_add(BONUS_WRAPPER);
    }
    if func.sig.params.first().is_some_and(|p| matches!(p.kind, ParamKind::Sret)) {
        budget = budget.saturating_add(BONUS_SRET_SLOT);
    }
    budget = budget.saturating_add(BONUS_SINGLE_CALLER);
    if const_param_mask != 0 {
        let arg_bonus = if (flags & THIN_FLAG_HAS_CONST_BRANCH) != 0 {
            BONUS_CONST_BRANCH_ARG
        } else {
            BONUS_CONST_ARG
        };
        let count = const_param_mask.count_ones();
        budget = budget.saturating_add(arg_bonus.saturating_mul(count).min(BONUS_CONST_ARGS_CAP));
    }
    budget
}

fn slot_bytes_total(body: &Body) -> u32 {
    body.slots.iter().fold(0u32, |acc, s| acc.saturating_add(s.size))
}

fn compute_unused_param_mask(body: &Body) -> u64 {
    if body.layout.is_empty() {
        return 0;
    }
    let entry = body.layout[0];
    let params = &body.blocks[entry.index()].params;
    if params.is_empty() {
        return 0;
    }
    let count = params.len().min(64);
    let mut used = 0u64;
    let mark = |v: Value, used: &mut u64| {
        let rv = body.resolve(v);
        if let ValueDef::Param(b, idx) = body.values[rv.index()].def
            && b == entry
            && (idx as usize) < count
        {
            *used |= 1u64 << idx;
        }
    };
    for inst in &body.insts {
        for_each_inst_val(body, inst, |v| mark(v, &mut used));
    }
    for call in &body.block_calls {
        for &v in body.list(call.args) {
            mark(v, &mut used);
        }
    }
    let all_mask = if count == 64 { u64::MAX } else { (1u64 << count) - 1 };
    all_mask & !used
}

fn for_each_inst_val(body: &Body, inst: &InstData, mut f: impl FnMut(Value)) {
    match *inst {
        InstData::Iconst { .. }
        | InstData::Fconst { .. }
        | InstData::StackAddr { .. }
        | InstData::FuncAddr { .. }
        | InstData::DataAddr { .. }
        | InstData::TlsAddr { .. }
        | InstData::Fence { .. }
        | InstData::Jump { .. }
        | InstData::Unreachable
        | InstData::Trap => {}
        InstData::Unary { arg, .. }
        | InstData::Cast { arg, .. }
        | InstData::Load { addr: arg, .. }
        | InstData::AtomicLoad { addr: arg, .. }
        | InstData::Brif { cond: arg, .. }
        | InstData::Switch { arg, .. }
        | InstData::Splat { arg, .. }
        | InstData::ExtractLane { arg, .. }
        | InstData::Movemask { arg, .. } => f(arg),
        InstData::Binary { args, .. }
        | InstData::Overflow { args, .. }
        | InstData::Icmp { args, .. }
        | InstData::Fcmp { args, .. }
        | InstData::Store { args, .. }
        | InstData::AtomicStore { args, .. }
        | InstData::AtomicRmw { args, .. }
        | InstData::Vector { args, .. }
        | InstData::VectorShift { args, .. }
        | InstData::InsertLane { args, .. }
        | InstData::Shuffle { args, .. } => {
            f(args[0]);
            f(args[1]);
        }
        InstData::Select { args }
        | InstData::Memcpy { args }
        | InstData::Memmove { args }
        | InstData::Memset { args }
        | InstData::AtomicCas { args, .. } => {
            f(args[0]);
            f(args[1]);
            f(args[2]);
        }
        InstData::Call { args, .. }
        | InstData::TailCall { args, .. }
        | InstData::Invoke { args, .. }
        | InstData::Return { args }
        | InstData::X86 { args, .. }
        | InstData::Arm { args, .. } => {
            for &v in body.list(args) {
                f(v);
            }
        }
    }
}

fn analyze_body_properties(
    func: &Function,
    body: &Body,
    datas: &DataTable<'_>,
    scratch: &mut AnalyzeScratch,
) -> (u32, u8, u64, u64, RetInfo) {
    if body.layout.is_empty() {
        return (u32::MAX, THIN_FLAG_IS_PANIC, 0, 0, RetInfo::None);
    }
    let entry = body.layout[0];
    let entry_params = &body.blocks[entry.index()].params;
    let param_count = entry_params.len().min(64);
    let param_of_val = &mut scratch.param_of_val;
    param_of_val.clear();
    param_of_val.resize(body.values.len(), 0u64);
    for (idx, &v) in entry_params.iter().take(param_count).enumerate() {
        param_of_val[v.index()] = 1u64 << idx;
    }

    let block_ord = &mut scratch.block_ord;
    block_ord.clear();
    block_ord.resize(body.blocks.len(), u32::MAX);
    for (ord, &b) in body.layout.iter().enumerate() {
        block_ord[b.index()] = ord as u32;
    }

    let mut cost = 0u32;
    let mut placed_insts = 0u32;
    let mut flags = 0u8;
    let mut const_param_mask = 0u64;
    let mut has_return = false;
    let mut is_pure = true;
    let mut call_count = 0u32;
    let mut hot_call_count = 0u32;
    let mut hot_block_count = 0u32;

    for (ord, &block) in body.layout.iter().enumerate() {
        let bdata = &body.blocks[block.index()];
        let is_diverging_cold = bdata.cold
            || bdata
                .insts
                .last()
                .is_some_and(|&t| matches!(body.insts[t.index()], InstData::Trap | InstData::Unreachable));
        if !is_diverging_cold {
            hot_block_count = hot_block_count.saturating_add(1);
        }
        let mut block_cost = 0u32;
        for &inst in &bdata.insts {
            placed_insts = placed_insts.saturating_add(1);
            let data = &body.insts[inst.index()];
            block_cost = block_cost.saturating_add(inst_cost(data));
            let res = body.inst_results(inst);
            let mut dep = 0u64;
            match *data {
                InstData::Binary { op, args } => {
                    if matches!(op, BinaryOp::Sdiv | BinaryOp::Udiv | BinaryOp::Srem | BinaryOp::Urem) {
                        is_pure = false;
                    }
                    dep = param_of_val[body.resolve(args[0]).index()] | param_of_val[body.resolve(args[1]).index()];
                }
                InstData::Unary { arg, .. } | InstData::Cast { arg, .. } => {
                    dep = param_of_val[body.resolve(arg).index()];
                }
                InstData::Icmp { args, .. } | InstData::Fcmp { args, .. } => {
                    dep = param_of_val[body.resolve(args[0]).index()] | param_of_val[body.resolve(args[1]).index()];
                }
                InstData::Select { args } => {
                    let c = param_of_val[body.resolve(args[0]).index()];
                    if c != 0 {
                        const_param_mask |= c;
                        flags |= THIN_FLAG_HAS_CONST_BRANCH;
                    }
                    dep = c | param_of_val[body.resolve(args[1]).index()] | param_of_val[body.resolve(args[2]).index()];
                }
                InstData::Load { flags: mflags, addr, .. } => {
                    if mflags.volatile {
                        is_pure = false;
                    }
                    dep = param_of_val[body.resolve(addr).index()];
                }
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    let c = param_of_val[body.resolve(cond).index()];
                    if c != 0 {
                        const_param_mask |= c;
                        flags |= THIN_FLAG_HAS_CONST_BRANCH;
                    }
                    let t_ord = block_ord[body.block_call(then_dest).block.index()];
                    let e_ord = block_ord[body.block_call(else_dest).block.index()];
                    if t_ord <= ord as u32 || e_ord <= ord as u32 {
                        is_pure = false;
                    }
                }
                InstData::Switch { arg, table } => {
                    let c = param_of_val[body.resolve(arg).index()];
                    if c != 0 {
                        const_param_mask |= c;
                        flags |= THIN_FLAG_HAS_CONST_BRANCH;
                    }
                    let jt = &body.jump_tables[table.index()];
                    if block_ord[body.block_call(jt.default).block.index()] <= ord as u32 {
                        is_pure = false;
                    }
                    for &(_, call) in &jt.cases {
                        if block_ord[body.block_call(call).block.index()] <= ord as u32 {
                            is_pure = false;
                        }
                    }
                }
                InstData::Jump { dest } => {
                    if block_ord[body.block_call(dest).block.index()] <= ord as u32 {
                        is_pure = false;
                    }
                }
                InstData::Call { callee, args } | InstData::TailCall { callee, args } | InstData::Invoke { callee, args, .. } => {
                    is_pure = false;
                    call_count = call_count.saturating_add(1);
                    if !is_diverging_cold {
                        hot_call_count = hot_call_count.saturating_add(1);
                    }
                    if let Callee::Indirect(_) = callee {
                        flags |= THIN_FLAG_HAS_INDIRECT_CALL;
                        let slice = body.list(args);
                        if let Some(&first) = slice.first() {
                            const_param_mask |= param_of_val[body.resolve(first).index()];
                        }
                    }
                }
                InstData::Return { .. } => {
                    has_return = true;
                }
                InstData::Store { .. }
                | InstData::Memcpy { .. }
                | InstData::Memmove { .. }
                | InstData::Memset { .. }
                | InstData::AtomicLoad { .. }
                | InstData::AtomicStore { .. }
                | InstData::AtomicRmw { .. }
                | InstData::AtomicCas { .. }
                | InstData::Fence { .. }
                | InstData::X86 { .. }
                | InstData::Arm { .. }
                | InstData::Trap
                | InstData::Unreachable => {
                    is_pure = false;
                }
                _ => {}
            }
            if dep != 0 {
                for &r in res {
                    param_of_val[r.index()] = dep;
                }
            }
        }
        let added = if is_diverging_cold {
            if bdata.insts.len() == 1 && matches!(body.insts[bdata.insts[0].index()], InstData::Trap | InstData::Unreachable) {
                0
            } else if block_cost <= 6 {
                block_cost.min(THIN_COLD_BLOCK_COST_MAX)
            } else if block_cost <= 18 {
                THIN_COLD_BLOCK_COST_MAX
            } else {
                block_cost / 3
            }
        } else {
            block_cost
        };
        cost = cost.saturating_add(added);
    }

    if placed_insts <= THIN_SMALL_INSTS_MAX {
        flags |= THIN_FLAG_IS_SMALL;
    }
    let tiny_cold_leaf = func.cold && has_return && call_count == 0 && placed_insts <= THIN_COLD_INSTS_MAX;
    if !has_return || (func.cold && !tiny_cold_leaf) {
        flags |= THIN_FLAG_IS_PANIC;
    }
    if is_pure && has_return {
        flags |= THIN_FLAG_IS_PURE;
    }
    if hot_call_count == 0 {
        flags |= THIN_FLAG_IS_LEAF;
    } else if hot_call_count == 1 && hot_block_count <= 2 && cost <= THIN_WRAPPER_COST_MAX && has_return && !func.cold {
        flags |= THIN_FLAG_IS_WRAPPER;
    }

    let ret_info =
        if has_return && func.sig.returns.len() == 1 && func.sig.returns[0].kind != ParamKind::Sret && func.sig.variadic.is_none() {
            extract_ret_info(body, datas, &mut scratch.known, &mut scratch.phi_lat, &mut scratch.slot_stores)
        } else {
            RetInfo::None
        };

    let unused_param_mask = compute_unused_param_mask(body);
    (cost, flags, const_param_mask, unused_param_mask, ret_info)
}

static ANALYZE_SCRATCH_POOL: std::sync::Mutex<Vec<AnalyzeScratch>> = std::sync::Mutex::new(Vec::new());

struct PooledAnalyzeScratch(Option<AnalyzeScratch>);

impl PooledAnalyzeScratch {
    fn take() -> Self {
        let sc = ANALYZE_SCRATCH_POOL.lock().ok().and_then(|mut pool| pool.pop()).unwrap_or_default();
        Self(Some(sc))
    }
}

impl std::ops::Deref for PooledAnalyzeScratch {
    type Target = AnalyzeScratch;
    fn deref(&self) -> &AnalyzeScratch {
        self.0.as_ref().expect("pooled analyze scratch")
    }
}

impl std::ops::DerefMut for PooledAnalyzeScratch {
    fn deref_mut(&mut self) -> &mut AnalyzeScratch {
        self.0.as_mut().expect("pooled analyze scratch")
    }
}

impl Drop for PooledAnalyzeScratch {
    fn drop(&mut self) {
        if let Some(sc) = self.0.take()
            && let Ok(mut pool) = ANALYZE_SCRATCH_POOL.lock()
            && pool.len() < 8
        {
            pool.push(sc);
        }
    }
}

#[derive(Default)]
struct AnalyzeScratch {
    param_of_val: Vec<u64>,
    block_ord: Vec<u32>,
    known: Vec<KnownVal>,
    phi_lat: Vec<PhiLat>,
    slot_stores: Vec<(u32, i64, u8, KnownVal)>,
}

fn read_rodata_known(datas: &DataTable<'_>, data_id: DataId, offset: i64, ty: Type) -> KnownVal {
    if offset < 0 {
        return KnownVal::Unknown;
    }
    let mut cur = data_id;
    for _ in 0..datas.len() {
        let Some(entry) = datas.get_opt(cur.index()) else {
            return KnownVal::Unknown;
        };
        if let Some(DataInit::Alias(next)) = entry.init
            && next != cur
        {
            cur = next;
        } else {
            break;
        }
    }
    let Some(data) = datas.get_opt(cur.index()) else {
        return KnownVal::Unknown;
    };
    if data.mutable || data.tls {
        return KnownVal::Unknown;
    }
    let Some(DataInit::Bytes { bytes, relocs }) = &data.init else {
        return KnownVal::Unknown;
    };
    let off = offset as usize;
    let size = ty.bytes() as usize;
    if size == 0 || off.checked_add(size).is_none_or(|end| end > bytes.len()) {
        return KnownVal::Unknown;
    }
    if ty == Type::Ptr {
        for reloc in relocs {
            if reloc.offset as usize == off {
                return match reloc.target {
                    SymbolRef::Func(f) if reloc.addend == 0 => KnownVal::Func(f),
                    SymbolRef::Data(d) => KnownVal::Data(d, reloc.addend),
                    _ => KnownVal::Unknown,
                };
            }
        }
    }
    for reloc in relocs {
        let r_start = reloc.offset as usize;
        let r_end = r_start.saturating_add(8);
        if r_start < off + size && r_end > off {
            return KnownVal::Unknown;
        }
    }
    if !ty.is_int() && ty != Type::Ptr {
        return KnownVal::Unknown;
    }
    let mut val = 0u128;
    for i in 0..size {
        val |= u128::from(bytes[off + i]) << (i * 8);
    }
    KnownVal::Int(ty, val)
}

#[allow(clippy::too_many_arguments)]
fn analyze_known_values(
    body: &Body,
    datas: &DataTable<'_>,
    upstream_summaries: &[ThinSummary],
    upstream_by_func: &[u32],
    own_summaries: &[ThinSummary],
    own_by_func: &[u32],
    known: &mut Vec<KnownVal>,
    phi_lat: &mut Vec<PhiLat>,
    slot_stores: &mut Vec<(u32, i64, u8, KnownVal)>,
) {
    known.clear();
    known.resize(body.values.len(), KnownVal::Unknown);
    phi_lat.clear();
    phi_lat.resize(body.values.len(), PhiLat::Unset);

    let passes = if body.layout.len() > 1 { 2 } else { 1 };
    for pass in 0..passes {
        if pass > 0 {
            let mut changed = false;
            for &b in body.layout.iter().skip(1) {
                for &p in &body.blocks[b.index()].params {
                    if let PhiLat::Known(kv) = phi_lat[p.index()]
                        && known[p.index()] != kv
                    {
                        known[p.index()] = kv;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
            phi_lat.fill(PhiLat::Unset);
        }

        for &block in &body.layout {
            slot_stores.clear();
            let bdata = &body.blocks[block.index()];
            for &inst in &bdata.insts {
                let results = body.inst_results(inst);
                let data = &body.insts[inst.index()];
                match *data {
                    InstData::Iconst { ty, imm } => {
                        if let Some(&r) = results.first() {
                            known[r.index()] = KnownVal::Int(ty, mask_int(ty, imm));
                        }
                    }
                    InstData::FuncAddr { func } => {
                        if let Some(&r) = results.first() {
                            known[r.index()] = KnownVal::Func(func);
                        }
                    }
                    InstData::DataAddr { data: d, offset } => {
                        if let Some(&r) = results.first() {
                            known[r.index()] = KnownVal::Data(d, i64::from(offset));
                        }
                    }
                    InstData::StackAddr { slot, offset } => {
                        if let Some(&r) = results.first() {
                            known[r.index()] = KnownVal::Stack(slot, i64::from(offset));
                        }
                    }
                    InstData::Unary { op, arg } => {
                        if let Some(&r) = results.first() {
                            let av = body.resolve(arg);
                            let rty = body.values[r.index()].ty;
                            if let KnownVal::Int(_, a) = known[av.index()]
                                && let Some(v) = fold_unary_int(op, rty, a)
                            {
                                known[r.index()] = KnownVal::Int(rty, v);
                            }
                        }
                    }
                    InstData::Overflow { op, args } => {
                        if results.len() >= 2 {
                            let av = body.resolve(args[0]);
                            let bv = body.resolve(args[1]);
                            let rty = body.values[results[0].index()].ty;
                            let oty = body.values[results[1].index()].ty;
                            if let (KnownVal::Int(_, a), KnownVal::Int(_, b)) = (known[av.index()], known[bv.index()])
                                && let Some((v, ovf)) = fold_overflow_int(op, rty, a, b)
                            {
                                known[results[0].index()] = KnownVal::Int(rty, v);
                                known[results[1].index()] = KnownVal::Int(oty, u128::from(ovf));
                            }
                        }
                    }
                    InstData::Binary { op, args } => {
                        if let Some(&r) = results.first() {
                            let ka = known[body.resolve(args[0]).index()];
                            let kb = known[body.resolve(args[1]).index()];
                            let rty = body.values[r.index()].ty;
                            let out = match (op, ka, kb) {
                                (BinaryOp::Iadd, KnownVal::Data(d, off), KnownVal::Int(_, k))
                                | (BinaryOp::Iadd, KnownVal::Int(_, k), KnownVal::Data(d, off)) => {
                                    off.checked_add(k as i64).map_or(KnownVal::Unknown, |o| KnownVal::Data(d, o))
                                }
                                (BinaryOp::Isub, KnownVal::Data(d, off), KnownVal::Int(_, k)) => {
                                    off.checked_sub(k as i64).map_or(KnownVal::Unknown, |o| KnownVal::Data(d, o))
                                }
                                (BinaryOp::Iadd, KnownVal::Stack(s, off), KnownVal::Int(_, k))
                                | (BinaryOp::Iadd, KnownVal::Int(_, k), KnownVal::Stack(s, off)) => {
                                    off.checked_add(k as i64).map_or(KnownVal::Unknown, |o| KnownVal::Stack(s, o))
                                }
                                (BinaryOp::Isub, KnownVal::Stack(s, off), KnownVal::Int(_, k)) => {
                                    off.checked_sub(k as i64).map_or(KnownVal::Unknown, |o| KnownVal::Stack(s, o))
                                }
                                (_, KnownVal::Int(_, a), KnownVal::Int(_, b)) => {
                                    fold_binary_int(op, rty, a, b).map_or(KnownVal::Unknown, |v| KnownVal::Int(rty, v))
                                }
                                _ => KnownVal::Unknown,
                            };
                            known[r.index()] = out;
                        }
                    }
                    InstData::Icmp { cond, args } => {
                        if let Some(&r) = results.first() {
                            let a_val = body.resolve(args[0]);
                            let b_val = body.resolve(args[1]);
                            let aty = body.values[a_val.index()].ty;
                            if let (KnownVal::Int(_, a), KnownVal::Int(_, b)) = (known[a_val.index()], known[b_val.index()])
                                && let Some(v) = fold_icmp(cond, aty, a, b)
                            {
                                known[r.index()] = KnownVal::Int(body.values[r.index()].ty, v);
                            }
                        }
                    }
                    InstData::Cast { op, to, arg } => {
                        if let Some(&r) = results.first() {
                            let av = body.resolve(arg);
                            let from_ty = body.values[av.index()].ty;
                            let ka = known[av.index()];
                            let out = match op {
                                CastOp::Bitcast => match ka {
                                    KnownVal::Func(f) if to == Type::Ptr || to == Type::I64 => KnownVal::Func(f),
                                    KnownVal::Data(d, o) if to == Type::Ptr || to == Type::I64 => KnownVal::Data(d, o),
                                    KnownVal::Stack(s, o) if to == Type::Ptr || to == Type::I64 => KnownVal::Stack(s, o),
                                    KnownVal::Int(_, v) if to.is_int() || to == Type::Ptr => KnownVal::Int(to, mask_int(to, v)),
                                    _ => KnownVal::Unknown,
                                },
                                CastOp::Zext => match ka {
                                    KnownVal::Int(_, v) if to.is_int() || to == Type::Ptr => {
                                        KnownVal::Int(to, mask_int(to, mask_int(from_ty, v)))
                                    }
                                    _ => KnownVal::Unknown,
                                },
                                CastOp::Trunc => match ka {
                                    KnownVal::Int(_, v) if to.is_int() || to == Type::Ptr => KnownVal::Int(to, mask_int(to, v)),
                                    _ => KnownVal::Unknown,
                                },
                                CastOp::Sext => match ka {
                                    KnownVal::Int(_, v) if from_ty.is_int() && (to.is_int() || to == Type::Ptr) => {
                                        KnownVal::Int(to, sext_int(from_ty.bits(), to, v))
                                    }
                                    _ => KnownVal::Unknown,
                                },
                                _ => KnownVal::Unknown,
                            };
                            known[r.index()] = out;
                        }
                    }
                    InstData::Select { args } => {
                        if let Some(&r) = results.first() {
                            let kc = known[body.resolve(args[0]).index()];
                            let kt = known[body.resolve(args[1]).index()];
                            let kf = known[body.resolve(args[2]).index()];
                            known[r.index()] = match kc {
                                KnownVal::Int(_, c) => {
                                    if c != 0 {
                                        kt
                                    } else {
                                        kf
                                    }
                                }
                                _ if kt == kf && !matches!(kt, KnownVal::Unknown) => kt,
                                _ => KnownVal::Unknown,
                            };
                        }
                    }
                    InstData::Load { ty, flags, offset, addr } => {
                        if !flags.volatile
                            && let Some(&r) = results.first()
                        {
                            match known[body.resolve(addr).index()] {
                                KnownVal::Data(d, base) => {
                                    if let Some(total) = base.checked_add(i64::from(offset)) {
                                        known[r.index()] = read_rodata_known(datas, d, total, ty);
                                    }
                                }
                                KnownVal::Stack(slot, base) => {
                                    if let Some(total) = base.checked_add(i64::from(offset)) {
                                        let sz = ty.bytes() as u8;
                                        for &(s, off, ssz, kv) in slot_stores.iter().rev() {
                                            if s == slot.0 && off == total && ssz == sz {
                                                let ty_ok = match kv {
                                                    KnownVal::Int(kt, _) => kt == ty,
                                                    KnownVal::Func(_) | KnownVal::Data(_, _) | KnownVal::Stack(_, _) => ty == Type::Ptr,
                                                    KnownVal::Unknown => false,
                                                };
                                                if ty_ok {
                                                    known[r.index()] = kv;
                                                }
                                                break;
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    InstData::Store { flags, offset, args } => {
                        let val_res = body.resolve(args[0]);
                        let addr_res = body.resolve(args[1]);
                        if !flags.volatile
                            && let KnownVal::Stack(slot, base) = known[addr_res.index()]
                            && let Some(total) = base.checked_add(i64::from(offset))
                        {
                            let sz = body.values[val_res.index()].ty.bytes() as i64;
                            let end = total.saturating_add(sz);
                            slot_stores
                                .retain(|&(s, off, ssz, _)| s != slot.0 || off.saturating_add(i64::from(ssz)) <= total || off >= end);
                            let kv = known[val_res.index()];
                            if !matches!(kv, KnownVal::Unknown) && sz > 0 && sz <= 16 && slot_stores.len() < 32 {
                                slot_stores.push((slot.0, total, sz as u8, kv));
                            }
                        } else {
                            slot_stores.clear();
                        }
                    }
                    InstData::Call { callee, args } | InstData::TailCall { callee, args } | InstData::Invoke { callee, args, .. } => {
                        slot_stores.clear();
                        if let Callee::Direct(target) = callee
                            && results.len() == 1
                        {
                            let ret = lookup_ret_info(target, upstream_summaries, upstream_by_func, own_summaries, own_by_func);
                            let kv = match ret {
                                RetInfo::None => KnownVal::Unknown,
                                RetInfo::ConstInt(ty, imm) => KnownVal::Int(ty, imm),
                                RetInfo::ConstFunc(f) => KnownVal::Func(f),
                                RetInfo::ConstData(d, off) => KnownVal::Data(d, i64::from(off)),
                                RetInfo::Param(k) => {
                                    let slice = body.list(args);
                                    slice.get(k as usize).map_or(KnownVal::Unknown, |&v| known[body.resolve(v).index()])
                                }
                            };
                            if !matches!(kv, KnownVal::Unknown) {
                                known[results[0].index()] = kv;
                            }
                        }
                        if let InstData::Invoke { normal, .. } = *data {
                            record_block_call_phi(body, normal, known, phi_lat);
                        }
                    }
                    InstData::Memcpy { .. }
                    | InstData::Memmove { .. }
                    | InstData::Memset { .. }
                    | InstData::AtomicStore { .. }
                    | InstData::AtomicRmw { .. }
                    | InstData::AtomicCas { .. }
                    | InstData::Fence { .. } => {
                        slot_stores.clear();
                    }
                    InstData::Jump { dest } => {
                        record_block_call_phi(body, dest, known, phi_lat);
                    }
                    InstData::Brif {
                        cond,
                        then_dest,
                        else_dest,
                    } => match known[body.resolve(cond).index()] {
                        KnownVal::Int(_, c) => {
                            let dest = if c != 0 { then_dest } else { else_dest };
                            record_block_call_phi(body, dest, known, phi_lat);
                        }
                        _ => {
                            record_block_call_phi(body, then_dest, known, phi_lat);
                            record_block_call_phi(body, else_dest, known, phi_lat);
                        }
                    },
                    InstData::Switch { table, .. } => {
                        let jt = &body.jump_tables[table.index()];
                        record_block_call_phi(body, jt.default, known, phi_lat);
                        for &(_, call) in &jt.cases {
                            record_block_call_phi(body, call, known, phi_lat);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

#[inline(always)]
fn record_block_call_phi(body: &Body, call: BlockCall, known: &[KnownVal], phi_lat: &mut [PhiLat]) {
    let bc = body.block_call(call);
    let dest_params = &body.blocks[bc.block.index()].params;
    let args = body.list(bc.args);
    for (&param, &arg) in dest_params.iter().zip(args.iter()) {
        let kv = known[body.resolve(arg).index()];
        phi_lat[param.index()] = phi_lat[param.index()].meet(kv);
    }
}

#[inline(always)]
fn lookup_ret_info(
    target: FuncId,
    upstream_summaries: &[ThinSummary],
    upstream_by_func: &[u32],
    own_summaries: &[ThinSummary],
    own_by_func: &[u32],
) -> RetInfo {
    let idx = target.index();
    if let Some(&s) = upstream_by_func.get(idx)
        && s != NO_SUMMARY
    {
        return upstream_summaries[s as usize].ret_info;
    }
    if let Some(&s) = own_by_func.get(idx)
        && s != NO_SUMMARY
    {
        return own_summaries[s as usize].ret_info;
    }
    RetInfo::None
}

#[inline(always)]
fn lookup_summary<'a>(
    target: FuncId,
    upstream_summaries: &'a [ThinSummary],
    upstream_by_func: &[u32],
    own_summaries: &'a [ThinSummary],
    own_by_func: &[u32],
) -> Option<&'a ThinSummary> {
    let idx = target.index();
    if let Some(&s) = upstream_by_func.get(idx)
        && s != NO_SUMMARY
    {
        return Some(&upstream_summaries[s as usize]);
    }
    if let Some(&s) = own_by_func.get(idx)
        && s != NO_SUMMARY
    {
        return Some(&own_summaries[s as usize]);
    }
    None
}

fn extract_ret_info(
    body: &Body,
    datas: &DataTable<'_>,
    known: &mut Vec<KnownVal>,
    phi_lat: &mut Vec<PhiLat>,
    slot_stores: &mut Vec<(u32, i64, u8, KnownVal)>,
) -> RetInfo {
    analyze_known_values(body, datas, &[], &[], &[], &[], known, phi_lat, slot_stores);
    let entry = body.layout[0];
    let mut found: Option<RetInfo> = None;
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            if matches!(body.insts[inst.index()], InstData::TailCall { .. }) {
                return RetInfo::None;
            }
            if let InstData::Return { args } = body.insts[inst.index()] {
                let slice = body.list(args);
                if slice.len() != 1 {
                    return RetInfo::None;
                }
                let rv = body.resolve(slice[0]);
                let cand = if let ValueDef::Param(b, idx) = body.values[rv.index()].def
                    && b == entry
                    && idx < 255
                {
                    RetInfo::Param(idx as u8)
                } else {
                    match known[rv.index()] {
                        KnownVal::Int(ty, imm) => RetInfo::ConstInt(ty, imm),
                        KnownVal::Func(f) => RetInfo::ConstFunc(f),
                        KnownVal::Data(d, off) => match i32::try_from(off) {
                            Ok(o) => RetInfo::ConstData(d, o),
                            Err(_) => return RetInfo::None,
                        },
                        _ => return RetInfo::None,
                    }
                };
                match found {
                    None => found = Some(cand),
                    Some(prev) if prev == cand => {}
                    Some(_) => return RetInfo::None,
                }
            }
        }
    }
    found.unwrap_or(RetInfo::None)
}

fn extract_one_summary(
    module: &Module,
    datas: &DataTable<'_>,
    index: usize,
    attrs: u8,
    nocapture_mask: u64,
    scratch: &mut AnalyzeScratch,
) -> Option<ThinSummary> {
    let func = &module.funcs[index];
    let body = func.body.as_ref()?;
    if body.layout.is_empty() {
        return None;
    }
    let (cost, mut flags, const_param_mask, unused_param_mask, ret_info) = analyze_body_properties(func, body, datas, scratch);
    let base_budget = body_summary_budget(func);
    let budget = summary_export_budget(func, base_budget, flags, const_param_mask);
    let spec_eligible = base_budget > 0
        && (flags & THIN_FLAG_IS_PANIC) == 0
        && cost <= THIN_COST_SPEC_MAX
        && ((const_param_mask != 0 && (flags & (THIN_FLAG_HAS_INDIRECT_CALL | THIN_FLAG_HAS_CONST_BRANCH)) != 0) || unused_param_mask != 0);
    let slots_max = if func.inline == InlineHint::Always {
        THIN_ALWAYS_SLOTS_BYTES_MAX
    } else {
        THIN_SLOTS_BYTES_MAX
    };
    let keep_body = (cost <= budget || spec_eligible) && slot_bytes_total(body) <= slots_max;
    if keep_body {
        flags |= THIN_FLAG_HAS_BODY;
        return Some(ThinSummary {
            func: index as u32,
            cost,
            flags,
            attrs,
            nocapture_mask,
            const_param_mask,
            unused_param_mask,
            ret_info,
            body_start: 0,
            body_end: 0,
        });
    }
    if ret_info != RetInfo::None || (flags & THIN_FLAG_IS_PANIC) != 0 || attrs != 0 || nocapture_mask != 0 {
        return Some(ThinSummary {
            func: index as u32,
            cost,
            flags,
            attrs,
            nocapture_mask,
            const_param_mask: 0,
            unused_param_mask: 0,
            ret_info,
            body_start: 0,
            body_end: 0,
        });
    }
    None
}

#[inline]
fn is_auto_summary_candidate(module: &Module, index: usize, func: &Function, body: &Body) -> bool {
    if func.cold || is_cold_symbol_name(&func.name) || func.inline == InlineHint::Never {
        return false;
    }
    if nanorust_backend::classify_function_tier(module, FuncId::new(index)) == nanorust_backend::FunctionTier::Hot {
        return true;
    }
    matches!(func.inline, InlineHint::Always | InlineHint::Hint) || body.insts.len() <= 96
}

pub fn extract_summaries_auto(module: &Module, threads: usize) -> (Vec<Signature>, Vec<ThinSummary>, Vec<u8>) {
    extract_summaries_mode(module, threads, true)
}

pub fn extract_summaries(module: &Module, threads: usize) -> (Vec<Signature>, Vec<ThinSummary>, Vec<u8>) {
    extract_summaries_mode(module, threads, false)
}

fn extract_summaries_mode(module: &Module, threads: usize, auto_only: bool) -> (Vec<Signature>, Vec<ThinSummary>, Vec<u8>) {
    assert!(threads >= 1);
    let datas = DataTable::from_slice(&module.datas);
    let datas_ref = &datas;
    let count = module.funcs.len();
    let (readonly, nounwind, nocapture) = if threads <= 1 || count < THIN_EXTRACT_CHUNK {
        (
            nanorust_opt::compute_readonly(module),
            nanorust_opt::compute_nounwind(module),
            nanorust_opt::compute_nocapture(module),
        )
    } else {
        std::thread::scope(|scope| {
            let nw_handle = scope.spawn(|| nanorust_opt::compute_nounwind(module));
            let nc_handle = scope.spawn(|| nanorust_opt::compute_nocapture(module));
            let ro = nanorust_opt::compute_readonly(module);
            let nw = nw_handle.join().expect("thin nounwind worker panicked");
            let nc = nc_handle.join().expect("thin nocapture worker panicked");
            (ro, nw, nc)
        })
    };
    let mut attrs_vec = vec![0u8; count];
    for i in 0..count {
        let mut a = 0u8;
        if readonly[i] {
            a |= THIN_ATTR_READONLY;
        }
        if nounwind[i] {
            a |= THIN_ATTR_NOUNWIND;
        }
        attrs_vec[i] = a;
    }
    let attrs_ref: &[u8] = &attrs_vec;
    let nocapture_ref: &[u64] = &nocapture;
    let mut work: Vec<(usize, u32)> = Vec::new();
    for (index, func) in module.funcs.iter().enumerate() {
        if let Some(body) = &func.body {
            if auto_only && !is_auto_summary_candidate(module, index, func, body) {
                continue;
            }
            work.push((index, (body.insts.len() + body.blocks.len()).max(1) as u32));
        }
    }
    let summaries = if threads <= 1 || work.len() < 16 {
        let mut scratch = PooledAnalyzeScratch::take();
        let mut out = Vec::new();
        for &(index, _) in &work {
            if let Some(summary) = extract_one_summary(module, datas_ref, index, attrs_ref[index], nocapture_ref[index], &mut scratch) {
                out.push(summary);
            }
        }
        out
    } else {
        work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let heavy_end = work.partition_point(|&(_, w)| w >= 64);
        let worker_count = threads.min(work.len());
        let next_heavy = AtomicUsize::new(0);
        let next_light = AtomicUsize::new(heavy_end);
        let work_slice = work.as_slice();
        let mut ordered: Vec<Option<ThinSummary>> = (0..count).map(|_| None).collect();
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..worker_count)
                .map(|_| {
                    scope.spawn(|| {
                        let mut scratch = PooledAnalyzeScratch::take();
                        let mut done: Vec<(usize, ThinSummary)> = Vec::new();
                        loop {
                            let (start, stop) = {
                                let h = next_heavy.fetch_add(1, Ordering::Relaxed);
                                if h < heavy_end {
                                    (h, h + 1)
                                } else {
                                    let cur = next_light.load(Ordering::Relaxed);
                                    if cur >= work_slice.len() {
                                        break;
                                    }
                                    let rem = work_slice.len() - cur;
                                    let step = (rem / (worker_count * 2)).clamp(1, 32);
                                    let s = next_light.fetch_add(step, Ordering::Relaxed);
                                    if s >= work_slice.len() {
                                        break;
                                    }
                                    (s, (s + step).min(work_slice.len()))
                                }
                            };
                            for &(index, _) in &work_slice[start..stop] {
                                if let Some(summary) =
                                    extract_one_summary(module, datas_ref, index, attrs_ref[index], nocapture_ref[index], &mut scratch)
                                {
                                    done.push((index, summary));
                                }
                            }
                        }
                        done
                    })
                })
                .collect();
            for worker in workers {
                for (index, summary) in worker.join().expect("thin extract worker panicked") {
                    ordered[index] = Some(summary);
                }
            }
        });
        ordered.into_iter().flatten().collect()
    };

    let mut summary_by_func = vec![NO_SUMMARY; count];
    for (slot, summary) in summaries.iter().enumerate() {
        summary_by_func[summary.func as usize] = slot as u32;
    }
    let mut reachable = vec![false; count];
    let mut worklist: Vec<u32> = Vec::with_capacity(summaries.len());
    for (idx, func) in module.funcs.iter().enumerate() {
        if func.linkage != Linkage::Local {
            reachable[idx] = true;
            if summary_by_func[idx] != NO_SUMMARY {
                worklist.push(idx as u32);
            }
        }
    }
    for (index, data) in module.datas.iter().enumerate() {
        let resolved = module.resolve_data_alias(DataId::new(index));
        if data.linkage != Linkage::Local
            && let Some(DataInit::Bytes { relocs, .. }) = &module.datas[resolved.index()].init
        {
            for reloc in relocs {
                if let SymbolRef::Func(f) = reloc.target {
                    let idx = f.index();
                    if !reachable[idx] {
                        reachable[idx] = true;
                        if summary_by_func[idx] != NO_SUMMARY {
                            worklist.push(idx as u32);
                        }
                    }
                }
            }
        }
    }
    let mut head = 0usize;
    while head < worklist.len() {
        let fid = worklist[head] as usize;
        head += 1;
        let slot = summary_by_func[fid] as usize;
        let summary = &summaries[slot];
        if let RetInfo::ConstFunc(f) = summary.ret_info {
            let idx = f.index();
            if !reachable[idx] {
                reachable[idx] = true;
                if summary_by_func[idx] != NO_SUMMARY {
                    worklist.push(idx as u32);
                }
            }
        }
        if (summary.flags & THIN_FLAG_HAS_BODY) != 0
            && let Some(body) = module.funcs[fid].body.as_ref()
        {
            for &b in &body.layout {
                for &inst in &body.blocks[b.index()].insts {
                    match body.insts[inst.index()] {
                        InstData::FuncAddr { func }
                        | InstData::Call {
                            callee: Callee::Direct(func),
                            ..
                        }
                        | InstData::TailCall {
                            callee: Callee::Direct(func),
                            ..
                        }
                        | InstData::Invoke {
                            callee: Callee::Direct(func),
                            ..
                        } => {
                            let idx = func.index();
                            if !reachable[idx] {
                                reachable[idx] = true;
                                if summary_by_func[idx] != NO_SUMMARY {
                                    worklist.push(idx as u32);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    let mut summaries = summaries;
    summaries.retain(|s| reachable[s.func as usize]);

    let mut sig_remap: Vec<u32> = vec![u32::MAX; module.sigs.len()];
    let mut summary_sigs: Vec<Signature> = Vec::new();
    for summary in &summaries {
        if (summary.flags & THIN_FLAG_HAS_BODY) == 0 {
            continue;
        }
        let body = module.funcs[summary.func as usize].body.as_ref().expect("summary func has body");
        for inst in &body.insts {
            if let InstData::Call {
                callee: Callee::Indirect(sig),
                ..
            }
            | InstData::TailCall {
                callee: Callee::Indirect(sig),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Indirect(sig),
                ..
            } = *inst
            {
                let old = sig.index();
                if sig_remap[old] == u32::MAX {
                    let id = summary_sigs.len() as u32;
                    sig_remap[old] = id;
                    summary_sigs.push(module.sigs[old].clone());
                }
            }
        }
    }

    let summary_count = summaries.len();
    let mut enc_work: Vec<(usize, u32)> = Vec::new();
    for (pos, summary) in summaries.iter().enumerate() {
        if (summary.flags & THIN_FLAG_HAS_BODY) != 0 {
            let body = module.funcs[summary.func as usize].body.as_ref().expect("summary func has body");
            enc_work.push((pos, (body.insts.len() + body.blocks.len()).max(1) as u32));
        }
    }
    let inline_body_bytes = if threads <= 1 || enc_work.len() < 16 {
        let mut writer = Writer {
            bytes: Vec::with_capacity(summary_count * 128),
        };
        for summary in &mut summaries {
            if (summary.flags & THIN_FLAG_HAS_BODY) == 0 {
                continue;
            }
            let start = writer.bytes.len();
            let body = module.funcs[summary.func as usize].body.as_ref().expect("summary func has body");
            writer.body_with_sig_remap(body, Some(&sig_remap));
            let end = writer.bytes.len();
            summary.body_start = u32::try_from(start).expect("inline body bytes fit in u32");
            summary.body_end = u32::try_from(end).expect("inline body bytes fit in u32");
        }
        writer.bytes
    } else {
        enc_work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let heavy_end = enc_work.partition_point(|&(_, w)| w >= 64);
        let worker_count = threads.min(enc_work.len());
        let next_heavy = AtomicUsize::new(0);
        let next_light = AtomicUsize::new(heavy_end);
        let work_slice = enc_work.as_slice();
        let summaries_ref: &[ThinSummary] = &summaries;
        let sig_remap_ref: &[u32] = &sig_remap;
        type EncodedWorker = (Vec<u8>, Vec<(usize, usize, usize)>);
        let worker_results: Vec<EncodedWorker> = std::thread::scope(|scope| {
            let workers: Vec<_> = (0..worker_count)
                .map(|_| {
                    scope.spawn(|| {
                        let mut writer = Writer { bytes: Vec::new() };
                        let mut spans: Vec<(usize, usize, usize)> = Vec::new();
                        loop {
                            let (start, stop) = {
                                let h = next_heavy.fetch_add(1, Ordering::Relaxed);
                                if h < heavy_end {
                                    (h, h + 1)
                                } else {
                                    let cur = next_light.load(Ordering::Relaxed);
                                    if cur >= work_slice.len() {
                                        break;
                                    }
                                    let rem = work_slice.len() - cur;
                                    let step = (rem / (worker_count * 2)).clamp(1, 32);
                                    let s = next_light.fetch_add(step, Ordering::Relaxed);
                                    if s >= work_slice.len() {
                                        break;
                                    }
                                    (s, (s + step).min(work_slice.len()))
                                }
                            };
                            for &(pos, _) in &work_slice[start..stop] {
                                let summary = &summaries_ref[pos];
                                let s = writer.bytes.len();
                                let body = module.funcs[summary.func as usize].body.as_ref().expect("summary func has body");
                                writer.body_with_sig_remap(body, Some(sig_remap_ref));
                                let e = writer.bytes.len();
                                spans.push((pos, s, e));
                            }
                        }
                        (writer.bytes, spans)
                    })
                })
                .collect();
            workers
                .into_iter()
                .map(|w| w.join().expect("thin encode worker panicked"))
                .collect()
        });
        let total_bytes: usize = worker_results.iter().map(|(b, _)| b.len()).sum();
        let mut loc: Vec<Option<(usize, usize, usize)>> = vec![None; summary_count];
        for (wid, (_, spans)) in worker_results.iter().enumerate() {
            for &(pos, s, e) in spans {
                loc[pos] = Some((wid, s, e));
            }
        }
        let mut combined = Vec::with_capacity(total_bytes);
        for (pos, entry) in loc.into_iter().enumerate() {
            if let Some((wid, s, e)) = entry {
                let start = combined.len();
                combined.extend_from_slice(&worker_results[wid].0[s..e]);
                let end = combined.len();
                summaries[pos].body_start = u32::try_from(start).expect("inline body bytes fit in u32");
                summaries[pos].body_end = u32::try_from(end).expect("inline body bytes fit in u32");
            }
        }
        combined
    };

    (summary_sigs, summaries, inline_body_bytes)
}

fn extract_one_own_summary(
    funcs: &[Function],
    datas: &DataTable<'_>,
    fid: usize,
    body: &Body,
    need_frozen_body: bool,
    scratch: &mut AnalyzeScratch,
) -> Option<(ThinSummary, Option<Body>)> {
    if body.layout.is_empty() {
        return None;
    }
    let func = &funcs[fid];
    let (cost, mut flags, const_param_mask, unused_param_mask, ret_info) = analyze_body_properties(func, body, datas, scratch);
    let base_budget = body_summary_budget(func);
    let budget = summary_export_budget(func, base_budget, flags, const_param_mask);
    let spec_eligible = base_budget > 0
        && (flags & THIN_FLAG_IS_PANIC) == 0
        && cost <= THIN_COST_SPEC_MAX
        && ((const_param_mask != 0 && (flags & (THIN_FLAG_HAS_INDIRECT_CALL | THIN_FLAG_HAS_CONST_BRANCH)) != 0) || unused_param_mask != 0);
    let slots_max = if func.inline == InlineHint::Always {
        THIN_ALWAYS_SLOTS_BYTES_MAX
    } else {
        THIN_SLOTS_BYTES_MAX
    };
    let keep_body = need_frozen_body && (cost <= budget || spec_eligible) && slot_bytes_total(body) <= slots_max;
    if keep_body {
        flags |= THIN_FLAG_HAS_BODY;
        return Some((
            ThinSummary {
                func: fid as u32,
                cost,
                flags,
                attrs: 0,
                nocapture_mask: 0,
                const_param_mask,
                unused_param_mask,
                ret_info,
                body_start: 0,
                body_end: 0,
            },
            Some(body.clone()),
        ));
    }
    if ret_info != RetInfo::None || (flags & THIN_FLAG_IS_PANIC) != 0 {
        return Some((
            ThinSummary {
                func: fid as u32,
                cost,
                flags,
                attrs: 0,
                nocapture_mask: 0,
                const_param_mask: 0,
                unused_param_mask: 0,
                ret_info,
                body_start: 0,
                body_end: 0,
            },
            None,
        ));
    }
    None
}

fn extract_own_summaries(
    funcs: &[Function],
    datas: &DataTable<'_>,
    own_func_ids: &[FuncId],
    taken_bodies: &[Option<Body>],
    own_referenced: &[bool],
    threads: usize,
) -> (Vec<ThinSummary>, Vec<Option<Body>>, Vec<u32>) {
    let count = own_func_ids.len();
    let mut work: Vec<(usize, u32)> = Vec::new();
    for (pos, body_opt) in taken_bodies.iter().enumerate() {
        if let Some(body) = body_opt {
            work.push((pos, (body.insts.len() + body.blocks.len()).max(1) as u32));
        }
    }
    let pairs: Vec<(ThinSummary, Option<Body>)> = if threads <= 1 || work.len() < 16 {
        let mut scratch = PooledAnalyzeScratch::take();
        let mut out = Vec::new();
        for &(pos, _) in &work {
            let body = taken_bodies[pos].as_ref().expect("body exists");
            let fid = own_func_ids[pos].index();
            if let Some(pair) = extract_one_own_summary(funcs, datas, fid, body, own_referenced[pos], &mut scratch) {
                out.push(pair);
            }
        }
        out
    } else {
        work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let heavy_end = work.partition_point(|&(_, w)| w >= 64);
        let worker_count = threads.min(work.len());
        let next_heavy = AtomicUsize::new(0);
        let next_light = AtomicUsize::new(heavy_end);
        let work_slice = work.as_slice();
        let mut ordered: Vec<Option<(ThinSummary, Option<Body>)>> = (0..count).map(|_| None).collect();
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..worker_count)
                .map(|_| {
                    scope.spawn(|| {
                        let mut scratch = PooledAnalyzeScratch::take();
                        let mut done: Vec<(usize, (ThinSummary, Option<Body>))> = Vec::new();
                        loop {
                            let (start, stop) = {
                                let h = next_heavy.fetch_add(1, Ordering::Relaxed);
                                if h < heavy_end {
                                    (h, h + 1)
                                } else {
                                    let cur = next_light.load(Ordering::Relaxed);
                                    if cur >= work_slice.len() {
                                        break;
                                    }
                                    let rem = work_slice.len() - cur;
                                    let step = (rem / (worker_count * 2)).clamp(1, 32);
                                    let s = next_light.fetch_add(step, Ordering::Relaxed);
                                    if s >= work_slice.len() {
                                        break;
                                    }
                                    (s, (s + step).min(work_slice.len()))
                                }
                            };
                            for &(pos, _) in &work_slice[start..stop] {
                                let body = taken_bodies[pos].as_ref().expect("body exists");
                                let fid = own_func_ids[pos].index();
                                if let Some(pair) = extract_one_own_summary(funcs, datas, fid, body, own_referenced[pos], &mut scratch) {
                                    done.push((pos, pair));
                                }
                            }
                        }
                        done
                    })
                })
                .collect();
            for worker in workers {
                for (pos, pair) in worker.join().expect("own thin extract worker panicked") {
                    ordered[pos] = Some(pair);
                }
            }
        });
        ordered.into_iter().flatten().collect()
    };

    let mut summaries = Vec::with_capacity(pairs.len());
    let mut frozen = Vec::with_capacity(pairs.len());
    let mut by_func = vec![NO_SUMMARY; funcs.len()];
    for (summary, body_opt) in pairs {
        let slot = summaries.len() as u32;
        by_func[summary.func as usize] = slot;
        summaries.push(summary);
        frozen.push(body_opt);
    }
    (summaries, frozen, by_func)
}

pub(crate) struct CrossCguInput<'a> {
    pub funcs: &'a mut Vec<Function>,
    pub datas: &'a DataTable<'a>,
    pub sigs: &'a mut Vec<Signature>,
    pub own_func_ids: &'a [FuncId],
    pub upstream_count: usize,
    pub upstream_funcs: Option<&'a [ShellFunc]>,
    pub summaries: &'a [ThinSummary],
    pub summary_bodies: &'a [u8],
    pub summary_sigs: &'a [Signature],
    pub upstream_active: &'a [bool],
    pub threads: usize,
}

static INLINE_SCRATCH_POOL: std::sync::Mutex<Vec<InlineScratch>> = std::sync::Mutex::new(Vec::new());

struct PooledInlineScratch(Option<InlineScratch>);

impl PooledInlineScratch {
    fn take() -> Self {
        let sc = INLINE_SCRATCH_POOL.lock().ok().and_then(|mut pool| pool.pop()).unwrap_or_default();
        Self(Some(sc))
    }
}

impl std::ops::Deref for PooledInlineScratch {
    type Target = InlineScratch;
    fn deref(&self) -> &InlineScratch {
        self.0.as_ref().expect("pooled inline scratch")
    }
}

impl std::ops::DerefMut for PooledInlineScratch {
    fn deref_mut(&mut self) -> &mut InlineScratch {
        self.0.as_mut().expect("pooled inline scratch")
    }
}

impl Drop for PooledInlineScratch {
    fn drop(&mut self) {
        if let Some(sc) = self.0.take()
            && let Ok(mut pool) = INLINE_SCRATCH_POOL.lock()
            && pool.len() < 8
        {
            pool.push(sc);
        }
    }
}

#[derive(Default)]
struct InlineScratch {
    known: Vec<KnownVal>,
    phi_lat: Vec<PhiLat>,
    slot_stores: Vec<(u32, i64, u8, KnownVal)>,
    in_loop: Vec<bool>,
    dfs_state: Vec<u8>,
    dfs_stack: Vec<(u32, u32)>,
    pred_head: Vec<u32>,
    pred_from: Vec<u32>,
    pred_next: Vec<u32>,
    loop_work: Vec<u32>,
    backedges: Vec<(u32, u32)>,
    val_map: Vec<Value>,
    block_map: Vec<Block>,
    slot_map: Vec<StackSlot>,
    call_map: Vec<BlockCall>,
    table_map: Vec<JumpTable>,
    shuffle_map: Vec<u32>,
    used_vals: Vec<bool>,
    args_vec: Vec<Value>,
    old_results: Vec<Value>,
    res_tys: Vec<Type>,
    invoke_normal_args: Vec<Value>,
    invoke_cleanup_args: Vec<Value>,
    dest_args: Vec<Value>,
    cloned_inst_ids: Vec<(Block, Inst, Inst)>,
    new_blocks: Vec<Block>,
}

fn compute_loop_blocks(body: &Body, scratch: &mut InlineScratch) {
    let n = body.blocks.len();
    scratch.in_loop.clear();
    scratch.in_loop.resize(n, false);
    if body.layout.len() <= 1 {
        return;
    }
    scratch.pred_head.clear();
    scratch.pred_head.resize(n, u32::MAX);
    scratch.pred_from.clear();
    scratch.pred_next.clear();

    let add_edge = |from: u32, to: u32, head: &mut [u32], pfrom: &mut Vec<u32>, pnext: &mut Vec<u32>| {
        let idx = pfrom.len() as u32;
        pfrom.push(from);
        pnext.push(head[to as usize]);
        head[to as usize] = idx;
    };

    for &b in &body.layout {
        let bi = b.0;
        if let Some(&term) = body.blocks[b.index()].insts.last() {
            match body.insts[term.index()] {
                InstData::Jump { dest } => {
                    let to = body.block_call(dest).block.0;
                    add_edge(bi, to, &mut scratch.pred_head, &mut scratch.pred_from, &mut scratch.pred_next);
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    let t = body.block_call(then_dest).block.0;
                    let e = body.block_call(else_dest).block.0;
                    add_edge(bi, t, &mut scratch.pred_head, &mut scratch.pred_from, &mut scratch.pred_next);
                    if e != t {
                        add_edge(bi, e, &mut scratch.pred_head, &mut scratch.pred_from, &mut scratch.pred_next);
                    }
                }
                InstData::Switch { table, .. } => {
                    let jt = &body.jump_tables[table.index()];
                    let d = body.block_call(jt.default).block.0;
                    add_edge(bi, d, &mut scratch.pred_head, &mut scratch.pred_from, &mut scratch.pred_next);
                    for &(_, call) in &jt.cases {
                        let c = body.block_call(call).block.0;
                        add_edge(bi, c, &mut scratch.pred_head, &mut scratch.pred_from, &mut scratch.pred_next);
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    let t = body.block_call(normal).block.0;
                    let c = body.block_call(cleanup).block.0;
                    add_edge(bi, t, &mut scratch.pred_head, &mut scratch.pred_from, &mut scratch.pred_next);
                    if c != t {
                        add_edge(bi, c, &mut scratch.pred_head, &mut scratch.pred_from, &mut scratch.pred_next);
                    }
                }
                _ => {}
            }
        }
    }

    scratch.dfs_state.clear();
    scratch.dfs_state.resize(n, 0);
    scratch.dfs_stack.clear();
    let entry = body.layout[0].0;
    scratch.dfs_state[entry as usize] = 1;
    scratch.dfs_stack.push((entry, 0));

    scratch.backedges.clear();
    while let Some((u, step)) = scratch.dfs_stack.pop() {
        let mut next_succ: Option<u32> = None;
        let next_step = step + 1;
        if let Some(&term) = body.blocks[u as usize].insts.last() {
            match body.insts[term.index()] {
                InstData::Jump { dest } => {
                    if step == 0 {
                        next_succ = Some(body.block_call(dest).block.0);
                    }
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    if step == 0 {
                        next_succ = Some(body.block_call(then_dest).block.0);
                    } else if step == 1 {
                        next_succ = Some(body.block_call(else_dest).block.0);
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    if step == 0 {
                        next_succ = Some(body.block_call(normal).block.0);
                    } else if step == 1 {
                        next_succ = Some(body.block_call(cleanup).block.0);
                    }
                }
                InstData::Switch { table, .. } => {
                    let jt = &body.jump_tables[table.index()];
                    if step == 0 {
                        next_succ = Some(body.block_call(jt.default).block.0);
                    } else if ((step - 1) as usize) < jt.cases.len() {
                        next_succ = Some(body.block_call(jt.cases[(step - 1) as usize].1).block.0);
                    }
                }
                _ => {}
            }
        }
        if let Some(v) = next_succ {
            scratch.dfs_stack.push((u, next_step));
            match scratch.dfs_state[v as usize] {
                0 => {
                    scratch.dfs_state[v as usize] = 1;
                    scratch.dfs_stack.push((v, 0));
                }
                1 => {
                    scratch.backedges.push((u, v));
                }
                _ => {}
            }
        } else {
            scratch.dfs_state[u as usize] = 2;
        }
    }

    for idx in 0..scratch.backedges.len() {
        let (latch, header) = scratch.backedges[idx];
        scratch.in_loop[header as usize] = true;
        if latch == header {
            continue;
        }
        scratch.loop_work.clear();
        if !scratch.in_loop[latch as usize] {
            scratch.in_loop[latch as usize] = true;
            scratch.loop_work.push(latch);
        }
        while let Some(cur) = scratch.loop_work.pop() {
            let mut edge = scratch.pred_head[cur as usize];
            while edge != u32::MAX {
                let p = scratch.pred_from[edge as usize];
                if !scratch.in_loop[p as usize] && scratch.dfs_state[p as usize] != 0 {
                    scratch.in_loop[p as usize] = true;
                    scratch.loop_work.push(p);
                }
                edge = scratch.pred_next[edge as usize];
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn devirtualize_and_fold_body(
    body: &mut Body,
    funcs: &[Function],
    sigs: &[Signature],
    upstream_summaries: &[ThinSummary],
    upstream_by_func: &[u32],
    own_summaries: &[ThinSummary],
    own_by_func: &[u32],
    scratch: &mut InlineScratch,
) -> (usize, bool) {
    let mut devirtualized = 0usize;
    let mut changed = false;
    let mut splits = 0usize;
    let mut layout_idx = 0usize;

    while layout_idx < body.layout.len() {
        let block = body.layout[layout_idx];
        let cold_block = body.blocks[block.index()].cold;
        let mut pos = 0usize;
        while pos < body.blocks[block.index()].insts.len() {
            let inst = body.blocks[block.index()].insts[pos];
            match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Indirect(sig_id),
                    args,
                } => {
                    let slice = body.list(args);
                    if let Some(&fn_ptr) = slice.first() {
                        let resolved = body.resolve(fn_ptr);
                        if let KnownVal::Func(target) = scratch.known[resolved.index()]
                            && target.index() < funcs.len()
                            && funcs[target.index()].sig == sigs[sig_id.index()]
                        {
                            let tail: Vec<Value> = body.list(args)[1..].to_vec();
                            let new_args = body.make_list(&tail);
                            body.insts[inst.index()] = InstData::Call {
                                callee: Callee::Direct(target),
                                args: new_args,
                            };
                            devirtualized += 1;
                            changed = true;
                            pos += 1;
                            continue;
                        }
                        if !cold_block
                            && splits < THIN_DEVIRT_SPLITS_MAX
                            && let ValueDef::Result(sel_inst, 0) = body.values[resolved.index()].def
                            && let InstData::Select { args: sel_args } = body.insts[sel_inst.index()]
                            && let KnownVal::Func(f1) = scratch.known[body.resolve(sel_args[1]).index()]
                            && let KnownVal::Func(f2) = scratch.known[body.resolve(sel_args[2]).index()]
                            && f1 != f2
                            && f1.index() < funcs.len()
                            && f2.index() < funcs.len()
                            && funcs[f1.index()].sig == sigs[sig_id.index()]
                            && funcs[f2.index()].sig == sigs[sig_id.index()]
                            && (lookup_summary(f1, upstream_summaries, upstream_by_func, own_summaries, own_by_func)
                                .is_some_and(|s| (s.flags & THIN_FLAG_HAS_BODY) != 0)
                                || lookup_summary(f2, upstream_summaries, upstream_by_func, own_summaries, own_by_func)
                                    .is_some_and(|s| (s.flags & THIN_FLAG_HAS_BODY) != 0))
                        {
                            let cond = body.resolve(sel_args[0]);
                            let call_args_tail: Vec<Value> = body.list(args)[1..].to_vec();
                            let old_results: Vec<Value> = body.inst_results(inst).to_vec();
                            let res_tys: Vec<Type> = old_results.iter().map(|v| body.values[v.index()].ty).collect();
                            let tail_insts: Vec<Inst> = body.blocks[block.index()].insts.split_off(pos + 1);

                            let b_then = body.make_block();
                            let b_else = body.make_block();
                            let b_cont = body.make_block();
                            let mut cont_params = Vec::with_capacity(res_tys.len());
                            for (i, &ty) in res_tys.iter().enumerate() {
                                let p = body.append_block_param(b_cont, ty);
                                cont_params.push(p);
                                body.values[old_results[i].index()].def = ValueDef::Alias(p);
                            }

                            let args1 = body.make_list(&call_args_tail);
                            let c1 = body.append_inst(
                                b_then,
                                InstData::Call {
                                    callee: Callee::Direct(f1),
                                    args: args1,
                                },
                                &res_tys,
                            );
                            let c1_res: Vec<Value> = body.inst_results(c1).to_vec();
                            let j1 = body.make_block_call(b_cont, &c1_res);
                            body.append_inst(b_then, InstData::Jump { dest: j1 }, &[]);

                            let args2 = body.make_list(&call_args_tail);
                            let c2 = body.append_inst(
                                b_else,
                                InstData::Call {
                                    callee: Callee::Direct(f2),
                                    args: args2,
                                },
                                &res_tys,
                            );
                            let c2_res: Vec<Value> = body.inst_results(c2).to_vec();
                            let j2 = body.make_block_call(b_cont, &c2_res);
                            body.append_inst(b_else, InstData::Jump { dest: j2 }, &[]);

                            body.blocks[b_cont.index()].insts = tail_insts;
                            let then_bc = body.make_block_call(b_then, &[]);
                            let else_bc = body.make_block_call(b_else, &[]);
                            body.insts[inst.index()] = InstData::Brif {
                                cond,
                                then_dest: then_bc,
                                else_dest: else_bc,
                            };
                            body.results[inst.index()] = ValueList { start: 0, len: 0 };

                            body.layout.splice(layout_idx + 1..layout_idx + 1, [b_then, b_else, b_cont]);
                            scratch.known.resize(body.values.len(), KnownVal::Unknown);
                            devirtualized += 1;
                            splits += 1;
                            changed = true;
                            break;
                        }
                    }
                }
                InstData::Invoke {
                    callee: Callee::Indirect(sig_id),
                    args,
                    normal,
                    cleanup,
                } => {
                    let slice = body.list(args);
                    if let Some(&fn_ptr) = slice.first() {
                        let resolved = body.resolve(fn_ptr);
                        if let KnownVal::Func(target) = scratch.known[resolved.index()]
                            && target.index() < funcs.len()
                            && funcs[target.index()].sig == sigs[sig_id.index()]
                        {
                            let tail: Vec<Value> = body.list(args)[1..].to_vec();
                            let new_args = body.make_list(&tail);
                            body.insts[inst.index()] = InstData::Invoke {
                                callee: Callee::Direct(target),
                                args: new_args,
                                normal,
                                cleanup,
                            };
                            devirtualized += 1;
                            changed = true;
                        }
                    }
                }
                InstData::Invoke {
                    callee: Callee::Direct(target),
                    args,
                    normal,
                    ..
                } => {
                    if let Some(summary) = lookup_summary(target, upstream_summaries, upstream_by_func, own_summaries, own_by_func)
                        && (summary.attrs & THIN_ATTR_NOUNWIND) != 0
                    {
                        body.insts[inst.index()] = InstData::Call {
                            callee: Callee::Direct(target),
                            args,
                        };
                        let jump = body.make_inst(InstData::Jump { dest: normal }, &[]);
                        body.blocks[block.index()].insts.push(jump);
                        changed = true;
                    }
                }
                InstData::Call {
                    callee: Callee::Direct(target),
                    ..
                } => {
                    if let Some(summary) = lookup_summary(target, upstream_summaries, upstream_by_func, own_summaries, own_by_func)
                        && (summary.flags & THIN_FLAG_IS_PURE) != 0
                        && body.inst_results(inst).len() == 1
                    {
                        let r = body.inst_results(inst)[0];
                        let rty = body.values[r.index()].ty;
                        let replacement = match summary.ret_info {
                            RetInfo::ConstInt(ty, imm) if ty == rty => Some(InstData::Iconst { ty, imm }),
                            RetInfo::ConstFunc(f) if rty == Type::Ptr => Some(InstData::FuncAddr { func: f }),
                            RetInfo::ConstData(d, offset) if rty == Type::Ptr => Some(InstData::DataAddr { data: d, offset }),
                            _ => None,
                        };
                        if let Some(new_inst) = replacement {
                            body.insts[inst.index()] = new_inst;
                            changed = true;
                        }
                    }
                }
                _ => {}
            }
            pos += 1;
        }
        layout_idx += 1;
    }

    (devirtualized, changed)
}

fn callee_call_counts_and_refs(
    funcs: &[Function],
    datas: &DataTable<'_>,
    own_func_ids: &[FuncId],
    taken_bodies: &[Option<Body>],
    upstream_count: usize,
) -> (Vec<u32>, Vec<bool>) {
    let mut counts = vec![0u32; funcs.len()];
    let mut addr_taken = vec![false; funcs.len()];
    for (pos, _) in own_func_ids.iter().enumerate() {
        let Some(body) = taken_bodies[pos].as_ref() else {
            continue;
        };
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                match body.insts[inst.index()] {
                    InstData::Call {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::TailCall {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(target),
                        ..
                    } => {
                        if let Some(slot) = counts.get_mut(target.index()) {
                            *slot = slot.saturating_add(1);
                        }
                    }
                    InstData::FuncAddr { func } => {
                        if let Some(slot) = addr_taken.get_mut(func.index()) {
                            *slot = true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    for idx in 0..datas.len() {
        if let Some(DataInit::Bytes { relocs, .. }) = &datas.get(idx).init {
            for reloc in relocs {
                if let SymbolRef::Func(func) = reloc.target
                    && let Some(slot) = addr_taken.get_mut(func.index())
                {
                    *slot = true;
                }
            }
        }
    }
    let own_referenced: Vec<bool> = own_func_ids
        .iter()
        .map(|&fid| {
            let idx = fid.index();
            counts[idx] > 0 || addr_taken[idx] || idx < upstream_count
        })
        .collect();
    for (idx, &taken) in addr_taken.iter().enumerate() {
        if taken && counts[idx] == 1 {
            counts[idx] = 2;
        }
    }
    (counts, own_referenced)
}

fn body_slot_bytes(body: &Body) -> u32 {
    body.slots.iter().fold(0u32, |total, slot| total.saturating_add(slot.size))
}

#[inline]
fn next_cfg_succ(body: &Body, bi: usize, edge_idx: u32) -> Option<usize> {
    let &term = body.blocks[bi].insts.last()?;
    match body.insts[term.index()] {
        InstData::Jump { dest } => (edge_idx == 0).then(|| body.block_call(dest).block.index()),
        InstData::Brif { then_dest, else_dest, .. } => match edge_idx {
            0 => Some(body.block_call(then_dest).block.index()),
            1 => Some(body.block_call(else_dest).block.index()),
            _ => None,
        },
        InstData::Invoke { normal, cleanup, .. } => match edge_idx {
            0 => Some(body.block_call(normal).block.index()),
            1 => Some(body.block_call(cleanup).block.index()),
            _ => None,
        },
        InstData::Switch { table, .. } => {
            let jt = &body.jump_tables[table.index()];
            if edge_idx == 0 {
                Some(body.block_call(jt.default).block.index())
            } else {
                jt.cases
                    .get((edge_idx - 1) as usize)
                    .map(|&(_, c)| body.block_call(c).block.index())
            }
        }
        _ => None,
    }
}

fn body_has_loop(body: &Body) -> bool {
    let n_layout = body.layout.len();
    if n_layout == 0 {
        return false;
    }
    let entry = body.entry().index();
    if n_layout == 1 {
        let mut e = 0u32;
        while let Some(s) = next_cfg_succ(body, entry, e) {
            if s == entry {
                return true;
            }
            e += 1;
        }
        return false;
    }
    let n_blocks = body.blocks.len();
    if n_blocks <= 128 {
        let mut color = [0u8; 128];
        let mut stack = [(0u16, 0u32); 128];
        let mut top = 1usize;
        color[entry] = 1;
        stack[0] = (entry as u16, 0);
        while top > 0 {
            let (bi_u16, edge_idx) = stack[top - 1];
            let bi = bi_u16 as usize;
            if let Some(succ) = next_cfg_succ(body, bi, edge_idx) {
                stack[top - 1].1 = edge_idx + 1;
                match color[succ] {
                    1 => return true,
                    0 => {
                        color[succ] = 1;
                        stack[top] = (succ as u16, 0);
                        top += 1;
                    }
                    _ => {}
                }
            } else {
                color[bi] = 2;
                top -= 1;
            }
        }
        false
    } else {
        let mut color = vec![0u8; n_blocks];
        let mut stack: Vec<(u32, u32)> = Vec::with_capacity(64);
        color[entry] = 1;
        stack.push((entry as u32, 0));
        while let Some((bi_u32, edge_idx)) = stack.last().copied() {
            let bi = bi_u32 as usize;
            if let Some(succ) = next_cfg_succ(body, bi, edge_idx) {
                stack.last_mut().expect("non-empty").1 = edge_idx + 1;
                match color[succ] {
                    1 => return true,
                    0 => {
                        color[succ] = 1;
                        stack.push((succ as u32, 0));
                    }
                    _ => {}
                }
            } else {
                color[bi] = 2;
                stack.pop();
            }
        }
        false
    }
}

#[allow(clippy::too_many_arguments)]
fn should_inline_site(
    caller_name: &str,
    callee_func: &Function,
    callee_name: &str,
    summary: &ThinSummary,
    args: &[Value],
    known: &[KnownVal],
    cold_block: bool,
    in_loop: bool,
    call_sites: u32,
    from_upstream: bool,
    is_invoke: bool,
    current_insts: u32,
    profile: ThinProfile,
) -> bool {
    if (summary.flags & THIN_FLAG_HAS_BODY) == 0 {
        return false;
    }
    if callee_func.inline == InlineHint::Never {
        return false;
    }
    if (summary.flags & THIN_FLAG_IS_PANIC) != 0 && callee_func.inline != InlineHint::Always {
        return false;
    }
    let is_leaf = (summary.flags & THIN_FLAG_IS_LEAF) != 0;
    let callee_cold = callee_func.cold || is_cold_symbol_name(callee_name);
    if callee_cold && callee_func.inline != InlineHint::Always {
        return summary.cost <= THIN_COLD_INSTS_MAX && (summary.flags & THIN_FLAG_IS_SMALL) != 0 && is_leaf;
    }
    if cold_block && callee_func.inline != InlineHint::Always {
        return summary.cost <= THIN_COLD_INSTS_MAX && (summary.flags & THIN_FLAG_IS_SMALL) != 0 && is_leaf;
    }
    if callee_func.inline != InlineHint::Always && !is_leaf {
        if is_slow_helper_name(callee_name) && summary.cost > if in_loop { 32 } else { 20 } {
            return false;
        }
        if is_drop_callee_name(callee_name) && !is_drop_caller_name(caller_name) {
            let drop_cap = match profile {
                ThinProfile::Size => 24,
                ThinProfile::SizeMin => 16,
                ThinProfile::Speed | ThinProfile::Auto => {
                    if in_loop {
                        72
                    } else {
                        48
                    }
                }
            };
            if summary.cost > drop_cap {
                return false;
            }
        }
    }
    let single_caller = call_sites == 1;
    let mut budget = match callee_func.inline {
        InlineHint::Always => THIN_COST_ALWAYS_MAX,
        InlineHint::Hint => match profile {
            ThinProfile::Speed | ThinProfile::Auto => {
                if from_upstream {
                    THIN_COST_HINT_MAX
                } else {
                    THIN_OWN_COST_HINT_MAX
                }
            }
            ThinProfile::Size => 48,
            ThinProfile::SizeMin => 12,
        },
        InlineHint::None => match profile {
            ThinProfile::Speed | ThinProfile::Auto => {
                if from_upstream {
                    THIN_COST_NORMAL_MAX
                } else {
                    THIN_OWN_COST_NORMAL_MAX
                }
            }
            ThinProfile::Size => 22,
            ThinProfile::SizeMin => 10,
        },
        InlineHint::Never => return false,
    };
    let is_wrapper = (summary.flags & THIN_FLAG_IS_WRAPPER) != 0;
    if callee_func.inline != InlineHint::Always && profile.is_size() {
        let arg_bonus = (args.len() as u32).min(4);
        budget = budget.saturating_add(arg_bonus);
        if !from_upstream && single_caller && callee_func.linkage == Linkage::Local {
            budget = budget.saturating_add(if profile == ThinProfile::Size { 160 } else { 80 });
        }
        if is_wrapper && !callee_cold {
            budget = budget.saturating_add(if profile == ThinProfile::Size { 8 } else { 4 });
        }
        if in_loop && !cold_block && !callee_cold && is_leaf && call_sites <= 2 && profile == ThinProfile::Size {
            budget = budget.saturating_add(12);
        }
        if is_leaf && !callee_cold && profile == ThinProfile::Size {
            budget = budget.saturating_add(6);
        }
        if callee_func.sig.params.first().is_some_and(|p| matches!(p.kind, ParamKind::Sret))
            && args.first().is_some_and(|a| matches!(known[a.index()], KnownVal::Stack(_, _)))
        {
            budget = budget.saturating_add(if profile == ThinProfile::Size { 12 } else { 6 });
        }
        if summary.const_param_mask != 0 {
            let has_const_branch = (summary.flags & THIN_FLAG_HAS_CONST_BRANCH) != 0;
            let mut const_bonus = 0u32;
            for (i, &arg) in args.iter().take(64).enumerate() {
                if (summary.const_param_mask & (1u64 << i)) == 0 {
                    continue;
                }
                match known[arg.index()] {
                    KnownVal::Func(_) => const_bonus = const_bonus.saturating_add(if profile == ThinProfile::Size { 12 } else { 6 }),
                    KnownVal::Int(_, _) if has_const_branch => {
                        const_bonus = const_bonus.saturating_add(if profile == ThinProfile::Size { 12 } else { 6 });
                    }
                    _ => {}
                }
            }
            budget = budget.saturating_add(const_bonus.min(if profile == ThinProfile::Size { 18 } else { 10 }));
        }
        if !single_caller && !is_wrapper {
            if profile == ThinProfile::Size {
                if call_sites >= 16 {
                    budget = budget.min(14);
                } else if call_sites >= 8 {
                    budget = budget.min(18);
                } else if call_sites >= 4 {
                    budget = (budget.saturating_mul(3) / 5).min(26);
                } else if call_sites >= 2 {
                    budget = (budget.saturating_mul(4) / 5).min(38);
                }
            } else if call_sites >= 4 {
                budget = budget.min(10);
            } else if call_sites >= 2 {
                budget = budget.min(14);
            }
        }
        if !single_caller && profile == ThinProfile::Size {
            if current_insts > 550 {
                budget = budget.min(18);
            } else if current_insts > 350 {
                budget = budget.min(26);
            }
        }
        if is_invoke && !single_caller && !is_leaf {
            budget = budget.saturating_sub(12);
        }
        return summary.cost <= budget;
    }
    if callee_func.inline != InlineHint::Always && !single_caller && !in_loop && !is_leaf && !is_wrapper {
        if call_sites >= 8 {
            budget = budget.saturating_mul(2) / 3;
        } else if call_sites >= 4 {
            budget = budget.saturating_mul(3) / 4;
        }
    }
    if is_invoke && !single_caller && !in_loop && callee_func.inline != InlineHint::Always && !is_leaf {
        if call_sites >= 6 && summary.cost > 96 {
            return false;
        }
        budget = budget.saturating_sub(THIN_INVOKE_NONLEAF_PENALTY);
    }
    if callee_func.sig.params.first().is_some_and(|p| matches!(p.kind, ParamKind::Sret))
        && args.first().is_some_and(|a| matches!(known[a.index()], KnownVal::Stack(_, _)))
    {
        budget = budget.saturating_add(BONUS_SRET_SLOT);
    }
    if single_caller && callee_func.linkage == Linkage::Local {
        budget = budget.saturating_add(BONUS_SINGLE_CALLER);
    }
    if is_leaf && !callee_cold {
        budget = budget.saturating_add(BONUS_LEAF);
    }
    if is_wrapper && !callee_cold {
        budget = budget.saturating_add(BONUS_WRAPPER);
    }
    if in_loop && !cold_block && !callee_cold {
        budget = budget.saturating_add(BONUS_LOOP_SITE);
    }
    if summary.const_param_mask != 0 {
        let int_bonus = if (summary.flags & THIN_FLAG_HAS_CONST_BRANCH) != 0 {
            BONUS_CONST_BRANCH_ARG
        } else {
            BONUS_CONST_ARG
        };
        let mut const_bonus = 0u32;
        for (i, &arg) in args.iter().take(64).enumerate() {
            if (summary.const_param_mask & (1u64 << i)) == 0 {
                continue;
            }
            match known[arg.index()] {
                KnownVal::Func(_) => const_bonus = const_bonus.saturating_add(BONUS_FUNC_ARG),
                KnownVal::Data(_, _) => const_bonus = const_bonus.saturating_add(BONUS_DATA_ARG),
                KnownVal::Int(_, _) => const_bonus = const_bonus.saturating_add(int_bonus),
                _ => {}
            }
        }
        budget = budget.saturating_add(const_bonus.min(BONUS_CONST_ARGS_CAP));
    }
    if callee_func.inline != InlineHint::Always {
        if current_insts > 1_600 {
            budget = (budget / 2).max(20);
        } else if current_insts > 1_100 {
            budget = (budget.saturating_mul(3) / 4).max(24);
        }
    }
    summary.cost <= budget
}

fn expand_features(mut f: u64) -> u64 {
    use nanorust_ir::features::*;
    if f & (AVX2 | FMA) != 0 {
        f |= AVX;
    }
    if f & AVX != 0 {
        f |= SSE42;
    }
    if f & SSE42 != 0 {
        f |= SSE41;
    }
    if f & SSE41 != 0 {
        f |= SSSE3;
    }
    if f & SSSE3 != 0 {
        f |= SSE3;
    }
    f
}

fn find_resume_func(funcs: &[Function], upstream_funcs: Option<&[ShellFunc]>) -> Option<FuncId> {
    for (index, function) in funcs.iter().enumerate() {
        if func_name(funcs, upstream_funcs, index) == "_Unwind_Resume"
            && function.linkage == Linkage::Import
            && function.sig.params.len() == 1
            && function.sig.params[0].ty == Type::Ptr
            && function.sig.returns.is_empty()
        {
            return Some(FuncId(index as u32));
        }
    }
    None
}

fn has_unwind(body: &Body) -> bool {
    body.layout.iter().any(|block| {
        body.blocks[block.index()].catch
            || body.blocks[block.index()]
                .insts
                .iter()
                .any(|inst| matches!(body.insts[inst.index()], InstData::Invoke { .. }))
    })
}

fn can_inline_unwind(callee: &Body, resume: Option<FuncId>) -> bool {
    for &block in &callee.layout {
        let data = &callee.blocks[block.index()];
        if data.catch {
            return false;
        }
        for (pos, &inst) in data.insts.iter().enumerate() {
            if let InstData::Call {
                callee: Callee::Direct(func),
                args,
            } = callee.insts[inst.index()]
                && Some(func) == resume
            {
                let list = callee.list(args);
                if list.len() != 1
                    || !callee.inst_results(inst).is_empty()
                    || callee.value_type(list[0]) != Type::Ptr
                    || pos + 2 != data.insts.len()
                    || !matches!(callee.insts[data.insts[pos + 1].index()], InstData::Trap | InstData::Unreachable)
                {
                    return false;
                }
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn can_inline_callee(
    caller_func: &Function,
    callee_func: &Function,
    caller_body: &Body,
    callee_body: &Body,
    invoke_targets: Option<(BlockCall, BlockCall)>,
    resume: Option<FuncId>,
) -> bool {
    if callee_body.layout.is_empty() {
        return false;
    }
    if callee_func.target_features & !expand_features(caller_func.target_features) != 0 {
        return false;
    }
    if callee_func.sig.variadic.is_some() {
        return false;
    }
    if callee_func.sig.params.iter().any(|p| matches!(p.kind, ParamKind::ByVal { .. })) {
        return false;
    }
    if let Some((_, cleanup)) = invoke_targets {
        let cleanup_data = caller_body.block_call(cleanup);
        let cleanup_block = cleanup_data.block;
        let cleanup_args = caller_body.list(cleanup_data.args);
        if has_unwind(callee_body) {
            let params = &caller_body.blocks[cleanup_block.index()].params;
            if caller_body.blocks[cleanup_block.index()].catch
                || params.len() != 1 + cleanup_args.len()
                || caller_body.values[params[0].index()].ty != Type::Ptr
                || !can_inline_unwind(callee_body, resume)
            {
                return false;
            }
        }
    }
    let caller_slots = slot_bytes_total(caller_body);
    let callee_slots = slot_bytes_total(callee_body);
    caller_slots.saturating_add(callee_slots) <= THIN_SLOTS_BYTES_MAX * 4
}

#[allow(clippy::too_many_arguments)]
fn splice_callee(
    caller: &mut Body,
    caller_block: Block,
    layout_idx: usize,
    call_pos: usize,
    call_inst: Inst,
    callee: &Body,
    summary_sig_map: &[SigId],
    remap_summary_sigs: bool,
    invoke_targets: Option<(BlockCall, BlockCall)>,
    resume: Option<FuncId>,
    upstream_summaries: &[ThinSummary],
    upstream_by_func: &[u32],
    own_summaries: &[ThinSummary],
    own_by_func: &[u32],
    scratch: &mut InlineScratch,
) -> bool {
    let entry_block = callee.layout[0];
    let entry_params = &callee.blocks[entry_block.index()].params;
    if entry_params.len() != scratch.args_vec.len() {
        return false;
    }

    scratch.old_results.clear();
    scratch.old_results.extend_from_slice(caller.inst_results(call_inst));
    let mut has_return = false;
    for &b in &callee.layout {
        for &ci in &callee.blocks[b.index()].insts {
            match callee.insts[ci.index()] {
                InstData::TailCall { .. } => return false,
                InstData::Return { args } => {
                    if callee.list(args).len() != scratch.old_results.len() {
                        return false;
                    }
                    has_return = true;
                }
                _ => {}
            }
        }
    }
    if invoke_targets.is_some() && !scratch.old_results.is_empty() && !has_return {
        return false;
    }

    scratch.res_tys.clear();
    for &v in &scratch.old_results {
        scratch.res_tys.push(caller.values[v.index()].ty);
    }

    scratch.slot_map.clear();
    scratch.slot_map.reserve(callee.slots.len());
    for slot in &callee.slots {
        let new_slot = StackSlot::new(caller.slots.len());
        caller.slots.push(StackSlotData {
            size: slot.size,
            align: slot.align,
        });
        scratch.slot_map.push(new_slot);
    }

    scratch.shuffle_map.clear();
    scratch.shuffle_map.reserve(callee.shuffles.len());
    for &mask in &callee.shuffles {
        let id = caller.shuffles.len() as u32;
        caller.shuffles.push(mask);
        scratch.shuffle_map.push(id);
    }

    let caller_cold = caller.blocks[caller_block.index()].cold;
    scratch.block_map.clear();
    scratch.block_map.resize(callee.blocks.len(), Block(u32::MAX));
    for &b in &callee.layout {
        let nb = caller.make_block();
        caller.blocks[nb.index()].cold = caller_cold || callee.blocks[b.index()].cold;
        caller.blocks[nb.index()].catch = callee.blocks[b.index()].catch;
        scratch.block_map[b.index()] = nb;
    }

    let mut invoke_ret_block: Option<Block> = None;
    let mut invoke_cleanup_block = Block(u32::MAX);
    scratch.invoke_normal_args.clear();
    scratch.invoke_cleanup_args.clear();
    let cont_block = if let Some((normal, cleanup)) = invoke_targets {
        let norm_block = caller.block_call(normal).block;
        scratch
            .invoke_normal_args
            .extend_from_slice(caller.list(caller.block_call(normal).args));
        invoke_cleanup_block = caller.block_call(cleanup).block;
        scratch
            .invoke_cleanup_args
            .extend_from_slice(caller.list(caller.block_call(cleanup).args));
        if !scratch.res_tys.is_empty() {
            let rb = caller.make_block();
            caller.blocks[rb.index()].cold = caller.blocks[caller_block.index()].cold;
            for i in 0..scratch.res_tys.len() {
                let ty = scratch.res_tys[i];
                let p = caller.append_block_param(rb, ty);
                caller.values[scratch.old_results[i].index()].def = ValueDef::Alias(p);
            }
            scratch.dest_args.clear();
            for &a in &scratch.invoke_normal_args {
                scratch.dest_args.push(caller.resolve(a));
            }
            let dest = caller.make_block_call(norm_block, &scratch.dest_args);
            let jump_inst = caller.make_inst(InstData::Jump { dest }, &[]);
            caller.blocks[rb.index()].insts.push(jump_inst);
            invoke_ret_block = Some(rb);
            rb
        } else {
            norm_block
        }
    } else {
        let nb = caller.make_block();
        caller.blocks[nb.index()].cold = caller.blocks[caller_block.index()].cold;
        let tail_insts = caller.blocks[caller_block.index()].insts.split_off(call_pos + 1);
        caller.blocks[nb.index()].insts = tail_insts;
        for i in 0..scratch.res_tys.len() {
            let ty = scratch.res_tys[i];
            let p = caller.append_block_param(nb, ty);
            caller.values[scratch.old_results[i].index()].def = ValueDef::Alias(p);
        }
        nb
    };

    scratch.val_map.clear();
    scratch.val_map.resize(callee.values.len(), Value(u32::MAX));
    for (i, &p) in entry_params.iter().enumerate() {
        scratch.val_map[p.index()] = caller.resolve(scratch.args_vec[i]);
    }
    for &b in callee.layout.iter().skip(1) {
        let nb = scratch.block_map[b.index()];
        for &p in &callee.blocks[b.index()].params {
            let ty = callee.values[p.index()].ty;
            let np = caller.append_block_param(nb, ty);
            scratch.val_map[p.index()] = np;
        }
    }

    scratch.cloned_inst_ids.clear();
    for &b in &callee.layout {
        let nb = scratch.block_map[b.index()];
        for &ci in &callee.blocks[b.index()].insts {
            let c_res = callee.inst_results(ci);
            let new_inst = Inst::new(caller.insts.len());
            caller.insts.push(InstData::Trap);
            let res_start = caller.pool.len() as u32;
            for (r_idx, &rv) in c_res.iter().enumerate() {
                let ty = callee.values[rv.index()].ty;
                let nv = caller.make_value(ty, ValueDef::Result(new_inst, r_idx as u32));
                caller.pool.push(nv);
                scratch.val_map[rv.index()] = nv;
            }
            caller.results.push(ValueList {
                start: res_start,
                len: c_res.len() as u32,
            });
            caller.blocks[nb.index()].insts.push(new_inst);
            scratch.cloned_inst_ids.push((nb, ci, new_inst));
        }
    }

    let map_val = |v: Value, callee: &Body, val_map: &[Value]| -> Value {
        let rv = callee.resolve(v);
        let mapped = val_map[rv.index()];
        assert!(mapped.0 != u32::MAX, "unmapped value during thin inline");
        mapped
    };

    let map_list = |list: ValueList, callee: &Body, caller: &mut Body, val_map: &[Value]| -> ValueList {
        let src = callee.list(list);
        let start = caller.pool.len() as u32;
        for &v in src {
            caller.pool.push(map_val(v, callee, val_map));
        }
        ValueList {
            start,
            len: src.len() as u32,
        }
    };

    scratch.call_map.clear();
    scratch.call_map.resize(callee.block_calls.len(), BlockCall(u32::MAX));
    let map_bc = |bc: BlockCall,
                  callee: &Body,
                  caller: &mut Body,
                  block_map: &[Block],
                  val_map: &[Value],
                  call_map: &mut [BlockCall]|
     -> BlockCall {
        if call_map[bc.index()].0 != u32::MAX {
            return call_map[bc.index()];
        }
        let data = callee.block_call(bc);
        let target = block_map[data.block.index()];
        let mapped_args = map_list(data.args, callee, caller, val_map);
        let id = BlockCall::new(caller.block_calls.len());
        caller.block_calls.push(BlockCallData {
            block: target,
            args: mapped_args,
        });
        call_map[bc.index()] = id;
        id
    };

    scratch.table_map.clear();
    scratch.table_map.resize(callee.jump_tables.len(), JumpTable(u32::MAX));

    scratch.new_blocks.clear();
    let mut prev_nb = Block(u32::MAX);
    let mut cur_block = Block(u32::MAX);
    let mut skip_next = false;
    for ci_idx in 0..scratch.cloned_inst_ids.len() {
        let (nb, ci, new_inst) = scratch.cloned_inst_ids[ci_idx];
        if skip_next {
            skip_next = false;
            continue;
        }
        if nb != prev_nb {
            prev_nb = nb;
            cur_block = nb;
            scratch.new_blocks.push(nb);
        }
        let orig = callee.insts[ci.index()];
        let mapped_inst = match orig {
            InstData::Iconst { ty, imm } => InstData::Iconst { ty, imm },
            InstData::Fconst { ty, bits } => InstData::Fconst { ty, bits },
            InstData::Unary { op, arg } => InstData::Unary {
                op,
                arg: map_val(arg, callee, &scratch.val_map),
            },
            InstData::Binary { op, args } => InstData::Binary {
                op,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
            },
            InstData::Overflow { op, args } => InstData::Overflow {
                op,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
            },
            InstData::Icmp { cond, args } => InstData::Icmp {
                cond,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
            },
            InstData::Fcmp { cond, args } => InstData::Fcmp {
                cond,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
            },
            InstData::Select { args } => InstData::Select {
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                    map_val(args[2], callee, &scratch.val_map),
                ],
            },
            InstData::Cast { op, to, arg } => InstData::Cast {
                op,
                to,
                arg: map_val(arg, callee, &scratch.val_map),
            },
            InstData::Load { ty, flags, offset, addr } => InstData::Load {
                ty,
                flags,
                offset,
                addr: map_val(addr, callee, &scratch.val_map),
            },
            InstData::Store { flags, offset, args } => InstData::Store {
                flags,
                offset,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
            },
            InstData::StackAddr { slot, offset } => InstData::StackAddr {
                slot: scratch.slot_map[slot.index()],
                offset,
            },
            InstData::FuncAddr { func } => InstData::FuncAddr { func },
            InstData::DataAddr { data, offset } => InstData::DataAddr { data, offset },
            InstData::TlsAddr { data } => InstData::TlsAddr { data },
            InstData::TailCall { .. } => unreachable!("tail-call callees are not inlined"),
            InstData::Call { callee: target, args } => {
                let target = match target {
                    Callee::Direct(f) => Callee::Direct(f),
                    Callee::Indirect(s) => Callee::Indirect(if remap_summary_sigs { summary_sig_map[s.index()] } else { s }),
                };
                if invoke_targets.is_some()
                    && let Callee::Direct(f) = target
                    && Some(f) == resume
                {
                    let exn = map_val(callee.list(args)[0], callee, &scratch.val_map);
                    scratch.dest_args.clear();
                    scratch.dest_args.push(exn);
                    scratch.dest_args.extend_from_slice(&scratch.invoke_cleanup_args);
                    let dest = caller.make_block_call(invoke_cleanup_block, &scratch.dest_args);
                    let pos_in_cur = caller.blocks[cur_block.index()]
                        .insts
                        .iter()
                        .position(|&x| x == new_inst)
                        .expect("inst in block");
                    caller.blocks[cur_block.index()].insts.truncate(pos_in_cur + 1);
                    skip_next = true;
                    InstData::Jump { dest }
                } else {
                    let mapped_args = map_list(args, callee, caller, &scratch.val_map);
                    let is_nounwind = match target {
                        Callee::Direct(f) => lookup_summary(f, upstream_summaries, upstream_by_func, own_summaries, own_by_func)
                            .is_some_and(|s| (s.attrs & THIN_ATTR_NOUNWIND) != 0),
                        Callee::Indirect(_) => false,
                    };
                    if invoke_targets.is_some() && !is_nounwind {
                        let b_after = caller.make_block();
                        caller.blocks[b_after.index()].cold = caller.blocks[cur_block.index()].cold;
                        let after_bc = caller.make_block_call(b_after, &[]);
                        let fresh_cleanup = caller.make_block_call(invoke_cleanup_block, &scratch.invoke_cleanup_args);
                        let pos_in_cur = caller.blocks[cur_block.index()]
                            .insts
                            .iter()
                            .position(|&x| x == new_inst)
                            .expect("inst in block");
                        let tail = caller.blocks[cur_block.index()].insts.split_off(pos_in_cur + 1);
                        caller.blocks[b_after.index()].insts = tail;
                        scratch.new_blocks.push(b_after);
                        cur_block = b_after;
                        InstData::Invoke {
                            callee: target,
                            args: mapped_args,
                            normal: after_bc,
                            cleanup: fresh_cleanup,
                        }
                    } else {
                        InstData::Call {
                            callee: target,
                            args: mapped_args,
                        }
                    }
                }
            }
            InstData::Memcpy { args } => InstData::Memcpy {
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                    map_val(args[2], callee, &scratch.val_map),
                ],
            },
            InstData::Memmove { args } => InstData::Memmove {
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                    map_val(args[2], callee, &scratch.val_map),
                ],
            },
            InstData::Memset { args } => InstData::Memset {
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                    map_val(args[2], callee, &scratch.val_map),
                ],
            },
            InstData::AtomicLoad { ty, order, addr } => InstData::AtomicLoad {
                ty,
                order,
                addr: map_val(addr, callee, &scratch.val_map),
            },
            InstData::AtomicStore { order, args } => InstData::AtomicStore {
                order,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
            },
            InstData::AtomicRmw { ty, op, order, args } => InstData::AtomicRmw {
                ty,
                op,
                order,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
            },
            InstData::AtomicCas {
                ty,
                success,
                failure,
                args,
            } => InstData::AtomicCas {
                ty,
                success,
                failure,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                    map_val(args[2], callee, &scratch.val_map),
                ],
            },
            InstData::Fence { order } => InstData::Fence { order },
            InstData::Jump { dest } => InstData::Jump {
                dest: map_bc(dest, callee, caller, &scratch.block_map, &scratch.val_map, &mut scratch.call_map),
            },
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => InstData::Brif {
                cond: map_val(cond, callee, &scratch.val_map),
                then_dest: map_bc(
                    then_dest,
                    callee,
                    caller,
                    &scratch.block_map,
                    &scratch.val_map,
                    &mut scratch.call_map,
                ),
                else_dest: map_bc(
                    else_dest,
                    callee,
                    caller,
                    &scratch.block_map,
                    &scratch.val_map,
                    &mut scratch.call_map,
                ),
            },
            InstData::Switch { arg, table } => {
                let mapped_table = if scratch.table_map[table.index()].0 != u32::MAX {
                    scratch.table_map[table.index()]
                } else {
                    let src = &callee.jump_tables[table.index()];
                    let default = map_bc(
                        src.default,
                        callee,
                        caller,
                        &scratch.block_map,
                        &scratch.val_map,
                        &mut scratch.call_map,
                    );
                    let mut cases = Vec::with_capacity(src.cases.len());
                    for &(cv, bc) in &src.cases {
                        cases.push((
                            cv,
                            map_bc(bc, callee, caller, &scratch.block_map, &scratch.val_map, &mut scratch.call_map),
                        ));
                    }
                    let id = JumpTable::new(caller.jump_tables.len());
                    caller.jump_tables.push(JumpTableData { cases, default });
                    scratch.table_map[table.index()] = id;
                    id
                };
                InstData::Switch {
                    arg: map_val(arg, callee, &scratch.val_map),
                    table: mapped_table,
                }
            }
            InstData::Return { args } => {
                let ret_vals = map_list(args, callee, caller, &scratch.val_map);
                if invoke_targets.is_some() && invoke_ret_block.is_none() {
                    let dest = caller.make_block_call(cont_block, &scratch.invoke_normal_args);
                    InstData::Jump { dest }
                } else {
                    let dest = BlockCall::new(caller.block_calls.len());
                    caller.block_calls.push(BlockCallData {
                        block: cont_block,
                        args: ret_vals,
                    });
                    InstData::Jump { dest }
                }
            }
            InstData::Unreachable => InstData::Unreachable,
            InstData::Trap => InstData::Trap,
            InstData::Invoke {
                callee: target,
                args,
                normal,
                cleanup,
            } => {
                let target = match target {
                    Callee::Direct(f) => Callee::Direct(f),
                    Callee::Indirect(s) => Callee::Indirect(if remap_summary_sigs { summary_sig_map[s.index()] } else { s }),
                };
                InstData::Invoke {
                    callee: target,
                    args: map_list(args, callee, caller, &scratch.val_map),
                    normal: map_bc(normal, callee, caller, &scratch.block_map, &scratch.val_map, &mut scratch.call_map),
                    cleanup: map_bc(cleanup, callee, caller, &scratch.block_map, &scratch.val_map, &mut scratch.call_map),
                }
            }
            InstData::Vector { op, lanes, args } => InstData::Vector {
                op,
                lanes,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
            },
            InstData::VectorShift { op, lanes, args } => InstData::VectorShift {
                op,
                lanes,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
            },
            InstData::Splat { lanes, arg } => InstData::Splat {
                lanes,
                arg: map_val(arg, callee, &scratch.val_map),
            },
            InstData::ExtractLane { lanes, lane, arg } => InstData::ExtractLane {
                lanes,
                lane,
                arg: map_val(arg, callee, &scratch.val_map),
            },
            InstData::InsertLane { lanes, lane, args } => InstData::InsertLane {
                lanes,
                lane,
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
            },
            InstData::Shuffle { args, mask } => InstData::Shuffle {
                args: [
                    map_val(args[0], callee, &scratch.val_map),
                    map_val(args[1], callee, &scratch.val_map),
                ],
                mask: scratch.shuffle_map[mask as usize],
            },
            InstData::Movemask { lanes, arg } => InstData::Movemask {
                lanes,
                arg: map_val(arg, callee, &scratch.val_map),
            },
            InstData::X86 { op, imm, args } => InstData::X86 {
                op,
                imm,
                args: map_list(args, callee, caller, &scratch.val_map),
            },
            InstData::Arm { op, args } => InstData::Arm {
                op,
                args: map_list(args, callee, caller, &scratch.val_map),
            },
        };
        caller.insts[new_inst.index()] = mapped_inst;
    }

    let mapped_entry = scratch.block_map[entry_block.index()];
    let jump_to_entry = caller.make_block_call(mapped_entry, &[]);
    caller.insts[call_inst.index()] = InstData::Jump { dest: jump_to_entry };
    caller.results[call_inst.index()] = ValueList { start: 0, len: 0 };

    if invoke_targets.is_none() {
        scratch.new_blocks.push(cont_block);
    } else if let Some(rb) = invoke_ret_block {
        scratch.new_blocks.push(rb);
    }
    caller
        .layout
        .splice(layout_idx + 1..layout_idx + 1, scratch.new_blocks.iter().copied());
    true
}

#[allow(clippy::too_many_arguments)]
fn inline_into_body(
    caller_fid: usize,
    caller_func: &Function,
    body: &mut Body,
    funcs: &[Function],
    upstream_funcs: Option<&[ShellFunc]>,
    upstream_summaries: &[ThinSummary],
    upstream_by_func: &[u32],
    upstream_cache: &UpstreamBodyCache<'_>,
    own_summaries: &[ThinSummary],
    own_frozen: &[Option<Body>],
    own_by_func: &[u32],
    summary_sig_map: &[SigId],
    call_counts: &[u32],
    resume: Option<FuncId>,
    profile: ThinProfile,
    scratch: &mut InlineScratch,
) -> usize {
    let mut total_inlined = 0usize;
    let initial_insts: u32 = body.layout.iter().map(|b| body.blocks[b.index()].insts.len() as u32).sum();
    let mut current_insts = initial_insts;
    let mut caller_slots = body_slot_bytes(body);
    let (growth_max, total_max) = match profile {
        ThinProfile::Speed | ThinProfile::Auto => (THIN_CALLER_GROWTH_MAX, THIN_CALLER_TOTAL_MAX),
        ThinProfile::Size => (180, 560),
        ThinProfile::SizeMin => (80, 400),
    };
    let growth_limit = initial_insts.saturating_add(growth_max).min(total_max);

    let mut loops_computed = false;
    let mut layout_idx = 0usize;
    while layout_idx < body.layout.len() {
        let block = body.layout[layout_idx];
        let cold_block = body.blocks[block.index()].cold;
        let mut pos = 0usize;
        while pos < body.blocks[block.index()].insts.len() {
            let inst = body.blocks[block.index()].insts[pos];
            let (callee_id, args_list, invoke_targets) = match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Direct(f),
                    args,
                } => (f, args, None),
                InstData::Invoke {
                    callee: Callee::Direct(f),
                    args,
                    normal,
                    cleanup,
                } => (f, args, Some((normal, cleanup))),
                _ => {
                    pos += 1;
                    continue;
                }
            };
            if callee_id.index() == caller_fid {
                pos += 1;
                continue;
            }
            let (summary, summary_slot, remap_sigs) = if let Some(&s) = upstream_by_func.get(callee_id.index())
                && s != NO_SUMMARY
            {
                (&upstream_summaries[s as usize], s as usize, true)
            } else if let Some(&s) = own_by_func.get(callee_id.index())
                && s != NO_SUMMARY
            {
                (&own_summaries[s as usize], s as usize, false)
            } else {
                pos += 1;
                continue;
            };
            if (summary.flags & THIN_FLAG_HAS_BODY) == 0 {
                pos += 1;
                continue;
            }
            let callee_func = &funcs[callee_id.index()];
            let is_leaf = (summary.flags & THIN_FLAG_IS_LEAF) != 0;
            let is_wrapper = (summary.flags & THIN_FLAG_IS_WRAPPER) != 0;
            let is_tiny = summary.cost <= 14 || ((is_leaf || is_wrapper) && summary.cost <= 18);
            let single_local =
                !remap_sigs && call_counts.get(callee_id.index()).copied().unwrap_or(0) == 1 && callee_func.linkage == Linkage::Local;
            let caller_cap = if callee_func.inline == InlineHint::Always {
                THIN_CALLER_ALWAYS_TOTAL_MAX
            } else if is_tiny {
                THIN_CALLER_TINY_TOTAL_MAX
            } else if profile.is_size() && single_local && summary.cost <= 200 {
                total_max.max(initial_insts.saturating_add(240))
            } else {
                growth_limit
            };
            if current_insts.saturating_add(summary.cost) > caller_cap {
                pos += 1;
                continue;
            }
            scratch.args_vec.clear();
            for &v in body.list(args_list) {
                scratch.args_vec.push(body.resolve(v));
            }
            if !loops_computed {
                compute_loop_blocks(body, scratch);
                loops_computed = true;
            }
            let in_loop = scratch.in_loop.get(block.index()).copied().unwrap_or(false);
            let call_sites = call_counts.get(callee_id.index()).copied().unwrap_or(0);
            let callee_name = func_name(funcs, upstream_funcs, callee_id.index());
            if !should_inline_site(
                caller_func.name.as_str(),
                callee_func,
                callee_name,
                summary,
                &scratch.args_vec,
                &scratch.known,
                cold_block,
                in_loop,
                call_sites,
                remap_sigs,
                invoke_targets.is_some(),
                current_insts,
                profile,
            ) {
                pos += 1;
                continue;
            }
            if callee_func.cold || is_cold_symbol_name(callee_name) {
                body.blocks[block.index()].cold = true;
            }
            let callee_body: &Body = if remap_sigs {
                upstream_cache.get(summary_slot)
            } else {
                match own_frozen[summary_slot].as_ref() {
                    Some(b) => b,
                    None => {
                        pos += 1;
                        continue;
                    }
                }
            };
            if !can_inline_callee(caller_func, callee_func, body, callee_body, invoke_targets, resume) {
                pos += 1;
                continue;
            }
            let callee_slots = body_slot_bytes(callee_body);
            if callee_func.inline != InlineHint::Always {
                let single_caller = !remap_sigs && call_sites == 1 && callee_func.linkage == Linkage::Local;
                let callee_loops = body_has_loop(callee_body);
                let size_loop_cap = if profile == ThinProfile::Size { 110 } else { 64 };
                if profile.is_size() && callee_loops && (!single_caller || summary.cost > size_loop_cap) {
                    pos += 1;
                    continue;
                }
                if in_loop && callee_loops && ((!single_caller && summary.cost > 60) || (single_caller && summary.cost > 160)) {
                    pos += 1;
                    continue;
                }
                if in_loop
                    && callee_slots >= 64
                    && caller_slots.saturating_add(callee_slots) > 256
                    && (!single_caller || callee_slots >= 128)
                {
                    pos += 1;
                    continue;
                }
                if !in_loop
                    && callee_slots >= 96
                    && caller_slots.saturating_add(callee_slots) > 448
                    && (!single_caller || caller_slots.saturating_add(callee_slots) > 640)
                {
                    pos += 1;
                    continue;
                }
            }

            if splice_callee(
                body,
                block,
                layout_idx,
                pos,
                inst,
                callee_body,
                summary_sig_map,
                remap_sigs,
                invoke_targets,
                resume,
                upstream_summaries,
                upstream_by_func,
                own_summaries,
                own_by_func,
                scratch,
            ) {
                total_inlined += 1;
                current_insts = current_insts.saturating_add(summary.cost);
                caller_slots = caller_slots.saturating_add(callee_slots);
                scratch.known.resize(body.values.len(), KnownVal::Unknown);
                break;
            }
            pos += 1;
        }
        layout_idx += 1;
    }
    total_inlined
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum SpecArg {
    Int(Type, u128),
    Func(FuncId),
    Data(DataId, i32),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct SpecKey {
    callee: FuncId,
    fixed: Vec<(u8, SpecArg)>,
    drop_params: u64,
    drop_return: bool,
}

struct SpecSite {
    caller_pos: usize,
    inst: Inst,
    key: SpecKey,
    from_upstream: bool,
}

fn mark_used_values(body: &Body, used: &mut Vec<bool>) {
    used.clear();
    used.resize(body.values.len(), false);
    for &b in &body.layout {
        for &inst in &body.blocks[b.index()].insts {
            let data = body.insts[inst.index()];
            for_each_inst_val(body, &data, |v| {
                used[body.resolve(v).index()] = true;
            });
            match data {
                InstData::Jump { dest } => {
                    for &v in body.list(body.block_call(dest).args) {
                        used[body.resolve(v).index()] = true;
                    }
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    for &v in body.list(body.block_call(then_dest).args) {
                        used[body.resolve(v).index()] = true;
                    }
                    for &v in body.list(body.block_call(else_dest).args) {
                        used[body.resolve(v).index()] = true;
                    }
                }
                InstData::Switch { table, .. } => {
                    let jt = &body.jump_tables[table.index()];
                    for &v in body.list(body.block_call(jt.default).args) {
                        used[body.resolve(v).index()] = true;
                    }
                    for &(_, bc) in &jt.cases {
                        for &v in body.list(body.block_call(bc).args) {
                            used[body.resolve(v).index()] = true;
                        }
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    for &v in body.list(body.block_call(normal).args) {
                        used[body.resolve(v).index()] = true;
                    }
                    for &v in body.list(body.block_call(cleanup).args) {
                        used[body.resolve(v).index()] = true;
                    }
                }
                _ => {}
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_specialization_sites(
    caller_pos: usize,
    caller_fid: usize,
    body: &Body,
    funcs: &[Function],
    upstream_summaries: &[ThinSummary],
    upstream_by_func: &[u32],
    own_summaries: &[ThinSummary],
    own_by_func: &[u32],
    scratch: &mut InlineScratch,
    out: &mut Vec<SpecSite>,
) {
    let mut used_marked = false;
    for &b in &body.layout {
        if body.blocks[b.index()].cold {
            continue;
        }
        for &inst in &body.blocks[b.index()].insts {
            let (callee, args_list) = match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Direct(f),
                    args,
                }
                | InstData::Invoke {
                    callee: Callee::Direct(f),
                    args,
                    ..
                } => (f, args),
                _ => continue,
            };
            if callee.index() == caller_fid {
                continue;
            }
            let (summary, from_upstream) = if let Some(&s) = upstream_by_func.get(callee.index())
                && s != NO_SUMMARY
            {
                (&upstream_summaries[s as usize], true)
            } else if let Some(&s) = own_by_func.get(callee.index())
                && s != NO_SUMMARY
            {
                (&own_summaries[s as usize], false)
            } else {
                continue;
            };
            if (summary.flags & THIN_FLAG_HAS_BODY) == 0 || (summary.flags & THIN_FLAG_IS_PANIC) != 0 {
                continue;
            }
            let callee_func = &funcs[callee.index()];
            if callee_func.sig.variadic.is_some() || callee_func.sig.call_conv != CallConv::C {
                continue;
            }
            if callee_func.sig.params.len() > 64 {
                continue;
            }
            let args = body.list(args_list);
            if args.len() != callee_func.sig.params.len() {
                continue;
            }
            let mut fixed: Vec<(u8, SpecArg)> = Vec::new();
            let mut fixed_mask = 0u64;
            for (i, (&arg, param)) in args.iter().zip(&callee_func.sig.params).enumerate() {
                if param.kind != ParamKind::Plain {
                    continue;
                }
                if (summary.const_param_mask & (1u64 << i)) == 0 {
                    continue;
                }
                let rv = body.resolve(arg);
                let spec_arg = match scratch.known[rv.index()] {
                    KnownVal::Func(f) if param.ty == Type::Ptr => Some(SpecArg::Func(f)),
                    KnownVal::Data(d, off) if param.ty == Type::Ptr => i32::try_from(off).ok().map(|o| SpecArg::Data(d, o)),
                    KnownVal::Int(ty, imm) if ty == param.ty => Some(SpecArg::Int(ty, imm)),
                    _ => None,
                };
                if let Some(sa) = spec_arg {
                    fixed.push((i as u8, sa));
                    fixed_mask |= 1u64 << i;
                }
            }
            let mut drop_params = 0u64;
            if summary.unused_param_mask != 0 {
                for (i, param) in callee_func.sig.params.iter().enumerate() {
                    if param.kind == ParamKind::Plain && (summary.unused_param_mask & (1u64 << i)) != 0 && (fixed_mask & (1u64 << i)) == 0 {
                        drop_params |= 1u64 << i;
                    }
                }
            }
            let results = body.inst_results(inst);
            let drop_return =
                if callee_func.sig.returns.len() == 1 && callee_func.sig.returns[0].kind != ParamKind::Sret && results.len() == 1 {
                    if !used_marked {
                        mark_used_values(body, &mut scratch.used_vals);
                        used_marked = true;
                    }
                    !scratch.used_vals[results[0].index()]
                } else {
                    false
                };

            let worthwhile = !fixed.is_empty() || (summary.cost >= 12 && (drop_params != 0 || drop_return));
            if !worthwhile {
                continue;
            }
            out.push(SpecSite {
                caller_pos,
                inst,
                key: SpecKey {
                    callee,
                    fixed,
                    drop_params,
                    drop_return,
                },
                from_upstream,
            });
        }
    }
}

fn build_specialized_function(
    callee_func: &Function,
    callee_body: &Body,
    key: &SpecKey,
    summary_sig_map: &[SigId],
    from_upstream: bool,
    name: String,
) -> Function {
    let mut body = callee_body.clone();
    if from_upstream {
        for inst in &mut body.insts {
            if let InstData::Call {
                callee: Callee::Indirect(sig),
                ..
            }
            | InstData::TailCall {
                callee: Callee::Indirect(sig),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Indirect(sig),
                ..
            } = inst
            {
                *sig = summary_sig_map[sig.index()];
            }
        }
    }

    let entry = body.layout[0];
    let mut fixed_by_idx: [Option<SpecArg>; 64] = [None; 64];
    for &(idx, arg) in &key.fixed {
        fixed_by_idx[idx as usize] = Some(arg);
    }

    let old_params = std::mem::take(&mut body.blocks[entry.index()].params);
    let mut new_sig_params = Vec::with_capacity(callee_func.sig.params.len());
    let mut new_entry_params = Vec::with_capacity(old_params.len());
    let mut prefix_insts: Vec<Inst> = Vec::with_capacity(key.fixed.len());

    for (i, (&val, param)) in old_params.iter().zip(&callee_func.sig.params).enumerate() {
        if let Some(spec_arg) = fixed_by_idx[i] {
            let inst_data = match spec_arg {
                SpecArg::Int(ty, imm) => InstData::Iconst { ty, imm },
                SpecArg::Func(f) => InstData::FuncAddr { func: f },
                SpecArg::Data(d, offset) => InstData::DataAddr { data: d, offset },
            };
            let new_inst = Inst::new(body.insts.len());
            body.insts.push(inst_data);
            let res_start = body.pool.len() as u32;
            let ty = body.values[val.index()].ty;
            let nv = body.make_value(ty, ValueDef::Result(new_inst, 0));
            body.pool.push(nv);
            body.results.push(ValueList { start: res_start, len: 1 });
            body.values[val.index()].def = ValueDef::Alias(nv);
            prefix_insts.push(new_inst);
        } else if (key.drop_params & (1u64 << i)) != 0 {
            body.values[val.index()].def = ValueDef::Unused;
        } else {
            let new_idx = new_entry_params.len() as u32;
            body.values[val.index()].def = ValueDef::Param(entry, new_idx);
            new_entry_params.push(val);
            new_sig_params.push(*param);
        }
    }

    body.blocks[entry.index()].params = new_entry_params;
    if !prefix_insts.is_empty() {
        let old_insts = std::mem::take(&mut body.blocks[entry.index()].insts);
        prefix_insts.extend(old_insts);
        body.blocks[entry.index()].insts = prefix_insts;
    }

    let mut new_returns = callee_func.sig.returns.clone();
    if key.drop_return {
        new_returns.clear();
        for &b in &body.layout {
            for &inst in &body.blocks[b.index()].insts {
                if let InstData::Return { args } = &mut body.insts[inst.index()] {
                    *args = ValueList { start: 0, len: 0 };
                }
            }
        }
    }

    Function {
        name,
        sig: Signature {
            call_conv: callee_func.sig.call_conv,
            params: new_sig_params,
            returns: new_returns,
            variadic: callee_func.sig.variadic,
        },
        linkage: Linkage::Local,
        visibility: Visibility::Hidden,
        target_features: callee_func.target_features,
        inline: InlineHint::None,
        cold: callee_func.cold,
        body: Some(body),
    }
}

fn rewrite_call_to_specialized(body: &mut Body, inst: Inst, spec_fid: FuncId, key: &SpecKey) {
    let mut fixed_mask = key.drop_params;
    for &(idx, _) in &key.fixed {
        fixed_mask |= 1u64 << idx;
    }
    let old_args = match body.insts[inst.index()] {
        InstData::Call { args, .. } | InstData::Invoke { args, .. } => args,
        _ => return,
    };
    let kept: Vec<Value> = body
        .list(old_args)
        .iter()
        .enumerate()
        .filter(|(i, _)| (fixed_mask & (1u64 << i)) == 0)
        .map(|(_, &v)| v)
        .collect();
    let new_args = body.make_list(&kept);
    match &mut body.insts[inst.index()] {
        InstData::Call { callee, args } => {
            *callee = Callee::Direct(spec_fid);
            *args = new_args;
        }
        InstData::Invoke { callee, args, .. } => {
            *callee = Callee::Direct(spec_fid);
            *args = new_args;
        }
        _ => {}
    }
    if key.drop_return {
        for &r in body.inst_results(inst).to_vec().iter() {
            body.values[r.index()].def = ValueDef::Unused;
        }
        body.results[inst.index()] = ValueList { start: 0, len: 0 };
    }
}

#[allow(clippy::too_many_arguments)]
fn optimize_modified_bodies(
    funcs: &mut Vec<Function>,
    upstream_count: usize,
    upstream_active: &[bool],
    upstream_funcs: Option<&[ShellFunc]>,
    upstream_summaries: &[ThinSummary],
    upstream_by_func: &[u32],
    datas: &DataTable<'_>,
    sigs: &mut Vec<Signature>,
    targets: &[FuncId],
    threads: usize,
    profile: ThinProfile,
) {
    if targets.is_empty() {
        return;
    }
    let mut is_target = vec![false; funcs.len()];
    let mut need_data = vec![false; datas.len()];
    let mut data_work: Vec<usize> = Vec::new();
    let mut saved_upstream: Vec<(usize, Body)> = Vec::new();
    for (idx, &active) in upstream_active.iter().enumerate().take(upstream_count.min(funcs.len())) {
        if active && let Some(body) = funcs[idx].body.take() {
            saved_upstream.push((idx, body));
        }
    }
    let mut populated_names: Vec<usize> = Vec::new();
    for &func in targets {
        is_target[func.index()] = true;
        if let Some(body) = funcs[func.index()].body.as_ref() {
            for &b in &body.layout {
                for &inst in &body.blocks[b.index()].insts {
                    if let InstData::DataAddr { data, .. } | InstData::TlsAddr { data } = body.insts[inst.index()] {
                        let d = data.index();
                        if d < need_data.len() && !need_data[d] {
                            need_data[d] = true;
                            data_work.push(d);
                        }
                    }
                }
            }
        }
    }
    if let Some(up) = upstream_funcs {
        for func in funcs.iter() {
            let Some(body) = func.body.as_ref() else {
                continue;
            };
            for &b in &body.layout {
                for &inst in &body.blocks[b.index()].insts {
                    match body.insts[inst.index()] {
                        InstData::Call {
                            callee: Callee::Direct(callee),
                            ..
                        }
                        | InstData::TailCall {
                            callee: Callee::Direct(callee),
                            ..
                        }
                        | InstData::Invoke {
                            callee: Callee::Direct(callee),
                            ..
                        }
                        | InstData::FuncAddr { func: callee } => {
                            let ci = callee.index();
                            if ci < up.len() && funcs[ci].name.is_empty() && !up[ci].name.is_empty() {
                                populated_names.push(ci);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        if !populated_names.is_empty() {
            populated_names.sort_unstable();
            populated_names.dedup();
            for &ci in &populated_names {
                funcs[ci].name = up[ci].name.clone();
            }
        }
    }
    while let Some(d) = data_work.pop() {
        match &datas.get(d).init {
            Some(DataInit::Bytes { relocs, .. }) => {
                for reloc in relocs {
                    if let SymbolRef::Data(next) = reloc.target {
                        let ni = next.index();
                        if ni < need_data.len() && !need_data[ni] {
                            need_data[ni] = true;
                            data_work.push(ni);
                        }
                    }
                }
            }
            Some(DataInit::Alias(next)) => {
                let ni = next.index();
                if ni < need_data.len() && !need_data[ni] {
                    need_data[ni] = true;
                    data_work.push(ni);
                }
            }
            _ => {}
        }
    }
    let mut opt_datas: Vec<Data> = Vec::with_capacity(datas.len());
    for (idx, &needed) in need_data.iter().enumerate() {
        if needed {
            let mut cloned = datas.get(idx).clone();
            cloned.linkage = datas.linkage(idx);
            opt_datas.push(cloned);
        } else {
            opt_datas.push(Data {
                name: String::new(),
                linkage: datas.linkage(idx),
                visibility: Visibility::Hidden,
                align: 1,
                mutable: false,
                tls: false,
                section: None,
                init: None,
            });
        }
    }
    let mut seed_ro = vec![false; funcs.len()];
    let mut seed_nw = vec![false; funcs.len()];
    let mut seed_nc = vec![0u64; funcs.len()];
    for (fid, &slot) in upstream_by_func.iter().enumerate() {
        if slot != NO_SUMMARY && fid < funcs.len() {
            let s = &upstream_summaries[slot as usize];
            seed_ro[fid] = (s.attrs & THIN_ATTR_READONLY) != 0;
            seed_nw[fid] = (s.attrs & THIN_ATTR_NOUNWIND) != 0;
            seed_nc[fid] = s.nocapture_mask;
        }
    }
    let mut module = Module {
        funcs: std::mem::take(funcs),
        datas: opt_datas,
        sigs: std::mem::take(sigs),
    };
    let facts = if threads <= 1 || module.funcs.len() < THIN_EXTRACT_CHUNK {
        nanorust_opt::ExternalFacts {
            readonly: nanorust_opt::compute_readonly_with_external(&module, &seed_ro),
            nounwind: nanorust_opt::compute_nounwind_with_external(&module, &seed_nw),
            nocapture: nanorust_opt::compute_nocapture_with_external(&module, &seed_nc),
        }
    } else {
        std::thread::scope(|scope| {
            let shared: &Module = &module;
            let nw_h = scope.spawn(|| nanorust_opt::compute_nounwind_with_external(shared, &seed_nw));
            let nc_h = scope.spawn(|| nanorust_opt::compute_nocapture_with_external(shared, &seed_nc));
            let ro = nanorust_opt::compute_readonly_with_external(shared, &seed_ro);
            nanorust_opt::ExternalFacts {
                readonly: ro,
                nounwind: nw_h.join().expect("thin facts nounwind panicked"),
                nocapture: nc_h.join().expect("thin facts nocapture panicked"),
            }
        })
    };
    let mut saved: Vec<Option<Body>> = Vec::with_capacity(module.funcs.len());
    let mut saved_linkages: Vec<(usize, Linkage)> = Vec::new();
    for (index, func) in module.funcs.iter_mut().enumerate() {
        if is_target[index] {
            saved.push(None);
            if func.linkage == Linkage::Local {
                saved_linkages.push((index, func.linkage));
                func.linkage = Linkage::Export;
            }
        } else {
            saved.push(func.body.take());
        }
    }
    let opt_profile = match profile {
        ThinProfile::Speed | ThinProfile::Auto => nanorust_opt::OptProfile::Speed,
        ThinProfile::Size => nanorust_opt::OptProfile::Size,
        ThinProfile::SizeMin => nanorust_opt::OptProfile::SizeMin,
    };
    nanorust_opt::optimize_threads_marked_with_profile_and_facts(&mut module, threads, opt_profile, &facts, &mut || {});
    *funcs = module.funcs;
    *sigs = module.sigs;
    for (index, linkage) in saved_linkages {
        funcs[index].linkage = linkage;
    }
    for (index, body) in saved.into_iter().enumerate() {
        if let Some(body) = body {
            funcs[index].body = Some(body);
        }
    }
    for (index, body) in saved_upstream {
        funcs[index].body = Some(body);
    }
    for ci in populated_names {
        funcs[ci].name.clear();
    }
}

pub(crate) fn optimize_cross_cgu_with_profile(input: CrossCguInput<'_>, profile: ThinProfile) -> (ThinStats, Vec<FuncId>) {
    if input.own_func_ids.is_empty() {
        return (ThinStats::default(), Vec::new());
    }
    let mut own_bodies: Vec<Option<Body>> = input.own_func_ids.iter().map(|&fid| input.funcs[fid.index()].body.take()).collect();

    let summary_sig_map: Vec<SigId> = if input.summary_sigs.is_empty() {
        Vec::new()
    } else {
        let hash_sig = |sig: &Signature| -> usize { FxBuild.hash_one(sig) as usize };
        let cap = (input.sigs.len().saturating_add(input.summary_sigs.len()).saturating_mul(2))
            .next_power_of_two()
            .max(64);
        let mask = cap - 1;
        let mut sig_table: Vec<u32> = vec![u32::MAX; cap];
        for (i, sig) in input.sigs.iter().enumerate() {
            let mut slot = hash_sig(sig) & mask;
            loop {
                let existing = sig_table[slot];
                if existing == u32::MAX {
                    sig_table[slot] = i as u32;
                    break;
                }
                if input.sigs[existing as usize] == *sig {
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
        let mut map = Vec::with_capacity(input.summary_sigs.len());
        for sig in input.summary_sigs {
            let mut slot = hash_sig(sig) & mask;
            let id = loop {
                let existing = sig_table[slot];
                if existing == u32::MAX {
                    let id = input.sigs.len() as u32;
                    input.sigs.push(sig.clone());
                    sig_table[slot] = id;
                    break SigId(id);
                }
                if input.sigs[existing as usize] == *sig {
                    break SigId(existing);
                }
                slot = (slot + 1) & mask;
            };
            map.push(id);
        }
        map
    };

    let mut upstream_by_func: Vec<u32> = vec![NO_SUMMARY; input.funcs.len()];
    for (slot, summary) in input.summaries.iter().enumerate() {
        let fid = summary.func as usize;
        if fid < input.upstream_count && input.upstream_active[fid] {
            upstream_by_func[fid] = slot as u32;
        }
    }

    let (call_counts, own_referenced) =
        callee_call_counts_and_refs(input.funcs, input.datas, input.own_func_ids, &own_bodies, input.upstream_count);

    let (own_summaries, own_frozen, own_by_func) = extract_own_summaries(
        input.funcs,
        input.datas,
        input.own_func_ids,
        &own_bodies,
        &own_referenced,
        input.threads,
    );

    let upstream_cache = UpstreamBodyCache::new(input.summaries, input.summary_bodies);

    let funcs_ref: &[Function] = input.funcs;
    let upstream_funcs_ref: Option<&[ShellFunc]> = input.upstream_funcs;
    let datas_ref: &DataTable<'_> = input.datas;
    let sigs_ref: &[Signature] = input.sigs;
    let summaries_ref: &[ThinSummary] = input.summaries;
    let own_func_ids = input.own_func_ids;
    let own_count = own_func_ids.len();
    let resume = find_resume_func(funcs_ref, upstream_funcs_ref);
    let own_is_hot: Vec<bool> = if profile.is_auto() {
        own_func_ids
            .iter()
            .enumerate()
            .map(|(pos, &fid)| {
                let func = &funcs_ref[fid.index()];
                if func.cold || is_cold_symbol_name(&func.name) {
                    return false;
                }
                let Some(body) = own_bodies[pos].as_ref() else {
                    return false;
                };
                if func.sig.params.iter().any(|p| p.ty == Type::V128) || func.sig.returns.iter().any(|r| r.ty == Type::V128) {
                    return true;
                }
                if body_has_loop(body) {
                    return true;
                }
                let mut kernel_ops = 0u32;
                let mut calls = 0u32;
                for inst in &body.insts {
                    match *inst {
                        InstData::Vector { .. } | InstData::VectorShift { .. } | InstData::Shuffle { .. } | InstData::X86 { .. } => {
                            return true;
                        }
                        InstData::Binary { op, args } => {
                            if matches!(
                                op,
                                BinaryOp::Bxor
                                    | BinaryOp::Rotl
                                    | BinaryOp::Rotr
                                    | BinaryOp::Ishl
                                    | BinaryOp::Ushr
                                    | BinaryOp::Sshr
                                    | BinaryOp::Imul
                                    | BinaryOp::Udiv
                                    | BinaryOp::Sdiv
                                    | BinaryOp::Fadd
                                    | BinaryOp::Fsub
                                    | BinaryOp::Fmul
                                    | BinaryOp::Fdiv
                            ) || body.values[args[0].index()].ty == Type::I128
                            {
                                kernel_ops += 1;
                            }
                        }
                        InstData::Call { .. } | InstData::Invoke { .. } => calls += 1,
                        _ => {}
                    }
                }
                body.insts.len() >= 24 && kernel_ops >= 16 && calls <= 2
            })
            .collect()
    } else {
        Vec::new()
    };
    let own_is_hot_ref: &[bool] = &own_is_hot;

    let process_one = |pos: usize, body: &mut Body, scratch: &mut InlineScratch| -> (usize, usize, bool, Vec<SpecSite>) {
        if profile.is_auto() && !own_is_hot_ref[pos] {
            return (0, 0, false, Vec::new());
        }
        let has_call = body.layout.iter().any(|&b| {
            body.blocks[b.index()].insts.iter().any(|&i| {
                matches!(
                    body.insts[i.index()],
                    InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. }
                )
            })
        });
        if !has_call {
            return (0, 0, false, Vec::new());
        }
        let fid = own_func_ids[pos].index();
        let caller_func = &funcs_ref[fid];
        let mut total_inlined = 0usize;
        let mut total_devirt = 0usize;
        let mut any_changed = false;
        let mut known_fresh = false;

        for _round in 0..THIN_CALLER_ROUNDS_MAX {
            if !known_fresh {
                analyze_known_values(
                    body,
                    datas_ref,
                    summaries_ref,
                    &upstream_by_func,
                    &own_summaries,
                    &own_by_func,
                    &mut scratch.known,
                    &mut scratch.phi_lat,
                    &mut scratch.slot_stores,
                );
                known_fresh = true;
            }
            let (devirt, folded) = devirtualize_and_fold_body(
                body,
                funcs_ref,
                sigs_ref,
                summaries_ref,
                &upstream_by_func,
                &own_summaries,
                &own_by_func,
                scratch,
            );
            total_devirt += devirt;
            if folded {
                any_changed = true;
                analyze_known_values(
                    body,
                    datas_ref,
                    summaries_ref,
                    &upstream_by_func,
                    &own_summaries,
                    &own_by_func,
                    &mut scratch.known,
                    &mut scratch.phi_lat,
                    &mut scratch.slot_stores,
                );
                known_fresh = true;
            }
            let inlined = inline_into_body(
                fid,
                caller_func,
                body,
                funcs_ref,
                upstream_funcs_ref,
                summaries_ref,
                &upstream_by_func,
                &upstream_cache,
                &own_summaries,
                &own_frozen,
                &own_by_func,
                &summary_sig_map,
                &call_counts,
                resume,
                profile,
                scratch,
            );
            total_inlined += inlined;
            if inlined > 0 {
                any_changed = true;
                known_fresh = false;
            }
            if inlined == 0 && !folded {
                break;
            }
        }

        if !known_fresh {
            analyze_known_values(
                body,
                datas_ref,
                summaries_ref,
                &upstream_by_func,
                &own_summaries,
                &own_by_func,
                &mut scratch.known,
                &mut scratch.phi_lat,
                &mut scratch.slot_stores,
            );
        }
        let mut sites = Vec::new();
        if !profile.is_size() {
            collect_specialization_sites(
                pos,
                fid,
                body,
                funcs_ref,
                summaries_ref,
                &upstream_by_func,
                &own_summaries,
                &own_by_func,
                scratch,
                &mut sites,
            );
        }
        (total_inlined, total_devirt, any_changed, sites)
    };

    let mut stats = ThinStats::default();
    let mut modified_pos: Vec<bool> = vec![false; own_count];
    let mut all_sites: Vec<SpecSite> = Vec::new();

    let mut inline_work: Vec<(usize, u32)> = Vec::new();
    for (pos, body_opt) in own_bodies.iter().enumerate() {
        if let Some(body) = body_opt {
            inline_work.push((pos, (body.insts.len() + body.blocks.len()).max(1) as u32));
        }
    }
    if input.threads <= 1 || inline_work.len() < 4 {
        let mut scratch = PooledInlineScratch::take();
        for pos in 0..own_count {
            let Some(body) = own_bodies[pos].as_mut() else {
                continue;
            };
            let (inl, dev, chg, sites) = process_one(pos, body, &mut scratch);
            stats.inlined += inl;
            stats.devirtualized += dev;
            modified_pos[pos] = chg;
            all_sites.extend(sites);
        }
    } else {
        inline_work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let heavy_end = inline_work.partition_point(|&(_, w)| w >= 32);
        let worker_count = input.threads.min(inline_work.len());
        let next_heavy = AtomicUsize::new(0);
        let next_light = AtomicUsize::new(heavy_end);
        let work_slice = inline_work.as_slice();
        let slots: Vec<std::sync::Mutex<Option<Body>>> = own_bodies.iter_mut().map(|b| std::sync::Mutex::new(b.take())).collect();
        type InlineOutcome = (usize, usize, bool, Vec<SpecSite>, Option<Body>);
        let mut ordered: Vec<Option<InlineOutcome>> = (0..own_count).map(|_| None).collect();

        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..worker_count)
                .map(|_| {
                    scope.spawn(|| {
                        let mut scratch = PooledInlineScratch::take();
                        let mut local = Vec::new();
                        loop {
                            let (start, stop) = {
                                let h = next_heavy.fetch_add(1, Ordering::Relaxed);
                                if h < heavy_end {
                                    (h, h + 1)
                                } else {
                                    let cur = next_light.load(Ordering::Relaxed);
                                    if cur >= work_slice.len() {
                                        break;
                                    }
                                    let rem = work_slice.len() - cur;
                                    let step = (rem / (worker_count * 2)).clamp(1, THIN_INLINE_CHUNK);
                                    let s = next_light.fetch_add(step, Ordering::Relaxed);
                                    if s >= work_slice.len() {
                                        break;
                                    }
                                    (s, (s + step).min(work_slice.len()))
                                }
                            };
                            for &(pos, _) in &work_slice[start..stop] {
                                let mut body_opt = slots[pos].lock().expect("inline slot").take();
                                if let Some(body) = body_opt.as_mut() {
                                    let (inl, dev, chg, sites) = process_one(pos, body, &mut scratch);
                                    local.push((pos, inl, dev, chg, sites, body_opt));
                                } else {
                                    local.push((pos, 0, 0, false, Vec::new(), None));
                                }
                            }
                        }
                        local
                    })
                })
                .collect();
            for worker in workers {
                for (pos, inl, dev, chg, sites, body_opt) in worker.join().expect("thin inline worker panicked") {
                    ordered[pos] = Some((inl, dev, chg, sites, body_opt));
                }
            }
        });

        for (pos, entry) in ordered.into_iter().enumerate() {
            if let Some((inl, dev, chg, sites, body_opt)) = entry {
                stats.inlined += inl;
                stats.devirtualized += dev;
                modified_pos[pos] = chg;
                all_sites.extend(sites);
                own_bodies[pos] = body_opt;
            }
        }
    }

    let mut specialized_ids: Vec<FuncId> = Vec::new();
    if !all_sites.is_empty() {
        let mut spec_names_taken: HashMap<String, (), FxBuild> = HashMap::with_hasher(FxBuild);
        for (idx, f) in input.funcs.iter().enumerate() {
            let name = if !f.name.is_empty() {
                f.name.as_str()
            } else if let Some(up) = input.upstream_funcs
                && idx < up.len()
            {
                up[idx].name.as_str()
            } else {
                ""
            };
            if name.contains(".lto_spec.") {
                spec_names_taken.insert(name.to_string(), ());
            }
        }
        for idx in 0..input.datas.len() {
            let d = input.datas.get(idx);
            if d.name.contains(".lto_spec.") {
                spec_names_taken.insert(d.name.clone(), ());
            }
        }

        let mut spec_map: HashMap<SpecKey, FuncId, FxBuild> = HashMap::with_hasher(FxBuild);
        let mut created = 0usize;

        for site in all_sites {
            let spec_fid = if let Some(&existing) = spec_map.get(&site.key) {
                existing
            } else {
                if created >= THIN_SPEC_CLONES_MAX {
                    continue;
                }
                let callee_idx = site.key.callee.index();
                let callee_body: &Body = if site.from_upstream {
                    let slot = upstream_by_func[callee_idx];
                    debug_assert_ne!(slot, NO_SUMMARY);
                    upstream_cache.get(slot as usize)
                } else {
                    let slot = own_by_func[callee_idx];
                    debug_assert_ne!(slot, NO_SUMMARY);
                    own_frozen[slot as usize].as_ref().expect("own summary body")
                };
                let base_name = if !input.funcs[callee_idx].name.is_empty() {
                    input.funcs[callee_idx].name.as_str()
                } else if let Some(up) = input.upstream_funcs
                    && callee_idx < up.len()
                {
                    up[callee_idx].name.as_str()
                } else {
                    ""
                };
                let mut suffix = created;
                let name = loop {
                    let cand = format!("{base_name}.lto_spec.{suffix}");
                    if !spec_names_taken.contains_key(&cand) {
                        spec_names_taken.insert(cand.clone(), ());
                        break cand;
                    }
                    suffix += 1;
                };
                let spec_fn = build_specialized_function(
                    &input.funcs[callee_idx],
                    callee_body,
                    &site.key,
                    &summary_sig_map,
                    site.from_upstream,
                    name,
                );
                let fid = FuncId::new(input.funcs.len());
                input.funcs.push(spec_fn);
                spec_map.insert(site.key.clone(), fid);
                specialized_ids.push(fid);
                created += 1;
                stats.specialized += 1;
                fid
            };
            if let Some(body) = own_bodies[site.caller_pos].as_mut() {
                rewrite_call_to_specialized(body, site.inst, spec_fid, &site.key);
                modified_pos[site.caller_pos] = true;
            }
        }
    }

    for (pos, body) in own_bodies.into_iter().enumerate() {
        input.funcs[own_func_ids[pos].index()].body = body;
    }

    let mut to_optimize: Vec<FuncId> = Vec::new();
    for (pos, &fid) in own_func_ids.iter().enumerate() {
        if modified_pos[pos] {
            to_optimize.push(fid);
        }
    }
    to_optimize.extend_from_slice(&specialized_ids);

    if !to_optimize.is_empty() {
        optimize_modified_bodies(
            input.funcs,
            input.upstream_count,
            input.upstream_active,
            input.upstream_funcs,
            input.summaries,
            &upstream_by_func,
            input.datas,
            input.sigs,
            &to_optimize,
            input.threads,
            profile,
        );
    }

    (stats, specialized_ids)
}
