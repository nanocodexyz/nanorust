pub mod a64;
mod fast_x86;
mod stencil;
mod stencil_vec;

pub use stencil::{Shape, Table};

use nanorust_ir::{
    AbiParam, AtomicOrdering, BinaryOp, Block, BlockCall, Body, Callee, CastOp, FloatCC, FuncId, Inst, InstData, IntCC, Lanes, Linkage,
    Module, OverflowOp, ParamKind, RmwOp, Signature, SymbolRef, Type, UnaryOp, Value, ValueDef, VectorOp, VectorShiftOp, Visibility, X86Op,
};
use nanorust_object::unwind::{Action, CallSite, Cfi};
use nanorust_x86_64::compile::PERSONALITY;
use nanorust_x86_64::{CodeReloc, CompiledCode, RelocTarget};
use stencil::HoleKind;

pub const FRAME_BYTES_MAX: u64 = 1 << 30;
pub const STACK_PROBE_PAGE_BYTES: u64 = 4096;
const HOME_DISP_FIRST: i32 = -1;
const HOME_DISP_LAST: i32 = -5;

#[inline]
const fn home_disp(idx: usize) -> i32 {
    HOME_DISP_FIRST - idx as i32
}

#[inline]
const fn is_home_disp(disp: i32) -> bool {
    disp <= HOME_DISP_FIRST && disp >= HOME_DISP_LAST
}

#[inline]
const fn home_idx_of(disp: i32) -> usize {
    (HOME_DISP_FIRST - disp) as usize
}
pub const FRAME_ALIGN_BYTES_MAX: u32 = 1 << 12;
pub const TLS_GET_ADDR: &str = "__tls_get_addr";
pub const SMALL_COPY_BYTES_MAX: i64 = 128;
pub const ADDR_CHAIN_MAX: u32 = 8;
pub const RETURNS_MAX: usize = 2;
pub const DWARF_RBP: u16 = 6;
pub const REG_RAX: usize = 6;
pub const REG_RDX: usize = 2;
pub const STORE_RAX: usize = 6;
pub const STORE_RDX: usize = 7;
pub const JMP_BYTES: u32 = 5;
pub const JCC_BYTES: u32 = 6;
pub const COND_NE: u8 = 5;
pub const COND_E: u8 = 4;
pub const COND_RAW_E: u8 = 4;
pub const RED_ZONE_BYTES: u64 = 128;
pub const RET: u8 = 0xc3;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Unsupported {
    pub what: &'static str,
}

type Result<T> = std::result::Result<T, Unsupported>;

pub(crate) fn unsupported<T>(what: &'static str) -> Result<T> {
    Err(Unsupported { what })
}

fn width_of(ty: Type) -> Option<usize> {
    match ty {
        Type::I8 => Some(0),
        Type::I16 => Some(1),
        Type::I32 | Type::F32 => Some(2),
        Type::I64 | Type::Ptr | Type::F64 => Some(3),
        _ => None,
    }
}

fn int_width(ty: Type) -> Result<usize> {
    if ty.is_float() {
        return unsupported("float atomic or bit count");
    }
    width(ty)
}

fn signed_bits(ty: Type, bits: u64) -> i64 {
    match ty.bytes() {
        1 => bits as u8 as i8 as i64,
        2 => bits as u16 as i16 as i64,
        4 => bits as u32 as i32 as i64,
        _ => bits as i64,
    }
}

fn imm32(value: i64) -> Option<i32> {
    i32::try_from(value).ok()
}

fn precision(ty: Type) -> usize {
    usize::from(ty == Type::F64)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Loc {
    Int(usize),
    IntPair(usize, usize),
    Float(usize),
    Vector(usize),
    Stack(usize),
    StackPair(usize),
    StackVector(usize),
    ByVal { offset: usize, size: u32 },
}

const INT_ARG_REGS: usize = 6;
const FLOAT_ARG_REGS: usize = 8;

fn is_wide(ty: Type) -> bool {
    matches!(ty, Type::I128 | Type::V128)
}

fn value_supported(ty: Type) -> bool {
    width_of(ty).is_some() || is_wide(ty)
}

fn classify(params: &[AbiParam], ints_max: usize, floats_max: usize, out: &mut Vec<Loc>) -> usize {
    out.clear();
    let (mut ints, mut floats, mut stack) = (0usize, 0usize, 0usize);
    for param in params {
        let loc = if let ParamKind::ByVal { size, align } = param.kind {
            let align_words = (align.max(8) as usize) / 8;
            stack = stack.next_multiple_of(align_words);
            let offset = stack;
            stack += (size.next_multiple_of(8) as usize) / 8;
            Loc::ByVal { offset, size }
        } else if param.kind == ParamKind::Vector || param.ty == Type::V128 {
            if floats < floats_max {
                floats += 1;
                if is_wide(param.ty) {
                    Loc::Vector(floats - 1)
                } else {
                    Loc::Float(floats - 1)
                }
            } else if param.ty == Type::V128 {
                stack = stack.next_multiple_of(2);
                let first = stack;
                stack += 2;
                Loc::StackVector(first)
            } else if param.ty == Type::I128 {
                stack = stack.next_multiple_of(2);
                let first = stack;
                stack += 2;
                Loc::StackPair(first)
            } else {
                stack += 1;
                Loc::Stack(stack - 1)
            }
        } else if param.ty.is_float() {
            if floats < floats_max {
                floats += 1;
                Loc::Float(floats - 1)
            } else {
                stack += 1;
                Loc::Stack(stack - 1)
            }
        } else if param.ty == Type::I128 {
            if ints + 2 <= ints_max {
                let first = ints;
                ints += 2;
                Loc::IntPair(first, first + 1)
            } else {
                stack = stack.next_multiple_of(2);
                let first = stack;
                stack += 2;
                Loc::StackPair(first)
            }
        } else if ints < ints_max {
            ints += 1;
            Loc::Int(ints - 1)
        } else {
            stack += 1;
            Loc::Stack(stack - 1)
        };
        out.push(loc);
    }
    stack
}

fn outgoing_stack_words(params: &[AbiParam], ints_max: usize, floats_max: usize) -> usize {
    let (mut ints, mut floats, mut stack) = (0usize, 0usize, 0usize);
    for param in params {
        if let ParamKind::ByVal { size, align } = param.kind {
            let align_words = (align.max(8) as usize) / 8;
            stack = stack.next_multiple_of(align_words);
            stack += (size.next_multiple_of(8) as usize) / 8;
        } else if param.kind == ParamKind::Vector || param.ty == Type::V128 {
            if floats < floats_max {
                floats += 1;
            } else if matches!(param.ty, Type::V128 | Type::I128) {
                stack = stack.next_multiple_of(2) + 2;
            } else {
                stack += 1;
            }
        } else if param.ty.is_float() {
            if floats < floats_max {
                floats += 1;
            } else {
                stack += 1;
            }
        } else if param.ty == Type::I128 {
            if ints + 2 <= ints_max {
                ints += 2;
            } else {
                stack = stack.next_multiple_of(2) + 2;
            }
        } else if ints < ints_max {
            ints += 1;
        } else {
            stack += 1;
        }
    }
    stack
}

fn emit_probed_prologue(code: &mut Vec<u8>, bytes: u64) {
    assert!((STACK_PROBE_PAGE_BYTES..=FRAME_BYTES_MAX).contains(&bytes) && bytes % 16 == 0);
    code.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5]);
    let pages = bytes / STACK_PROBE_PAGE_BYTES;
    let rem = (bytes % STACK_PROBE_PAGE_BYTES) as u32;
    if pages == 1 {
        code.extend_from_slice(&[0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00]);
        code.extend_from_slice(&[0x48, 0xc7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00]);
    } else {
        let span = (pages * STACK_PROBE_PAGE_BYTES) as i32;
        code.extend_from_slice(&[0x4c, 0x8d, 0x9c, 0x24]);
        code.extend_from_slice(&(-span).to_le_bytes());
        code.extend_from_slice(&[0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00]);
        code.extend_from_slice(&[0x48, 0xc7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00]);
        code.extend_from_slice(&[0x4c, 0x39, 0xdc]);
        code.extend_from_slice(&[0x75, (-20i8) as u8]);
    }
    if rem > 0 {
        code.extend_from_slice(&[0x48, 0x81, 0xec]);
        code.extend_from_slice(&rem.to_le_bytes());
        code.extend_from_slice(&[0x48, 0xc7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00]);
    }
}

fn width(ty: Type) -> Result<usize> {
    width_of(ty).map_or_else(|| unsupported("a value wider than 64 bits"), Ok)
}

fn extend_kind(kind: ParamKind, ty: Type) -> Result<usize> {
    let width = width(ty)?;
    Ok(match (kind, width) {
        (ParamKind::Sext, 0) => 4,
        (ParamKind::Sext, 1) => 5,
        _ => width,
    })
}

fn extend_const(kind: ParamKind, ty: Type, imm: i64) -> i64 {
    match (kind, ty) {
        (ParamKind::Sext, Type::I8) => i64::from(imm as i8),
        (ParamKind::Sext, Type::I16) => i64::from(imm as i16),
        (_, Type::I8) => i64::from(imm as u8),
        (_, Type::I16) => i64::from(imm as u16),
        (_, Type::I32 | Type::F32) => i64::from(imm as u32),
        _ => imm,
    }
}

fn signature_supported(sig: &Signature) -> Result<()> {
    if !matches!(sig.call_conv, nanorust_ir::CallConv::C | nanorust_ir::CallConv::PreserveMost) {
        return unsupported("unsupported calling convention");
    }
    for param in &sig.params {
        if let ParamKind::ByVal { align, .. } = param.kind
            && (align > FRAME_ALIGN_BYTES_MAX || (align > 0 && !align.is_power_of_two()))
        {
            return unsupported("byval parameter alignment out of range");
        }
        if !value_supported(param.ty) {
            return unsupported("a value wider than 64 bits");
        }
    }
    let (mut r_ints, mut r_floats) = (0usize, 0usize);
    for ret in &sig.returns {
        if matches!(ret.kind, ParamKind::ByVal { .. }) {
            return unsupported("byval return");
        }
        if !value_supported(ret.ty) {
            return unsupported("a value wider than 64 bits");
        }
        if ret.ty.is_float() || ret.ty == Type::V128 || ret.kind == ParamKind::Vector {
            r_floats += 1;
        } else if ret.ty == Type::I128 {
            if r_ints != 0 {
                return unsupported("128-bit return after integer return");
            }
            r_ints = 2;
        } else {
            r_ints += 1;
        }
        if r_ints > RETURNS_MAX || r_floats > RETURNS_MAX {
            return unsupported("more returns than registers");
        }
    }
    Ok(())
}

fn swap_cond(cond: IntCC) -> IntCC {
    match cond {
        IntCC::Slt => IntCC::Sgt,
        IntCC::Sgt => IntCC::Slt,
        IntCC::Sle => IntCC::Sge,
        IntCC::Sge => IntCC::Sle,
        IntCC::Ult => IntCC::Ugt,
        IntCC::Ugt => IntCC::Ult,
        IntCC::Ule => IntCC::Uge,
        IntCC::Uge => IntCC::Ule,
        other => other,
    }
}

fn cond_index(cond: IntCC) -> usize {
    match cond {
        IntCC::Eq => 0,
        IntCC::Ne => 1,
        IntCC::Slt => 2,
        IntCC::Sle => 3,
        IntCC::Sgt => 4,
        IntCC::Sge => 5,
        IntCC::Ult => 6,
        IntCC::Ule => 7,
        IntCC::Ugt => 8,
        IntCC::Uge => 9,
    }
}

fn lanes_index(lanes: Lanes) -> usize {
    match lanes {
        Lanes::I8x16 => 0,
        Lanes::I16x8 => 1,
        Lanes::I32x4 => 2,
        Lanes::I64x2 => 3,
        Lanes::F32x4 => 4,
        Lanes::F64x2 => 5,
    }
}

fn vector_op_index(op: VectorOp) -> usize {
    match op {
        VectorOp::Add => 0,
        VectorOp::Sub => 1,
        VectorOp::Mul => 2,
        VectorOp::Div => 3,
        VectorOp::And => 4,
        VectorOp::Or => 5,
        VectorOp::Xor => 6,
        VectorOp::AndNot => 7,
        VectorOp::MinS => 8,
        VectorOp::MaxS => 9,
        VectorOp::MinU => 10,
        VectorOp::MaxU => 11,
        VectorOp::FMin => 12,
        VectorOp::FMax => 13,
        VectorOp::CmpEq => 14,
        VectorOp::CmpGtS => 15,
        VectorOp::CmpLt => 16,
        VectorOp::CmpLe => 17,
        VectorOp::CmpUnord => 18,
        VectorOp::AvgU => 19,
        VectorOp::AddSatS => 20,
        VectorOp::AddSatU => 21,
        VectorOp::SubSatS => 22,
        VectorOp::SubSatU => 23,
        VectorOp::MulHiS => 24,
        VectorOp::MulHiU => 25,
        VectorOp::UnpackLo => 26,
        VectorOp::UnpackHi => 27,
        VectorOp::PackS => 28,
        VectorOp::PackU => 29,
    }
}

fn vector_shift_op_index(op: VectorShiftOp) -> usize {
    match op {
        VectorShiftOp::Shl => 0,
        VectorShiftOp::ShrU => 1,
        VectorShiftOp::ShrS => 2,
    }
}

fn rmw_op_index(op: RmwOp) -> usize {
    match op {
        RmwOp::Xchg => 0,
        RmwOp::Add => 1,
        RmwOp::Sub => 2,
        RmwOp::And => 3,
        RmwOp::Nand => 4,
        RmwOp::Or => 5,
        RmwOp::Xor => 6,
        RmwOp::Smax => 7,
        RmwOp::Smin => 8,
        RmwOp::Umax => 9,
        RmwOp::Umin => 10,
    }
}

struct Frame {
    scratch: i64,
    slots: Vec<(i32, u32)>,
    bytes: u64,
}

fn is_pure_skippable(data: InstData, body: &Body) -> bool {
    match data {
        InstData::Binary { op, .. } => !matches!(
            op,
            BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem | BinaryOp::Frem
        ),
        InstData::Unary { op, .. } => !matches!(op, UnaryOp::Floor | UnaryOp::Ceil | UnaryOp::Ftrunc | UnaryOp::Nearest),
        InstData::Cast { op, to, arg } => {
            !matches!(op, CastOp::UtoF | CastOp::StoF | CastOp::FtoUSat | CastOp::FtoSSat)
                || (body.value_type(arg) != Type::I128 && to != Type::I128)
        }
        InstData::Icmp { .. }
        | InstData::Fcmp { .. }
        | InstData::Select { .. }
        | InstData::StackAddr { .. }
        | InstData::DataAddr { .. }
        | InstData::FuncAddr { .. } => true,
        _ => false,
    }
}

fn is_int_scalar(ty: Type) -> bool {
    matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr)
}

fn fold_const_cast(op: CastOp, from: Type, to: Type, c: i64) -> Option<i64> {
    if !is_int_scalar(from) || !is_int_scalar(to) {
        return None;
    }
    match op {
        CastOp::Trunc => Some(signed_bits(to, c as u64)),
        CastOp::Zext => Some(signed_bits(to, (c as u64) & (from.mask() as u64))),
        CastOp::Sext => Some(signed_bits(to, signed_bits(from, c as u64) as u64)),
        CastOp::Bitcast if from.bytes() == to.bytes() => Some(signed_bits(to, c as u64)),
        _ => None,
    }
}

fn fold_const_unary(op: UnaryOp, ty: Type, c: i64) -> Option<i64> {
    if !is_int_scalar(ty) {
        return None;
    }
    match op {
        UnaryOp::Ineg => Some(signed_bits(ty, (c as u64).wrapping_neg())),
        UnaryOp::Bnot => Some(signed_bits(ty, !(c as u64))),
        _ => None,
    }
}

fn fold_const_binary(op: BinaryOp, ty: Type, a: i64, b: i64) -> Option<i64> {
    if !is_int_scalar(ty) {
        return None;
    }
    let ua = a as u64;
    let ub = b as u64;
    let bits = ty.bytes() * 8;
    let mask = ty.mask() as u64;
    match op {
        BinaryOp::Iadd => Some(signed_bits(ty, ua.wrapping_add(ub))),
        BinaryOp::Isub => Some(signed_bits(ty, ua.wrapping_sub(ub))),
        BinaryOp::Imul => Some(signed_bits(ty, ua.wrapping_mul(ub))),
        BinaryOp::Band => Some(signed_bits(ty, ua & ub)),
        BinaryOp::Bor => Some(signed_bits(ty, ua | ub)),
        BinaryOp::Bxor => Some(signed_bits(ty, ua ^ ub)),
        BinaryOp::Ishl => Some(signed_bits(ty, ua.wrapping_shl((ub as u32) & (bits - 1)))),
        BinaryOp::Ushr => Some(signed_bits(ty, (ua & mask).wrapping_shr((ub as u32) & (bits - 1)))),
        BinaryOp::Sshr => Some(signed_bits(ty, (signed_bits(ty, ua).wrapping_shr((ub as u32) & (bits - 1))) as u64)),
        _ => None,
    }
}

fn layout(body: &Body, values: u64, mut slots: Vec<(i32, u32)>) -> Result<Frame> {
    let mut cursor = values;
    slots.clear();
    slots.reserve(body.slots.len());
    for slot in &body.slots {
        let align = u64::from(slot.align.max(1));
        if align > 16 {
            cursor += u64::from(slot.size) + align - 1;
            slots.push(((align as i64 - 1 - cursor as i64) as i32, align as u32));
        } else {
            cursor = (cursor + u64::from(slot.size)).div_ceil(align) * align;
            slots.push((-(cursor as i64) as i32, 0));
        }
        if cursor > FRAME_BYTES_MAX {
            return unsupported("frame too large");
        }
    }
    let params_max = body
        .layout
        .iter()
        .map(|block| {
            body.blocks[block.index()]
                .params
                .iter()
                .map(|param| if is_wide(body.value_type(*param)) { 2u64 } else { 1u64 })
                .sum::<u64>()
        })
        .max()
        .unwrap_or(0);
    let scratch = cursor;
    cursor += 8 * params_max.max(1);
    Ok(Frame {
        scratch: scratch as i64,
        slots,
        bytes: cursor,
    })
}

struct Emitter {
    frameless: bool,
    rbp_slots: bool,
    debug_mode: bool,
    code: Vec<u8>,
    relocs: Vec<CodeReloc>,
    block_offsets: Vec<u32>,
    fixups: Vec<(u32, Block)>,
    calls: Vec<(u32, u32, u32)>,
    pads: Vec<(u32, BlockCall)>,
    pad_offsets: Vec<u32>,
    locs: Vec<Loc>,
    outgoing: usize,
    rax: Option<i32>,
    pending: Option<i32>,
    keep: Option<i32>,
    uses: Vec<u32>,
    defs: Vec<Def>,
    def_stamps: Vec<u32>,
    stored: Vec<u32>,
    epoch: u32,
    serial: u32,
    fuse: Option<i32>,
    lone: bool,
    flags: Option<u8>,
    slots: Vec<i32>,
    order: Vec<Value>,
    starts: Vec<(u32, u32)>,
    stacks: Vec<(Value, usize, i32)>,
    home: Vec<u32>,
    shared: Vec<u32>,
    born: Vec<u32>,
    last: Vec<u32>,
    dies: Vec<i32>,
    link: Vec<i32>,
    free: Vec<i32>,
    stack_slots: Vec<(i32, u32)>,
    switch_pending: Vec<(u32, BlockCall)>,
    const_canary: i64,
    careless: bool,
    block_serial: u32,
    forwarded_stamps: Vec<u32>,
    reg_cache: [Option<i32>; 4],
    reg_cache_mask: u8,
    reg_cache_dirty: u8,
    reg_lru: u8,
    pinned_inv_count: usize,
    pinned_params: [Option<i32>; 2],
    pinned_params_mask: u8,
    home_count: usize,
    home_save_disps: [i32; 5],
    hoisted_stamps: Vec<u32>,
    block_pos: Vec<u32>,
    in_loop_stamps: Vec<u32>,
    inv_ready_stamps: Vec<u32>,
    slot_home: Vec<u8>,
    slot_home_ok: Vec<bool>,
    slot_accesses: Vec<u32>,
    value_home_read_bad_stamps: Vec<u32>,
    value_home_write_ok_stamps: Vec<u32>,
    slot_store_blocks: Vec<(u32, u32, u32)>,
    slot_sblk_head: Vec<u32>,
    slot_sblk_next: Vec<u32>,
    block_has_pred_stamps: Vec<u32>,
    block_succ: Vec<u32>,
    slot_escaped: Vec<bool>,
    slot_store_pairs: Vec<(u32, u32)>,
    slot_store_head: Vec<u32>,
    slot_store_next: Vec<u32>,
    slot_load_pairs: Vec<(u32, u32)>,
    slot_load_head: Vec<u32>,
    slot_load_next: Vec<u32>,
    slot_fwd_ranges: Vec<(u32, u32, u32)>,
    slot_fwd_head: Vec<u32>,
    slot_fwd_next: Vec<u32>,
    slot_aliased_stores: Vec<(u32, u32, u32)>,
    slot_alias_head: Vec<u32>,
    slot_alias_next: Vec<u32>,
    stack_addr_stamps: Vec<u32>,
    stack_addr_vals: Vec<(usize, i32)>,
    load_candidates: Vec<(Value, usize, i32, u32, u32, bool)>,
    store_candidates: Vec<(Inst, Value, usize, i32, u32, u32)>,
    alias_ok_stamps: Vec<u32>,
    no_keep_stamps: Vec<u32>,
    elided_store_stamps: Vec<u32>,
    add_cands: Vec<(Value, Value, i32)>,
    scale_cand_stamps: Vec<u32>,
    scale_cand_vals: Vec<(Value, u8)>,
    idx_cands: Vec<(Value, Value, Value)>,
    add_useful: Vec<u32>,
    edge_arg_stamps: Vec<u32>,
    edge_arg_param: Vec<(Value, Value)>,
    zf_slot: Option<(i32, u8)>,
    rcx_imm: Option<u64>,
    may_mat: Vec<u32>,

    wide_vals: Vec<u32>,
    scc_stack: Vec<u32>,
    scc_work: Vec<(u32, u32)>,
    scc_min: Vec<u32>,
    scc_max: Vec<u32>,
    back_edges: Vec<(u32, u32)>,
    param_order: Vec<Value>,
    block_start: Vec<u32>,
    live_list: Vec<u64>,
    call_sites_buf: Vec<CallSite>,
    fast_leaf: fast_x86::FastLeafState,
    direct: fast_x86::DirectState,
    track_branches: bool,
    branches: Vec<(u32, u32, u8)>,
    branch_prefix: Vec<u32>,
    slot_uses: Vec<u32>,
    slot_order: Vec<usize>,
    rsp_bias: i32,
    block_new_off: Vec<u32>,
    dvals: Vec<DebugVal>,
    has_fwd_pred: Vec<u8>,
}

const DV_SHARED: u16 = 1;
const DV_MAY_MAT: u16 = 2;
const DV_DEF: u16 = 4;
const DV_USE_BEFORE_DEF: u16 = 8;
const DV_WIDE: u16 = 16;
const DV_FLOAT: u16 = 32;
const DV_I64_PTR: u16 = 64;

#[derive(Clone, Copy)]
#[repr(C)]
struct DebugVal {
    born: u32,
    last: u32,
    def_block: u32,
    uses: u16,
    flags: u16,
}

const EMPTY_DEBUG_VAL: DebugVal = DebugVal {
    born: u32::MAX,
    last: 0,
    def_block: u32::MAX,
    uses: 0,
    flags: 0,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Def {
    None,
    Const(i64),
    Stack(i32),
    Add(Value, i32),
    Scaled(Value, u8),
    Indexed(Value, Value, u8, i32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Addr {
    Slot(i32),
    Base(Value, i32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum AddrScalar {
    Slot(i32),
    Base(Value, i32),
    Indexed(Value, Value, u8, i32),
}

impl Emitter {
    fn new() -> Emitter {
        Emitter {
            frameless: false,
            rbp_slots: false,
            debug_mode: false,
            code: Vec::new(),
            relocs: Vec::new(),
            block_offsets: Vec::new(),
            fixups: Vec::new(),
            calls: Vec::new(),
            pads: Vec::new(),
            pad_offsets: Vec::new(),
            locs: Vec::new(),
            outgoing: 0,
            rax: None,
            pending: None,
            keep: None,
            uses: Vec::new(),
            defs: Vec::new(),
            def_stamps: Vec::new(),
            stored: Vec::new(),
            epoch: 0,
            serial: 0,
            fuse: None,
            lone: false,
            flags: None,
            slots: Vec::new(),
            order: Vec::new(),
            starts: Vec::new(),
            stacks: Vec::new(),
            home: Vec::new(),
            shared: Vec::new(),
            born: Vec::new(),
            last: Vec::new(),
            dies: Vec::new(),
            link: Vec::new(),
            free: Vec::new(),
            stack_slots: Vec::new(),
            switch_pending: Vec::new(),
            const_canary: 0,
            careless: false,
            block_serial: 0,
            forwarded_stamps: Vec::new(),
            reg_cache: [None; 4],
            reg_cache_mask: 0,
            reg_cache_dirty: 0,
            reg_lru: 0,
            pinned_inv_count: 0,
            pinned_params: [None; 2],
            pinned_params_mask: 0,
            home_count: 0,
            home_save_disps: [0; 5],
            hoisted_stamps: Vec::new(),
            block_pos: Vec::new(),
            in_loop_stamps: Vec::new(),
            inv_ready_stamps: Vec::new(),
            slot_home: Vec::new(),
            slot_home_ok: Vec::new(),
            slot_accesses: Vec::new(),
            value_home_read_bad_stamps: Vec::new(),
            value_home_write_ok_stamps: Vec::new(),
            slot_store_blocks: Vec::new(),
            slot_sblk_head: Vec::new(),
            slot_sblk_next: Vec::new(),
            block_has_pred_stamps: Vec::new(),
            block_succ: Vec::new(),
            slot_escaped: Vec::new(),
            slot_store_pairs: Vec::new(),
            slot_store_head: Vec::new(),
            slot_store_next: Vec::new(),
            slot_load_pairs: Vec::new(),
            slot_load_head: Vec::new(),
            slot_load_next: Vec::new(),
            slot_fwd_ranges: Vec::new(),
            slot_fwd_head: Vec::new(),
            slot_fwd_next: Vec::new(),
            slot_aliased_stores: Vec::new(),
            slot_alias_head: Vec::new(),
            slot_alias_next: Vec::new(),
            stack_addr_stamps: Vec::new(),
            stack_addr_vals: Vec::new(),
            load_candidates: Vec::new(),
            store_candidates: Vec::new(),
            alias_ok_stamps: Vec::new(),
            no_keep_stamps: Vec::new(),
            elided_store_stamps: Vec::new(),
            add_cands: Vec::new(),
            scale_cand_stamps: Vec::new(),
            scale_cand_vals: Vec::new(),
            idx_cands: Vec::new(),
            add_useful: Vec::new(),
            edge_arg_stamps: Vec::new(),
            edge_arg_param: Vec::new(),
            zf_slot: None,
            rcx_imm: None,
            may_mat: Vec::new(),

            wide_vals: Vec::new(),
            scc_stack: Vec::new(),
            scc_work: Vec::new(),
            scc_min: Vec::new(),
            scc_max: Vec::new(),
            back_edges: Vec::new(),
            param_order: Vec::new(),
            block_start: Vec::new(),
            live_list: Vec::new(),
            call_sites_buf: Vec::new(),
            fast_leaf: fast_x86::FastLeafState::new(),
            direct: fast_x86::DirectState::new(),
            track_branches: false,
            branches: Vec::new(),
            branch_prefix: Vec::new(),
            slot_uses: Vec::new(),
            slot_order: Vec::new(),
            rsp_bias: 0,
            block_new_off: Vec::new(),
            dvals: Vec::new(),
            has_fwd_pred: Vec::new(),
        }
    }

    #[inline]
    fn home_for_slot_disp(&self, disp: i32) -> Option<usize> {
        self.home_save_disps[..self.home_count].iter().position(|&d| d == disp)
    }

    #[inline(always)]
    fn find_cached_reg(&self, slot: i32) -> Option<usize> {
        if is_home_disp(slot) {
            return Some(6 + home_idx_of(slot));
        }
        if (self.reg_cache_mask | self.pinned_params_mask) == 0 {
            return None;
        }
        if self.reg_cache_mask != 0 {
            if self.reg_cache[0] == Some(slot) {
                return Some(0);
            }
            if self.reg_cache[1] == Some(slot) {
                return Some(1);
            }
            if self.reg_cache[2] == Some(slot) {
                return Some(2);
            }
            if self.reg_cache[3] == Some(slot) {
                return Some(3);
            }
        }
        if self.pinned_params_mask != 0 {
            if self.pinned_params[0] == Some(slot) {
                return Some(4);
            }
            if self.pinned_params[1] == Some(slot) {
                return Some(5);
            }
        }
        None
    }

    #[inline(always)]
    fn clear_volatile_cache(&mut self) {
        if self.reg_cache_mask == 0 {
            self.reg_cache_dirty = 0;
            return;
        }
        let start = self.pinned_inv_count;
        for idx in start..4 {
            self.reg_cache[idx] = None;
            self.reg_cache_mask &= !(1u8 << idx);
        }
        self.reg_cache_dirty = 0;
    }

    #[inline(always)]
    fn invalidate_cache_slot(&mut self, disp: i32) {
        if self.reg_cache_mask == 0 {
            return;
        }
        let start = self.pinned_inv_count;
        for idx in start..4 {
            if let Some(c) = self.reg_cache[idx]
                && (c - disp).abs() < 8
            {
                self.reg_cache[idx] = None;
                self.reg_cache_mask &= !(1u8 << idx);
                self.reg_cache_dirty &= !(1u8 << idx);
            }
        }
    }

    #[inline]
    fn flush_cache_slot(&mut self, idx: usize) {
        if (self.reg_cache_dirty & (1u8 << idx)) != 0 {
            self.reg_cache_dirty &= !(1u8 << idx);
            if let Some(disp) = self.reg_cache[idx] {
                fast_x86::emit_reg_save(&mut self.code, self.frameless && !self.rbp_slots, self.rsp_bias, idx, disp);
            }
        }
    }

    #[inline]
    fn flush_all_dirty_cache(&mut self) {
        if self.reg_cache_dirty == 0 {
            return;
        }
        for idx in 0..4 {
            if (self.reg_cache_dirty & (1u8 << idx)) != 0 {
                self.flush_cache_slot(idx);
            }
        }
    }

    #[inline]
    fn flush_dirty_if_matches(&mut self, disp: i32) {
        if self.reg_cache_dirty == 0 || disp == 0 {
            return;
        }
        for idx in 0..4 {
            if (self.reg_cache_dirty & (1u8 << idx)) != 0
                && let Some(c) = self.reg_cache[idx]
                && (c - disp).abs() < 8
            {
                self.flush_cache_slot(idx);
            }
        }
    }

    #[inline]
    fn pick_cache_slot(&mut self) -> Option<usize> {
        let start = self.pinned_inv_count;
        if start >= 4 {
            return None;
        }
        for (idx, slot) in self.reg_cache.iter().enumerate().skip(start) {
            if slot.is_none() {
                return Some(idx);
            }
        }
        for idx in start..4 {
            if (self.reg_cache_dirty & (1u8 << idx)) == 0 {
                return Some(idx);
            }
        }
        let span = 4 - start;
        let pick = start + (self.reg_lru as usize % span);
        self.reg_lru = self.reg_lru.wrapping_add(1);
        self.flush_cache_slot(pick);
        Some(pick)
    }

    #[inline]
    fn cache_rax_slot(&mut self, disp: i32) {
        if self.debug_mode || is_home_disp(disp) || self.find_cached_reg(disp).is_some() {
            return;
        }
        let Some(idx) = self.pick_cache_slot() else { return };
        self.put(Shape::RegCacheStore, idx, 0, [0; 4], 0, None);
        self.reg_cache[idx] = Some(disp);
        self.reg_cache_mask |= 1u8 << idx;
        self.reg_cache_dirty &= !(1u8 << idx);
    }

    #[inline]
    fn cache_rax_slot_dirty(&mut self, disp: i32) {
        if self.debug_mode || is_home_disp(disp) || self.pinned_params[0] == Some(disp) || self.pinned_params[1] == Some(disp) {
            return;
        }
        let idx = if let Some(existing) = self.find_cached_reg(disp)
            && existing >= self.pinned_inv_count
            && existing < 4
        {
            existing
        } else {
            let Some(picked) = self.pick_cache_slot() else { return };
            picked
        };
        self.pending = None;
        self.put(Shape::RegCacheStore, idx, 0, [0; 4], 0, None);
        self.reg_cache[idx] = Some(disp);
        self.reg_cache_mask |= 1u8 << idx;
        self.reg_cache_dirty |= 1u8 << idx;
    }

    #[inline]
    fn load_into_cache(&mut self, disp: i32) -> Option<usize> {
        if self.debug_mode {
            return None;
        }
        if let Some(existing) = self.find_cached_reg(disp) {
            return Some(existing);
        }
        let idx = self.pick_cache_slot()?;
        self.put(Shape::LoadCacheReg, idx, 0, [disp, 0, 0, 0], 0, None);
        self.reg_cache[idx] = Some(disp);
        self.reg_cache_mask |= 1u8 << idx;
        self.reg_cache_dirty &= !(1u8 << idx);
        Some(idx)
    }

    #[inline(always)]
    fn spill_pending_if_needed(&mut self, shape: Shape, a: usize, b: usize, disps: [i32; 4], take: bool, chain: i32) {
        let Some(pending) = self.pending else {
            return;
        };
        let preserves_pending = matches!(
            shape,
            Shape::StoreSlotImm
                | Shape::RspStoreImm
                | Shape::RegCacheStore
                | Shape::RegMovImm32
                | Shape::HomeBinImm8
                | Shape::HomeBinImm
                | Shape::HomeCmpReg
                | Shape::HomeCmp32
                | Shape::HomeLoadBin0
                | Shape::HomeLoadBin
                | Shape::HomeLoadSibBin0
                | Shape::HomeLoadSibBin
                | Shape::StoreSibImm0
                | Shape::StoreSibImm
        ) || (shape == Shape::HomeBinSlot && pending != disps[0])
            || (matches!(shape, Shape::RegMovReg | Shape::HomeBinReg) && b < 11)
            || (shape == Shape::ArgFromRax && b > 0)
            || (shape == Shape::StoreImm && a >= 2)
            || (shape == Shape::RegSave && pending != disps[2])
            || (shape == Shape::RegLoad && pending != disps[0])
            || (shape == Shape::LoadCacheReg && pending != disps[0])
            || (shape == Shape::Const32 && pending != disps[2])
            || (shape == Shape::Const64 && a == 1 && pending != disps[2])
            || (matches!(shape, Shape::ArgImm | Shape::ArgStackAddr) && a < 6)
            || (matches!(shape, Shape::FloatLoad | Shape::VecLoad) && pending != disps[0])
            || (shape == Shape::ArgLoad && a < 6 && pending != disps[0])
            || (shape == Shape::TestMem && pending != disps[0])
            || (matches!(shape, Shape::ZextRax | Shape::SextRax) && pending == disps[0]);
        if !preserves_pending {
            self.pending = None;
            if !(take && pending == chain) {
                self.spill(pending);
            }
        } else if matches!(shape, Shape::ZextRax | Shape::SextRax) && pending == disps[0] {
            self.pending = None;
        }
    }

    #[inline(always)]
    fn maintain_reg_cache(&mut self, shape: Shape, a: usize, disps: [i32; 4], take: bool, keep: bool) {
        let cache_safe = matches!(
            shape,
            Shape::Bin
                | Shape::BinImm
                | Shape::BinImm8
                | Shape::BinImm64
                | Shape::BinReg
                | Shape::Shift
                | Shape::ShiftImm
                | Shape::Div
                | Shape::MulHi
                | Shape::Icmp
                | Shape::IcmpFlags
                | Shape::IcmpImm
                | Shape::IcmpImm8
                | Shape::IcmpImmFlags
                | Shape::IcmpImmFlags8
                | Shape::IcmpRegFlags
                | Shape::Select
                | Shape::Unary
                | Shape::Copy
                | Shape::Zext
                | Shape::Sext
                | Shape::ZextRax
                | Shape::SextRax
                | Shape::Const32
                | Shape::Const64
                | Shape::Load
                | Shape::LoadSlot
                | Shape::LoadRax
                | Shape::LoadRaxFromReg
                | Shape::LoadCacheReg
                | Shape::RegCacheStore
                | Shape::RegStore
                | Shape::StoreSlot
                | Shape::StoreSlotImm
                | Shape::StackAddr
                | Shape::StackAddrAligned
                | Shape::SymbolLocal
                | Shape::SymbolGot
                | Shape::Test
                | Shape::TestMem
                | Shape::CmpImm
                | Shape::CmpImm8
                | Shape::Overflow
                | Shape::OverflowFlags
                | Shape::Clz
                | Shape::Ctz
                | Shape::Popcnt
                | Shape::Bitrev
                | Shape::Fbin
                | Shape::Fcmp
                | Shape::Fsign
                | Shape::Fcvt
                | Shape::IntToFloat
                | Shape::Fminmax
                | Shape::Fcopysign
                | Shape::UtoF64
                | Shape::FloatLoad
                | Shape::FloatStore
                | Shape::RegSave
                | Shape::RegLoad
                | Shape::RegMovImm32
                | Shape::RegMovReg
                | Shape::HomeBinImm8
                | Shape::HomeBinImm
                | Shape::HomeBinReg
                | Shape::HomeCmpReg
                | Shape::HomeCmp32
                | Shape::HomeBinSlot
                | Shape::HomeLoadBin0
                | Shape::HomeLoadBin
                | Shape::HomeLoadSibBin0
                | Shape::HomeLoadSibBin
                | Shape::LoadSib
                | Shape::LoadSibReg0
                | Shape::LoadSibReg
                | Shape::ArgImm
                | Shape::ArgStackAddr
                | Shape::ArgLoad
                | Shape::ArgFromRax
        );
        if !cache_safe {
            if self.reg_cache_dirty != 0 {
                self.flush_all_dirty_cache();
            }
            self.clear_volatile_cache();
            return;
        }
        let arg_clobber_cache: Option<usize> = if matches!(shape, Shape::ArgImm | Shape::ArgStackAddr | Shape::ArgLoad | Shape::ArgFromRax)
        {
            match a {
                2 => Some(3),
                4 => Some(0),
                5 => Some(1),
                _ => None,
            }
        } else {
            None
        };
        let clobbers_rdx = matches!(
            shape,
            Shape::Div
                | Shape::MulHi
                | Shape::Overflow
                | Shape::OverflowFlags
                | Shape::Fcopysign
                | Shape::Clz
                | Shape::Ctz
                | Shape::Popcnt
                | Shape::FloatToIntSat
        );
        if self.reg_cache_dirty != 0 {
            if clobbers_rdx {
                self.flush_cache_slot(3);
            }
            if let Some(ci) = arg_clobber_cache {
                self.flush_cache_slot(ci);
            }
            if !matches!(
                shape,
                Shape::RegCacheStore
                    | Shape::LoadRaxFromReg
                    | Shape::RegSave
                    | Shape::RegMovImm32
                    | Shape::RegMovReg
                    | Shape::HomeBinImm8
                    | Shape::HomeBinImm
                    | Shape::HomeBinReg
                    | Shape::HomeCmpReg
                    | Shape::HomeCmp32
                    | Shape::RetImm
                    | Shape::RetReg
                    | Shape::ArgFromRax
                    | Shape::ArgImm
                    | Shape::ArgStackAddr
            ) {
                let mut d = disps;
                if take || matches!(shape, Shape::ZextRax | Shape::SextRax) {
                    if matches!(
                        shape,
                        Shape::Store | Shape::StoreSlot | Shape::StoreSib | Shape::StoreSibReg0 | Shape::StoreSibReg
                    ) {
                        d[1] = 0;
                    } else {
                        d[0] = 0;
                    }
                }
                if keep {
                    d[2] = 0;
                }
                if d[0] != 0 {
                    self.flush_dirty_if_matches(d[0]);
                }
                if d[1] != 0 {
                    self.flush_dirty_if_matches(d[1]);
                }
                if d[3] != 0
                    && !matches!(
                        shape,
                        Shape::Load
                            | Shape::Store
                            | Shape::StoreImm
                            | Shape::Load128
                            | Shape::Store128
                            | Shape::LoadSib
                            | Shape::StoreSib
                            | Shape::HomeLoadBin0
                            | Shape::HomeLoadBin
                            | Shape::HomeLoadSibBin0
                            | Shape::HomeLoadSibBin
                            | Shape::LoadSibReg0
                            | Shape::LoadSibReg
                            | Shape::StoreSibReg0
                            | Shape::StoreSibReg
                            | Shape::StoreSibImm0
                            | Shape::StoreSibImm
                    )
                {
                    self.flush_dirty_if_matches(d[3]);
                }
            }
        }
        if clobbers_rdx {
            self.reg_cache[3] = None;
            self.reg_cache_mask &= !(1u8 << 3);
            self.reg_cache_dirty &= !(1u8 << 3);
        }
        if let Some(ci) = arg_clobber_cache {
            self.reg_cache[ci] = None;
            self.reg_cache_mask &= !(1u8 << ci);
            self.reg_cache_dirty &= !(1u8 << ci);
        }
        if matches!(shape, Shape::StoreSlot | Shape::StoreSlotImm) {
            self.invalidate_cache_slot(disps[0]);
        } else if !matches!(
            shape,
            Shape::RegCacheStore
                | Shape::LoadCacheReg
                | Shape::LoadRaxFromReg
                | Shape::LoadRax
                | Shape::IcmpFlags
                | Shape::IcmpImmFlags
                | Shape::IcmpImmFlags8
                | Shape::IcmpRegFlags
                | Shape::Test
                | Shape::TestMem
                | Shape::CmpImm
                | Shape::CmpImm8
                | Shape::FloatLoad
                | Shape::RegLoad
                | Shape::RegMovImm32
                | Shape::RegMovReg
                | Shape::HomeBinImm8
                | Shape::HomeBinImm
                | Shape::HomeBinReg
                | Shape::HomeCmpReg
                | Shape::HomeCmp32
                | Shape::HomeBinSlot
                | Shape::HomeLoadBin0
                | Shape::HomeLoadBin
                | Shape::HomeLoadSibBin0
                | Shape::HomeLoadSibBin
                | Shape::ArgImm
                | Shape::ArgStackAddr
                | Shape::ArgLoad
                | Shape::ArgFromRax
        ) {
            self.invalidate_cache_slot(disps[2]);
            if shape == Shape::Overflow {
                self.invalidate_cache_slot(disps[3]);
            }
        }
    }

    fn put(&mut self, shape: Shape, a: usize, b: usize, disps: [i32; 4], imm: i64, reloc: Option<(RelocTarget, i64)>) {
        let (target, extra) = match reloc {
            Some((target, extra)) => (Some(target), extra),
            None => (None, 0),
        };
        let chain = if matches!(
            shape,
            Shape::Store | Shape::StoreSlot | Shape::StoreSib | Shape::StoreSibReg0 | Shape::StoreSibReg
        ) {
            disps[1]
        } else {
            disps[0]
        };
        let take = self.rax == Some(chain) && stencil::chain_in(shape, a, b);
        if self.debug_mode {
            if let Some(pending) = self.pending {
                let preserves = matches!(shape, Shape::StoreSlotImm | Shape::RspStoreImm)
                    || (shape == Shape::ArgFromRax && b > 0)
                    || (shape == Shape::StoreImm && a >= 2)
                    || (shape == Shape::Const32 && pending != disps[2])
                    || (shape == Shape::Const64 && a == 1 && pending != disps[2])
                    || (matches!(shape, Shape::ArgImm | Shape::ArgStackAddr) && a < 6)
                    || (matches!(shape, Shape::FloatLoad | Shape::VecLoad) && pending != disps[0])
                    || (shape == Shape::ArgLoad && a < 6 && pending != disps[0])
                    || (shape == Shape::TestMem && pending != disps[0])
                    || (matches!(shape, Shape::ZextRax | Shape::SextRax) && pending == disps[0]);
                if !preserves {
                    self.pending = None;
                    if !(take && pending == chain) {
                        self.spill(pending);
                    }
                } else if matches!(shape, Shape::ZextRax | Shape::SextRax) && pending == disps[0] {
                    self.pending = None;
                }
            }
            let keep = self.keep == Some(disps[2]) && stencil::chain_keep(shape, a);
            if keep {
                self.pending = Some(disps[2]);
            }
            self.rax = if stencil::chain_keep(shape, a)
                || (shape == Shape::RegStore && a == STORE_RAX)
                || matches!(shape, Shape::Overflow | Shape::OverflowFlags)
            {
                Some(disps[2])
            } else if matches!(shape, Shape::Store) {
                Some(disps[1])
            } else if shape == Shape::StoreSlot {
                if b < 3 && (disps[1] - disps[0]).abs() < 8 {
                    None
                } else {
                    Some(disps[1])
                }
            } else if (shape == Shape::StoreImm && a < 2)
                || matches!(shape, Shape::Test | Shape::IcmpFlags)
                || (matches!(shape, Shape::IcmpImmFlags | Shape::IcmpImmFlags8 | Shape::LoadRax) && b == 3)
                || (shape == Shape::ArgLoad && a == REG_RAX && b == 3)
            {
                Some(disps[0])
            } else if (shape == Shape::StoreImm && a >= 2)
                || (shape == Shape::StoreSlotImm && !matches!(self.rax, Some(r) if (r - disps[0]).abs() < 8))
                || (shape == Shape::Const32 && self.rax != Some(disps[2]))
                || (shape == Shape::Const64 && a == 1 && self.rax != Some(disps[2]))
                || matches!(
                    shape,
                    Shape::RspStore
                        | Shape::RspStoreImm
                        | Shape::ArgFromRax
                        | Shape::FloatLoad
                        | Shape::VecLoad
                        | Shape::CmpImm
                        | Shape::CmpImm8
                        | Shape::TestMem
                        | Shape::Store128
                        | Shape::RspStore128
                )
                || (matches!(shape, Shape::ArgImm | Shape::ArgStackAddr | Shape::ArgLoad) && a < 6)
                || (matches!(shape, Shape::Copy128 | Shape::Load128 | Shape::Zero128)
                    && !matches!(self.rax, Some(r) if r == disps[2] || r == disps[2].wrapping_add(8)))
            {
                self.rax
            } else {
                None
            };
            let use_rsp = self.frameless;
            if imm == 0 && self.flags.is_none() {
                if shape == Shape::Const32 {
                    fast_x86::emit_zero_store(&mut self.code, use_rsp, self.rsp_bias, 3, disps[2], self.rcx_imm == Some(0));
                    self.rcx_imm = Some(0);
                    return;
                }
                if shape == Shape::StoreSlotImm && b >= 2 {
                    fast_x86::emit_zero_store(&mut self.code, use_rsp, self.rsp_bias, b, disps[0], self.rcx_imm == Some(0));
                    self.rcx_imm = Some(0);
                    return;
                }
                if shape == Shape::RspStoreImm {
                    fast_x86::emit_zero_store(&mut self.code, true, 0, 3, disps[2], self.rcx_imm == Some(0));
                    self.rcx_imm = Some(0);
                    return;
                }
            }
            if self.rcx_imm.is_some()
                && !matches!(
                    shape,
                    Shape::BinImm8
                        | Shape::BinImm
                        | Shape::ShiftImm
                        | Shape::LoadRax
                        | Shape::RegStore
                        | Shape::Const32
                        | Shape::StoreSlotImm
                        | Shape::RspStoreImm
                )
            {
                self.rcx_imm = None;
            }
            let variant_base = usize::from(take) * stencil::IN_RAX + usize::from(keep) * stencil::KEEP;
            if fast_x86::try_emit_hot_shape(
                &mut self.code,
                &mut self.relocs,
                use_rsp,
                self.rsp_bias,
                shape,
                a,
                b,
                variant_base,
                disps,
                imm,
                target,
                extra,
            ) {
                return;
            }
            let mut d = disps;
            if matches!(shape, Shape::RetImm | Shape::RetReg) {
                d = [0; 4];
            } else {
                if take || matches!(shape, Shape::ZextRax | Shape::SextRax) {
                    if matches!(shape, Shape::Store | Shape::StoreSlot) {
                        d[1] = 0;
                    } else {
                        d[0] = 0;
                    }
                }
                if keep {
                    d[2] = 0;
                }
            }
            let narrow = ((d[0].wrapping_add(128) | d[1].wrapping_add(128) | d[2].wrapping_add(128) | d[3].wrapping_add(128)) as u32) < 256;
            let variant = variant_base + usize::from(narrow) * stencil::DISP8;
            let baked = stencil::shared_get(use_rsp, shape, a, b, variant);
            let base = self.code.len();
            self.code.extend_from_slice(baked.bytes());
            let holes = baked.holes();
            if !holes.is_empty() {
                let dst = &mut self.code[base..];
                for hole in holes {
                    let at = hole.at as usize;
                    match hole.kind {
                        HoleKind::Disp(k) => dst[at..at + 4].copy_from_slice(&disps[k as usize].to_le_bytes()),
                        HoleKind::Disp8(k) => dst[at] = disps[k as usize] as u8,
                        HoleKind::Imm32 => dst[at..at + 4].copy_from_slice(&(imm as i32).to_le_bytes()),
                        HoleKind::Imm64 => dst[at..at + 8].copy_from_slice(&imm.to_le_bytes()),
                        HoleKind::Imm16 => dst[at..at + 2].copy_from_slice(&(imm as u16).to_le_bytes()),
                        HoleKind::Imm8 => dst[at] = imm as u8,
                        HoleKind::Reloc(kind, addend, symbol) => self.relocs.push(CodeReloc {
                            offset: (base + at) as u32,
                            kind,
                            target: if symbol == 0 {
                                target.expect("relocated stencil has a target")
                            } else {
                                RelocTarget::Extern(TLS_GET_ADDR)
                            },
                            addend: addend + if symbol == 0 { extra } else { 0 },
                        }),
                    }
                }
            }
            return;
        }
        if self.pending.is_some() {
            self.spill_pending_if_needed(shape, a, b, disps, take, chain);
        }
        let keep = self.keep == Some(disps[2]) && stencil::chain_keep(shape, a);
        if keep {
            self.pending = Some(disps[2]);
        }
        if self.reg_cache_mask != 0 {
            self.maintain_reg_cache(shape, a, disps, take, keep);
        }
        self.rax = if stencil::chain_keep(shape, a)
            || (shape == Shape::RegStore && a == STORE_RAX)
            || matches!(shape, Shape::Overflow | Shape::OverflowFlags)
        {
            Some(disps[2])
        } else if matches!(shape, Shape::Store | Shape::StoreSib | Shape::StoreSibReg0 | Shape::StoreSibReg) {
            Some(disps[1])
        } else if shape == Shape::StoreSlot {
            if b < 3 && (disps[1] - disps[0]).abs() < 8 {
                None
            } else {
                Some(disps[1])
            }
        } else if (shape == Shape::StoreImm && a < 2)
            || matches!(shape, Shape::Test | Shape::IcmpFlags | Shape::IcmpRegFlags | Shape::LoadRaxFromReg)
            || (matches!(shape, Shape::IcmpImmFlags | Shape::IcmpImmFlags8 | Shape::LoadRax) && b == 3)
            || (shape == Shape::ArgLoad && a == REG_RAX && b == 3)
        {
            Some(disps[0])
        } else if (shape == Shape::StoreImm && a >= 2)
            || (shape == Shape::StoreSlotImm && !matches!(self.rax, Some(r) if (r - disps[0]).abs() < 8))
            || (shape == Shape::Const32 && self.rax != Some(disps[2]))
            || (shape == Shape::Const64 && a == 1 && self.rax != Some(disps[2]))
            || matches!(
                shape,
                Shape::RegCacheStore
                    | Shape::LoadCacheReg
                    | Shape::RspStore
                    | Shape::RspStoreImm
                    | Shape::ArgFromRax
                    | Shape::FloatLoad
                    | Shape::VecLoad
                    | Shape::CmpImm
                    | Shape::CmpImm8
                    | Shape::TestMem
                    | Shape::Store128
                    | Shape::RspStore128
            )
            || (matches!(shape, Shape::ArgImm | Shape::ArgStackAddr | Shape::ArgLoad) && a < 6)
            || (matches!(shape, Shape::Copy128 | Shape::Load128 | Shape::Zero128)
                && !matches!(self.rax, Some(r) if r == disps[2] || r == disps[2].wrapping_add(8)))
            || (shape == Shape::RegSave && self.rax != Some(disps[2]))
            || (!self.debug_mode
                && matches!(
                    shape,
                    Shape::HomeCmpReg | Shape::HomeCmp32 | Shape::StoreSibImm0 | Shape::StoreSibImm
                ))
        {
            self.rax
        } else if !self.debug_mode {
            if shape == Shape::RegMovReg && a >= 6 && b == 11 {
                Some(home_disp(a - 6))
            } else if matches!(shape, Shape::RegLoad | Shape::RegMovImm32 | Shape::RegMovReg) && a >= 6 {
                let modified = home_disp(a - 6);
                if self.rax == Some(modified) { None } else { self.rax }
            } else if matches!(shape, Shape::HomeBinImm8 | Shape::HomeBinImm) {
                let modified = home_disp(b);
                if self.rax == Some(modified) { None } else { self.rax }
            } else if matches!(
                shape,
                Shape::HomeBinReg | Shape::HomeBinSlot | Shape::HomeLoadBin0 | Shape::HomeLoadBin
            ) {
                let modified = home_disp(a % 5);
                if self.rax == Some(modified) { None } else { self.rax }
            } else if matches!(shape, Shape::HomeLoadSibBin0 | Shape::HomeLoadSibBin) {
                let modified = home_disp(a / 5);
                if self.rax == Some(modified) { None } else { self.rax }
            } else {
                None
            }
        } else {
            None
        };
        let use_rsp = self.frameless && !self.rbp_slots;
        if self.debug_mode && imm == 0 && self.flags.is_none() {
            if shape == Shape::Const32 {
                fast_x86::emit_zero_store(&mut self.code, use_rsp, self.rsp_bias, 3, disps[2], self.rcx_imm == Some(0));
                self.rcx_imm = Some(0);
                return;
            }
            if shape == Shape::StoreSlotImm && b >= 2 {
                fast_x86::emit_zero_store(&mut self.code, use_rsp, self.rsp_bias, b, disps[0], self.rcx_imm == Some(0));
                self.rcx_imm = Some(0);
                return;
            }
            if shape == Shape::RspStoreImm {
                fast_x86::emit_zero_store(&mut self.code, true, 0, 3, disps[2], self.rcx_imm == Some(0));
                self.rcx_imm = Some(0);
                return;
            }
        }
        if self.rcx_imm.is_some()
            && !matches!(
                shape,
                Shape::BinImm8
                    | Shape::BinImm
                    | Shape::ShiftImm
                    | Shape::LoadRax
                    | Shape::LoadRaxFromReg
                    | Shape::RegStore
                    | Shape::Const32
                    | Shape::StoreSlotImm
                    | Shape::RspStoreImm
                    | Shape::RegCacheStore
                    | Shape::LoadCacheReg
                    | Shape::RegSave
            )
        {
            self.rcx_imm = None;
        }
        if !self.debug_mode {
            if !matches!(shape, Shape::RegCacheStore)
                && !(shape == Shape::RegStore && matches!(self.zf_slot, Some((s, _)) if s == disps[2]))
                && !(shape == Shape::RegMovReg && a >= 6 && b == 11 && matches!(self.zf_slot, Some((s, _)) if s == home_disp(a - 6)))
            {
                self.zf_slot = None;
            }
            if matches!(shape, Shape::HomeBinImm8 | Shape::HomeBinImm) && a < 5 {
                self.zf_slot = Some((home_disp(b), 3));
            } else if (matches!(shape, Shape::HomeBinReg | Shape::HomeLoadBin0 | Shape::HomeLoadBin)
                || (shape == Shape::HomeBinSlot && b == 0))
                && a / 5 < 5
            {
                self.zf_slot = Some((home_disp(a % 5), 3));
            } else if matches!(shape, Shape::HomeLoadSibBin0 | Shape::HomeLoadSibBin) {
                self.zf_slot = Some((home_disp(a / 5), 3));
            }
        }
        let variant_base = usize::from(take) * stencil::IN_RAX + usize::from(keep) * stencil::KEEP;
        if fast_x86::try_emit_hot_shape(
            &mut self.code,
            &mut self.relocs,
            use_rsp,
            self.rsp_bias,
            shape,
            a,
            b,
            variant_base,
            disps,
            imm,
            target,
            extra,
        ) {
            return;
        }
        let mut d = disps;
        if matches!(
            shape,
            Shape::LoadRaxFromReg
                | Shape::RegCacheStore
                | Shape::RegMovImm32
                | Shape::RegMovReg
                | Shape::HomeBinImm8
                | Shape::HomeBinImm
                | Shape::HomeBinReg
                | Shape::HomeCmpReg
                | Shape::HomeCmp32
                | Shape::HomeLoadBin0
                | Shape::HomeLoadSibBin0
                | Shape::StoreSibImm0
                | Shape::RetImm
                | Shape::RetReg
        ) {
            d = [0; 4];
        } else {
            if take || matches!(shape, Shape::ZextRax | Shape::SextRax) {
                if matches!(
                    shape,
                    Shape::Store | Shape::StoreSlot | Shape::StoreSib | Shape::StoreSibReg0 | Shape::StoreSibReg
                ) {
                    d[1] = 0;
                } else {
                    d[0] = 0;
                }
            }
            if keep {
                d[2] = 0;
            }
        }
        let narrow = ((d[0].wrapping_add(128) | d[1].wrapping_add(128) | d[2].wrapping_add(128) | d[3].wrapping_add(128)) as u32) < 256;
        let variant = variant_base + usize::from(narrow) * stencil::DISP8;
        let baked = stencil::shared_get(use_rsp, shape, a, b, variant);
        let base = self.code.len();
        self.code.extend_from_slice(baked.bytes());
        let holes = baked.holes();
        if !holes.is_empty() {
            let dst = &mut self.code[base..];
            for hole in holes {
                let at = hole.at as usize;
                match hole.kind {
                    HoleKind::Disp(k) => {
                        debug_assert!(!is_home_disp(disps[k as usize]), "home disp leaked into memory hole");
                        dst[at..at + 4].copy_from_slice(&disps[k as usize].to_le_bytes());
                    }
                    HoleKind::Disp8(k) => {
                        debug_assert!(!is_home_disp(disps[k as usize]), "home disp leaked into memory hole");
                        dst[at] = disps[k as usize] as u8;
                    }
                    HoleKind::Imm32 => dst[at..at + 4].copy_from_slice(&(imm as i32).to_le_bytes()),
                    HoleKind::Imm64 => dst[at..at + 8].copy_from_slice(&imm.to_le_bytes()),
                    HoleKind::Imm16 => dst[at..at + 2].copy_from_slice(&(imm as u16).to_le_bytes()),
                    HoleKind::Imm8 => dst[at] = imm as u8,
                    HoleKind::Reloc(kind, addend, symbol) => self.relocs.push(CodeReloc {
                        offset: (base + at) as u32,
                        kind,
                        target: if symbol == 0 {
                            target.expect("relocated stencil has a target")
                        } else {
                            RelocTarget::Extern(TLS_GET_ADDR)
                        },
                        addend: addend + if symbol == 0 { extra } else { 0 },
                    }),
                }
            }
        }
    }

    fn spill(&mut self, disp: i32) {
        let keep = self.keep.take();
        self.put(Shape::RegStore, STORE_RAX, 0, [0, 0, disp, 0], 0, None);
        self.keep = keep;
    }

    fn settle(&mut self) {
        if let Some(pending) = self.pending.take() {
            self.spill(pending);
        }
        self.flush_all_dirty_cache();
    }

    #[inline]
    fn def_of(&self, value: Value) -> Def {
        if self.def_stamps.get(value.index()).copied() == Some(self.serial) {
            self.defs[value.index()]
        } else {
            Def::None
        }
    }

    fn jump(&mut self, cond: Option<u8>) -> u32 {
        self.settle();
        match cond {
            None => self.code.push(0xe9),
            Some(cond) => self.code.extend_from_slice(&[0x0f, 0x80 + cond]),
        }
        let at = self.code.len() as u32;
        self.code.extend_from_slice(&[0; 4]);
        if self.track_branches {
            self.branches.push((at, u32::MAX, u8::from(cond.is_some())));
        }
        if cond.is_none() {
            self.rax = None;
            self.zf_slot = None;
            self.rcx_imm = None;
            self.clear_volatile_cache();
        }
        at
    }

    #[inline]
    fn branch_to_block(&mut self, at: u32, block: Block) {
        if self.track_branches {
            let last = self.branches.last_mut().expect("recorded branch");
            debug_assert_eq!(last.0, at);
            last.1 = block.index() as u32;
        } else {
            self.fixups.push((at, block));
        }
    }

    fn patch(&mut self, at: u32, target: u32) {
        if self.track_branches {
            let idx = self.branches.binary_search_by_key(&at, |e| e.0).expect("tracked branch");
            self.branches[idx].1 = target | 0x8000_0000;
            return;
        }
        let rel = target as i64 - (at as i64 + 4);
        self.code[at as usize..at as usize + 4].copy_from_slice(&(rel as i32).to_le_bytes());
    }

    fn relax_branches(&mut self, layout: &[Block]) {
        let n = self.branches.len();
        if n == 0 {
            return;
        }
        if n == 1 {
            let (at, raw, flags) = self.branches[0];
            let is_jcc = flags & 1;
            let target = if raw & 0x8000_0000 != 0 {
                raw & 0x7fff_ffff
            } else {
                let off = self.block_offsets[raw as usize];
                assert!(off != u32::MAX, "branch to a block outside the layout");
                off
            };
            let dist = target as i64 - (at as i64 + 4);
            if !(-128..=127).contains(&dist) {
                self.code[at as usize..at as usize + 4].copy_from_slice(&(dist as i32).to_le_bytes());
                return;
            }
            let saved = if is_jcc != 0 { 4u32 } else { 3u32 };
            let old_end = at + 4;
            let op_start = (at - if is_jcc != 0 { 2 } else { 1 }) as usize;
            for reloc in &mut self.relocs {
                if reloc.offset >= old_end {
                    reloc.offset -= saved;
                }
            }
            for call in &mut self.calls {
                if call.0 >= old_end {
                    call.0 -= saved;
                    call.1 -= saved;
                }
            }
            for pad in &mut self.pads {
                if pad.0 >= old_end {
                    pad.0 -= saved;
                }
            }
            let new_target = if target >= old_end { target - saved } else { target };
            let rel = new_target as i64 - (op_start as i64 + 2);
            debug_assert!((-128..=127).contains(&rel));
            let old_len = self.code.len();
            let ptr = self.code.as_mut_ptr();
            let op = if is_jcc != 0 {
                0x70 + (unsafe { ptr.add(at as usize - 1).read() } - 0x80)
            } else {
                0xeb
            };
            unsafe {
                ptr.add(op_start).write(op);
                ptr.add(op_start + 1).write(rel as i8 as u8);
                let tail = old_len - old_end as usize;
                if tail > 0 {
                    std::ptr::copy(ptr.add(old_end as usize), ptr.add(op_start + 2), tail);
                }
                self.code.set_len(old_len - saved as usize);
            }
            return;
        }
        self.branch_prefix.clear();
        self.branch_prefix.reserve(n + 1);
        self.branch_prefix.push(0);
        let mut total_saved = 0u32;
        let mut first_short_end = u32::MAX;
        let mut first_short_idx = n;
        let code_ptr = self.code.as_mut_ptr();
        for i in 0..n {
            let (at, raw, flags) = self.branches[i];
            let is_jcc = flags & 1;
            let target = if raw & 0x8000_0000 != 0 {
                raw & 0x7fff_ffff
            } else {
                let off = self.block_offsets[raw as usize];
                assert!(off != u32::MAX, "branch to a block outside the layout");
                off
            };
            let dist = target as i64 - (at as i64 + 4);
            if (-128..=127).contains(&dist) {
                self.branches[i].2 = is_jcc | 2;
                total_saved += if is_jcc != 0 { 4 } else { 3 };
                if first_short_end == u32::MAX {
                    first_short_end = at + 4;
                    first_short_idx = i;
                }
            } else if total_saved == 0 {
                unsafe {
                    (code_ptr.add(at as usize) as *mut u32).write_unaligned((dist as i32).to_le() as u32);
                }
            }
            self.branch_prefix.push(total_saved);
        }
        if total_saved == 0 {
            return;
        }
        let block_count = self.block_offsets.len();
        if self.block_new_off.len() < block_count {
            self.block_new_off.resize(block_count, 0);
        }
        let mut bi = first_short_idx;
        for &blk in layout {
            let bidx = blk.index();
            let old = self.block_offsets[bidx];
            if old < first_short_end {
                self.block_new_off[bidx] = old;
                continue;
            }
            while bi < n && self.branches[bi].0 + 4 <= old {
                bi += 1;
            }
            self.block_new_off[bidx] = old - self.branch_prefix[bi];
        }
        if self.relocs.last().is_some_and(|r| r.offset >= first_short_end) {
            bi = first_short_idx;
            for reloc in &mut self.relocs {
                if reloc.offset < first_short_end {
                    continue;
                }
                while bi < n && self.branches[bi].0 + 4 <= reloc.offset {
                    bi += 1;
                }
                reloc.offset -= self.branch_prefix[bi];
            }
        }
        if self.calls.last().is_some_and(|c| c.0 >= first_short_end) {
            bi = first_short_idx;
            for call in &mut self.calls {
                if call.0 < first_short_end {
                    continue;
                }
                while bi < n && self.branches[bi].0 + 4 <= call.0 {
                    bi += 1;
                }
                let delta = self.branch_prefix[bi];
                call.0 -= delta;
                call.1 -= delta;
            }
        }
        if self.pads.last().is_some_and(|p| p.0 >= first_short_end) {
            bi = first_short_idx;
            for pad in &mut self.pads {
                if pad.0 < first_short_end {
                    continue;
                }
                while bi < n && self.branches[bi].0 + 4 <= pad.0 {
                    bi += 1;
                }
                pad.0 -= self.branch_prefix[bi];
            }
        }
        let old_len = self.code.len();
        let new_len = old_len - total_saved as usize;
        let ptr = self.code.as_mut_ptr();
        for i in 0..first_short_idx {
            let (at, raw, _) = self.branches[i];
            let new_target = if raw & 0x8000_0000 != 0 {
                let t = raw & 0x7fff_ffff;
                if t < first_short_end {
                    t
                } else {
                    let ti = self.branches.partition_point(|&(bat, _, _)| bat + 4 <= t);
                    t - self.branch_prefix[ti]
                }
            } else {
                self.block_new_off[raw as usize]
            };
            let rel = (new_target as i64 - (at as i64 + 4)) as i32;
            unsafe {
                (ptr.add(at as usize) as *mut u32).write_unaligned(rel.to_le() as u32);
            }
        }
        let (fs_at, _, fs_flags) = self.branches[first_short_idx];
        let start_off = (fs_at - if (fs_flags & 1) != 0 { 2 } else { 1 }) as usize;
        let mut src = start_off;
        let mut dst = start_off;
        for i in first_short_idx..n {
            let (at, raw, flags) = self.branches[i];
            let is_jcc = flags & 1;
            let op_start = (at - if is_jcc != 0 { 2 } else { 1 }) as usize;
            let chunk = op_start - src;
            if chunk > 0 {
                if dst != src {
                    unsafe {
                        let mut s_p = ptr.add(src);
                        let mut d_p = ptr.add(dst);
                        let mut rem = chunk;
                        if rem <= 64 {
                            while rem >= 8 {
                                (d_p as *mut u64).write_unaligned((s_p as *const u64).read_unaligned());
                                s_p = s_p.add(8);
                                d_p = d_p.add(8);
                                rem -= 8;
                            }
                            if rem >= 4 {
                                (d_p as *mut u32).write_unaligned((s_p as *const u32).read_unaligned());
                                s_p = s_p.add(4);
                                d_p = d_p.add(4);
                                rem -= 4;
                            }
                            while rem > 0 {
                                d_p.write(s_p.read());
                                s_p = s_p.add(1);
                                d_p = d_p.add(1);
                                rem -= 1;
                            }
                        } else {
                            std::ptr::copy(s_p, d_p, rem);
                        }
                    }
                }
                dst += chunk;
            }
            let new_target = if raw & 0x8000_0000 != 0 {
                let t = raw & 0x7fff_ffff;
                let ti = self.branches.partition_point(|&(bat, _, _)| bat + 4 <= t);
                t - self.branch_prefix[ti]
            } else {
                self.block_new_off[raw as usize]
            };
            if flags & 2 != 0 {
                let new_end = dst as i64 + 2;
                let rel = new_target as i64 - new_end;
                debug_assert!((-128..=127).contains(&rel));
                let op = if is_jcc != 0 {
                    0x70 + (unsafe { ptr.add(at as usize - 1).read() } - 0x80)
                } else {
                    0xeb
                };
                unsafe {
                    ptr.add(dst).write(op);
                    ptr.add(dst + 1).write(rel as i8 as u8);
                }
                dst += 2;
            } else {
                if is_jcc != 0 {
                    if dst != op_start {
                        unsafe {
                            let w = (ptr.add(op_start) as *const u16).read_unaligned();
                            (ptr.add(dst) as *mut u16).write_unaligned(w);
                        }
                    }
                    dst += 2;
                } else {
                    if dst != op_start {
                        unsafe {
                            ptr.add(dst).write(0xe9);
                        }
                    }
                    dst += 1;
                }
                let new_end = dst as i64 + 4;
                let rel = (new_target as i64 - new_end) as i32;
                unsafe {
                    (ptr.add(dst) as *mut u32).write_unaligned(rel.to_le() as u32);
                }
                dst += 4;
            }
            src = (at + 4) as usize;
        }
        let tail = old_len - src;
        if tail > 0 {
            if dst != src {
                unsafe {
                    std::ptr::copy(ptr.add(src), ptr.add(dst), tail);
                }
            }
            dst += tail;
        }
        debug_assert_eq!(dst, new_len);
        unsafe {
            self.code.set_len(dst);
        }
    }

    fn copy(&mut self, from: i32, to: i32) {
        if from != to {
            if self.rax != Some(from)
                && let Some(r) = self.find_cached_reg(from)
                && r < 4
            {
                self.put(Shape::RegSave, r, 0, [0, 0, to, 0], 0, None);
            } else {
                self.put(Shape::Copy, 0, 0, [from, 0, to, 0], 0, None);
            }
        } else if self.pending == Some(from) {
            self.pending = None;
            self.spill(from);
        } else {
            self.flush_dirty_if_matches(from);
        }
    }

    fn copy128(&mut self, from: i32, to: i32) {
        if from != to {
            self.put(Shape::Copy128, 0, 0, [from, 0, to, 0], 0, None);
        }
    }

    fn const64(&mut self, imm: i64, to: i32) {
        match imm32(imm) {
            Some(small) => self.put(Shape::Const32, 0, 0, [0, 0, to, 0], i64::from(small) ^ self.const_canary, None),
            None => {
                let a = usize::from(self.keep != Some(to));
                self.put(Shape::Const64, a, 0, [0, 0, to, 0], imm, None);
            }
        }
    }
}

struct Function<'a> {
    module: &'a Module,
    body: &'a Body,
    signature: &'a Signature,
    features: u64,
    frame: Frame,
    sret: Option<Value>,
    next: Option<Block>,
    has_alias: bool,
    slots: Vec<i32>,
}

impl Function<'_> {
    #[inline]
    fn resolve(&self, value: Value) -> Value {
        if self.has_alias { self.body.resolve(value) } else { value }
    }

    #[inline]
    fn slot(&self, value: Value) -> i32 {
        self.slots[value.index()]
    }

    #[inline]
    fn v(&self, value: Value) -> i32 {
        self.slot(self.resolve(value))
    }

    #[inline]
    fn ty(&self, value: Value) -> Type {
        self.body.value_type(value)
    }

    fn edge(&self, e: &mut Emitter, call: BlockCall, skip: usize, fall: bool) {
        let data = self.body.block_call(call);
        let params = &self.body.blocks[data.block.index()].params[skip..];
        let args = self.body.list(data.args);
        let cyclic = args.iter().enumerate().any(|(j, arg)| {
            let r = self.resolve(*arg);
            let slot_a = if matches!(e.def_of(r), Def::None) { self.slot(r) } else { 0 };
            params.iter().enumerate().any(|(i, p)| {
                if *p == r {
                    i != j
                } else {
                    i != j && slot_a != 0 && slot_a == self.slot(*p)
                }
            })
        });
        if cyclic {
            let mut offset = 0i64;
            for arg in args {
                if is_wide(self.ty(*arg)) {
                    offset += 2;
                    e.copy128(self.v(*arg), -(self.frame.scratch + 8 * offset) as i32);
                } else {
                    offset += 1;
                    self.move_value(e, *arg, -(self.frame.scratch + 8 * offset) as i32);
                }
            }
            let mut offset = 0i64;
            for param in params {
                if is_wide(self.ty(*param)) {
                    offset += 2;
                    e.copy128(-(self.frame.scratch + 8 * offset) as i32, self.slot(*param));
                } else {
                    offset += 1;
                    e.copy(-(self.frame.scratch + 8 * offset) as i32, self.slot(*param));
                }
            }
        } else {
            let first = if args.len() >= 2
                && let Some(rax_slot) = e.rax
            {
                params.iter().zip(args).position(|(param, arg)| {
                    !is_wide(self.ty(*param))
                        && matches!(self.def(e, *arg), Def::None)
                        && self.v(*arg) == rax_slot
                        && self.slot(*param) != rax_slot
                })
            } else {
                None
            };
            if let Some(k) = first {
                self.move_value(e, args[k], self.slot(params[k]));
            }
            for (idx, (param, arg)) in params.iter().zip(args).enumerate() {
                if first == Some(idx) {
                    continue;
                }
                if is_wide(self.ty(*param)) {
                    e.copy128(self.v(*arg), self.slot(*param));
                } else {
                    self.move_value(e, *arg, self.slot(*param));
                }
            }
        }
        if fall {
            e.reg_cache_dirty = 0;
            if !e.careless {
                e.pending = None;
            }
        }
        if !fall || Some(data.block) != self.next {
            if !e.track_branches {
                let target_off = e.block_offsets[data.block.index()];
                if target_off != u32::MAX {
                    e.settle();
                    let delta = i64::from(target_off) - (e.code.len() as i64 + 2);
                    if let Ok(rel8) = i8::try_from(delta) {
                        e.code.extend_from_slice(&[0xeb, rel8 as u8]);
                        e.rax = None;
                        e.zf_slot = None;
                        e.rcx_imm = None;
                        e.clear_volatile_cache();
                        return;
                    }
                }
            }
            let at = e.jump(None);
            e.branch_to_block(at, data.block);
        }
    }

    #[inline]
    fn def(&self, e: &Emitter, value: Value) -> Def {
        e.def_of(self.resolve(value))
    }

    fn materialize(&self, e: &mut Emitter, value: Value) {
        let value = self.resolve(value);
        if e.stored[value.index()] == e.epoch {
            return;
        }
        match e.def_of(value) {
            Def::None => return,
            def => {
                let to = self.slot(value);
                assert!(to != 0, "materialized deferred value without stack slot");
                self.put_def(e, def, to);
            }
        }
        e.stored[value.index()] = e.epoch;
    }

    fn put_def(&self, e: &mut Emitter, def: Def, to: i32) {
        match def {
            Def::Const(imm) => e.const64(imm, to),
            Def::Stack(disp) => e.put(Shape::StackAddr, 0, 0, [disp, 0, to, 0], 0, None),
            Def::Add(base, delta) => {
                self.materialize(e, base);
                let base_slot = self.slot(base);
                if e.rax != Some(base_slot)
                    && let Some(reg) = self.reg_of(e, base)
                {
                    e.put(Shape::LoadRaxFromReg, reg, 0, [base_slot, 0, 0, 0], 0, None);
                }
                let shape = if i8::try_from(delta).is_ok() {
                    Shape::BinImm8
                } else {
                    Shape::BinImm
                };
                e.put(shape, 0, 1, [base_slot, 0, to, 0], i64::from(delta), None);
            }
            Def::Scaled(idx, shift) => {
                self.materialize(e, idx);
                let from = self.v(idx);
                if e.rax != Some(from)
                    && let Some(reg) = self.reg_of(e, idx)
                {
                    e.put(Shape::LoadRaxFromReg, reg, 0, [from, 0, 0, 0], 0, None);
                }
                if shift == 0 {
                    e.put(Shape::Copy, 0, 0, [from, 0, to, 0], 0, None);
                } else {
                    e.put(Shape::ShiftImm, 0, 3, [from, 0, to, 0], i64::from(shift), None);
                }
            }
            Def::Indexed(base, idx, shift, delta) => {
                self.materialize(e, base);
                self.materialize(e, idx);
                let bslot = self.v(base);
                let islot = self.v(idx);
                if e.rax != Some(islot)
                    && let Some(ireg) = self.reg_of(e, idx)
                {
                    e.put(Shape::LoadRaxFromReg, ireg, 0, [islot, 0, 0, 0], 0, None);
                }
                if shift != 0 {
                    e.put(Shape::ShiftImm, 0, 3, [islot, 0, to, 0], i64::from(shift), None);
                    if let Some(breg) = self.reg_of(e, base) {
                        e.put(Shape::BinReg, 0, breg, [to, 0, to, 0], 0, None);
                    } else {
                        e.put(Shape::Bin, 0, 1, [to, bslot, to, 0], 0, None);
                    }
                } else if let Some(breg) = self.reg_of(e, base) {
                    if e.rax != Some(islot) {
                        e.put(Shape::LoadRax, 0, 3, [islot, 0, 0, 0], 0, None);
                    }
                    e.put(Shape::BinReg, 0, breg, [islot, 0, to, 0], 0, None);
                } else {
                    e.put(Shape::Bin, 0, 1, [islot, bslot, to, 0], 0, None);
                }
                if delta != 0 {
                    let shape = if i8::try_from(delta).is_ok() {
                        Shape::BinImm8
                    } else {
                        Shape::BinImm
                    };
                    e.put(shape, 0, 1, [to, 0, to, 0], i64::from(delta), None);
                }
            }
            Def::None => unreachable!("only deferred values are put"),
        }
    }

    #[inline]
    fn try_fuse_load_bin(&self, e: &mut Emitter, load_inst: Inst, bin_inst: Inst, serial: u32) -> bool {
        let InstData::Load { ty, offset, addr, .. } = self.body.insts[load_inst.index()] else {
            return false;
        };
        if !matches!(ty, Type::I64 | Type::Ptr) {
            return false;
        }
        let [lv] = self.body.inst_results(load_inst) else {
            return false;
        };
        let lv = *lv;
        if e.uses[lv.index()] != 1
            || e.shared[lv.index()] == serial
            || e.def_stamps[lv.index()] == serial
            || e.forwarded_stamps.get(lv.index()).copied() == Some(serial)
        {
            return false;
        }
        let InstData::Binary { op, args } = self.body.insts[bin_inst.index()] else {
            return false;
        };
        let Some(op_idx) = (match op {
            BinaryOp::Iadd => Some(0usize),
            BinaryOp::Isub => Some(1),
            BinaryOp::Band => Some(2),
            BinaryOp::Bor => Some(3),
            BinaryOp::Bxor => Some(4),
            BinaryOp::Imul => Some(5),
            _ => None,
        }) else {
            return false;
        };
        if !matches!(self.ty(args[0]), Type::I64 | Type::Ptr) {
            return false;
        }
        let [bv] = self.body.inst_results(bin_inst) else {
            return false;
        };
        let bv = *bv;
        if e.def_stamps[bv.index()] == serial {
            return false;
        }
        let bin_slot = self.slot(bv);
        if !is_home_disp(bin_slot) {
            return false;
        }
        let commutative = matches!(
            op,
            BinaryOp::Iadd | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
        );
        let rx = self.resolve(args[0]);
        let ry = self.resolve(args[1]);
        let other = if ry == lv && rx != lv {
            rx
        } else if commutative && rx == lv && ry != lv {
            ry
        } else {
            return false;
        };
        if e.def_of(other) != Def::None || self.v(other) != bin_slot {
            return false;
        }
        let h = home_idx_of(bin_slot);
        match self.addr_scalar(e, addr, offset) {
            AddrScalar::Base(base, off) => {
                if e.def_of(base) != Def::None {
                    return false;
                }
                let Some(breg) = self.reg_of(e, base) else {
                    return false;
                };
                let shape = if off == 0 { Shape::HomeLoadBin0 } else { Shape::HomeLoadBin };
                e.put(shape, op_idx * 5 + h, breg, [0, 0, 0, off], 0, None);
                true
            }
            AddrScalar::Indexed(base, idx, 3, off) => {
                let sib_op = match op_idx {
                    0 => 0usize,
                    1 => 1,
                    4 => 2,
                    _ => return false,
                };
                if e.def_of(base) != Def::None || e.def_of(idx) != Def::None {
                    return false;
                }
                let bs = self.v(base);
                let is = self.v(idx);
                if !is_home_disp(bs) || !is_home_disp(is) {
                    return false;
                }
                let bh = home_idx_of(bs);
                let ih = home_idx_of(is);
                let shape = if off == 0 { Shape::HomeLoadSibBin0 } else { Shape::HomeLoadSibBin };
                e.put(shape, h * 5 + ih, bh * 3 + sib_op, [0, 0, 0, off], 0, None);
                true
            }
            AddrScalar::Slot(slot_disp) => {
                if is_home_disp(slot_disp) {
                    return false;
                }
                e.put(Shape::HomeBinSlot, op_idx * 5 + h, 0, [slot_disp, 0, 0, 0], 0, None);
                true
            }
            _ => false,
        }
    }

    fn reg_of(&self, e: &Emitter, value: Value) -> Option<usize> {
        let disp = self.v(value);
        if is_home_disp(disp) {
            Some(6 + home_idx_of(disp))
        } else {
            e.find_cached_reg(disp)
        }
    }

    fn move_value(&self, e: &mut Emitter, value: Value, to: i32) {
        match self.def(e, value) {
            Def::None => e.copy(self.v(value), to),
            def => self.put_def(e, def, to),
        }
    }

    fn addr(&self, e: &mut Emitter, value: Value, offset: i32) -> Addr {
        let mut value = self.resolve(value);
        let mut offset = i64::from(offset);
        for _ in 0..ADDR_CHAIN_MAX {
            match e.def_of(value) {
                Def::Stack(disp) => {
                    if let Ok(total) = i32::try_from(offset + i64::from(disp)) {
                        return Addr::Slot(total);
                    }
                    break;
                }
                Def::Add(base, delta) if i32::try_from(offset + i64::from(delta)).is_ok() => {
                    offset += i64::from(delta);
                    value = base;
                }
                _ => break,
            }
        }
        self.materialize(e, value);
        Addr::Base(value, offset as i32)
    }

    fn addr_scalar(&self, e: &mut Emitter, value: Value, offset: i32) -> AddrScalar {
        let mut value = self.resolve(value);
        let mut offset = i64::from(offset);
        for _ in 0..ADDR_CHAIN_MAX {
            match e.def_of(value) {
                Def::Stack(disp) => {
                    if let Ok(total) = i32::try_from(offset + i64::from(disp)) {
                        return AddrScalar::Slot(total);
                    }
                    break;
                }
                Def::Add(base, delta) if i32::try_from(offset + i64::from(delta)).is_ok() => {
                    offset += i64::from(delta);
                    value = base;
                }
                Def::Indexed(base, idx, shift, delta) if i32::try_from(offset + i64::from(delta)).is_ok() => {
                    return AddrScalar::Indexed(self.resolve(base), self.resolve(idx), shift, (offset + i64::from(delta)) as i32);
                }
                _ => break,
            }
        }
        self.materialize(e, value);
        AddrScalar::Base(value, offset as i32)
    }

    fn small_len(&self, e: &Emitter, len: Value) -> Option<usize> {
        match self.def(e, len) {
            Def::Const(bytes) if (1..=SMALL_COPY_BYTES_MAX).contains(&bytes) => Some(bytes as usize),
            _ => None,
        }
    }

    fn bin_imm(&self, e: &Emitter, op: BinaryOp, args: [Value; 2]) -> Option<(usize, i64, Value)> {
        let (index, commutative) = match op {
            BinaryOp::Iadd => (0, true),
            BinaryOp::Isub => (1, false),
            BinaryOp::Band => (2, true),
            BinaryOp::Bor => (3, true),
            BinaryOp::Bxor => (4, true),
            BinaryOp::Imul => (5, true),
            _ => return None,
        };
        if let Def::Const(imm) = self.def(e, args[1])
            && let Some(small) = imm32(imm)
        {
            return Some((index, i64::from(small), args[0]));
        }
        if commutative
            && let Def::Const(imm) = self.def(e, args[0])
            && let Some(small) = imm32(imm)
        {
            return Some((index, i64::from(small), args[1]));
        }
        None
    }

    fn bin_imm64(&self, e: &Emitter, op: BinaryOp, args: [Value; 2]) -> Option<(usize, i64, Value)> {
        if !matches!(self.ty(args[0]), Type::I64 | Type::Ptr) {
            return None;
        }
        let (index, commutative) = match op {
            BinaryOp::Iadd => (0, true),
            BinaryOp::Isub => (1, false),
            BinaryOp::Band => (2, true),
            BinaryOp::Bor => (3, true),
            BinaryOp::Bxor => (4, true),
            BinaryOp::Imul => (5, true),
            _ => return None,
        };
        if let Def::Const(imm) = self.def(e, args[1])
            && imm32(imm).is_none()
        {
            return Some((index, imm, args[0]));
        }
        if commutative
            && let Def::Const(imm) = self.def(e, args[0])
            && imm32(imm).is_none()
        {
            return Some((index, imm, args[1]));
        }
        None
    }

    fn icmp_order(&self, e: &Emitter, cond: IntCC, args: [Value; 2]) -> (IntCC, [Value; 2]) {
        let constant = |value: Value| matches!(self.def(e, value), Def::Const(_));
        if constant(args[0]) && !constant(args[1]) {
            (swap_cond(cond), [args[1], args[0]])
        } else {
            (cond, args)
        }
    }

    fn cmp_imm(&self, e: &Emitter, w: usize, cond: usize, value: Value) -> Option<i64> {
        let Def::Const(imm) = self.def(e, value) else { return None };
        let signed = (2..6).contains(&cond);
        let adjusted = match (w, signed) {
            (0, false) => imm & 0xff,
            (1, false) => imm & 0xffff,
            _ => imm,
        };
        imm32(adjusted).map(i64::from)
    }

    fn overflow_imm(&self, e: &Emitter, op: OverflowOp, args: [Value; 2], result: i32, flag_slot: i32) -> Option<(usize, i64, Value)> {
        if e.const_canary != 0 || is_home_disp(result) || is_home_disp(flag_slot) || self.ty(args[0]) == Type::I128 {
            return None;
        }
        let (index, commutative) = match op {
            OverflowOp::Uadd => (0, true),
            OverflowOp::Sadd => (1, true),
            OverflowOp::Usub => (2, false),
            OverflowOp::Ssub => (3, false),
            _ => return None,
        };
        if let Def::Const(imm) = self.def(e, args[1])
            && let Some(small) = imm32(imm)
            && !is_home_disp(self.v(args[0]))
        {
            return Some((index, i64::from(small), args[0]));
        }
        if commutative
            && let Def::Const(imm) = self.def(e, args[0])
            && let Some(small) = imm32(imm)
            && !is_home_disp(self.v(args[1]))
        {
            return Some((index, i64::from(small), args[1]));
        }
        None
    }

    fn udiv_urem_pow2(&self, e: &Emitter, op: BinaryOp, args: [Value; 2], result: i32) -> Option<u64> {
        if e.const_canary != 0 || is_home_disp(result) || self.ty(args[0]) == Type::I128 {
            return None;
        }
        let Def::Const(imm) = self.def(e, args[1]) else {
            return None;
        };
        let u = (imm as u64) & (self.ty(args[0]).mask() as u64);
        if u > 0 && u.is_power_of_two() && (op == BinaryOp::Udiv || imm32((u - 1) as i64).is_some()) {
            Some(u)
        } else {
            None
        }
    }

    fn prepare(&self, e: &mut Emitter, inst: Inst) -> Result<()> {
        if !e.debug_mode && e.elided_store_stamps.get(inst.index()).copied() == Some(e.serial) {
            return Ok(());
        }
        let data = self.body.insts[inst.index()];
        let immediate = match data {
            InstData::Binary {
                op: BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr,
                args,
            } if self.ty(args[0]) != Type::I128 && matches!(self.def(e, args[1]), Def::Const(_)) => Some(args[0]),
            InstData::Binary {
                op: op @ (BinaryOp::Udiv | BinaryOp::Urem),
                args,
            } if self
                .body
                .inst_results(inst)
                .first()
                .is_some_and(|r| self.udiv_urem_pow2(e, op, args, self.slot(*r)).is_some()) =>
            {
                Some(args[0])
            }
            InstData::Binary { op, args } if self.ty(args[0]) != Type::I128 => self
                .bin_imm(e, op, args)
                .or_else(|| self.bin_imm64(e, op, args))
                .map(|(_, _, first)| first),
            InstData::Overflow { op, args } if self.ty(args[0]) != Type::I128 => {
                let results = self.body.inst_results(inst);
                self.overflow_imm(e, op, args, self.slot(results[0]), self.slot(results[1]))
                    .map(|(_, _, first)| first)
            }
            InstData::Icmp { cond, args } if self.ty(args[0]) != Type::I128 => {
                let w = width(self.ty(args[0]))?;
                let (cond, args) = self.icmp_order(e, cond, args);
                self.cmp_imm(e, w, cond_index(cond), args[1]).map(|_| args[0])
            }
            _ => None,
        };
        if let Some(first) = immediate {
            self.materialize(e, first);
            return Ok(());
        }
        let mut operands: [Option<Value>; 3] = [None; 3];
        match data {
            InstData::Jump { .. } => return Ok(()),
            InstData::Brif { cond, .. } => operands[0] = Some(cond),
            InstData::Switch { arg, .. } => operands[0] = Some(arg),
            InstData::Load { .. } => {}
            InstData::Store { offset, args, .. } => {
                let skip_add = matches!(
                    (self.addr(e, args[1], offset), self.def(e, args[0])),
                    (Addr::Slot(disp), Def::Add(base, _))
                        if e.home_for_slot_disp(disp).is_some_and(|h| self.v(base) == home_disp(h))
                );
                if !skip_add && !is_wide(self.ty(args[0])) && !matches!(self.def(e, args[0]), Def::Const(imm) if imm32(imm).is_some()) {
                    operands[1] = Some(args[0]);
                }
            }
            InstData::Binary { .. }
                if self.body.inst_results(inst).len() == 1
                    && matches!(
                        e.def_of(self.body.inst_results(inst)[0]),
                        Def::Add(..) | Def::Scaled(..) | Def::Indexed(..)
                    ) =>
            {
                return Ok(());
            }
            InstData::Call { args, .. } | InstData::Invoke { args, .. } | InstData::Return { args } => {
                let _ = args;
                return Ok(());
            }
            InstData::Memcpy { args } | InstData::Memset { args } if e.debug_mode || self.small_len(e, args[2]).is_none() => {
                return Ok(());
            }
            InstData::Memmove { .. } => {
                return Ok(());
            }
            _ => {
                self.body.for_each_arg(inst, |value| self.materialize(e, value));
                return Ok(());
            }
        }
        for value in operands.into_iter().flatten() {
            self.materialize(e, value);
        }
        Ok(())
    }

    fn has_args(&self, call: BlockCall) -> bool {
        !self.body.block_call_args(call).is_empty()
    }

    fn branch(&self, e: &mut Emitter, cond: u8, call: BlockCall) -> Option<(u32, BlockCall)> {
        if !e.track_branches && !self.has_args(call) {
            let target = self.body.block_call(call).block;
            let target_off = e.block_offsets[target.index()];
            if target_off != u32::MAX {
                e.settle();
                let delta = i64::from(target_off) - (e.code.len() as i64 + 2);
                if let Ok(rel8) = i8::try_from(delta) {
                    e.code.extend_from_slice(&[0x70 + cond, rel8 as u8]);
                    return None;
                }
            }
        }
        let at = e.jump(Some(cond));
        if self.has_args(call) {
            Some((at, call))
        } else {
            e.branch_to_block(at, self.body.block_call(call).block);
            None
        }
    }

    fn symbol_local(&self, target: SymbolRef) -> bool {
        let (linkage, visibility, defined) = match target {
            SymbolRef::Func(func) => {
                let function = self.module.func(func);
                (function.linkage, function.visibility, function.body.is_some())
            }
            SymbolRef::Data(data) => {
                let object = self.module.data(data);
                (object.linkage, object.visibility, object.init.is_some())
            }
        };
        defined && (linkage == Linkage::Local || visibility == Visibility::Hidden)
    }

    fn address(&self, e: &mut Emitter, target: SymbolRef, offset: i32, result: i32) {
        if self.symbol_local(target) {
            e.put(
                Shape::SymbolLocal,
                0,
                0,
                [0, 0, result, 0],
                0,
                Some((RelocTarget::Symbol(target), i64::from(offset))),
            );
        } else {
            e.put(
                Shape::SymbolGot,
                usize::from(offset != 0),
                0,
                [0, 0, result, 0],
                i64::from(offset),
                Some((RelocTarget::Symbol(target), 0)),
            );
        }
    }

    fn load_reg_arg(&self, e: &mut Emitter, reg: usize, value: Value, param_kind: ParamKind) -> Result<()> {
        let ty = self.ty(value);
        let kind = extend_kind(param_kind, ty)?;
        match self.def(e, value) {
            Def::Const(imm) => {
                let adjusted = extend_const(param_kind, ty, imm);
                let adjusted = if imm32(adjusted).is_some() {
                    adjusted ^ e.const_canary
                } else {
                    adjusted
                };
                if adjusted == 0 {
                    e.put(Shape::ArgImm, reg, 0, [0; 4], 0, None);
                } else if (0..=i64::from(u32::MAX)).contains(&adjusted) {
                    e.put(Shape::ArgImm, reg, 1, [0; 4], adjusted, None);
                } else if imm32(adjusted).is_some() {
                    e.put(Shape::ArgImm, reg, 2, [0; 4], adjusted, None);
                } else {
                    e.put(Shape::ArgImm, reg, 3, [0; 4], adjusted, None);
                }
                return Ok(());
            }
            Def::Stack(disp) => {
                e.put(Shape::ArgStackAddr, reg, 0, [disp, 0, 0, 0], 0, None);
                return Ok(());
            }
            Def::Add(..) | Def::Scaled(..) | Def::Indexed(..) => {
                self.materialize(e, value);
            }
            Def::None => {}
        }
        let from = self.v(value);
        if e.rax == Some(from) && (kind == 3 || e.debug_mode) {
            if e.pending == Some(from) {
                e.pending = None;
            }
            if reg == REG_RAX && kind == 3 {
                return Ok(());
            }
            if e.debug_mode {
                let ci = match reg {
                    2 => Some(3),
                    4 => Some(0),
                    5 => Some(1),
                    _ => None,
                };
                if let Some(ci) = ci {
                    e.flush_cache_slot(ci);
                    e.reg_cache[ci] = None;
                    e.reg_cache_mask &= !(1u8 << ci);
                    e.reg_cache_dirty &= !(1u8 << ci);
                }
                fast_x86::emit_arg_from_rax_kind(&mut e.code, reg, kind);
                if reg == 3 {
                    e.rcx_imm = None;
                }
                if reg == REG_RAX {
                    e.rax = None;
                }
                return Ok(());
            }
            e.put(Shape::ArgFromRax, reg, 0, [0; 4], 0, None);
            return Ok(());
        }
        if kind == 3 {
            let sreg = if is_home_disp(from) {
                Some(6 + home_idx_of(from))
            } else {
                e.find_cached_reg(from)
            };
            if let Some(sreg) = sreg {
                if reg == REG_RAX {
                    e.put(Shape::LoadRaxFromReg, sreg, 0, [from, 0, 0, 0], 0, None);
                } else if (reg == 2 && sreg == 3) || (reg == 4 && sreg == 0) || (reg == 5 && sreg == 1) {
                    if e.reg_cache_dirty & (1u8 << sreg) != 0 {
                        e.flush_cache_slot(sreg);
                    }
                    e.reg_cache[sreg] = None;
                    e.reg_cache_mask &= !(1u8 << sreg);
                } else {
                    e.put(Shape::ArgFromRax, reg, sreg + 1, [0; 4], 0, None);
                }
                return Ok(());
            }
        }
        e.put(Shape::ArgLoad, reg, kind, [from, 0, 0, 0], 0, None);
        Ok(())
    }

    fn call(&self, e: &mut Emitter, inst: Inst, callee: Callee, args: &[Value], pad: u32) -> Result<()> {
        let sig = match callee {
            Callee::Direct(func) => &self.module.func(func).sig,
            Callee::Indirect(sig) => self.module.sig(sig),
        };
        signature_supported(sig)?;
        let skip = usize::from(matches!(callee, Callee::Indirect(_)));
        let saved_keep = e.keep.take();
        if skip == 1 {
            self.materialize(e, args[0]);
        }
        let mut locs = std::mem::take(&mut e.locs);
        let stack = classify(&sig.params, INT_ARG_REGS, FLOAT_ARG_REGS, &mut locs);
        e.outgoing = e.outgoing.max(stack);
        for pass in 0..2 {
            for ((arg, param), loc) in args[skip..].iter().zip(&sig.params).zip(&locs) {
                match (*loc, pass) {
                    (Loc::StackPair(k) | Loc::StackVector(k), 0) => {
                        self.materialize(e, *arg);
                        let from = self.v(*arg);
                        e.put(Shape::RspStore128, 0, 0, [from, 0, 8 * k as i32, 0], 0, None);
                    }
                    (Loc::Stack(k), 0) => {
                        if let Def::Const(imm) = self.def(e, *arg) {
                            let adjusted = extend_const(param.kind, self.ty(*arg), imm);
                            if let Some(small) = imm32(adjusted) {
                                e.put(
                                    Shape::RspStoreImm,
                                    0,
                                    0,
                                    [0, 0, 8 * k as i32, 0],
                                    i64::from(small) ^ e.const_canary,
                                    None,
                                );
                                continue;
                            }
                        }
                        self.load_reg_arg(e, REG_RAX, *arg, param.kind)?;
                        e.put(Shape::RspStore, 0, 0, [0, 0, 8 * k as i32, 0], 0, None);
                    }
                    (Loc::ByVal { offset, size }, 0) => {
                        if size > 0 {
                            self.load_reg_arg(e, 1, *arg, ParamKind::Plain)?;
                            e.put(Shape::ByValCopy, 0, 0, [0, 0, 8 * offset as i32, 0], i64::from(size), None);
                        }
                    }
                    (Loc::IntPair(..) | Loc::Float(_) | Loc::Vector(_), 0) => {
                        self.materialize(e, *arg);
                    }
                    (Loc::Int(_), 0) => {
                        if matches!(self.def(e, *arg), Def::Add(..) | Def::Scaled(..) | Def::Indexed(..)) {
                            self.materialize(e, *arg);
                        }
                    }
                    (Loc::IntPair(r0, r1), 1) => {
                        let from = self.v(*arg);
                        e.put(Shape::ArgLoad, r0, 3, [from, 0, 0, 0], 0, None);
                        e.put(Shape::ArgLoad, r1, 3, [from + 8, 0, 0, 0], 0, None);
                    }
                    (Loc::Int(r), 1) => {
                        self.load_reg_arg(e, r, *arg, param.kind)?;
                    }
                    (Loc::Float(x), 1) => {
                        e.put(Shape::FloatLoad, x, 0, [self.v(*arg), 0, 0, 0], 0, None);
                    }
                    (Loc::Vector(x), 1) => {
                        e.put(Shape::VecLoad, x, 0, [self.v(*arg), 0, 0, 0], 0, None);
                    }
                    _ => {}
                }
            }
        }
        if sig.variadic.is_some() {
            let vec_regs = locs.iter().filter(|loc| matches!(loc, Loc::Float(_) | Loc::Vector(_))).count();
            e.put(Shape::SetAl, vec_regs, 0, [0; 4], 0, None);
        }
        classify(&sig.returns, RETURNS_MAX, RETURNS_MAX, &mut locs);
        let inst_results = self.body.inst_results(inst);
        if pad == u32::MAX
            && let Callee::Direct(func) = callee
            && inst_results.len() == 1
            && locs.len() == 1
            && matches!(locs[0], Loc::Int(0))
        {
            let dst = self.slot(inst_results[0]);
            if !is_home_disp(dst) {
                e.keep = saved_keep;
                let start = e.code.len() as u32;
                e.put(
                    Shape::CallStore,
                    0,
                    0,
                    [0, 0, dst, 0],
                    0,
                    Some((RelocTarget::Symbol(SymbolRef::Func(func)), 0)),
                );
                e.calls.push((start, start + 5, pad));
                e.locs = locs;
                return Ok(());
            }
        }
        let start = e.code.len() as u32;
        match callee {
            Callee::Direct(func) => e.put(Shape::Call, 0, 0, [0; 4], 0, Some((RelocTarget::Symbol(SymbolRef::Func(func)), 0))),
            Callee::Indirect(_) => e.put(Shape::CallIndirect, 0, 0, [self.v(args[0]), 0, 0, 0], 0, None),
        }
        e.calls.push((start, e.code.len() as u32, pad));
        e.keep = saved_keep;
        for (result, loc) in inst_results.iter().zip(&locs) {
            match *loc {
                Loc::Int(r) => e.put(
                    Shape::RegStore,
                    if r == 0 { STORE_RAX } else { STORE_RDX },
                    0,
                    [0, 0, self.slot(*result), 0],
                    0,
                    None,
                ),
                Loc::IntPair(..) => {
                    let dst = self.slot(*result);
                    e.put(Shape::RegStore, STORE_RAX, 0, [0, 0, dst, 0], 0, None);
                    e.put(Shape::RegStore, STORE_RDX, 0, [0, 0, dst + 8, 0], 0, None);
                }
                Loc::Float(x) => e.put(Shape::FloatStore, x, 0, [0, 0, self.slot(*result), 0], 0, None),
                Loc::Vector(x) => e.put(Shape::VecStore, x, 0, [0, 0, self.slot(*result), 0], 0, None),
                Loc::Stack(_) | Loc::StackPair(_) | Loc::StackVector(_) | Loc::ByVal { .. } => {
                    unreachable!("two returns fit registers")
                }
            }
        }
        e.locs = locs;
        Ok(())
    }

    fn libcall(&self, e: &mut Emitter, name: &'static str, args: [Value; 3], set: bool) {
        for arg in &args {
            if matches!(self.def(e, *arg), Def::Add(..) | Def::Scaled(..) | Def::Indexed(..)) {
                self.materialize(e, *arg);
            }
        }
        for (index, arg) in args.iter().enumerate() {
            let param_kind = if set && index == 1 { ParamKind::Zext } else { ParamKind::Plain };
            let _ = self.load_reg_arg(e, index, *arg, param_kind);
        }
        let start = e.code.len() as u32;
        e.put(Shape::Call, 0, 0, [0; 4], 0, Some((RelocTarget::Extern(name), 0)));
        e.calls.push((start, e.code.len() as u32, u32::MAX));
    }

    fn inst(&self, e: &mut Emitter, inst: Inst) -> Result<()> {
        let data = self.body.insts[inst.index()];
        let results = self.body.inst_results(inst);
        let result = results.first().map_or(0, |value| self.slot(*value));
        match data {
            InstData::Iconst {
                ty: Type::I128 | Type::V128,
                imm,
            } => {
                if imm == 0 && e.const_canary == 0 {
                    e.put(Shape::Zero128, 0, 0, [0, 0, result, 0], 0, None);
                } else {
                    e.const64(imm as u64 as i64, result);
                    e.const64((imm >> 64) as u64 as i64, result + 8);
                }
            }
            InstData::Iconst { .. } | InstData::Fconst { .. } => {}
            InstData::Binary { op, args } if op.is_float() => {
                let p = precision(self.ty(args[0]));
                match op {
                    BinaryOp::Fadd => e.put(Shape::Fbin, 0, p, [self.v(args[0]), self.v(args[1]), result, 0], 0, None),
                    BinaryOp::Fsub => e.put(Shape::Fbin, 1, p, [self.v(args[0]), self.v(args[1]), result, 0], 0, None),
                    BinaryOp::Fmul => e.put(Shape::Fbin, 2, p, [self.v(args[0]), self.v(args[1]), result, 0], 0, None),
                    BinaryOp::Fdiv => e.put(Shape::Fbin, 3, p, [self.v(args[0]), self.v(args[1]), result, 0], 0, None),
                    BinaryOp::Fmin => e.put(Shape::Fminmax, 0, p, [self.v(args[0]), self.v(args[1]), result, 0], 0, None),
                    BinaryOp::Fmax => e.put(Shape::Fminmax, 1, p, [self.v(args[0]), self.v(args[1]), result, 0], 0, None),
                    BinaryOp::Fcopysign => e.put(Shape::Fcopysign, 0, p, [self.v(args[0]), self.v(args[1]), result, 0], 0, None),
                    BinaryOp::Frem => {
                        let name = if p == 0 { "fmodf" } else { "fmod" };
                        e.put(Shape::FloatLoad, 0, 0, [self.v(args[0]), 0, 0, 0], 0, None);
                        e.put(Shape::FloatLoad, 1, 0, [self.v(args[1]), 0, 0, 0], 0, None);
                        let start = e.code.len() as u32;
                        e.put(Shape::Call, 0, 0, [0; 4], 0, Some((RelocTarget::Extern(name), 0)));
                        e.calls.push((start, e.code.len() as u32, u32::MAX));
                        e.put(Shape::FloatStore, 0, 0, [0, 0, result, 0], 0, None);
                    }
                    _ => return unsupported("float binary operation"),
                }
            }
            InstData::Fcmp { cond, args } => {
                let p = precision(self.ty(args[0]));
                let index = FloatCC::ALL
                    .iter()
                    .position(|candidate| *candidate == cond)
                    .expect("float condition");
                e.put(Shape::Fcmp, index, p, [self.v(args[0]), self.v(args[1]), result, 0], 0, None);
            }
            InstData::Binary { .. }
                if results.len() == 1 && matches!(e.def_of(results[0]), Def::Add(..) | Def::Scaled(..) | Def::Indexed(..)) => {}
            InstData::Binary { op, args } if self.ty(args[0]) == Type::I128 => {
                let (a, b) = (self.v(args[0]), self.v(args[1]));
                match op {
                    BinaryOp::Iadd => e.put(Shape::WideAddSub, 0, 0, [a, b, result, 0], 0, None),
                    BinaryOp::Isub => e.put(Shape::WideAddSub, 1, 0, [a, b, result, 0], 0, None),
                    BinaryOp::Band => {
                        e.put(Shape::Bin, 2, 1, [a, b, result, 0], 0, None);
                        e.put(Shape::Bin, 2, 1, [a + 8, b + 8, result + 8, 0], 0, None);
                    }
                    BinaryOp::Bor => {
                        e.put(Shape::Bin, 3, 1, [a, b, result, 0], 0, None);
                        e.put(Shape::Bin, 3, 1, [a + 8, b + 8, result + 8, 0], 0, None);
                    }
                    BinaryOp::Bxor => {
                        e.put(Shape::Bin, 4, 1, [a, b, result, 0], 0, None);
                        e.put(Shape::Bin, 4, 1, [a + 8, b + 8, result + 8, 0], 0, None);
                    }
                    BinaryOp::Imul => e.put(Shape::WideMul, 0, 0, [a, b, result, 0], 0, None),
                    BinaryOp::Ishl => e.put(Shape::WideShift, 0, 0, [a, 0, result, b], 0, None),
                    BinaryOp::Ushr => e.put(Shape::WideShift, 1, 0, [a, 0, result, b], 0, None),
                    BinaryOp::Sshr => e.put(Shape::WideShift, 2, 0, [a, 0, result, b], 0, None),
                    BinaryOp::Rotl => e.put(Shape::WideShift, 3, 0, [a, 0, result, b], 0, None),
                    BinaryOp::Rotr => e.put(Shape::WideShift, 4, 0, [a, 0, result, b], 0, None),
                    BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem => {
                        let name = match op {
                            BinaryOp::Udiv => "__udivti3",
                            BinaryOp::Sdiv => "__divti3",
                            BinaryOp::Urem => "__umodti3",
                            _ => "__modti3",
                        };
                        e.put(Shape::ArgLoad, 0, 3, [a, 0, 0, 0], 0, None);
                        e.put(Shape::ArgLoad, 1, 3, [a + 8, 0, 0, 0], 0, None);
                        e.put(Shape::ArgLoad, 2, 3, [b, 0, 0, 0], 0, None);
                        e.put(Shape::ArgLoad, 3, 3, [b + 8, 0, 0, 0], 0, None);
                        let start = e.code.len() as u32;
                        e.put(Shape::Call, 0, 0, [0; 4], 0, Some((RelocTarget::Extern(name), 0)));
                        e.calls.push((start, e.code.len() as u32, u32::MAX));
                        e.put(Shape::RegStore, STORE_RAX, 0, [0, 0, result, 0], 0, None);
                        e.put(Shape::RegStore, STORE_RDX, 0, [0, 0, result + 8, 0], 0, None);
                    }
                    BinaryOp::Umulhi => e.put(Shape::WideMulHi, 0, 0, [a, b, result, 0], 0, None),
                    BinaryOp::Smulhi => e.put(Shape::WideMulHi, 1, 0, [a, b, result, 0], 0, None),
                    _ => return unsupported("128-bit binary operation"),
                }
            }
            InstData::Binary { op, args } if self.bin_imm(e, op, args).is_some() => {
                let (index, imm, first) = self.bin_imm(e, op, args).expect("checked");
                let w = width(self.ty(first))?;
                let first_slot = self.v(first);
                if e.const_canary == 0 && !is_home_disp(result) {
                    let bits = 8u64 << w;
                    if index == 5 && imm == 0 {
                        e.const64(0, result);
                        return Ok(());
                    }
                    if index == 5 && imm == 1 {
                        if w == 3
                            && e.rax != Some(first_slot)
                            && let Some(reg) = e.find_cached_reg(first_slot)
                        {
                            e.put(Shape::LoadRaxFromReg, reg, 0, [first_slot, 0, 0, 0], 0, None);
                        }
                        e.copy(first_slot, result);
                        return Ok(());
                    }
                    if index == 5 && imm > 1 && (imm as u64).is_power_of_two() {
                        let k = (imm as u64).trailing_zeros() as u64;
                        if k < bits {
                            if w == 3
                                && e.rax != Some(first_slot)
                                && let Some(reg) = e.find_cached_reg(first_slot)
                            {
                                e.put(Shape::LoadRaxFromReg, reg, 0, [first_slot, 0, 0, 0], 0, None);
                            }
                            e.put(Shape::ShiftImm, 0, w, [first_slot, 0, result, 0], k as i64, None);
                            return Ok(());
                        }
                    }
                    if matches!(index, 0 | 1 | 3 | 4) && imm == 0 {
                        if w == 3
                            && e.rax != Some(first_slot)
                            && let Some(reg) = e.find_cached_reg(first_slot)
                        {
                            e.put(Shape::LoadRaxFromReg, reg, 0, [first_slot, 0, 0, 0], 0, None);
                        }
                        e.copy(first_slot, result);
                        return Ok(());
                    }
                    if index == 2 && imm == 0 {
                        e.const64(0, result);
                        return Ok(());
                    }
                }
                if w == 3 && is_home_disp(result) {
                    let h = home_idx_of(result);
                    if first_slot == result && index < 5 {
                        let shape = if i8::try_from(imm).is_ok() {
                            Shape::HomeBinImm8
                        } else {
                            Shape::HomeBinImm
                        };
                        e.put(shape, index, h, [0; 4], imm, None);
                        e.zf_slot = Some((result, 3));
                        return Ok(());
                    }
                    if e.rax != Some(first_slot)
                        && let Some(reg) = e.find_cached_reg(first_slot)
                    {
                        e.put(Shape::LoadRaxFromReg, reg, 0, [first_slot, 0, 0, 0], 0, None);
                    }
                    let saved_keep = e.keep.replace(result);
                    let shape = if i8::try_from(imm).is_ok() { Shape::BinImm8 } else { Shape::BinImm };
                    e.put(shape, index, 1, [first_slot, 0, result, 0], imm, None);
                    e.keep = saved_keep;
                    e.pending = None;
                    if index < 5 {
                        e.zf_slot = Some((result, 3));
                    }
                    e.put(Shape::RegMovReg, 6 + h, 11, [0; 4], 0, None);
                    return Ok(());
                }
                if w == 3
                    && e.rax != Some(first_slot)
                    && let Some(reg) = e.find_cached_reg(first_slot)
                {
                    e.put(Shape::LoadRaxFromReg, reg, 0, [first_slot, 0, 0, 0], 0, None);
                }
                if w == 3 && e.rax == Some(first_slot) && e.keep == Some(result) && !is_home_disp(result) && e.reg_cache_dirty == 0 {
                    if let Some(pending) = e.pending.take()
                        && (pending != first_slot || !e.lone)
                    {
                        e.spill(pending);
                    }
                    e.flags = None;
                    e.invalidate_cache_slot(result);
                    if let Ok(imm8) = i8::try_from(imm) {
                        let b = imm8 as u8;
                        match index {
                            0 => e.code.extend_from_slice(&[0x48, 0x83, 0xc0, b]),
                            1 => e.code.extend_from_slice(&[0x48, 0x83, 0xe8, b]),
                            2 => e.code.extend_from_slice(&[0x48, 0x83, 0xe0, b]),
                            3 => e.code.extend_from_slice(&[0x48, 0x83, 0xc8, b]),
                            4 => e.code.extend_from_slice(&[0x48, 0x83, 0xf0, b]),
                            _ => e.code.extend_from_slice(&[0x48, 0x6b, 0xc0, b]),
                        }
                    } else {
                        let b = (imm as i32).to_le_bytes();
                        match index {
                            0 => e.code.extend_from_slice(&[0x48, 0x05, b[0], b[1], b[2], b[3]]),
                            1 => e.code.extend_from_slice(&[0x48, 0x2d, b[0], b[1], b[2], b[3]]),
                            2 => e.code.extend_from_slice(&[0x48, 0x25, b[0], b[1], b[2], b[3]]),
                            3 => e.code.extend_from_slice(&[0x48, 0x0d, b[0], b[1], b[2], b[3]]),
                            4 => e.code.extend_from_slice(&[0x48, 0x35, b[0], b[1], b[2], b[3]]),
                            _ => e.code.extend_from_slice(&[0x48, 0x69, 0xc0, b[0], b[1], b[2], b[3]]),
                        }
                    }
                    e.rax = Some(result);
                    e.pending = Some(result);
                    e.zf_slot = if index < 5 { Some((result, 3)) } else { None };
                    return Ok(());
                }
                let shape = if i8::try_from(imm).is_ok() { Shape::BinImm8 } else { Shape::BinImm };
                e.put(shape, index, usize::from(w == 3), [first_slot, 0, result, 0], imm, None);
                if index < 5 && w >= 2 {
                    e.zf_slot = Some((result, w as u8));
                }
            }
            InstData::Binary { op, args } if self.bin_imm64(e, op, args).is_some() => {
                let (index, imm, first) = self.bin_imm64(e, op, args).expect("checked");
                let first_slot = self.v(first);
                if e.rax != Some(first_slot)
                    && let Some(reg) = e.find_cached_reg(first_slot)
                {
                    e.put(Shape::LoadRaxFromReg, reg, 0, [first_slot, 0, 0, 0], 0, None);
                }
                if e.rax == Some(first_slot) && (is_home_disp(result) || e.keep == Some(result)) && e.reg_cache_dirty == 0 {
                    if let Some(pending) = e.pending.take()
                        && (pending != first_slot || !e.lone)
                    {
                        e.spill(pending);
                    }
                    e.flags = None;
                    e.invalidate_cache_slot(result);
                    if e.rcx_imm != Some(imm as u64) {
                        let b = (imm as u64).to_le_bytes();
                        e.code
                            .extend_from_slice(&[0x48, 0xb9, b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
                        e.rcx_imm = Some(imm as u64);
                    }
                    match index {
                        0 => e.code.extend_from_slice(&[0x48, 0x01, 0xc8]),
                        1 => e.code.extend_from_slice(&[0x48, 0x29, 0xc8]),
                        2 => e.code.extend_from_slice(&[0x48, 0x21, 0xc8]),
                        3 => e.code.extend_from_slice(&[0x48, 0x09, 0xc8]),
                        4 => e.code.extend_from_slice(&[0x48, 0x31, 0xc8]),
                        _ => e.code.extend_from_slice(&[0x48, 0x0f, 0xaf, 0xc1]),
                    }
                    e.rax = Some(result);
                    e.zf_slot = if index < 5 { Some((result, 3)) } else { None };
                    if is_home_disp(result) {
                        let h = home_idx_of(result);
                        e.put(Shape::RegMovReg, 6 + h, 11, [0; 4], 0, None);
                    } else {
                        e.pending = Some(result);
                    }
                    return Ok(());
                }
                if is_home_disp(result) {
                    let h = home_idx_of(result);
                    let saved_keep = e.keep.replace(result);
                    e.put(Shape::BinImm64, index, 0, [first_slot, 0, result, 0], imm, None);
                    e.rcx_imm = Some(imm as u64);
                    e.keep = saved_keep;
                    e.pending = None;
                    if index < 5 {
                        e.zf_slot = Some((result, 3));
                    }
                    e.put(Shape::RegMovReg, 6 + h, 11, [0; 4], 0, None);
                    return Ok(());
                }
                e.put(Shape::BinImm64, index, 0, [first_slot, 0, result, 0], imm, None);
                e.rcx_imm = Some(imm as u64);
                if index < 5 {
                    e.zf_slot = Some((result, 3));
                }
            }
            InstData::Binary {
                op: op @ (BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr),
                args,
            } if matches!(self.def(e, args[1]), Def::Const(_)) => {
                let w = width(self.ty(args[0]))?;
                let Def::Const(raw) = self.def(e, args[1]) else {
                    unreachable!("checked")
                };
                let bits = 8u64 << w;
                let amount = (raw as u64 & self.ty(args[1]).mask() as u64) % bits;
                let index = match op {
                    BinaryOp::Ishl => 0,
                    BinaryOp::Ushr => 1,
                    BinaryOp::Sshr => 2,
                    BinaryOp::Rotl => 3,
                    _ => 4,
                };
                let a_slot = self.v(args[0]);
                if w == 3
                    && e.rax != Some(a_slot)
                    && let Some(reg) = e.find_cached_reg(a_slot)
                {
                    e.put(Shape::LoadRaxFromReg, reg, 0, [a_slot, 0, 0, 0], 0, None);
                }
                if amount == 0 {
                    e.copy(a_slot, result);
                } else if w == 3 && e.rax == Some(a_slot) && e.keep == Some(result) && !is_home_disp(result) && e.reg_cache_dirty == 0 {
                    if let Some(pending) = e.pending.take()
                        && (pending != a_slot || !e.lone)
                    {
                        e.spill(pending);
                    }
                    e.flags = None;
                    e.zf_slot = None;
                    e.invalidate_cache_slot(result);
                    let modrm = match index {
                        0 => 0xe0u8,
                        1 => 0xe8,
                        2 => 0xf8,
                        3 => 0xc0,
                        _ => 0xc8,
                    };
                    e.code.extend_from_slice(&[0x48, 0xc1, modrm, amount as u8]);
                    e.rax = Some(result);
                    e.pending = Some(result);
                } else {
                    e.put(Shape::ShiftImm, index, w, [a_slot, 0, result, 0], amount as i64, None);
                }
            }
            InstData::Binary {
                op: op @ (BinaryOp::Udiv | BinaryOp::Urem),
                args,
            } if self.udiv_urem_pow2(e, op, args, result).is_some() => {
                let w = width(self.ty(args[0]))?;
                let u = self.udiv_urem_pow2(e, op, args, result).expect("checked");
                let a_slot = self.v(args[0]);
                if w == 3
                    && e.rax != Some(a_slot)
                    && let Some(reg) = e.find_cached_reg(a_slot)
                {
                    e.put(Shape::LoadRaxFromReg, reg, 0, [a_slot, 0, 0, 0], 0, None);
                }
                if op == BinaryOp::Udiv {
                    let k = u.trailing_zeros() as i64;
                    if k == 0 {
                        e.copy(a_slot, result);
                    } else {
                        e.put(Shape::ShiftImm, 1, w, [a_slot, 0, result, 0], k, None);
                    }
                } else {
                    let mask = (u - 1) as i64;
                    if mask == 0 {
                        e.const64(0, result);
                    } else {
                        let shape = if i8::try_from(mask).is_ok() {
                            Shape::BinImm8
                        } else {
                            Shape::BinImm
                        };
                        e.put(shape, 2, usize::from(w == 3), [a_slot, 0, result, 0], mask, None);
                    }
                }
            }
            InstData::Binary { op, args } => {
                let w = width(self.ty(args[0]))?;
                let (mut a, mut b) = (self.v(args[0]), self.v(args[1]));
                let commutative = matches!(
                    op,
                    BinaryOp::Iadd | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
                );
                let bin_idx = match op {
                    BinaryOp::Iadd => Some(0),
                    BinaryOp::Isub => Some(1),
                    BinaryOp::Band => Some(2),
                    BinaryOp::Bor => Some(3),
                    BinaryOp::Bxor => Some(4),
                    BinaryOp::Imul => Some(5),
                    _ => None,
                };
                if w == 3
                    && is_home_disp(result)
                    && let Some(idx) = bin_idx
                {
                    let h = home_idx_of(result);
                    if commutative && b == result && a != result {
                        (a, b) = (b, a);
                    }
                    if a == result {
                        if e.rax == Some(b) {
                            if e.pending == Some(b) {
                                e.pending = None;
                            }
                            e.put(Shape::HomeBinReg, idx * 5 + h, 11, [0; 4], 0, None);
                            if idx < 5 {
                                e.zf_slot = Some((result, 3));
                            }
                            return Ok(());
                        }
                        if let Some(rreg) = e.find_cached_reg(b) {
                            e.put(Shape::HomeBinReg, idx * 5 + h, rreg, [0; 4], 0, None);
                            if idx < 5 {
                                e.zf_slot = Some((result, 3));
                            }
                            return Ok(());
                        }
                        if !is_home_disp(b) {
                            e.put(Shape::HomeBinSlot, idx * 5 + h, 0, [b, 0, 0, 0], 0, None);
                            if idx < 5 {
                                e.zf_slot = Some((result, 3));
                            }
                            return Ok(());
                        }
                    }
                    if commutative
                        && a != b
                        && e.rax != Some(a)
                        && (e.rax == Some(b) || (e.find_cached_reg(a).is_some() && e.find_cached_reg(b).is_none()))
                    {
                        (a, b) = (b, a);
                    }
                    if e.rax != Some(a)
                        && let Some(lreg) = e.find_cached_reg(a)
                    {
                        e.put(Shape::LoadRaxFromReg, lreg, 0, [a, 0, 0, 0], 0, None);
                    }
                    let saved_keep = e.keep.replace(result);
                    if let Some(rreg) = e.find_cached_reg(b) {
                        e.put(Shape::BinReg, idx, rreg, [a, 0, result, 0], 0, None);
                    } else {
                        e.put(Shape::Bin, idx, 1, [a, b, result, 0], 0, None);
                    }
                    e.keep = saved_keep;
                    e.pending = None;
                    if idx < 5 {
                        e.zf_slot = Some((result, 3));
                    }
                    e.put(Shape::RegMovReg, 6 + h, 11, [0; 4], 0, None);
                    return Ok(());
                }
                if commutative
                    && a != b
                    && e.rax != Some(a)
                    && (e.rax == Some(b) || (w == 3 && e.find_cached_reg(a).is_some() && e.find_cached_reg(b).is_none()))
                {
                    (a, b) = (b, a);
                }
                if w == 3
                    && let Some(idx) = bin_idx
                {
                    if e.rax != Some(a)
                        && let Some(lreg) = e.find_cached_reg(a)
                    {
                        e.put(Shape::LoadRaxFromReg, lreg, 0, [a, 0, 0, 0], 0, None);
                    }
                    let rreg = if let Some(rreg) = e.find_cached_reg(b) {
                        Some(rreg)
                    } else {
                        let rhs_val = if a == self.v(args[0]) { args[1] } else { args[0] };
                        let rhs_r = self.resolve(rhs_val);
                        if !e.debug_mode && e.uses[rhs_r.index()] >= 3 && e.pending != Some(b) && e.rax != Some(b) {
                            e.load_into_cache(b)
                        } else {
                            None
                        }
                    };
                    if let Some(rreg) = rreg {
                        e.put(Shape::BinReg, idx, rreg, [a, 0, result, 0], 0, None);
                        if idx < 5 {
                            e.zf_slot = Some((result, 3));
                        }
                        return Ok(());
                    }
                }
                let disps = [a, b, result, 0];
                let bin = |index: usize| (Shape::Bin, index, usize::from(w == 3));
                let (shape, x, y) = match op {
                    BinaryOp::Iadd => bin(0),
                    BinaryOp::Isub => bin(1),
                    BinaryOp::Band => bin(2),
                    BinaryOp::Bor => bin(3),
                    BinaryOp::Bxor => bin(4),
                    BinaryOp::Imul => bin(5),
                    BinaryOp::Ishl => (Shape::Shift, 0, w),
                    BinaryOp::Ushr => (Shape::Shift, 1, w),
                    BinaryOp::Sshr => (Shape::Shift, 2, w),
                    BinaryOp::Rotl => (Shape::Shift, 3, w),
                    BinaryOp::Rotr => (Shape::Shift, 4, w),
                    BinaryOp::Udiv => (Shape::Div, 0, w),
                    BinaryOp::Sdiv => (Shape::Div, 1, w),
                    BinaryOp::Urem => (Shape::Div, 2, w),
                    BinaryOp::Srem => (Shape::Div, 3, w),
                    BinaryOp::Umulhi => (Shape::MulHi, 0, w),
                    BinaryOp::Smulhi => (Shape::MulHi, 1, w),
                    _ => return unsupported(data.opcode_name()),
                };
                e.put(shape, x, y, disps, 0, None);
                if shape == Shape::Bin && x < 5 && w >= 2 {
                    e.zf_slot = Some((result, w as u8));
                }
            }
            InstData::Overflow { op, args } if self.ty(args[0]) == Type::I128 => {
                let index = match op {
                    OverflowOp::Uadd => 0,
                    OverflowOp::Sadd => 1,
                    OverflowOp::Usub => 2,
                    OverflowOp::Ssub => 3,
                    OverflowOp::Umul => 4,
                    OverflowOp::Smul => 5,
                };
                e.put(
                    Shape::WideOverflow,
                    index,
                    0,
                    [self.v(args[0]), self.v(args[1]), result, self.slot(results[1])],
                    0,
                    None,
                );
            }
            InstData::Overflow { op, args } => {
                let w = width(self.ty(args[0]))?;
                let flag_slot = self.slot(results[1]);
                let fused = e.fuse == Some(flag_slot);
                if let Some((index, imm, first)) = self.overflow_imm(e, op, args, result, flag_slot) {
                    let first_slot = self.v(first);
                    let only = fused && e.lone;
                    let take = e.rax == Some(first_slot);
                    if let Some(pending) = e.pending.take()
                        && !(take && pending == first_slot)
                    {
                        e.spill(pending);
                    }
                    if !take {
                        e.flush_dirty_if_matches(first_slot);
                    }
                    e.invalidate_cache_slot(result);
                    if !only {
                        e.invalidate_cache_slot(flag_slot);
                    }
                    let use_rsp = e.frameless && !e.rbp_slots;
                    fast_x86::emit_overflow_imm(
                        &mut e.code,
                        use_rsp,
                        e.rsp_bias,
                        index,
                        w,
                        take,
                        only,
                        first_slot,
                        result,
                        flag_slot,
                        imm,
                    );
                    e.rax = Some(result);
                    e.rcx_imm = None;
                    e.zf_slot = None;
                    if fused {
                        let cond = match index {
                            0 | 2 => nanorust_x86_64::Cond::B,
                            _ => nanorust_x86_64::Cond::O,
                        };
                        e.flags = Some(cond.code());
                    }
                } else {
                    let index = match op {
                        OverflowOp::Uadd => 0,
                        OverflowOp::Sadd => 1,
                        OverflowOp::Usub => 2,
                        OverflowOp::Ssub => 3,
                        OverflowOp::Umul => 4,
                        OverflowOp::Smul => 5,
                    };
                    let shape = if fused && e.lone { Shape::OverflowFlags } else { Shape::Overflow };
                    e.put(shape, index, w, [self.v(args[0]), self.v(args[1]), result, flag_slot], 0, None);
                    if fused {
                        let cond = match index {
                            0 | 2 => nanorust_x86_64::Cond::B,
                            _ => nanorust_x86_64::Cond::O,
                        };
                        e.flags = Some(cond.code());
                    }
                }
            }
            InstData::Icmp { cond, args } if self.ty(args[0]) == Type::I128 => {
                let (a, b, index) = match cond {
                    IntCC::Eq => (args[0], args[1], 0),
                    IntCC::Ne => (args[0], args[1], 1),
                    IntCC::Slt => (args[0], args[1], 2),
                    IntCC::Sge => (args[0], args[1], 3),
                    IntCC::Sgt => (args[1], args[0], 2),
                    IntCC::Sle => (args[1], args[0], 3),
                    IntCC::Ult => (args[0], args[1], 4),
                    IntCC::Uge => (args[0], args[1], 5),
                    IntCC::Ugt => (args[1], args[0], 4),
                    IntCC::Ule => (args[1], args[0], 5),
                };
                e.put(Shape::WideIcmp, index, 0, [self.v(a), self.v(b), result, 0], 0, None);
            }
            InstData::Icmp { cond, args } => {
                let w = width(self.ty(args[0]))?;
                let fused = e.fuse == Some(result);
                let (cond, args) = self.icmp_order(e, cond, args);
                let index = cond_index(cond);
                let only = fused && e.lone;
                match self.cmp_imm(e, w, index, args[1]) {
                    Some(imm) => {
                        let lhs = self.v(args[0]);
                        if only {
                            if imm == 0 && w >= 2 && index <= 1 && e.zf_slot == Some((lhs, w as u8)) {
                                e.flags = Some(stencil::CONDS[index].code());
                                return Ok(());
                            }
                            if w == 3 || w == 2 {
                                let lreg = if is_home_disp(lhs) {
                                    Some(6 + home_idx_of(lhs))
                                } else {
                                    e.find_cached_reg(lhs)
                                };
                                if let Some(lreg) = lreg {
                                    let cmp_shape = if w == 3 { Shape::HomeCmpReg } else { Shape::HomeCmp32 };
                                    if imm == 0 && index <= 5 {
                                        e.put(cmp_shape, lreg, 11, [0; 4], 0, None);
                                    } else if i8::try_from(imm).is_ok() {
                                        e.put(cmp_shape, lreg, 12, [0; 4], imm, None);
                                    } else {
                                        e.put(cmp_shape, lreg, 13, [0; 4], imm, None);
                                    }
                                    e.flags = Some(stencil::CONDS[index].code());
                                    return Ok(());
                                }
                            }
                            if imm == 0 && w >= 2 && index <= 5 && e.rax == Some(lhs) {
                                e.put(Shape::Test, 0, w, [lhs, 0, 0, 0], 0, None);
                                e.flags = Some(stencil::CONDS[index].code());
                                return Ok(());
                            }
                        }
                        if w == 3
                            && e.rax != Some(lhs)
                            && let Some(lreg) = e.find_cached_reg(lhs)
                        {
                            e.put(Shape::LoadRaxFromReg, lreg, 0, [lhs, 0, 0, 0], 0, None);
                        }
                        let shape = match (only, i8::try_from(imm).is_ok()) {
                            (true, true) => Shape::IcmpImmFlags8,
                            (true, false) => Shape::IcmpImmFlags,
                            (false, true) => Shape::IcmpImm8,
                            (false, false) => Shape::IcmpImm,
                        };
                        e.put(shape, index, w, [lhs, 0, result, 0], imm, None);
                        if fused {
                            e.flags = Some(stencil::CONDS[index].code());
                        }
                    }
                    None => {
                        let (mut a, mut b, mut index) = (self.v(args[0]), self.v(args[1]), index);
                        if e.rax == Some(b) && a != b {
                            (a, b, index) = (b, a, cond_index(swap_cond(cond)));
                        }
                        if only && (w == 3 || w == 2) {
                            let lreg = if is_home_disp(a) {
                                Some(6 + home_idx_of(a))
                            } else {
                                e.find_cached_reg(a)
                            };
                            let rreg = if is_home_disp(b) {
                                Some(6 + home_idx_of(b))
                            } else {
                                e.find_cached_reg(b)
                            };
                            if let (Some(lreg), Some(rreg)) = (lreg, rreg) {
                                let cmp_shape = if w == 3 { Shape::HomeCmpReg } else { Shape::HomeCmp32 };
                                e.put(cmp_shape, lreg, rreg, [0; 4], 0, None);
                                e.flags = Some(stencil::CONDS[index].code());
                                return Ok(());
                            }
                            if w == 3 {
                                if e.rax != Some(a)
                                    && let Some(lreg) = e.find_cached_reg(a)
                                {
                                    e.put(Shape::LoadRaxFromReg, lreg, 0, [a, 0, 0, 0], 0, None);
                                }
                                if let Some(rreg) = e.find_cached_reg(b) {
                                    e.put(Shape::IcmpRegFlags, index, rreg, [a, 0, result, 0], 0, None);
                                    e.flags = Some(stencil::CONDS[index].code());
                                    return Ok(());
                                }
                            }
                        }
                        if w == 3 && is_home_disp(b) && !is_home_disp(a) {
                            (a, b, index) = (b, a, cond_index(swap_cond(cond)));
                        }
                        if w == 3 && is_home_disp(a) && e.rax != Some(a) {
                            e.put(Shape::LoadRaxFromReg, 6 + home_idx_of(a), 0, [a, 0, 0, 0], 0, None);
                        }
                        let shape = if only { Shape::IcmpFlags } else { Shape::Icmp };
                        e.put(shape, index, w, [a, b, result, 0], 0, None);
                        if fused {
                            e.flags = Some(stencil::CONDS[index].code());
                        }
                    }
                }
            }
            InstData::Select { args } => {
                let w = width(self.ty(args[0]))?;
                if is_wide(self.ty(args[1])) {
                    e.put(
                        Shape::WideSelect,
                        0,
                        w,
                        [self.v(args[1]), self.v(args[2]), result, self.v(args[0])],
                        0,
                        None,
                    );
                } else {
                    width(self.ty(args[1]))?;
                    let cond_slot = self.v(args[0]);
                    let t_slot = self.v(args[1]);
                    let f_slot = self.v(args[2]);
                    if e.debug_mode && e.rax == Some(cond_slot) && cond_slot != t_slot && cond_slot != f_slot {
                        if e.pending == Some(cond_slot) {
                            e.pending = None;
                        }
                        e.flush_dirty_if_matches(t_slot);
                        e.flush_dirty_if_matches(f_slot);
                        e.invalidate_cache_slot(result);
                        let keep = e.keep == Some(result);
                        if keep {
                            e.pending = Some(result);
                        }
                        let use_rsp = e.frameless && !e.rbp_slots;
                        fast_x86::emit_select_cond_rax(&mut e.code, use_rsp, e.rsp_bias, w, t_slot, f_slot, result, keep);
                        e.rax = Some(result);
                        e.flags = None;
                        e.zf_slot = None;
                    } else {
                        e.put(Shape::Select, 0, w, [t_slot, f_slot, result, cond_slot], 0, None);
                    }
                }
            }
            InstData::Unary { op, arg } if self.ty(arg) == Type::I128 => {
                let a = self.v(arg);
                let index = match op {
                    UnaryOp::Ineg => 0,
                    UnaryOp::Bnot => 1,
                    UnaryOp::Bswap => 2,
                    UnaryOp::Clz => 3,
                    UnaryOp::Ctz => 4,
                    UnaryOp::Popcnt => 5,
                    UnaryOp::Bitrev => 6,
                    _ => return unsupported("128-bit unary operation"),
                };
                e.put(Shape::WideUnary, index, 0, [a, 0, result, 0], 0, None);
            }
            InstData::Unary { op, arg } => {
                let w = width(self.ty(arg))?;
                let a = self.v(arg);
                match op {
                    UnaryOp::Ineg => e.put(Shape::Unary, 0, 3, [a, 0, result, 0], 0, None),
                    UnaryOp::Bnot => e.put(Shape::Unary, 1, 3, [a, 0, result, 0], 0, None),
                    UnaryOp::Bswap if w == 0 => e.copy(a, result),
                    UnaryOp::Clz => e.put(Shape::Clz, 0, int_width(self.ty(arg))?, [a, 0, result, 0], 0, None),
                    UnaryOp::Ctz => e.put(Shape::Ctz, 0, int_width(self.ty(arg))?, [a, 0, result, 0], 0, None),
                    UnaryOp::Popcnt => e.put(Shape::Popcnt, 0, int_width(self.ty(arg))?, [a, 0, result, 0], 0, None),
                    UnaryOp::Bitrev => e.put(Shape::Bitrev, 0, int_width(self.ty(arg))?, [a, 0, result, 0], 0, None),
                    UnaryOp::Bswap => e.put(Shape::Unary, 2, w, [a, 0, result, 0], 0, None),
                    UnaryOp::Fneg => e.put(Shape::Fsign, 0, precision(self.ty(arg)), [a, 0, result, 0], 0, None),
                    UnaryOp::Fabs => e.put(Shape::Fsign, 1, precision(self.ty(arg)), [a, 0, result, 0], 0, None),
                    UnaryOp::Sqrt => e.put(Shape::Fcvt, 1, precision(self.ty(arg)), [a, 0, result, 0], 0, None),
                    UnaryOp::Floor | UnaryOp::Ceil | UnaryOp::Ftrunc | UnaryOp::Nearest => {
                        let is_f64 = self.ty(arg) == Type::F64;
                        let name = match (op, is_f64) {
                            (UnaryOp::Floor, false) => "floorf",
                            (UnaryOp::Floor, true) => "floor",
                            (UnaryOp::Ceil, false) => "ceilf",
                            (UnaryOp::Ceil, true) => "ceil",
                            (UnaryOp::Ftrunc, false) => "truncf",
                            (UnaryOp::Ftrunc, true) => "trunc",
                            (_, false) => "roundevenf",
                            (_, true) => "roundeven",
                        };
                        e.put(Shape::FloatLoad, 0, 0, [a, 0, 0, 0], 0, None);
                        let start = e.code.len() as u32;
                        e.put(Shape::Call, 0, 0, [0; 4], 0, Some((RelocTarget::Extern(name), 0)));
                        e.calls.push((start, e.code.len() as u32, u32::MAX));
                        e.put(Shape::FloatStore, 0, 0, [0, 0, result, 0], 0, None);
                    }
                }
            }
            InstData::Cast { op, to, arg } => {
                let from = self.ty(arg);
                let a = self.v(arg);
                if is_wide(to) || is_wide(from) {
                    match op {
                        CastOp::Zext if to == Type::I128 => {
                            let w = width(from)?;
                            if w == 3 {
                                e.copy(a, result);
                            } else {
                                e.put(Shape::Zext, 0, w, [a, 0, result, 0], 0, None);
                            }
                            e.put(Shape::Const32, 0, 0, [0, 0, result + 8, 0], 0, None);
                        }
                        CastOp::Sext if to == Type::I128 => {
                            let w = width(from)?;
                            e.put(Shape::Sext128, 0, w, [a, 0, result, 0], 0, None);
                        }
                        CastOp::Trunc if from == Type::I128 => {
                            width(to)?;
                            e.copy(a, result);
                        }
                        CastOp::Bitcast if is_wide(from) && is_wide(to) => e.copy128(a, result),
                        CastOp::UtoF | CastOp::StoF if from == Type::I128 => {
                            let name = match (op == CastOp::StoF, to == Type::F64) {
                                (false, false) => "__floatuntisf",
                                (false, true) => "__floatuntidf",
                                (true, false) => "__floattisf",
                                (true, true) => "__floattidf",
                            };
                            e.put(Shape::ArgLoad, 0, 3, [a, 0, 0, 0], 0, None);
                            e.put(Shape::ArgLoad, 1, 3, [a + 8, 0, 0, 0], 0, None);
                            let start = e.code.len() as u32;
                            e.put(Shape::Call, 0, 0, [0; 4], 0, Some((RelocTarget::Extern(name), 0)));
                            e.calls.push((start, e.code.len() as u32, u32::MAX));
                            e.put(Shape::FloatStore, 0, 0, [0, 0, result, 0], 0, None);
                        }
                        CastOp::FtoUSat | CastOp::FtoSSat if to == Type::I128 => {
                            let signed = usize::from(op == CastOp::FtoSSat);
                            let is_f64 = usize::from(from == Type::F64);
                            let name = if signed != 0 { "__fixdfti" } else { "__fixunsdfti" };
                            let start = e.code.len() as u32;
                            e.put(
                                Shape::FloatToWideSat,
                                (signed << 1) | is_f64,
                                0,
                                [a, 0, result, 0],
                                0,
                                Some((RelocTarget::Extern(name), 0)),
                            );
                            e.calls.push((start, e.code.len() as u32, u32::MAX));
                        }
                        _ => return unsupported("128-bit float conversion"),
                    }
                } else {
                    width(to)?;
                    let w = width(from)?;
                    match op {
                        CastOp::Zext if e.rax == Some(a) && w < 3 => e.put(Shape::ZextRax, 0, w, [a, 0, result, 0], 0, None),
                        CastOp::Sext if e.rax == Some(a) && w < 3 => e.put(Shape::SextRax, 0, w, [a, 0, result, 0], 0, None),
                        CastOp::Zext => e.put(Shape::Zext, 0, w, [a, 0, result, 0], 0, None),
                        CastOp::Sext => e.put(Shape::Sext, 0, w, [a, 0, result, 0], 0, None),
                        CastOp::Trunc | CastOp::Bitcast => e.copy(a, result),
                        CastOp::Fpromote => e.put(Shape::Fcvt, 0, 0, [a, 0, result, 0], 0, None),
                        CastOp::Fdemote => e.put(Shape::Fcvt, 0, 1, [a, 0, result, 0], 0, None),
                        CastOp::StoF => e.put(Shape::IntToFloat, 4 + w, precision(to), [a, 0, result, 0], 0, None),
                        CastOp::UtoF if w < 3 => e.put(Shape::IntToFloat, w, precision(to), [a, 0, result, 0], 0, None),
                        CastOp::UtoF => e.put(Shape::UtoF64, 0, precision(to), [a, 0, result, 0], 0, None),
                        CastOp::FtoSSat | CastOp::FtoUSat => {
                            let signed = usize::from(op == CastOp::FtoSSat);
                            let src_prec = precision(from);
                            let dst_w = int_width(to)?;
                            e.put(
                                Shape::FloatToIntSat,
                                (signed << 3) | (src_prec << 2) | dst_w,
                                0,
                                [a, 0, result, 0],
                                0,
                                None,
                            );
                        }
                    }
                }
            }
            InstData::Load {
                ty: Type::I128 | Type::V128,
                offset,
                addr,
                ..
            } => match self.addr(e, addr, offset) {
                Addr::Slot(disp) => {
                    e.put(Shape::Copy128, 0, 0, [disp, 0, result, 0], 0, None);
                }
                Addr::Base(base, offset) => {
                    let base_slot = self.slot(base);
                    e.put(Shape::Load128, usize::from(offset == 0), 0, [base_slot, 0, result, offset], 0, None);
                }
            },
            InstData::Load { ty, offset, addr, .. } => {
                if !e.debug_mode && e.forwarded_stamps.get(results[0].index()).copied() == Some(e.serial) {
                    return Ok(());
                }
                let w = width(ty)?;
                match self.addr_scalar(e, addr, offset) {
                    AddrScalar::Slot(disp) => {
                        if let Some(h) = e.home_for_slot_disp(disp) {
                            if e.keep == Some(result) {
                                e.put(Shape::LoadRaxFromReg, 6 + h, 0, [result, 0, 0, 0], 0, None);
                                e.pending = Some(result);
                            } else {
                                e.put(Shape::RegSave, 6 + h, 0, [0, 0, result, 0], 0, None);
                            }
                        } else {
                            e.put(Shape::LoadSlot, 0, w, [disp, 0, result, 0], 0, None);
                        }
                    }
                    AddrScalar::Base(base, offset) => {
                        if let Some(breg) = self.reg_of(e, base) {
                            let a = if offset == 0 { 13 + breg } else { 2 + breg };
                            e.put(Shape::Load, a, w, [0, 0, result, offset], 0, None);
                        } else {
                            e.put(
                                Shape::Load,
                                usize::from(offset == 0),
                                w,
                                [self.slot(base), 0, result, offset],
                                0,
                                None,
                            );
                        }
                    }
                    AddrScalar::Indexed(base, idx, shift, indexed_off) => {
                        self.materialize(e, base);
                        self.materialize(e, idx);
                        let bs = self.v(base);
                        let is = self.v(idx);
                        if is_home_disp(bs) && is_home_disp(is) {
                            let bh = home_idx_of(bs);
                            let ih = home_idx_of(is);
                            let shape = if indexed_off == 0 { Shape::LoadSibReg0 } else { Shape::LoadSibReg };
                            e.put(
                                shape,
                                ih * 5 + bh,
                                ((shift as usize) << 2) | w,
                                [0, 0, result, indexed_off],
                                0,
                                None,
                            );
                        } else if let Some(breg) = self.reg_of(e, base) {
                            if e.rax != Some(is)
                                && let Some(ireg) = self.reg_of(e, idx)
                            {
                                e.put(Shape::LoadRaxFromReg, ireg, 0, [is, 0, 0, 0], 0, None);
                            }
                            let a = if indexed_off == 0 { 16 + breg } else { breg };
                            e.put(
                                Shape::LoadSib,
                                a,
                                ((shift as usize) << 2) | w,
                                [is, 0, result, indexed_off],
                                0,
                                None,
                            );
                        } else {
                            self.materialize(e, addr);
                            e.put(
                                Shape::Load,
                                usize::from(offset == 0),
                                w,
                                [self.slot(addr), 0, result, offset],
                                0,
                                None,
                            );
                        }
                    }
                }
            }
            InstData::Store { offset, args, .. } if is_wide(self.ty(args[0])) => {
                let val = self.v(args[0]);
                match self.addr(e, args[1], offset) {
                    Addr::Slot(disp) => {
                        e.put(Shape::Copy128, 0, 0, [val, 0, disp, 0], 0, None);
                    }
                    Addr::Base(base, offset) => {
                        let base_slot = self.slot(base);
                        e.put(Shape::Store128, usize::from(offset == 0), 0, [base_slot, val, 0, offset], 0, None);
                    }
                }
            }
            InstData::Store { offset, args, .. } => {
                if !e.debug_mode && e.elided_store_stamps.get(inst.index()).copied() == Some(e.serial) {
                    return Ok(());
                }
                let w = width(self.ty(args[0]))?;
                let value = match self.def(e, args[0]) {
                    Def::Const(imm) => imm32(imm),
                    _ => None,
                };
                match (self.addr_scalar(e, args[1], offset), value) {
                    (AddrScalar::Slot(disp), Some(imm)) => {
                        if let Some(h) = e.home_for_slot_disp(disp) {
                            let mode = if imm == 0 {
                                0
                            } else if imm > 0 {
                                1
                            } else {
                                2
                            };
                            e.put(Shape::RegMovImm32, 6 + h, mode, [0; 4], i64::from(imm), None);
                        } else {
                            e.put(Shape::StoreSlotImm, 0, w, [disp, 0, 0, 0], i64::from(imm), None);
                        }
                    }
                    (AddrScalar::Slot(disp), None) => {
                        if let Some(h) = e.home_for_slot_disp(disp) {
                            if let Def::Add(base, delta) = self.def(e, args[0])
                                && self.v(base) == home_disp(h)
                            {
                                let shape = if i8::try_from(delta).is_ok() {
                                    Shape::HomeBinImm8
                                } else {
                                    Shape::HomeBinImm
                                };
                                e.put(shape, 0, h, [0; 4], i64::from(delta), None);
                            } else {
                                let src_slot = self.v(args[0]);
                                if e.rax == Some(src_slot) {
                                    if e.pending == Some(src_slot) {
                                        e.pending = None;
                                    }
                                    e.put(Shape::RegMovReg, 6 + h, 11, [0; 4], 0, None);
                                } else if let Some(reg) = self.reg_of(e, args[0]) {
                                    e.put(Shape::RegMovReg, 6 + h, reg, [0; 4], 0, None);
                                } else {
                                    e.put(Shape::RegLoad, 6 + h, 0, [src_slot, 0, 0, 0], 0, None);
                                }
                            }
                        } else {
                            let src_slot = self.v(args[0]);
                            if w == 3
                                && e.rax != Some(src_slot)
                                && let Some(reg) = self.reg_of(e, args[0])
                            {
                                e.put(Shape::LoadRaxFromReg, reg, 0, [src_slot, 0, 0, 0], 0, None);
                            }
                            e.put(Shape::StoreSlot, 0, w, [disp, src_slot, 0, 0], 0, None);
                        }
                    }
                    (AddrScalar::Base(base, offset), Some(imm)) => {
                        if let Some(breg) = self.reg_of(e, base) {
                            let a = if offset == 0 { 13 + breg } else { 2 + breg };
                            e.put(Shape::StoreImm, a, w, [0, 0, 0, offset], i64::from(imm), None);
                        } else {
                            e.put(
                                Shape::StoreImm,
                                usize::from(offset == 0),
                                w,
                                [self.slot(base), 0, 0, offset],
                                i64::from(imm),
                                None,
                            );
                        }
                    }
                    (AddrScalar::Base(base, offset), None) => {
                        let vs = self.v(args[0]);
                        if let Some(breg) = self.reg_of(e, base) {
                            if e.rax != Some(vs) && is_home_disp(vs) {
                                e.put(Shape::LoadRaxFromReg, 6 + home_idx_of(vs), 0, [vs, 0, 0, 0], 0, None);
                            }
                            let a = if offset == 0 { 13 + breg } else { 2 + breg };
                            e.put(Shape::Store, a, w, [0, vs, 0, offset], 0, None);
                        } else {
                            let base_slot = self.slot(base);
                            if e.debug_mode && e.rax == Some(base_slot) && base_slot != vs && !is_home_disp(vs) {
                                if e.pending == Some(base_slot) {
                                    e.pending = None;
                                }
                                let vreg = e.find_cached_reg(vs);
                                if vreg.is_none() {
                                    e.flush_dirty_if_matches(vs);
                                }
                                let use_rsp = e.frameless && !e.rbp_slots;
                                fast_x86::emit_store_base_rax(&mut e.code, use_rsp, e.rsp_bias, w, vreg, vs, offset);
                                if vreg.is_none() {
                                    e.rcx_imm = None;
                                }
                                e.zf_slot = None;
                            } else {
                                if e.rax != Some(vs) && is_home_disp(vs) {
                                    e.put(Shape::LoadRaxFromReg, 6 + home_idx_of(vs), 0, [vs, 0, 0, 0], 0, None);
                                }
                                e.put(Shape::Store, usize::from(offset == 0), w, [base_slot, vs, 0, offset], 0, None);
                            }
                        }
                    }
                    (AddrScalar::Indexed(base, idx, shift, indexed_off), Some(imm)) => {
                        self.materialize(e, base);
                        self.materialize(e, idx);
                        let bs = self.v(base);
                        let is = self.v(idx);
                        if w >= 2 && is_home_disp(bs) && is_home_disp(is) {
                            let bh = home_idx_of(bs);
                            let ih = home_idx_of(is);
                            let shape = if indexed_off == 0 {
                                Shape::StoreSibImm0
                            } else {
                                Shape::StoreSibImm
                            };
                            e.put(
                                shape,
                                ih * 5 + bh,
                                ((shift as usize) << 2) | w,
                                [0, 0, 0, indexed_off],
                                i64::from(imm),
                                None,
                            );
                        } else {
                            self.materialize(e, args[1]);
                            e.put(
                                Shape::StoreImm,
                                usize::from(offset == 0),
                                w,
                                [self.slot(args[1]), 0, 0, offset],
                                i64::from(imm),
                                None,
                            );
                        }
                    }
                    (AddrScalar::Indexed(base, idx, shift, indexed_off), None) => {
                        self.materialize(e, base);
                        self.materialize(e, idx);
                        let bs = self.v(base);
                        let is = self.v(idx);
                        if is_home_disp(bs) && is_home_disp(is) {
                            let bh = home_idx_of(bs);
                            let ih = home_idx_of(is);
                            let vs = self.v(args[0]);
                            if e.rax != Some(vs) && is_home_disp(vs) {
                                e.put(Shape::LoadRaxFromReg, 6 + home_idx_of(vs), 0, [vs, 0, 0, 0], 0, None);
                            }
                            let shape = if indexed_off == 0 {
                                Shape::StoreSibReg0
                            } else {
                                Shape::StoreSibReg
                            };
                            e.put(shape, ih * 5 + bh, ((shift as usize) << 2) | w, [0, vs, 0, indexed_off], 0, None);
                        } else if let Some(breg) = self.reg_of(e, base)
                            && !is_home_disp(is)
                        {
                            let vs = self.v(args[0]);
                            if e.rax != Some(vs) && is_home_disp(vs) {
                                e.put(Shape::LoadRaxFromReg, 6 + home_idx_of(vs), 0, [vs, 0, 0, 0], 0, None);
                            }
                            let a = if indexed_off == 0 { 16 + breg } else { breg };
                            e.put(Shape::StoreSib, a, ((shift as usize) << 2) | w, [is, vs, 0, indexed_off], 0, None);
                        } else {
                            self.materialize(e, args[1]);
                            let vs = self.v(args[0]);
                            if e.rax != Some(vs) && is_home_disp(vs) {
                                e.put(Shape::LoadRaxFromReg, 6 + home_idx_of(vs), 0, [vs, 0, 0, 0], 0, None);
                            }
                            e.put(
                                Shape::Store,
                                usize::from(offset == 0),
                                w,
                                [self.slot(args[1]), vs, 0, offset],
                                0,
                                None,
                            );
                        }
                    }
                }
            }
            InstData::StackAddr { slot: stack, offset } => {
                let (disp, over) = self.frame.slots[stack.index()];
                if over == 0 && e.def_of(results[0]) != Def::None {
                } else if over == 0 {
                    e.put(Shape::StackAddr, 0, 0, [disp + offset, 0, result, 0], 0, None);
                } else {
                    e.put(Shape::StackAddrAligned, 0, 0, [disp, offset, result, 0], -i64::from(over), None);
                }
            }
            InstData::DataAddr { data, offset } => self.address(e, SymbolRef::Data(data), offset, result),
            InstData::FuncAddr { func } => self.address(e, SymbolRef::Func(func), 0, result),
            InstData::Memcpy { args } if matches!(self.def(e, args[2]), Def::Const(0)) => {}
            InstData::Memcpy { args } if self.small_len(e, args[2]).is_some() => {
                let len = self.small_len(e, args[2]).expect("checked");
                if !e.debug_mode {
                    e.put(
                        Shape::CopySmall,
                        len / 8,
                        len % 8,
                        [self.v(args[0]), self.v(args[1]), 0, 0],
                        0,
                        None,
                    );
                } else {
                    for &arg in &[args[0], args[1]] {
                        if matches!(self.def(e, arg), Def::Add(..) | Def::Scaled(..) | Def::Indexed(..) | Def::Const(_)) {
                            self.materialize(e, arg);
                        }
                    }
                    let dst = match self.def(e, args[0]) {
                        Def::Stack(d) => fast_x86::CopyAddr::Stack(d),
                        _ => {
                            let s = self.v(args[0]);
                            if e.rax == Some(s) {
                                fast_x86::CopyAddr::Rax
                            } else if let Some(r) = e.find_cached_reg(s) {
                                fast_x86::CopyAddr::Reg(r)
                            } else {
                                e.flush_dirty_if_matches(s);
                                fast_x86::CopyAddr::Slot(s)
                            }
                        }
                    };
                    let src = match self.def(e, args[1]) {
                        Def::Stack(d) => fast_x86::CopyAddr::Stack(d),
                        _ => {
                            let s = self.v(args[1]);
                            if e.rax == Some(s) {
                                fast_x86::CopyAddr::Rax
                            } else if let Some(r) = e.find_cached_reg(s) {
                                fast_x86::CopyAddr::Reg(r)
                            } else {
                                e.flush_dirty_if_matches(s);
                                fast_x86::CopyAddr::Slot(s)
                            }
                        }
                    };
                    let used_rax = matches!(dst, fast_x86::CopyAddr::Rax) || matches!(src, fast_x86::CopyAddr::Rax);
                    if let Some(pending) = e.pending.take()
                        && !used_rax
                    {
                        e.spill(pending);
                    }
                    let use_rsp = e.frameless && !e.rbp_slots;
                    fast_x86::emit_memcpy_direct(&mut e.code, use_rsp, e.rsp_bias, dst, src, len);
                    e.rax = None;
                    e.flags = None;
                    e.rcx_imm = None;
                    e.zf_slot = None;
                }
            }
            InstData::Memset { args } if matches!(self.def(e, args[2]), Def::Const(0)) => {}
            InstData::Memset { args } if self.small_len(e, args[2]).is_some() => {
                let len = self.small_len(e, args[2]).expect("checked");
                if !e.debug_mode {
                    if matches!(self.def(e, args[1]), Def::Const(0)) {
                        e.put(Shape::SetZeroSmall, len / 8, len % 8, [self.v(args[0]), 0, 0, 0], 0, None);
                    } else {
                        e.put(Shape::SetSmall, len / 8, len % 8, [self.v(args[0]), self.v(args[1]), 0, 0], 0, None);
                    }
                } else {
                    if matches!(
                        self.def(e, args[0]),
                        Def::Add(..) | Def::Scaled(..) | Def::Indexed(..) | Def::Const(_)
                    ) {
                        self.materialize(e, args[0]);
                    }
                    let val_imm = match self.def(e, args[1]) {
                        Def::Const(v) => Some(v as u8),
                        Def::None => None,
                        _ => {
                            self.materialize(e, args[1]);
                            None
                        }
                    };
                    let dst = match self.def(e, args[0]) {
                        Def::Stack(d) => fast_x86::CopyAddr::Stack(d),
                        _ => {
                            let s = self.v(args[0]);
                            if e.rax == Some(s) {
                                fast_x86::CopyAddr::Rax
                            } else if let Some(r) = e.find_cached_reg(s) {
                                fast_x86::CopyAddr::Reg(r)
                            } else {
                                e.flush_dirty_if_matches(s);
                                fast_x86::CopyAddr::Slot(s)
                            }
                        }
                    };
                    let used_rax = matches!(dst, fast_x86::CopyAddr::Rax);
                    if let Some(pending) = e.pending.take()
                        && !used_rax
                    {
                        e.spill(pending);
                    }
                    let val_slot = if val_imm.is_none() {
                        let s = self.v(args[1]);
                        e.flush_dirty_if_matches(s);
                        s
                    } else {
                        0
                    };
                    let use_rsp = e.frameless && !e.rbp_slots;
                    fast_x86::emit_memset_direct(&mut e.code, use_rsp, e.rsp_bias, dst, val_imm, val_slot, len);
                    e.rax = None;
                    e.flags = None;
                    e.rcx_imm = None;
                    e.zf_slot = None;
                }
            }
            InstData::Memcpy { args } => self.libcall(e, "memcpy", args, false),
            InstData::Memmove { args } => self.libcall(e, "memmove", args, false),
            InstData::Memset { args } => self.libcall(e, "memset", args, true),
            InstData::Call { callee, args } => {
                self.call(e, inst, callee, self.body.list(args), u32::MAX)?;
            }
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => {
                let pad = e.pads.len() as u32;
                e.pads.push((0, cleanup));
                self.call(e, inst, callee, self.body.list(args), pad)?;
                self.edge(e, normal, 0, true);
            }
            InstData::Jump { dest } => self.edge(e, dest, 0, true),
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                let w = width(self.ty(cond))?;
                if let Def::Const(imm) = self.def(e, cond) {
                    self.edge(e, if imm != 0 { then_dest } else { else_dest }, 0, true);
                    return Ok(());
                }
                let code = match e.flags.take() {
                    Some(code) => code,
                    None => {
                        let slot = self.v(cond);
                        if e.rax == Some(slot) {
                            e.put(Shape::Test, 0, w, [slot, 0, 0, 0], 0, None);
                        } else if (w == 3 || w == 2)
                            && let Some(reg) = self.reg_of(e, cond)
                        {
                            let shape = if w == 3 { Shape::HomeCmpReg } else { Shape::HomeCmp32 };
                            e.put(shape, reg, 11, [0; 4], 0, None);
                        } else {
                            e.put(Shape::TestMem, 0, w, [slot, 0, 0, 0], 0, None);
                        }
                        COND_NE
                    }
                };
                let then_block = self.body.block_call(then_dest).block;
                let no_edge_args = !self.has_args(then_dest) && !self.has_args(else_dest);
                if no_edge_args {
                    e.reg_cache_dirty = 0;
                    if !e.careless {
                        e.pending = None;
                    }
                }
                if no_edge_args && Some(then_block) == self.next {
                    let _ = self.branch(e, code ^ 1, else_dest);
                } else {
                    let pending = self.branch(e, code, then_dest);
                    self.edge(e, else_dest, 0, pending.is_none());
                    if let Some((at, call)) = pending {
                        let here = e.code.len() as u32;
                        e.patch(at, here);
                        self.edge(e, call, 0, true);
                    }
                }
            }
            InstData::Switch { arg, table } => {
                let w = width(self.ty(arg))?;
                let slot = self.v(arg);
                if e.rax == Some(slot) && w == 3 {
                    if e.pending == Some(slot) {
                        e.pending = None;
                    }
                } else {
                    e.put(Shape::LoadRax, 0, w, [slot, 0, 0, 0], 0, None);
                }
                let data = &self.body.jump_tables[table.index()];
                let mut pending = std::mem::take(&mut e.switch_pending);
                pending.clear();
                for (key, call) in &data.cases {
                    let key = *key as u64 as i64;
                    if i8::try_from(key).is_ok() {
                        e.put(Shape::CmpImm8, 0, 0, [0; 4], key, None);
                    } else if i32::try_from(key).is_ok() {
                        e.put(Shape::CmpImm, 0, 0, [0; 4], key, None);
                    } else {
                        e.put(Shape::CmpImm64, 0, 0, [0; 4], key, None);
                    }
                    if let Some(entry) = self.branch(e, COND_RAW_E, *call) {
                        pending.push(entry);
                    }
                }
                self.edge(e, data.default, 0, pending.is_empty());
                let last = pending.len();
                for (index, &(at, call)) in pending.iter().enumerate() {
                    let here = e.code.len() as u32;
                    e.patch(at, here);
                    self.edge(e, call, 0, index + 1 == last);
                }
                e.switch_pending = pending;
            }
            InstData::Return { args } => {
                let sig = self.signature;
                let values = self.body.list(args);
                let mut locs = std::mem::take(&mut e.locs);
                classify(&sig.returns, RETURNS_MAX, RETURNS_MAX, &mut locs);
                for (value, loc) in values.iter().zip(&locs) {
                    match *loc {
                        Loc::Int(_) => {
                            if matches!(self.def(e, *value), Def::Add(..) | Def::Scaled(..) | Def::Indexed(..)) {
                                self.materialize(e, *value);
                            }
                        }
                        Loc::IntPair(..) | Loc::Float(_) | Loc::Vector(_) => {
                            self.materialize(e, *value);
                        }
                        Loc::Stack(_) | Loc::StackPair(_) | Loc::StackVector(_) | Loc::ByVal { .. } => {
                            unreachable!("two returns fit registers")
                        }
                    }
                }
                if e.home_count == 0 && self.sret.is_none() && values.len() == 1 && locs.len() == 1 && matches!(locs[0], Loc::Int(0)) {
                    let value = values[0];
                    let ret_kind = sig.returns[0].kind;
                    let ty = self.ty(value);
                    let kind = extend_kind(ret_kind, ty)?;
                    let fl = usize::from(e.frameless);
                    let fused = match self.def(e, value) {
                        Def::Const(imm) => {
                            let adjusted = extend_const(ret_kind, ty, imm);
                            let adjusted = if imm32(adjusted).is_some() {
                                adjusted ^ e.const_canary
                            } else {
                                adjusted
                            };
                            let mode = if adjusted == 0 {
                                0
                            } else if (0..=i64::from(u32::MAX)).contains(&adjusted) {
                                1
                            } else if imm32(adjusted).is_some() {
                                2
                            } else {
                                3
                            };
                            e.pending = None;
                            e.reg_cache_dirty = 0;
                            e.put(Shape::RetImm, mode, fl, [0; 4], adjusted, None);
                            true
                        }
                        Def::None => {
                            let from = self.v(value);
                            if e.rax == Some(from) {
                                e.pending = None;
                                e.reg_cache_dirty = 0;
                                if kind != 3 {
                                    fast_x86::emit_arg_from_rax_kind(&mut e.code, REG_RAX, kind);
                                }
                                if e.frameless {
                                    e.code.push(RET);
                                } else {
                                    e.code.extend_from_slice(&[0xc9, 0xc3]);
                                }
                                e.rax = None;
                                true
                            } else if kind == 3
                                && let Some(sreg) = if is_home_disp(from) {
                                    Some(6 + home_idx_of(from))
                                } else {
                                    e.find_cached_reg(from)
                                }
                            {
                                e.pending = None;
                                e.reg_cache_dirty = 0;
                                e.put(Shape::RetReg, sreg, fl, [0; 4], 0, None);
                                true
                            } else if !is_home_disp(from) {
                                if e.pending == Some(from) {
                                    e.spill(from);
                                    e.pending = None;
                                } else {
                                    e.pending = None;
                                }
                                e.put(Shape::RetSlot, kind, fl, [from, 0, 0, 0], 0, None);
                                true
                            } else {
                                false
                            }
                        }
                        _ => false,
                    };
                    if fused {
                        e.locs = locs;
                        return Ok(());
                    }
                }
                for pass in 0..2 {
                    for ((value, ret), loc) in values.iter().zip(&sig.returns).zip(&locs) {
                        match (*loc, pass) {
                            (Loc::Int(r), 0) if r != 0 => {
                                self.load_reg_arg(e, REG_RDX, *value, ret.kind)?;
                            }
                            (Loc::Float(x), 0) => {
                                e.put(Shape::FloatLoad, x, 0, [self.v(*value), 0, 0, 0], 0, None);
                            }
                            (Loc::Vector(x), 0) => {
                                e.put(Shape::VecLoad, x, 0, [self.v(*value), 0, 0, 0], 0, None);
                            }
                            (Loc::Int(0), 1) => {
                                self.load_reg_arg(e, REG_RAX, *value, ret.kind)?;
                            }
                            (Loc::IntPair(..), 1) => {
                                let from = self.v(*value);
                                e.put(Shape::ArgLoad, REG_RAX, 3, [from, 0, 0, 0], 0, None);
                                e.put(Shape::ArgLoad, REG_RDX, 3, [from + 8, 0, 0, 0], 0, None);
                            }
                            _ => {}
                        }
                    }
                }
                e.locs = locs;
                if let Some(sret) = self.sret {
                    e.put(Shape::ArgLoad, REG_RAX, 3, [self.slot(sret), 0, 0, 0], 0, None);
                }
                e.pending = None;
                e.reg_cache_dirty = 0;
                for h in 0..e.home_count {
                    let save_disp = e.home_save_disps[h];
                    e.put(Shape::RegLoad, 6 + h, 0, [save_disp, 0, 0, 0], 0, None);
                }
                if e.frameless {
                    e.code.push(RET);
                    e.rax = None;
                } else {
                    e.code.extend_from_slice(&[0xc9, 0xc3]);
                    e.rax = None;
                }
            }
            InstData::Trap | InstData::Unreachable => e.put(Shape::Trap, 0, 0, [0; 4], 0, None),
            InstData::AtomicLoad { ty: Type::I128, addr, .. } => {
                if self.features & nanorust_ir::features::CX16 == 0 && self.features & nanorust_ir::features::NO_CX16 != 0 {
                    return unsupported("wide atomic without cx16");
                }
                e.put(Shape::WideAtomicLoad, 0, 0, [self.v(addr), 0, result, 0], 0, None);
            }
            InstData::AtomicLoad { ty, addr, .. } => {
                let w = int_width(ty)?;
                e.put(Shape::Load, 1, w, [self.v(addr), 0, result, 0], 0, None);
            }
            InstData::AtomicStore { args, .. } if self.ty(args[0]) == Type::I128 => {
                if self.features & nanorust_ir::features::CX16 == 0 && self.features & nanorust_ir::features::NO_CX16 != 0 {
                    return unsupported("wide atomic without cx16");
                }
                e.put(Shape::WideAtomicStore, 0, 0, [self.v(args[1]), self.v(args[0]), 0, 0], 0, None);
            }
            InstData::AtomicStore { args, .. } => {
                let w = int_width(self.ty(args[0]))?;
                e.put(Shape::AtomicStore, 0, w, [self.v(args[1]), self.v(args[0]), 0, 0], 0, None);
            }
            InstData::AtomicRmw {
                ty: Type::I128, op, args, ..
            } => {
                if self.features & nanorust_ir::features::CX16 == 0 && self.features & nanorust_ir::features::NO_CX16 != 0 {
                    return unsupported("wide atomic without cx16");
                }
                e.put(
                    Shape::WideAtomicRmw,
                    rmw_op_index(op),
                    0,
                    [self.v(args[0]), self.v(args[1]), result, 0],
                    0,
                    None,
                );
            }
            InstData::AtomicRmw { ty, op, args, .. } => {
                let w = int_width(ty)?;
                let disps = [self.v(args[0]), self.v(args[1]), result, 0];
                match op {
                    RmwOp::Xchg => e.put(Shape::AtomicXchg, 0, w, disps, 0, None),
                    RmwOp::Add => e.put(Shape::AtomicAdd, 0, w, disps, 0, None),
                    RmwOp::Sub => e.put(Shape::AtomicAdd, 1, w, disps, 0, None),
                    RmwOp::And => e.put(Shape::AtomicLoop, 0, w, disps, 0, None),
                    RmwOp::Or => e.put(Shape::AtomicLoop, 1, w, disps, 0, None),
                    RmwOp::Xor => e.put(Shape::AtomicLoop, 2, w, disps, 0, None),
                    RmwOp::Nand => e.put(Shape::AtomicLoop, 3, w, disps, 0, None),
                    RmwOp::Smax => e.put(Shape::AtomicLoop, 5, w, disps, 0, None),
                    RmwOp::Smin => e.put(Shape::AtomicLoop, 6, w, disps, 0, None),
                    RmwOp::Umax => e.put(Shape::AtomicLoop, 7, w, disps, 0, None),
                    RmwOp::Umin => e.put(Shape::AtomicLoop, 8, w, disps, 0, None),
                }
            }
            InstData::AtomicCas { ty: Type::I128, args, .. } => {
                if self.features & nanorust_ir::features::CX16 == 0 && self.features & nanorust_ir::features::NO_CX16 != 0 {
                    return unsupported("wide atomic without cx16");
                }
                e.put(
                    Shape::WideAtomicCas,
                    0,
                    0,
                    [self.v(args[0]), self.v(args[1]), result, self.v(args[2])],
                    i64::from(self.slot(results[1])),
                    None,
                );
            }
            InstData::AtomicCas { ty, args, .. } => {
                let w = int_width(ty)?;
                e.put(
                    Shape::AtomicCas,
                    0,
                    w,
                    [self.v(args[0]), self.v(args[1]), result, self.v(args[2])],
                    i64::from(self.slot(results[1])),
                    None,
                );
            }
            InstData::Fence { order } => {
                if order == AtomicOrdering::SeqCst {
                    e.put(Shape::Fence, 0, 0, [0; 4], 0, None);
                }
            }
            InstData::TlsAddr { data } => {
                let start = e.code.len() as u32;
                e.put(
                    Shape::Tls,
                    0,
                    0,
                    [0, 0, result, 0],
                    0,
                    Some((RelocTarget::Symbol(SymbolRef::Data(data)), 0)),
                );
                e.calls.push((start, e.code.len() as u32, u32::MAX));
            }
            InstData::Vector { op, lanes, args } => {
                e.put(
                    Shape::Vector,
                    vector_op_index(op),
                    lanes_index(lanes),
                    [self.v(args[0]), self.v(args[1]), result, 0],
                    0,
                    None,
                );
            }
            InstData::VectorShift { op, lanes, args } => {
                let amount_ty = self.ty(args[1]);
                let shift_idx = vector_shift_op_index(op);
                let l_idx = lanes_index(lanes);
                let bits = u64::from(lanes.lane_bits());
                if amount_ty != Type::I128
                    && let Def::Const(raw) = self.def(e, args[1])
                {
                    let amount = (raw as u64) & (amount_ty.mask() as u64);
                    if amount < bits || op == VectorShiftOp::ShrS {
                        let imm = amount.min(bits - 1);
                        e.put(
                            Shape::VectorShiftImm,
                            shift_idx,
                            l_idx,
                            [self.v(args[0]), 0, result, 0],
                            imm as i64,
                            None,
                        );
                    } else {
                        e.const64(0, result);
                        e.const64(0, result + 8);
                    }
                } else {
                    let w_code = if amount_ty == Type::I128 { 4 } else { int_width(amount_ty)? };
                    e.put(
                        Shape::VectorShift,
                        shift_idx * 5 + w_code,
                        l_idx,
                        [self.v(args[0]), self.v(args[1]), result, 0],
                        0,
                        None,
                    );
                }
            }
            InstData::Splat { lanes, arg } => {
                e.put(Shape::Splat, 0, lanes_index(lanes), [self.v(arg), 0, result, 0], 0, None);
            }
            InstData::ExtractLane { lanes, lane, arg } => {
                e.put(
                    Shape::ExtractLane,
                    usize::from(lane),
                    lanes_index(lanes),
                    [self.v(arg), 0, result, 0],
                    0,
                    None,
                );
            }
            InstData::InsertLane { lanes, lane, args } => {
                e.put(
                    Shape::InsertLane,
                    usize::from(lane),
                    lanes_index(lanes),
                    [self.v(args[0]), self.v(args[1]), result, 0],
                    0,
                    None,
                );
            }
            InstData::Movemask { lanes, arg } => {
                e.put(Shape::Movemask, 0, lanes_index(lanes), [self.v(arg), 0, result, 0], 0, None);
            }
            InstData::Shuffle { args, mask } => {
                let bytes = self.body.shuffles[mask as usize];
                let a = self.v(args[0]);
                let b = self.v(args[1]);
                if bytes == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] {
                    e.copy128(a, result);
                } else if bytes == [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] {
                    e.copy128(b, result);
                } else {
                    let lo_rev: [u8; 8] = [bytes[7], bytes[6], bytes[5], bytes[4], bytes[3], bytes[2], bytes[1], bytes[0]];
                    let hi_rev: [u8; 8] = [bytes[15], bytes[14], bytes[13], bytes[12], bytes[11], bytes[10], bytes[9], bytes[8]];
                    e.put(Shape::ShuffleHalf, 0, 0, [a, b, result, 0], u64::from_le_bytes(lo_rev) as i64, None);
                    e.put(Shape::ShuffleHalf, 1, 0, [a, b, result, 0], u64::from_le_bytes(hi_rev) as i64, None);
                }
            }
            InstData::X86 { op, imm, args } => {
                let req = op.feature();
                if !matches!(op, X86Op::Fmadd32 | X86Op::Fmadd64) && self.features & req != req {
                    return unsupported("x86 feature not enabled");
                }
                let list = self.body.list(args);
                match op {
                    X86Op::Fmadd32 | X86Op::Fmadd64 => {
                        let name = if op == X86Op::Fmadd64 { "fma" } else { "fmaf" };
                        e.put(Shape::FloatLoad, 0, 0, [self.v(list[0]), 0, 0, 0], 0, None);
                        e.put(Shape::FloatLoad, 1, 0, [self.v(list[1]), 0, 0, 0], 0, None);
                        e.put(Shape::FloatLoad, 2, 0, [self.v(list[2]), 0, 0, 0], 0, None);
                        let start = e.code.len() as u32;
                        e.put(Shape::Call, 0, 0, [0; 4], 0, Some((RelocTarget::Extern(name), 0)));
                        e.calls.push((start, e.code.len() as u32, u32::MAX));
                        e.put(Shape::FloatStore, 0, 0, [0, 0, result, 0], 0, None);
                    }
                    X86Op::Crc32U8 | X86Op::Crc32U16 | X86Op::Crc32U32 | X86Op::Crc32U64 => {
                        let w = match op {
                            X86Op::Crc32U8 => 0,
                            X86Op::Crc32U16 => 1,
                            X86Op::Crc32U32 => 2,
                            _ => 3,
                        };
                        e.put(Shape::X86Crc32, 0, w, [self.v(list[0]), self.v(list[1]), result, 0], 0, None);
                    }
                    X86Op::Palignr | X86Op::Pblendw | X86Op::Pclmulqdq | X86Op::Aeskeygenassist => {
                        let idx = match op {
                            X86Op::Palignr => 0,
                            X86Op::Pblendw => 1,
                            X86Op::Pclmulqdq => 2,
                            _ => 3,
                        };
                        let b_slot = if list.len() > 1 { self.v(list[1]) } else { 0 };
                        e.put(Shape::X86VecImm, idx, 0, [self.v(list[0]), b_slot, result, 0], i64::from(imm), None);
                    }
                    X86Op::Sha256Rnds2 | X86Op::Pblendvb => {
                        let idx = if op == X86Op::Sha256Rnds2 { 10 } else { 11 };
                        e.put(
                            Shape::X86Vec,
                            idx,
                            0,
                            [self.v(list[0]), self.v(list[1]), result, self.v(list[2])],
                            0,
                            None,
                        );
                    }
                    X86Op::Aesimc => {
                        e.put(Shape::X86Vec, 7, 0, [self.v(list[0]), 0, result, 0], 0, None);
                    }
                    _ => {
                        let idx = match op {
                            X86Op::Pmaddwd => 0,
                            X86Op::Psadbw => 1,
                            X86Op::Pshufb => 2,
                            X86Op::Aesenc => 3,
                            X86Op::Aesenclast => 4,
                            X86Op::Aesdec => 5,
                            X86Op::Aesdeclast => 6,
                            X86Op::Sha256Msg1 => 8,
                            X86Op::Sha256Msg2 => 9,
                            _ => return unsupported(data.opcode_name()),
                        };
                        e.put(Shape::X86Vec, idx, 0, [self.v(list[0]), self.v(list[1]), result, 0], 0, None);
                    }
                }
            }
            other => return unsupported(other.opcode_name()),
        }
        Ok(())
    }
}

thread_local! {
    static EMITTER: std::cell::RefCell<Emitter> = std::cell::RefCell::new(Emitter::new());
}

pub fn prewarm_hot_stencils() {
    stencil::prewarm_hot_stencils();
}

pub const STANDARD_CFI: [(u32, Cfi); 3] = [
    (1, Cfi::DefCfaOffset(16)),
    (
        1,
        Cfi::Offset {
            register: DWARF_RBP,
            cfa_offset: -16,
        },
    ),
    (4, Cfi::DefCfaRegister(DWARF_RBP)),
];

#[inline(always)]
fn ensure_cap<T>(v: &mut Vec<T>, need: usize, floor: usize) {
    if v.capacity() < need {
        let target = need.max(floor);
        v.reserve(target - v.len());
    }
}

pub fn compile_function(module: &Module, func: FuncId) -> Result<CompiledCode> {
    EMITTER.with(|emitter| {
        let mut e = emitter.borrow_mut();
        compile_into_emitter(&mut e, module, func)?;
        Ok(finish_compiled(&mut e, module, func))
    })
}

pub fn compile_function_debug(module: &Module, func: FuncId) -> Result<CompiledCode> {
    EMITTER.with(|emitter| {
        let mut e = emitter.borrow_mut();
        compile_into_emitter_debug(&mut e, module, func)?;
        Ok(finish_compiled(&mut e, module, func))
    })
}

pub fn compile_function_with<R>(
    module: &Module,
    func: FuncId,
    debug: bool,
    f: impl FnOnce(&[u8], &[CodeReloc], Vec<(u32, Cfi)>, Vec<CallSite>, Option<RelocTarget>) -> R,
) -> Result<R> {
    EMITTER.with(|emitter| {
        let mut e = emitter.borrow_mut();
        if debug {
            compile_into_emitter_debug(&mut e, module, func)?;
        } else {
            compile_into_emitter(&mut e, module, func)?;
        }
        let (cfi, personality) = fill_metadata(&mut e, module, func);
        Ok(f(&e.code, &e.relocs, cfi.to_vec(), e.call_sites_buf.clone(), personality))
    })
}

pub fn compile_function_borrowed_meta<R>(
    module: &Module,
    func: FuncId,
    debug: bool,
    f: impl FnOnce(&[u8], &[CodeReloc], &[(u32, Cfi)], &[CallSite], Option<RelocTarget>) -> R,
) -> Result<R> {
    EMITTER.with(|emitter| {
        let mut e = emitter.borrow_mut();
        if debug {
            compile_into_emitter_debug(&mut e, module, func)?;
        } else {
            compile_into_emitter(&mut e, module, func)?;
        }
        let (cfi, personality) = fill_metadata(&mut e, module, func);
        Ok(f(&e.code, &e.relocs, cfi, &e.call_sites_buf, personality))
    })
}

pub struct TemplateEmitter<'a> {
    e: &'a mut Emitter,
    canary: nanorust_sim_core::Canary,
}

impl TemplateEmitter<'_> {
    #[inline]
    pub fn compile_into_buf<R>(
        &mut self,
        module: &Module,
        func: FuncId,
        debug: bool,
        out_code: &mut Vec<u8>,
        f: impl FnOnce(&[u8], &[CodeReloc], &[(u32, Cfi)], &[CallSite], Option<RelocTarget>) -> R,
    ) -> Result<R> {
        let e = &mut *self.e;
        let base_len = out_code.len();
        let canary = self.canary;
        if debug && canary == nanorust_sim_core::Canary::None {
            let function = module.func(func);
            let Some(body) = &function.body else {
                return unsupported("function without a body");
            };
            if body.layout.len() == 1
                && body.slots.is_empty()
                && fast_x86::try_compile_fast_leaf(&mut e.fast_leaf, &mut e.code, body, &function.sig)
            {
                e.frameless = true;
                e.relocs.clear();
                e.calls.clear();
                e.pads.clear();
                out_code.extend_from_slice(&e.code);
                let (cfi, personality) = fill_metadata(e, module, func);
                return Ok(f(&out_code[base_len..], &e.relocs, cfi, &e.call_sites_buf, personality));
            }
            if fast_x86::try_compile_direct_single_pass(&mut e.direct, out_code, &mut e.relocs, &mut e.calls, &mut e.pads, module, func) {
                e.frameless = false;
                let (cfi, personality) = fill_metadata(e, module, func);
                return Ok(f(&out_code[base_len..], &e.relocs, cfi, &e.call_sites_buf, personality));
            }
        }
        if debug {
            compile_into_emitter_debug_general(e, module, func, canary == nanorust_sim_core::Canary::TemplateDebugBackEdgeLiveness)?;
        } else {
            compile_into_emitter(e, module, func)?;
        }
        out_code.extend_from_slice(&e.code);
        let (cfi, personality) = fill_metadata(e, module, func);
        Ok(f(&out_code[base_len..], &e.relocs, cfi, &e.call_sites_buf, personality))
    }
}

pub fn with_emitter<R>(f: impl FnOnce(&mut TemplateEmitter<'_>) -> R) -> R {
    EMITTER.with(|emitter| {
        let mut guard = emitter.borrow_mut();
        let mut te = TemplateEmitter {
            e: &mut guard,
            canary: nanorust_sim_core::armed_canary(),
        };
        f(&mut te)
    })
}

pub fn compile_function_into_buf<R>(
    module: &Module,
    func: FuncId,
    debug: bool,
    out_code: &mut Vec<u8>,
    f: impl FnOnce(&[u8], &[CodeReloc], &[(u32, Cfi)], &[CallSite], Option<RelocTarget>) -> R,
) -> Result<R> {
    with_emitter(|te| te.compile_into_buf(module, func, debug, out_code, f))
}

pub fn compile_function_borrowed<R>(module: &Module, func: FuncId, f: impl FnOnce(&[u8], &[CodeReloc]) -> R) -> Result<R> {
    EMITTER.with(|emitter| {
        let mut e = emitter.borrow_mut();
        compile_into_emitter(&mut e, module, func)?;
        Ok(f(&e.code, &e.relocs))
    })
}

fn fill_metadata(e: &mut Emitter, module: &Module, func: FuncId) -> (&'static [(u32, Cfi)], Option<RelocTarget>) {
    let body = module.func(func).body.as_ref().expect("checked body");
    let cfi: &'static [(u32, Cfi)] = if e.frameless { &[] } else { &STANDARD_CFI };
    let landing = !e.pads.is_empty();
    e.call_sites_buf.clear();
    if landing {
        ensure_cap(&mut e.call_sites_buf, e.calls.len(), 32);
        for &(start, end, pad) in &e.calls {
            let (landing_pad, action) = if pad == u32::MAX {
                (None, Action::Cleanup)
            } else {
                let (offset, call) = e.pads[pad as usize];
                let catch = body.blocks[body.block_call(call).block.index()].catch;
                (Some(offset), if catch { Action::CatchAll } else { Action::Cleanup })
            };
            e.call_sites_buf.push(CallSite {
                start,
                length: end - start,
                landing_pad,
                action,
            });
        }
    }
    (cfi, landing.then_some(RelocTarget::Extern(PERSONALITY)))
}

fn finish_compiled(e: &mut Emitter, module: &Module, func: FuncId) -> CompiledCode {
    let (cfi, personality) = fill_metadata(e, module, func);
    CompiledCode {
        align: nanorust_x86_64::compile::FUNCTION_ALIGN_BYTES,
        code: e.code.clone(),
        relocs: e.relocs.clone(),
        cfi: cfi.to_vec(),
        call_sites: e.call_sites_buf.clone(),
        personality,
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn ensure_lazy_def(body: &Body, defs: &mut [Def], stacks: &mut Vec<(Value, usize, i32)>, dvals: &mut [DebugVal], vi: usize) {
    if let ValueDef::Result(def_inst, 0) = body.values[vi].def {
        let def = match body.insts[def_inst.index()] {
            InstData::Iconst { ty, imm } if !is_wide(ty) => Def::Const(signed_bits(ty, imm as u64)),
            InstData::Fconst { ty, bits } => Def::Const(signed_bits(ty, bits)),
            InstData::StackAddr { slot: stack, offset } if body.slots[stack.index()].align <= 16 => {
                let idx = stacks.len() as i32;
                stacks.push((Value(vi as u32), stack.index(), offset));
                Def::Stack(idx)
            }
            _ => Def::None,
        };
        if def != Def::None {
            defs[vi] = def;
            dvals[vi].flags |= DV_DEF;
        }
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn debug_touch_arg_cold(
    body: &Body,
    rv: Value,
    bi_u32: u32,
    pos: u32,
    dvals: &mut [DebugVal],
    defs: &mut [Def],
    stacks: &mut Vec<(Value, usize, i32)>,
    slot_uses: &mut [u32],
    any_slot_uses: &mut bool,
    any_ubd: &mut bool,
    blk_cross: &mut bool,
) -> (Value, Def) {
    let vi = rv.index();
    ensure_lazy_def(body, defs, stacks, dvals, vi);
    let dv = &mut dvals[vi];
    if (dv.flags & DV_DEF) == 0 {
        dv.flags |= DV_SHARED | DV_USE_BEFORE_DEF;
        if dv.born == u32::MAX {
            dv.born = pos;
        }
        if (dv.flags & DV_WIDE) == 0 {
            *blk_cross = true;
        }
        dv.last = pos;
        *any_ubd = true;
        return (rv, Def::None);
    }
    if dv.def_block != bi_u32 {
        dv.flags |= DV_SHARED;
    }
    let def = defs[vi];
    if let Def::Stack(sidx) = def {
        let slot_i = stacks[sidx as usize].1;
        slot_uses[slot_i] = slot_uses[slot_i].saturating_add(1);
        *any_slot_uses = true;
    }
    (rv, def)
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn debug_touch_arg_fast(
    has_alias: bool,
    body: &Body,
    value: Value,
    bi_u32: u32,
    pos: u32,
    dvals: &mut [DebugVal],
    defs: &mut [Def],
    stacks: &mut Vec<(Value, usize, i32)>,
    slot_uses: &mut [u32],
    any_slot_uses: &mut bool,
    any_ubd: &mut bool,
    blk_cross: &mut bool,
) -> (Value, Def) {
    let rv = if has_alias { body.resolve(value) } else { value };
    let vi = rv.index();
    let dv = &mut dvals[vi];
    dv.uses = dv.uses.saturating_add(1);
    let flags = dv.flags;
    if (flags & DV_DEF) == 0 {
        let db = dv.def_block;
        if db == bi_u32 {
            dv.last = pos;
            return (rv, Def::None);
        }
        if db != u32::MAX {
            dv.flags = flags | DV_SHARED;
            if (flags & DV_WIDE) == 0 {
                *blk_cross = true;
            }
            dv.last = pos;
            return (rv, Def::None);
        }
        return debug_touch_arg_cold(
            body,
            rv,
            bi_u32,
            pos,
            dvals,
            defs,
            stacks,
            slot_uses,
            any_slot_uses,
            any_ubd,
            blk_cross,
        );
    }
    if dv.def_block != bi_u32 {
        dv.flags = flags | DV_SHARED;
    }
    let def = defs[vi];
    if let Def::Stack(sidx) = def {
        let slot_i = stacks[sidx as usize].1;
        slot_uses[slot_i] = slot_uses[slot_i].saturating_add(1);
        *any_slot_uses = true;
    }
    (rv, def)
}

#[inline(always)]
fn debug_mark_mat(rv: Value, pos: u32, dvals: &mut [DebugVal], order: &mut Vec<Value>) {
    let dv = &mut dvals[rv.index()];
    if (dv.flags & DV_DEF) != 0 {
        if (dv.flags & DV_MAY_MAT) == 0 {
            dv.flags |= DV_MAY_MAT;
            order.push(rv);
            dv.born = pos;
        }
        dv.last = pos;
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn debug_use_mat_fast(
    has_alias: bool,
    body: &Body,
    value: Value,
    bi_u32: u32,
    pos: u32,
    dvals: &mut [DebugVal],
    defs: &mut [Def],
    stacks: &mut Vec<(Value, usize, i32)>,
    slot_uses: &mut [u32],
    order: &mut Vec<Value>,
    any_slot_uses: &mut bool,
    any_ubd: &mut bool,
    blk_cross: &mut bool,
) {
    let (rv, def) = debug_touch_arg_fast(
        has_alias,
        body,
        value,
        bi_u32,
        pos,
        dvals,
        defs,
        stacks,
        slot_uses,
        any_slot_uses,
        any_ubd,
        blk_cross,
    );
    if def != Def::None {
        debug_mark_mat(rv, pos, dvals, order);
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn debug_record_edge_fast(
    body: &Body,
    call: BlockCall,
    reach: u8,
    term_pos: u32,
    dvals: &mut [DebugVal],
    block_start: &[u32],
    fwd_reach: &mut [u8],
    back_edges: &mut Vec<(u32, u32)>,
    has_non_rpo: &mut bool,
) {
    let ti = body.block_call(call).block.index();
    let dst_start = block_start[ti];
    if dst_start != u32::MAX {
        let fr = fwd_reach[ti];
        if (fr & 2) == 0 {
            if (fr & 5) == 0 {
                *has_non_rpo = true;
                back_edges.push((term_pos | (1u32 << 31), dst_start));
            } else {
                back_edges.push((term_pos, dst_start));
            }
        }
    } else if reach != 0 {
        fwd_reach[ti] |= 1;
    }
    for &param in &body.blocks[ti].params {
        let dv = &mut dvals[param.index()];
        dv.uses = dv.uses.saturating_add(1);
        if dv.born == u32::MAX {
            dv.born = term_pos;
        }
        dv.last = term_pos;
    }
}

#[inline(always)]
fn debug_flush_pending(e: &mut Emitter, use_rsp: bool, rsp_bias: i32, consume: Option<i32>) {
    if let Some(p) = e.pending.take()
        && consume != Some(p)
    {
        fast_x86::emit_debug_spill_rax(&mut e.code, use_rsp, rsp_bias, p);
    }
}

#[cold]
#[inline(never)]
fn sync_debug_def_stamp(e: &mut Emitter, dvals: &[DebugVal], mut vi: usize) {
    let serial = e.serial;
    if e.def_stamps.len() < dvals.len() {
        e.def_stamps.resize(dvals.len(), 0);
    }
    while (dvals[vi].flags & DV_DEF) != 0 && e.def_stamps[vi] != serial {
        e.def_stamps[vi] = serial;
        match e.defs[vi] {
            Def::Add(base, _) | Def::Scaled(base, _) => vi = base.index(),
            _ => break,
        }
    }
}

#[inline(always)]
fn debug_mat(f: &Function<'_>, e: &mut Emitter, dvals: &[DebugVal], val: Value) -> i32 {
    let rv = f.resolve(val);
    let vi = rv.index();
    if (dvals[vi].flags & DV_DEF) != 0 && e.stored[vi] != e.epoch {
        sync_debug_def_stamp(e, dvals, vi);
        f.materialize(e, rv);
    }
    f.slots[vi]
}

#[inline(always)]
fn debug_emit_branch(e: &mut Emitter, cond: Option<u8>, target: Block) {
    let target_off = e.block_offsets[target.index()];
    if target_off != u32::MAX && e.branches.last().is_none_or(|&(at, _, _)| at + 4 <= target_off) {
        let delta = i64::from(target_off) - (e.code.len() as i64 + 2);
        if let Ok(rel8) = i8::try_from(delta) {
            match cond {
                None => {
                    e.code.extend_from_slice(&[0xeb, rel8 as u8]);
                    e.rax = None;
                    e.zf_slot = None;
                    e.rcx_imm = None;
                }
                Some(cc) => {
                    e.code.extend_from_slice(&[0x70 + cc, rel8 as u8]);
                }
            }
            return;
        }
    }
    match cond {
        None => {
            e.code.push(0xe9);
            let at = e.code.len() as u32;
            e.code.extend_from_slice(&[0; 4]);
            e.branches.push((at, target.index() as u32, 0));
            e.rax = None;
            e.zf_slot = None;
            e.rcx_imm = None;
        }
        Some(cc) => {
            e.code.extend_from_slice(&[0x0f, 0x80 + cc, 0, 0, 0, 0]);
            let at = e.code.len() as u32 - 4;
            e.branches.push((at, target.index() as u32, 1));
        }
    }
}

#[inline(always)]
fn debug_emit_move_val(f: &Function<'_>, e: &mut Emitter, dvals: &[DebugVal], arg: Value, to: i32, use_rsp: bool, rsp_bias: i32) {
    let rarg = f.resolve(arg);
    let ai = rarg.index();
    if (dvals[ai].flags & DV_DEF) != 0 {
        match e.defs[ai] {
            Def::Const(imm) => {
                if imm == 0 && e.flags.is_none() {
                    fast_x86::emit_zero_store(&mut e.code, use_rsp, rsp_bias, 3, to, e.rcx_imm == Some(0));
                    e.rcx_imm = Some(0);
                    if e.rax == Some(to) {
                        e.rax = None;
                    }
                    e.zf_slot = None;
                } else {
                    if i32::try_from(imm).is_err() {
                        debug_flush_pending(e, use_rsp, rsp_bias, None);
                    }
                    fast_x86::emit_debug_const_store64(&mut e.code, use_rsp, rsp_bias, imm, to);
                    if i32::try_from(imm).is_err() {
                        e.rax = Some(to);
                    } else if e.rax == Some(to) {
                        e.rax = None;
                    }
                    e.zf_slot = None;
                }
            }
            Def::Stack(disp) => {
                debug_flush_pending(e, use_rsp, rsp_bias, None);
                fast_x86::emit_debug_stack_addr_store(&mut e.code, use_rsp, rsp_bias, disp, to);
                e.rax = Some(to);
                e.zf_slot = None;
            }
            _ => unreachable!(),
        }
    } else {
        let from = f.slots[ai];
        if from != to {
            let in_rax = e.rax == Some(from);
            debug_flush_pending(e, use_rsp, rsp_bias, in_rax.then_some(from));
            fast_x86::emit_debug_copy(&mut e.code, use_rsp, rsp_bias, from, to, in_rax, false);
            e.rax = Some(to);
            e.zf_slot = None;
        } else if e.pending == Some(from) {
            debug_flush_pending(e, use_rsp, rsp_bias, None);
        }
    }
}

#[inline(always)]
fn debug_emit_edge(
    f: &Function<'_>,
    e: &mut Emitter,
    dvals: &[DebugVal],
    call: BlockCall,
    fall: bool,
    use_rsp: bool,
    rsp_bias: i32,
) -> bool {
    let body = f.body;
    let data = body.block_call(call);
    let args = body.list(data.args);
    if args.is_empty() {
        if fall {
            e.pending = None;
        }
        if !fall || f.next != Some(data.block) {
            debug_emit_branch(e, None, data.block);
        }
        return true;
    }
    let params = &body.blocks[data.block.index()].params;
    if args.len() == 1 {
        let param = params[0];
        let arg = args[0];
        if is_wide(body.values[param.index()].ty) {
            let from = f.slots[f.resolve(arg).index()];
            let to = f.slots[param.index()];
            if from != to {
                fast_x86::emit_debug_copy128(&mut e.code, use_rsp, rsp_bias, from, to);
            }
        } else {
            debug_emit_move_val(f, e, dvals, arg, f.slots[param.index()], use_rsp, rsp_bias);
        }
        if fall {
            e.pending = None;
        }
        if !fall || f.next != Some(data.block) {
            debug_emit_branch(e, None, data.block);
        }
        return true;
    }
    for (j, &arg) in args.iter().enumerate() {
        let r = f.resolve(arg);
        let ri = r.index();
        let slot_a = if (dvals[ri].flags & DV_DEF) == 0 { f.slots[ri] } else { 0 };
        for (i, &p) in params.iter().enumerate() {
            if i != j && (p == r || (slot_a != 0 && slot_a == f.slots[p.index()])) {
                return false;
            }
        }
    }
    let first = if let Some(rax_slot) = e.rax {
        params.iter().zip(args).position(|(&param, &arg)| {
            let r = f.resolve(arg);
            !is_wide(body.values[param.index()].ty)
                && (dvals[r.index()].flags & DV_DEF) == 0
                && f.slots[r.index()] == rax_slot
                && f.slots[param.index()] != rax_slot
        })
    } else {
        None
    };
    if let Some(k) = first {
        debug_emit_move_val(f, e, dvals, args[k], f.slots[params[k].index()], use_rsp, rsp_bias);
    }
    for (idx, (&param, &arg)) in params.iter().zip(args).enumerate() {
        if first == Some(idx) {
            continue;
        }
        if is_wide(body.values[param.index()].ty) {
            let from = f.slots[f.resolve(arg).index()];
            let to = f.slots[param.index()];
            if from != to {
                fast_x86::emit_debug_copy128(&mut e.code, use_rsp, rsp_bias, from, to);
            }
        } else {
            debug_emit_move_val(f, e, dvals, arg, f.slots[param.index()], use_rsp, rsp_bias);
        }
    }
    if fall {
        e.pending = None;
    }
    if !fall || f.next != Some(data.block) {
        debug_emit_branch(e, None, data.block);
    }
    true
}

#[inline(always)]
fn debug_emit_edge_full(f: &Function<'_>, e: &mut Emitter, dvals: &[DebugVal], call: BlockCall, fall: bool, use_rsp: bool, rsp_bias: i32) {
    if !debug_emit_edge(f, e, dvals, call, fall, use_rsp, rsp_bias) {
        for &arg in f.body.block_call_args(call) {
            let r = f.resolve(arg);
            if (dvals[r.index()].flags & DV_DEF) != 0 {
                sync_debug_def_stamp(e, dvals, r.index());
            }
        }
        f.edge(e, call, 0, fall);
    }
}

#[inline(always)]
fn debug_width(ty: Type) -> usize {
    match ty {
        Type::I8 => 0,
        Type::I16 => 1,
        Type::I32 | Type::F32 => 2,
        _ => 3,
    }
}

#[allow(clippy::too_many_arguments)]
fn try_emit_debug_call_buf(
    use_rsp: bool,
    f: &Function<'_>,
    e: &mut Emitter,
    dvals: &[DebugVal],
    buf: &mut fast_x86::DebugBuf,
    callee: Callee,
    list: &[Value],
    results: &[Value],
    pad: u32,
    has_alias: bool,
    rsp_bias: i32,
    rax: &mut i32,
    pending: &mut i32,
    flags: &mut u8,
    zf_slot: &mut i32,
    zf_w: &mut u8,
    rcx_zero: &mut bool,
) -> Result<bool> {
    let body = f.body;
    let sig = match callee {
        Callee::Direct(id) => &f.module.func(id).sig,
        Callee::Indirect(sig_id) => f.module.sig(sig_id),
    };
    if sig.call_conv != nanorust_ir::CallConv::C || sig.variadic.is_some() || sig.returns.len() > 2 {
        return Ok(false);
    }
    let mut reg_total = 0usize;
    for p in &sig.params {
        if !matches!(p.kind, ParamKind::Plain | ParamKind::Sret | ParamKind::Zext | ParamKind::Sext)
            || matches!(p.ty, Type::F32 | Type::F64 | Type::V128)
        {
            return Ok(false);
        }
        reg_total += if p.ty == Type::I128 { 2 } else { 1 };
        if reg_total > 6 {
            return Ok(false);
        }
    }
    for (ri, r) in sig.returns.iter().enumerate() {
        if !matches!(r.kind, ParamKind::Plain | ParamKind::Zext | ParamKind::Sext)
            || matches!(r.ty, Type::F32 | Type::F64 | Type::V128)
            || (r.ty == Type::I128 && (ri != 0 || sig.returns.len() != 1))
        {
            return Ok(false);
        }
    }
    buf.ensure(&mut e.code, 160);
    let skip = usize::from(matches!(callee, Callee::Indirect(_)));
    let fn_slot = if skip == 1 {
        let rf = if has_alias { body.resolve(list[0]) } else { list[0] };
        let rfi = rf.index();
        if (dvals[rfi].flags & DV_DEF) != 0 && e.stored[rfi] != e.epoch {
            buf_materialize_cold(f, e, buf, rf, rax, pending, flags, zf_slot, zf_w, rcx_zero);
        }
        Some(f.slots[rfi])
    } else {
        None
    };
    let mut reg_i = 0usize;
    for (&arg, param) in list[skip..].iter().zip(&sig.params) {
        let rarg = if has_alias { body.resolve(arg) } else { arg };
        let rai = rarg.index();
        let ty = body.values[arg.index()].ty;
        if ty == Type::I128 {
            let from = f.slots[rai];
            fast_x86::buf_arg_load(buf, use_rsp, rsp_bias, reg_i, 3, from);
            fast_x86::buf_arg_load(buf, use_rsp, rsp_bias, reg_i + 1, 3, from + 8);
            reg_i += 2;
        } else if (dvals[rai].flags & DV_DEF) != 0 {
            match e.defs[rai] {
                Def::Const(imm) => {
                    fast_x86::buf_arg_imm(buf, reg_i, extend_const(param.kind, ty, imm));
                }
                Def::Stack(disp) => {
                    fast_x86::buf_arg_stack_addr(buf, use_rsp, rsp_bias, reg_i, disp);
                }
                _ => unreachable!(),
            }
            reg_i += 1;
        } else {
            let from = f.slots[rai];
            let kind = extend_kind(param.kind, ty)?;
            if *rax == from {
                if *pending == from {
                    *pending = 0;
                }
                fast_x86::buf_arg_from_rax_kind(buf, reg_i, kind);
            } else {
                fast_x86::buf_arg_load(buf, use_rsp, rsp_bias, reg_i, kind, from);
            }
            reg_i += 1;
        }
    }
    let (store0, store1, keep_dst) = match results {
        [] => (None, None, None),
        [res] => {
            let ri = res.index();
            let rdv = dvals[ri];
            if rdv.uses == 0 {
                (None, None, None)
            } else {
                let d = f.slots[ri];
                if sig.returns[0].ty == Type::I128 {
                    (Some(d), Some(d + 8), None)
                } else if rdv.uses == 1 && (rdv.flags & (DV_SHARED | DV_DEF)) == 0 {
                    (None, None, Some(d))
                } else {
                    (Some(d), None, None)
                }
            }
        }
        [r0, r1] => {
            let s0 = (dvals[r0.index()].uses != 0).then(|| f.slots[r0.index()]);
            let s1 = (dvals[r1.index()].uses != 0).then(|| f.slots[r1.index()]);
            (s0, s1, None)
        }
        _ => return Ok(false),
    };
    let (call_start, call_end) = match callee {
        Callee::Direct(callee_id) => {
            if *pending != 0 {
                fast_x86::buf_spill_rax(buf, use_rsp, rsp_bias, *pending);
            }
            let start = fast_x86::buf_call_direct_pair(
                buf,
                &mut e.relocs,
                use_rsp,
                rsp_bias,
                RelocTarget::Symbol(SymbolRef::Func(callee_id)),
                store0,
                store1,
            );
            (start, start + 5)
        }
        Callee::Indirect(_) => {
            let fs = fn_slot.expect("indirect callee slot");
            let fn_in_rax = *rax == fs;
            if *pending != 0 && (!fn_in_rax || *pending != fs) {
                fast_x86::buf_spill_rax(buf, use_rsp, rsp_bias, *pending);
            }
            fast_x86::buf_call_indirect_pair(buf, use_rsp, rsp_bias, fs, fn_in_rax, store0, store1)
        }
    };
    e.calls.push((call_start, call_end, pad));
    *rax = if results.len() == 1 && sig.returns.first().is_some_and(|r| r.ty == Type::I128) {
        0
    } else {
        store0.or(keep_dst).unwrap_or(0)
    };
    *pending = keep_dst.unwrap_or(0);
    *flags = 0xff;
    *zf_slot = 0;
    *rcx_zero = false;
    Ok(true)
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn try_emit_debug_call(
    f: &Function<'_>,
    e: &mut Emitter,
    dvals: &[DebugVal],
    callee: Callee,
    list: &[Value],
    results: &[Value],
    pad: u32,
    use_rsp: bool,
    rsp_bias: i32,
) -> Result<bool> {
    let body = f.body;
    let sig = match callee {
        Callee::Direct(id) => &f.module.func(id).sig,
        Callee::Indirect(sig_id) => f.module.sig(sig_id),
    };
    if sig.call_conv != nanorust_ir::CallConv::C || sig.variadic.is_some() || sig.returns.len() > 2 {
        return Ok(false);
    }
    let mut reg_total = 0usize;
    for p in &sig.params {
        if !matches!(p.kind, ParamKind::Plain | ParamKind::Sret | ParamKind::Zext | ParamKind::Sext)
            || matches!(p.ty, Type::F32 | Type::F64 | Type::V128)
        {
            return Ok(false);
        }
        reg_total += if p.ty == Type::I128 { 2 } else { 1 };
        if reg_total > 6 {
            return Ok(false);
        }
    }
    for (ri, r) in sig.returns.iter().enumerate() {
        if !matches!(r.kind, ParamKind::Plain | ParamKind::Zext | ParamKind::Sext)
            || matches!(r.ty, Type::F32 | Type::F64 | Type::V128)
            || (r.ty == Type::I128 && (ri != 0 || sig.returns.len() != 1))
        {
            return Ok(false);
        }
    }
    let skip = usize::from(matches!(callee, Callee::Indirect(_)));
    let fn_slot = if skip == 1 { Some(debug_mat(f, e, dvals, list[0])) } else { None };
    let mut reg_i = 0usize;
    for (&arg, param) in list[skip..].iter().zip(&sig.params) {
        let rarg = f.resolve(arg);
        let ty = body.value_type(arg);
        if ty == Type::I128 {
            let from = f.slots[rarg.index()];
            fast_x86::emit_debug_arg_load(&mut e.code, use_rsp, rsp_bias, reg_i, 3, from);
            fast_x86::emit_debug_arg_load(&mut e.code, use_rsp, rsp_bias, reg_i + 1, 3, from + 8);
            reg_i += 2;
        } else if (dvals[rarg.index()].flags & DV_DEF) != 0 {
            match e.defs[rarg.index()] {
                Def::Const(imm) => {
                    fast_x86::emit_debug_arg_imm(&mut e.code, reg_i, extend_const(param.kind, ty, imm));
                }
                Def::Stack(disp) => {
                    fast_x86::emit_debug_arg_stack_addr(&mut e.code, use_rsp, rsp_bias, reg_i, disp);
                }
                _ => unreachable!(),
            }
            reg_i += 1;
        } else {
            let from = f.slots[rarg.index()];
            let kind = extend_kind(param.kind, ty)?;
            if e.rax == Some(from) {
                if e.pending == Some(from) {
                    e.pending = None;
                }
                fast_x86::emit_arg_from_rax_kind(&mut e.code, reg_i, kind);
            } else {
                fast_x86::emit_debug_arg_load(&mut e.code, use_rsp, rsp_bias, reg_i, kind, from);
            }
            reg_i += 1;
        }
    }
    let (store0, store1, keep_dst) = match results {
        [] => (None, None, None),
        [res] => {
            if dvals[res.index()].uses == 0 {
                (None, None, None)
            } else {
                let d = f.slots[res.index()];
                if sig.returns[0].ty == Type::I128 {
                    (Some(d), Some(d + 8), None)
                } else if e.keep == Some(d) {
                    (None, None, Some(d))
                } else {
                    (Some(d), None, None)
                }
            }
        }
        [r0, r1] => {
            let s0 = (dvals[r0.index()].uses != 0).then(|| f.slots[r0.index()]);
            let s1 = (dvals[r1.index()].uses != 0).then(|| f.slots[r1.index()]);
            (s0, s1, None)
        }
        _ => return Ok(false),
    };
    let (call_start, call_end) = match callee {
        Callee::Direct(callee_id) => {
            debug_flush_pending(e, use_rsp, rsp_bias, None);
            let start = fast_x86::emit_debug_call_direct_pair(
                &mut e.code,
                &mut e.relocs,
                use_rsp,
                rsp_bias,
                RelocTarget::Symbol(SymbolRef::Func(callee_id)),
                store0,
                store1,
            );
            (start, start + 5)
        }
        Callee::Indirect(_) => {
            let fs = fn_slot.expect("indirect callee slot");
            let fn_in_rax = e.rax == Some(fs);
            debug_flush_pending(e, use_rsp, rsp_bias, fn_in_rax.then_some(fs));
            fast_x86::emit_debug_call_indirect_pair(&mut e.code, use_rsp, rsp_bias, fs, fn_in_rax, store0, store1)
        }
    };
    e.calls.push((call_start, call_end, pad));
    e.rax = if results.len() == 1 && sig.returns.first().is_some_and(|r| r.ty == Type::I128) {
        None
    } else {
        store0.or(keep_dst)
    };
    e.pending = keep_dst;
    e.flags = None;
    e.zf_slot = None;
    e.rcx_imm = None;
    Ok(true)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn try_emit_inst_debug(
    f: &Function<'_>,
    e: &mut Emitter,
    dvals: &[DebugVal],
    inst_data: InstData,
    results: &[Value],
    use_rsp: bool,
    rsp_bias: i32,
) -> Result<bool> {
    let body = f.body;
    match inst_data {
        InstData::Jump { dest } => {
            let fall = f.next == Some(body.block_call(dest).block);
            debug_emit_edge_full(f, e, dvals, dest, fall, use_rsp, rsp_bias);
            Ok(true)
        }
        InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } => {
            let rcond = f.resolve(cond);
            if (dvals[rcond.index()].flags & DV_DEF) != 0
                && let Def::Const(imm) = e.defs[rcond.index()]
            {
                let target = if imm != 0 { then_dest } else { else_dest };
                let fall = f.next == Some(body.block_call(target).block);
                debug_emit_edge_full(f, e, dvals, target, fall, use_rsp, rsp_bias);
                return Ok(true);
            }
            let cc = if let Some(c) = e.flags.take() {
                debug_flush_pending(e, use_rsp, rsp_bias, None);
                c
            } else {
                let w = width(body.value_type(cond))?;
                let cs = debug_mat(f, e, dvals, rcond);
                let in_rax = e.rax == Some(cs);
                debug_flush_pending(e, use_rsp, rsp_bias, in_rax.then_some(cs));
                let mut buf = fast_x86::DebugBuf::open(&mut e.code, 32);
                fast_x86::buf_test_cond(&mut buf, use_rsp, rsp_bias, w, cs, in_rax);
                buf.sync(&mut e.code);
                COND_NE
            };
            let then_args = body.block_call_args(then_dest);
            let else_args = body.block_call_args(else_dest);
            let then_blk = body.block_call(then_dest).block;
            let else_blk = body.block_call(else_dest).block;
            if then_args.is_empty() && else_args.is_empty() {
                if f.next == Some(then_blk) {
                    debug_emit_branch(e, Some(cc ^ 1), else_blk);
                } else if f.next == Some(else_blk) {
                    debug_emit_branch(e, Some(cc), then_blk);
                } else {
                    debug_emit_branch(e, Some(cc), then_blk);
                    debug_emit_branch(e, None, else_blk);
                }
            } else if then_args.is_empty() {
                debug_emit_branch(e, Some(cc), then_blk);
                debug_emit_edge_full(f, e, dvals, else_dest, f.next == Some(else_blk), use_rsp, rsp_bias);
            } else if else_args.is_empty() {
                debug_emit_branch(e, Some(cc ^ 1), else_blk);
                debug_emit_edge_full(f, e, dvals, then_dest, f.next == Some(then_blk), use_rsp, rsp_bias);
            } else {
                e.code.extend_from_slice(&[0x0f, 0x80 + (cc ^ 1), 0, 0, 0, 0]);
                let skip_at = e.code.len() as u32 - 4;
                let skip_idx = e.branches.len();
                e.branches.push((skip_at, 0, 1));
                debug_emit_edge_full(f, e, dvals, then_dest, false, use_rsp, rsp_bias);
                let else_off = e.code.len() as u32;
                e.branches[skip_idx].1 = 0x8000_0000 | else_off;
                e.rax = None;
                e.pending = None;
                e.flags = None;
                e.zf_slot = None;
                e.rcx_imm = None;
                debug_emit_edge_full(f, e, dvals, else_dest, f.next == Some(else_blk), use_rsp, rsp_bias);
            }
            Ok(true)
        }
        InstData::Select { args } if !is_wide(body.value_type(args[1])) => {
            let w = width(body.value_type(args[0]))?;
            width(body.value_type(args[1]))?;
            let dst = f.slots[results[0].index()];
            let keep = e.keep == Some(dst);
            let cond_slot = debug_mat(f, e, dvals, args[0]);
            let t_slot = debug_mat(f, e, dvals, args[1]);
            let f_slot = debug_mat(f, e, dvals, args[2]);
            let cond_in_rax = e.rax == Some(cond_slot) && cond_slot != t_slot && cond_slot != f_slot;
            debug_flush_pending(e, use_rsp, rsp_bias, cond_in_rax.then_some(cond_slot));
            fast_x86::emit_debug_select(&mut e.code, use_rsp, rsp_bias, w, cond_slot, t_slot, f_slot, dst, cond_in_rax, keep);
            e.rax = Some(dst);
            e.pending = keep.then_some(dst);
            e.flags = None;
            e.zf_slot = None;
            if !cond_in_rax {
                e.rcx_imm = None;
            }
            Ok(true)
        }
        InstData::Memset { args } => {
            let rlen = f.resolve(args[2]);
            if (dvals[rlen.index()].flags & DV_DEF) == 0 {
                return Ok(false);
            }
            let Def::Const(len) = e.defs[rlen.index()] else {
                return Ok(false);
            };
            if len == 0 {
                return Ok(true);
            }
            if !(1..=SMALL_COPY_BYTES_MAX).contains(&len) {
                return Ok(false);
            }
            let r0 = f.resolve(args[0]);
            let r1 = f.resolve(args[1]);
            let s0 = if (dvals[r0.index()].flags & DV_DEF) != 0
                && let Def::Stack(d) = e.defs[r0.index()]
            {
                Err(d)
            } else {
                Ok(debug_mat(f, e, dvals, r0))
            };
            let (val_imm, val_slot) = if (dvals[r1.index()].flags & DV_DEF) != 0
                && let Def::Const(v) = e.defs[r1.index()]
            {
                (Some(v as u8), 0)
            } else {
                (None, debug_mat(f, e, dvals, r1))
            };
            let dst = match s0 {
                Err(d) => fast_x86::CopyAddr::Stack(d),
                Ok(s) => {
                    if e.rax == Some(s) {
                        fast_x86::CopyAddr::Rax
                    } else {
                        fast_x86::CopyAddr::Slot(s)
                    }
                }
            };
            let used_rax = matches!(dst, fast_x86::CopyAddr::Rax);
            if let Some(p) = e.pending.take()
                && !used_rax
            {
                fast_x86::emit_debug_spill_rax(&mut e.code, use_rsp, rsp_bias, p);
            }
            fast_x86::emit_memset_direct(&mut e.code, use_rsp, rsp_bias, dst, val_imm, val_slot, len as usize);
            e.rax = None;
            e.flags = None;
            e.rcx_imm = None;
            e.zf_slot = None;
            Ok(true)
        }
        InstData::Switch { arg, table } => {
            let sw = &body.jump_tables[table.index()];
            if !body.block_call_args(sw.default).is_empty() || sw.cases.iter().any(|&(_, call)| !body.block_call_args(call).is_empty()) {
                return Ok(false);
            }
            let w = width(body.value_type(arg))?;
            let slot = debug_mat(f, e, dvals, arg);
            let in_rax = e.rax == Some(slot) && w == 3;
            debug_flush_pending(e, use_rsp, rsp_bias, in_rax.then_some(slot));
            if !in_rax {
                fast_x86::emit_debug_load_rax(&mut e.code, use_rsp, rsp_bias, w, slot);
            }
            for &(key, call) in &sw.cases {
                let rel_at = fast_x86::emit_debug_switch_cmp(&mut e.code, key as u64 as i64);
                let target = body.block_call(call).block;
                e.branches.push((rel_at, target.index() as u32, 1));
            }
            let def_block = body.block_call(sw.default).block;
            if f.next != Some(def_block) {
                debug_emit_branch(e, None, def_block);
            }
            e.rax = None;
            e.flags = None;
            e.zf_slot = None;
            e.rcx_imm = None;
            Ok(true)
        }
        InstData::Invoke {
            callee,
            args,
            normal,
            cleanup,
        } => {
            let pad = e.pads.len() as u32;
            e.pads.push((0, cleanup));
            if !try_emit_debug_call(f, e, dvals, callee, body.list(args), results, pad, use_rsp, rsp_bias)? {
                e.pads.pop();
                return Ok(false);
            }
            debug_emit_edge_full(f, e, dvals, normal, true, use_rsp, rsp_bias);
            Ok(true)
        }
        _ => Ok(false),
    }
}

#[inline(always)]
fn buf_emit_branch(buf: &mut fast_x86::DebugBuf, e: &mut Emitter, cond: Option<u8>, target: Block) {
    let target_off = e.block_offsets[target.index()];
    if target_off != u32::MAX && e.branches.last().is_none_or(|&(at, _, _)| at + 4 <= target_off) {
        let delta = i64::from(target_off) - (buf.len() as i64 + 2);
        if let Ok(rel8) = i8::try_from(delta) {
            match cond {
                None => buf.extend_from_slice(&[0xeb, rel8 as u8]),
                Some(cc) => buf.extend_from_slice(&[0x70 + cc, rel8 as u8]),
            }
            return;
        }
    }
    match cond {
        None => {
            buf.push(0xe9);
            let at = buf.len() as u32;
            buf.extend_from_slice(&[0; 4]);
            e.branches.push((at, target.index() as u32, 0));
        }
        Some(cc) => {
            buf.extend_from_slice(&[0x0f, 0x80 + cc, 0, 0, 0, 0]);
            let at = buf.len() as u32 - 4;
            e.branches.push((at, target.index() as u32, 1));
        }
    }
}

#[inline(always)]
fn buf_edge_no_cycle(f: &Function<'_>, dvals: &[DebugVal], call: BlockCall, has_alias: bool) -> bool {
    let body = f.body;
    let data = body.block_call(call);
    let args = body.list(data.args);
    if args.len() <= 1 {
        return true;
    }
    let params = &body.blocks[data.block.index()].params;
    for (j, &arg) in args.iter().enumerate() {
        let r = if has_alias { body.resolve(arg) } else { arg };
        let ri = r.index();
        let slot_a = if (dvals[ri].flags & DV_DEF) == 0 { f.slots[ri] } else { 0 };
        for (i, &p) in params.iter().enumerate() {
            if i != j && (p == r || (slot_a != 0 && slot_a == f.slots[p.index()])) {
                return false;
            }
        }
    }
    true
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn buf_emit_move_val(
    buf: &mut fast_x86::DebugBuf,
    f: &Function<'_>,
    e: &Emitter,
    dvals: &[DebugVal],
    arg: Value,
    to: i32,
    has_alias: bool,
    use_rsp: bool,
    rsp_bias: i32,
    rax: &mut i32,
    pending: &mut i32,
    flags: u8,
    zf_slot: &mut i32,
    rcx_zero: &mut bool,
) {
    let rarg = if has_alias { f.body.resolve(arg) } else { arg };
    let ai = rarg.index();
    if (dvals[ai].flags & DV_DEF) != 0 {
        match e.defs[ai] {
            Def::Const(imm) => {
                if imm == 0 && flags == 0xff {
                    fast_x86::buf_zero_store(buf, use_rsp, rsp_bias, 3, to, *rcx_zero);
                    *rcx_zero = true;
                    if *rax == to {
                        *rax = 0;
                    }
                } else {
                    if i32::try_from(imm).is_err() && *pending != 0 {
                        fast_x86::buf_spill_rax(buf, use_rsp, rsp_bias, *pending);
                        *pending = 0;
                    }
                    fast_x86::buf_const_store64(buf, use_rsp, rsp_bias, imm, to);
                    if i32::try_from(imm).is_err() {
                        *rax = to;
                    } else if *rax == to {
                        *rax = 0;
                    }
                }
                *zf_slot = 0;
            }
            Def::Stack(disp) => {
                if *pending != 0 {
                    fast_x86::buf_spill_rax(buf, use_rsp, rsp_bias, *pending);
                    *pending = 0;
                }
                fast_x86::buf_stack_addr_store(buf, use_rsp, rsp_bias, disp, to);
                *rax = to;
                *zf_slot = 0;
            }
            _ => unreachable!(),
        }
    } else {
        let from = f.slots[ai];
        if from != to {
            let in_rax = *rax == from;
            if *pending != 0 && (!in_rax || *pending != from) {
                fast_x86::buf_spill_rax(buf, use_rsp, rsp_bias, *pending);
            }
            *pending = 0;
            fast_x86::buf_copy(buf, use_rsp, rsp_bias, from, to, in_rax, false);
            *rax = to;
            *zf_slot = 0;
        } else if *pending == from {
            fast_x86::buf_spill_rax(buf, use_rsp, rsp_bias, *pending);
            *pending = 0;
        }
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn buf_emit_edge_unchecked(
    buf: &mut fast_x86::DebugBuf,
    f: &Function<'_>,
    e: &mut Emitter,
    dvals: &[DebugVal],
    call: BlockCall,
    fall: bool,
    has_alias: bool,
    use_rsp: bool,
    rsp_bias: i32,
    rax: &mut i32,
    pending: &mut i32,
    flags: u8,
    zf_slot: &mut i32,
    rcx_zero: &mut bool,
) {
    let body = f.body;
    let data = body.block_call(call);
    let args = body.list(data.args);
    let params = &body.blocks[data.block.index()].params;
    if !args.is_empty() {
        buf.ensure(&mut e.code, args.len().saturating_mul(28) + 32);
        let first = if args.len() > 1 && *rax != 0 {
            let rax_slot = *rax;
            params.iter().zip(args).position(|(&param, &arg)| {
                let r = if has_alias { body.resolve(arg) } else { arg };
                !is_wide(body.values[param.index()].ty)
                    && (dvals[r.index()].flags & DV_DEF) == 0
                    && f.slots[r.index()] == rax_slot
                    && f.slots[param.index()] != rax_slot
            })
        } else {
            None
        };
        if let Some(k) = first {
            buf_emit_move_val(
                buf,
                f,
                e,
                dvals,
                args[k],
                f.slots[params[k].index()],
                has_alias,
                use_rsp,
                rsp_bias,
                rax,
                pending,
                flags,
                zf_slot,
                rcx_zero,
            );
        }
        for (idx, (&param, &arg)) in params.iter().zip(args).enumerate() {
            if first == Some(idx) {
                continue;
            }
            if is_wide(body.values[param.index()].ty) {
                let r = if has_alias { body.resolve(arg) } else { arg };
                let from = f.slots[r.index()];
                let to = f.slots[param.index()];
                if from != to {
                    fast_x86::buf_copy128(buf, use_rsp, rsp_bias, from, to);
                }
            } else {
                buf_emit_move_val(
                    buf,
                    f,
                    e,
                    dvals,
                    arg,
                    f.slots[param.index()],
                    has_alias,
                    use_rsp,
                    rsp_bias,
                    rax,
                    pending,
                    flags,
                    zf_slot,
                    rcx_zero,
                );
            }
        }
    }
    if fall {
        *pending = 0;
    }
    if !fall || f.next != Some(data.block) {
        buf_emit_branch(buf, e, None, data.block);
        *rax = 0;
        *zf_slot = 0;
        *rcx_zero = false;
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn buf_emit_libcall(
    buf: &mut fast_x86::DebugBuf,
    f: &Function<'_>,
    e: &mut Emitter,
    dvals: &[DebugVal],
    name: &'static str,
    args: [Value; 3],
    set: bool,
    has_alias: bool,
    use_rsp: bool,
    rsp_bias: i32,
    rax: &mut i32,
    pending: &mut i32,
    flags: &mut u8,
    zf_slot: &mut i32,
    rcx_zero: &mut bool,
) -> Result<()> {
    buf.ensure(&mut e.code, 96);
    let body = f.body;
    for (reg_i, &arg) in args.iter().enumerate() {
        let rarg = if has_alias { body.resolve(arg) } else { arg };
        let rai = rarg.index();
        let ty = body.values[arg.index()].ty;
        let param_kind = if set && reg_i == 1 { ParamKind::Zext } else { ParamKind::Plain };
        if (dvals[rai].flags & DV_DEF) != 0 {
            match e.defs[rai] {
                Def::Const(imm) => {
                    fast_x86::buf_arg_imm(buf, reg_i, extend_const(param_kind, ty, imm));
                }
                Def::Stack(disp) => {
                    fast_x86::buf_arg_stack_addr(buf, use_rsp, rsp_bias, reg_i, disp);
                }
                _ => unreachable!(),
            }
        } else {
            let from = f.slots[rai];
            let kind = extend_kind(param_kind, ty)?;
            if *rax == from {
                if *pending == from {
                    *pending = 0;
                }
                fast_x86::buf_arg_from_rax_kind(buf, reg_i, kind);
            } else {
                fast_x86::buf_arg_load(buf, use_rsp, rsp_bias, reg_i, kind, from);
            }
        }
    }
    if *pending != 0 {
        fast_x86::buf_spill_rax(buf, use_rsp, rsp_bias, *pending);
    }
    let start = fast_x86::buf_call_direct_pair(buf, &mut e.relocs, use_rsp, rsp_bias, RelocTarget::Extern(name), None, None);
    e.calls.push((start, start + 5, u32::MAX));
    *rax = 0;
    *pending = 0;
    *flags = 0xff;
    *zf_slot = 0;
    *rcx_zero = false;
    Ok(())
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn buf_materialize_cold(
    f: &Function<'_>,
    e: &mut Emitter,
    buf: &mut fast_x86::DebugBuf,
    rv: Value,
    rax: &mut i32,
    pending: &mut i32,
    flags: &mut u8,
    zf_slot: &mut i32,
    zf_w: &mut u8,
    rcx_zero: &mut bool,
) {
    buf.sync(&mut e.code);
    e.rax = (*rax != 0).then_some(*rax);
    e.pending = (*pending != 0).then_some(*pending);
    e.flags = (*flags != 0xff).then_some(*flags);
    e.zf_slot = (*zf_slot != 0).then_some((*zf_slot, *zf_w));
    e.rcx_imm = (*rcx_zero).then_some(0);
    let vi = rv.index();
    if e.def_stamps.len() <= vi {
        e.def_stamps.resize(vi + 1, 0);
    }
    e.def_stamps[vi] = e.serial;
    f.materialize(e, rv);
    *rax = e.rax.unwrap_or(0);
    *pending = e.pending.unwrap_or(0);
    *flags = e.flags.unwrap_or(0xff);
    (*zf_slot, *zf_w) = e.zf_slot.unwrap_or((0, 0));
    *rcx_zero = e.rcx_imm == Some(0);
    *buf = fast_x86::DebugBuf::open(&mut e.code, 128);
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn emit_debug_blocks_rsp(
    f: &mut Function<'_>,
    e: &mut Emitter,
    dvals: &[DebugVal],
    entry: Block,
    elided_stores: &[u32],
    has_alias: bool,
    rsp_bias: i32,
) -> Result<()> {
    emit_debug_blocks_inner(true, f, e, dvals, entry, elided_stores, has_alias, rsp_bias)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn emit_debug_blocks_rbp(
    f: &mut Function<'_>,
    e: &mut Emitter,
    dvals: &[DebugVal],
    entry: Block,
    elided_stores: &[u32],
    has_alias: bool,
    rsp_bias: i32,
) -> Result<()> {
    emit_debug_blocks_inner(false, f, e, dvals, entry, elided_stores, has_alias, rsp_bias)
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn emit_debug_blocks_inner(
    use_rsp: bool,
    f: &mut Function<'_>,
    e: &mut Emitter,
    dvals: &[DebugVal],
    entry: Block,
    elided_stores: &[u32],
    has_alias: bool,
    rsp_bias: i32,
) -> Result<()> {
    let body = f.body;
    let insts_data = body.insts.as_slice();
    let values = body.values.as_slice();
    let results_tbl = body.results.as_slice();
    let pool = body.pool.as_slice();
    let has_elided = !elided_stores.is_empty();
    let mut buf = fast_x86::DebugBuf::open(&mut e.code, 256);

    for (position, &block) in body.layout.iter().enumerate() {
        let mut rax: i32 = 0;
        let mut pending: i32 = 0;
        let mut flags: u8 = 0xff;
        let mut zf_slot: i32 = 0;
        let mut zf_w: u8 = 0;
        let mut rcx_zero = false;
        e.epoch += 1;
        e.block_offsets[block.index()] = buf.len() as u32;
        f.next = body.layout.get(position + 1).copied();
        let next_blk = f.next;
        let insts = body.blocks[block.index()].insts.as_slice();
        let is_entry_block = has_elided && block == entry;

        for (idx, &inst) in insts.iter().enumerate() {
            let ii = inst.index();
            if is_entry_block && elided_stores.contains(&(ii as u32)) {
                continue;
            }
            let inst_data = insts_data[ii];
            if matches!(inst_data, InstData::Fconst { .. }) || matches!(inst_data, InstData::Iconst { ty, .. } if !is_wide(ty)) {
                continue;
            }
            buf.ensure(&mut e.code, 128);
            match inst_data {
                InstData::Trap | InstData::Unreachable => {
                    pending = 0;
                    buf.extend_from_slice(&[0x0f, 0x0b]);
                    continue;
                }
                InstData::Iconst { ty: Type::I128, imm } => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    if dvals[ri].uses == 0 {
                        continue;
                    }
                    let dst = f.slots[ri];
                    let lo = imm as i64;
                    let hi = (imm >> 64) as i64;
                    if (i32::try_from(lo).is_err() || i32::try_from(hi).is_err()) && pending != 0 {
                        fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                        pending = 0;
                    }
                    if lo == 0 && flags == 0xff {
                        fast_x86::buf_zero_store(&mut buf, use_rsp, rsp_bias, 3, dst, rcx_zero);
                        rcx_zero = true;
                    } else {
                        fast_x86::buf_const_store64(&mut buf, use_rsp, rsp_bias, lo, dst);
                    }
                    if hi == 0 && flags == 0xff {
                        fast_x86::buf_zero_store(&mut buf, use_rsp, rsp_bias, 3, dst + 8, rcx_zero);
                        rcx_zero = true;
                    } else {
                        fast_x86::buf_const_store64(&mut buf, use_rsp, rsp_bias, hi, dst + 8);
                    }
                    if i32::try_from(lo).is_err() || i32::try_from(hi).is_err() || rax == dst || rax == dst + 8 {
                        rax = 0;
                    }
                    zf_slot = 0;
                    continue;
                }
                InstData::Load { ty, offset, addr, .. } => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    let dst = f.slots[ri];
                    let raddr = if has_alias { body.resolve(addr) } else { addr };
                    let rai = raddr.index();
                    if is_wide(ty) {
                        if (dvals[rai].flags & DV_DEF) != 0
                            && let Def::Stack(base) = e.defs[rai]
                            && offset.abs() <= 0x1000_0000
                        {
                            fast_x86::buf_copy128(&mut buf, use_rsp, rsp_bias, base + offset, dst);
                        } else {
                            if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                                buf_materialize_cold(
                                    f,
                                    e,
                                    &mut buf,
                                    raddr,
                                    &mut rax,
                                    &mut pending,
                                    &mut flags,
                                    &mut zf_slot,
                                    &mut zf_w,
                                    &mut rcx_zero,
                                );
                            }
                            let base_slot = f.slots[rai];
                            let in_rax = rax == base_slot;
                            if pending != 0 {
                                if !in_rax || pending != base_slot {
                                    fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                }
                                pending = 0;
                            }
                            fast_x86::buf_load128_base(&mut buf, use_rsp, rsp_bias, base_slot, offset, dst, in_rax);
                            if !in_rax {
                                rcx_zero = false;
                            }
                        }
                        if rax == dst {
                            rax = 0;
                        }
                        continue;
                    }
                    let w = debug_width(ty);
                    let rdv = dvals[ri];
                    let dead = rdv.uses == 0;
                    let keep = dead || (rdv.uses == 1 && (rdv.flags & (DV_SHARED | DV_DEF)) == 0);
                    if (dvals[rai].flags & DV_DEF) != 0
                        && let Def::Stack(base) = e.defs[rai]
                        && offset.abs() <= 0x1000_0000
                    {
                        if pending != 0 {
                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                        }
                        fast_x86::buf_load_slot(&mut buf, use_rsp, rsp_bias, w, base + offset, dst, keep);
                    } else {
                        if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                raddr,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        let base_slot = f.slots[rai];
                        let in_rax = rax == base_slot;
                        if pending != 0 && (!in_rax || pending != base_slot) {
                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                        }
                        fast_x86::buf_load_base(&mut buf, use_rsp, rsp_bias, w, base_slot, offset, dst, in_rax, keep);
                    }
                    rax = if dead { 0 } else { dst };
                    pending = if !dead && keep { dst } else { 0 };
                    flags = 0xff;
                    zf_slot = 0;
                    rcx_zero = false;
                    continue;
                }
                InstData::Store { offset, args, .. } => {
                    let val_ty = values[args[0].index()].ty;
                    let rval = if has_alias { body.resolve(args[0]) } else { args[0] };
                    let raddr = if has_alias { body.resolve(args[1]) } else { args[1] };
                    let rvi = rval.index();
                    let rai = raddr.index();
                    if is_wide(val_ty) {
                        if (dvals[rvi].flags & DV_DEF) != 0 && e.stored[rvi] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                rval,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        let val_slot = f.slots[rvi];
                        if (dvals[rai].flags & DV_DEF) != 0
                            && let Def::Stack(base) = e.defs[rai]
                            && offset.abs() <= 0x1000_0000
                        {
                            fast_x86::buf_copy128(&mut buf, use_rsp, rsp_bias, val_slot, base + offset);
                        } else {
                            if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                                buf_materialize_cold(
                                    f,
                                    e,
                                    &mut buf,
                                    raddr,
                                    &mut rax,
                                    &mut pending,
                                    &mut flags,
                                    &mut zf_slot,
                                    &mut zf_w,
                                    &mut rcx_zero,
                                );
                            }
                            let base_slot = f.slots[rai];
                            let in_rax = rax == base_slot;
                            if pending != 0 {
                                if !in_rax || pending != base_slot {
                                    fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                }
                                pending = 0;
                            }
                            fast_x86::buf_store128_base(&mut buf, use_rsp, rsp_bias, base_slot, offset, val_slot, in_rax);
                            if !in_rax {
                                rcx_zero = false;
                            }
                        }
                        continue;
                    }
                    let w = debug_width(val_ty);
                    let stack_disp = if (dvals[rai].flags & DV_DEF) != 0
                        && let Def::Stack(base) = e.defs[rai]
                        && offset.abs() <= 0x1000_0000
                    {
                        Some(base + offset)
                    } else {
                        None
                    };
                    let val_imm = if (dvals[rvi].flags & DV_DEF) != 0
                        && let Def::Const(imm) = e.defs[rvi]
                    {
                        imm32(imm)
                    } else {
                        None
                    };
                    match (stack_disp, val_imm) {
                        (Some(disp), Some(imm)) => {
                            if imm == 0 && flags == 0xff && w >= 2 {
                                fast_x86::buf_zero_store(&mut buf, use_rsp, rsp_bias, w, disp, rcx_zero);
                                rcx_zero = true;
                            } else {
                                fast_x86::buf_store_slot_imm(&mut buf, use_rsp, rsp_bias, w, disp, i64::from(imm));
                            }
                            if rax != 0 && (rax - disp).abs() < 8 {
                                rax = 0;
                            }
                            zf_slot = 0;
                        }
                        (Some(disp), None) => {
                            if (dvals[rvi].flags & DV_DEF) != 0 && e.stored[rvi] != e.epoch {
                                buf_materialize_cold(
                                    f,
                                    e,
                                    &mut buf,
                                    rval,
                                    &mut rax,
                                    &mut pending,
                                    &mut flags,
                                    &mut zf_slot,
                                    &mut zf_w,
                                    &mut rcx_zero,
                                );
                            }
                            let val_slot = f.slots[rvi];
                            let in_rax = rax == val_slot;
                            if pending != 0 {
                                if !in_rax || pending != val_slot {
                                    fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                }
                                pending = 0;
                            }
                            fast_x86::buf_store_slot(&mut buf, use_rsp, rsp_bias, w, disp, val_slot, in_rax);
                            rax = if w < 3 && (val_slot - disp).abs() < 8 { 0 } else { val_slot };
                            flags = 0xff;
                            zf_slot = 0;
                            rcx_zero = false;
                        }
                        (None, Some(imm)) => {
                            if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                                buf_materialize_cold(
                                    f,
                                    e,
                                    &mut buf,
                                    raddr,
                                    &mut rax,
                                    &mut pending,
                                    &mut flags,
                                    &mut zf_slot,
                                    &mut zf_w,
                                    &mut rcx_zero,
                                );
                            }
                            let base_slot = f.slots[rai];
                            let in_rax = rax == base_slot;
                            if pending != 0 {
                                if !in_rax || pending != base_slot {
                                    fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                }
                                pending = 0;
                            }
                            if imm == 0 && flags == 0xff && w >= 2 {
                                fast_x86::buf_zero_store_base(&mut buf, use_rsp, rsp_bias, w, base_slot, offset, in_rax, rcx_zero);
                                rcx_zero = true;
                            } else {
                                fast_x86::buf_store_base_imm(&mut buf, use_rsp, rsp_bias, w, base_slot, offset, i64::from(imm), in_rax);
                                rcx_zero = false;
                            }
                            rax = base_slot;
                            flags = 0xff;
                            zf_slot = 0;
                        }
                        (None, None) => {
                            if (dvals[rvi].flags & DV_DEF) != 0 && e.stored[rvi] != e.epoch {
                                buf_materialize_cold(
                                    f,
                                    e,
                                    &mut buf,
                                    rval,
                                    &mut rax,
                                    &mut pending,
                                    &mut flags,
                                    &mut zf_slot,
                                    &mut zf_w,
                                    &mut rcx_zero,
                                );
                            }
                            if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                                buf_materialize_cold(
                                    f,
                                    e,
                                    &mut buf,
                                    raddr,
                                    &mut rax,
                                    &mut pending,
                                    &mut flags,
                                    &mut zf_slot,
                                    &mut zf_w,
                                    &mut rcx_zero,
                                );
                            }
                            let val_slot = f.slots[rvi];
                            let base_slot = f.slots[rai];
                            if rax == base_slot && base_slot != val_slot {
                                if pending != 0 {
                                    if pending != base_slot {
                                        fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                    }
                                    pending = 0;
                                }
                                fast_x86::buf_store_base_rax(&mut buf, use_rsp, rsp_bias, w, val_slot, offset);
                                rcx_zero = false;
                                zf_slot = 0;
                            } else {
                                let in_rax = rax == val_slot;
                                if pending != 0 {
                                    if !in_rax || pending != val_slot {
                                        fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                    }
                                    pending = 0;
                                }
                                fast_x86::buf_store_base(&mut buf, use_rsp, rsp_bias, w, base_slot, offset, val_slot, in_rax);
                                rax = val_slot;
                                flags = 0xff;
                                zf_slot = 0;
                                rcx_zero = false;
                            }
                        }
                    }
                    continue;
                }
                InstData::Binary { op, args: [a, b] } => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    let rdv = dvals[ri];
                    if (rdv.flags & DV_DEF) != 0 {
                        continue;
                    }
                    if rdv.uses == 0
                        && !matches!(
                            op,
                            BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem | BinaryOp::Frem
                        )
                    {
                        continue;
                    }
                    let ty = values[a.index()].ty;
                    if !matches!(ty, Type::I128 | Type::V128 | Type::F32 | Type::F64) {
                        let w = debug_width(ty);
                        let dst = f.slots[ri];
                        let keep = rdv.uses == 1 && (rdv.flags & DV_SHARED) == 0;
                        let ra = if has_alias { body.resolve(a) } else { a };
                        let rb = if has_alias { body.resolve(b) } else { b };
                        let rai = ra.index();
                        let rbi = rb.index();
                        match op {
                            BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul => {
                                let (op_idx, comm) = match op {
                                    BinaryOp::Iadd => (0usize, true),
                                    BinaryOp::Isub => (1, false),
                                    BinaryOp::Band => (2, true),
                                    BinaryOp::Bor => (3, true),
                                    BinaryOp::Bxor => (4, true),
                                    _ => (5, true),
                                };
                                let mut imm_fall = false;
                                let imm_pair = if (dvals[rbi].flags & DV_DEF) != 0
                                    && let Def::Const(imm) = e.defs[rbi]
                                {
                                    if let Some(small) = imm32(imm) {
                                        Some((ra, small))
                                    } else if w == 3 {
                                        imm_fall = true;
                                        None
                                    } else {
                                        None
                                    }
                                } else if comm
                                    && (dvals[rai].flags & DV_DEF) != 0
                                    && let Def::Const(imm) = e.defs[rai]
                                {
                                    if let Some(small) = imm32(imm) {
                                        Some((rb, small))
                                    } else if w == 3 {
                                        imm_fall = true;
                                        None
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                };
                                if !imm_fall {
                                    if let Some((first, small)) = imm_pair {
                                        let imm = i64::from(small);
                                        let fi = first.index();
                                        if (dvals[fi].flags & DV_DEF) != 0 && e.stored[fi] != e.epoch {
                                            buf_materialize_cold(
                                                f,
                                                e,
                                                &mut buf,
                                                first,
                                                &mut rax,
                                                &mut pending,
                                                &mut flags,
                                                &mut zf_slot,
                                                &mut zf_w,
                                                &mut rcx_zero,
                                            );
                                        }
                                        let first_slot = f.slots[fi];
                                        if (op_idx == 5 || op_idx == 2) && imm == 0 && flags == 0xff {
                                            fast_x86::buf_zero_store(&mut buf, use_rsp, rsp_bias, 3, dst, rcx_zero);
                                            rcx_zero = true;
                                            if rax == dst {
                                                rax = 0;
                                            }
                                            if pending == dst {
                                                pending = 0;
                                            }
                                            zf_slot = 0;
                                            continue;
                                        }
                                        if (op_idx == 5 && imm == 1) || (matches!(op_idx, 0 | 1 | 3 | 4) && imm == 0) {
                                            if first_slot != dst {
                                                let in_rax = rax == first_slot;
                                                if pending != 0 && (!in_rax || pending != first_slot) {
                                                    fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                                }
                                                fast_x86::buf_copy(&mut buf, use_rsp, rsp_bias, first_slot, dst, in_rax, keep);
                                                rax = dst;
                                                pending = if keep { dst } else { 0 };
                                                flags = 0xff;
                                                zf_slot = 0;
                                                rcx_zero = false;
                                            } else if pending == first_slot && !keep {
                                                fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                                pending = 0;
                                            }
                                            continue;
                                        }
                                        if op_idx == 5 && imm > 1 && (imm as u64).is_power_of_two() {
                                            let k = (imm as u64).trailing_zeros();
                                            if u64::from(k) < (8u64 << w) {
                                                let in_rax = rax == first_slot;
                                                if pending != 0 && (!in_rax || pending != first_slot) {
                                                    fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                                }
                                                fast_x86::buf_shift_imm(
                                                    &mut buf, use_rsp, rsp_bias, 0, w, first_slot, dst, k as u8, in_rax, keep,
                                                );
                                                rax = dst;
                                                pending = if keep { dst } else { 0 };
                                                flags = 0xff;
                                                zf_slot = 0;
                                                continue;
                                            }
                                        }
                                        if !((op_idx == 5 || op_idx == 2) && imm == 0) {
                                            let in_rax = rax == first_slot;
                                            if pending != 0 && (!in_rax || pending != first_slot) {
                                                fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                            }
                                            fast_x86::buf_bin_imm(
                                                &mut buf,
                                                use_rsp,
                                                rsp_bias,
                                                op_idx,
                                                w == 3,
                                                first_slot,
                                                dst,
                                                imm,
                                                in_rax,
                                                keep,
                                            );
                                            rax = dst;
                                            pending = if keep { dst } else { 0 };
                                            flags = 0xff;
                                            if op_idx < 5 && w >= 2 {
                                                zf_slot = dst;
                                                zf_w = w as u8;
                                            } else {
                                                zf_slot = 0;
                                            }
                                            continue;
                                        }
                                    } else {
                                        if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                                            buf_materialize_cold(
                                                f,
                                                e,
                                                &mut buf,
                                                ra,
                                                &mut rax,
                                                &mut pending,
                                                &mut flags,
                                                &mut zf_slot,
                                                &mut zf_w,
                                                &mut rcx_zero,
                                            );
                                        }
                                        if (dvals[rbi].flags & DV_DEF) != 0 && e.stored[rbi] != e.epoch {
                                            buf_materialize_cold(
                                                f,
                                                e,
                                                &mut buf,
                                                rb,
                                                &mut rax,
                                                &mut pending,
                                                &mut flags,
                                                &mut zf_slot,
                                                &mut zf_w,
                                                &mut rcx_zero,
                                            );
                                        }
                                        let mut a_slot = f.slots[rai];
                                        let mut b_slot = f.slots[rbi];
                                        if comm && rax == b_slot && rax != a_slot {
                                            std::mem::swap(&mut a_slot, &mut b_slot);
                                        }
                                        let in_rax = rax == a_slot;
                                        if pending != 0 && (!in_rax || pending != a_slot) {
                                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                        }
                                        fast_x86::buf_bin_mem(
                                            &mut buf,
                                            use_rsp,
                                            rsp_bias,
                                            op_idx,
                                            w == 3,
                                            a_slot,
                                            b_slot,
                                            dst,
                                            in_rax,
                                            keep,
                                        );
                                        rax = dst;
                                        pending = if keep { dst } else { 0 };
                                        flags = 0xff;
                                        if op_idx < 5 && w >= 2 {
                                            zf_slot = dst;
                                            zf_w = w as u8;
                                        } else {
                                            zf_slot = 0;
                                        }
                                        rcx_zero = false;
                                        continue;
                                    }
                                }
                            }
                            BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr => {
                                if (dvals[rbi].flags & DV_DEF) != 0
                                    && let Def::Const(imm) = e.defs[rbi]
                                {
                                    if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                                        buf_materialize_cold(
                                            f,
                                            e,
                                            &mut buf,
                                            ra,
                                            &mut rax,
                                            &mut pending,
                                            &mut flags,
                                            &mut zf_slot,
                                            &mut zf_w,
                                            &mut rcx_zero,
                                        );
                                    }
                                    let amt = ((imm as u64) & ((8u64 << w) - 1)) as u8;
                                    let a_slot = f.slots[rai];
                                    if amt == 0 {
                                        if a_slot != dst {
                                            let in_rax = rax == a_slot;
                                            if pending != 0 && (!in_rax || pending != a_slot) {
                                                fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                            }
                                            fast_x86::buf_copy(&mut buf, use_rsp, rsp_bias, a_slot, dst, in_rax, keep);
                                            rax = dst;
                                            pending = if keep { dst } else { 0 };
                                            flags = 0xff;
                                            zf_slot = 0;
                                            rcx_zero = false;
                                        } else if pending == a_slot && !keep {
                                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                            pending = 0;
                                        }
                                    } else {
                                        let op_idx = match op {
                                            BinaryOp::Ishl => 0,
                                            BinaryOp::Ushr => 1,
                                            BinaryOp::Sshr => 2,
                                            BinaryOp::Rotl => 3,
                                            _ => 4,
                                        };
                                        let can_chain = op_idx == 0 || op_idx >= 3 || w >= 2;
                                        let in_rax = can_chain && rax == a_slot;
                                        if pending != 0 && (!in_rax || pending != a_slot) {
                                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                        }
                                        fast_x86::buf_shift_imm(&mut buf, use_rsp, rsp_bias, op_idx, w, a_slot, dst, amt, in_rax, keep);
                                        rax = dst;
                                        pending = if keep { dst } else { 0 };
                                        flags = 0xff;
                                        zf_slot = 0;
                                    }
                                    continue;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                InstData::Icmp { cond, args: [a, b] } => {
                    let res = pool[results_tbl[ii].start as usize];
                    let ri = res.index();
                    let rdv = dvals[ri];
                    if rdv.uses == 0 {
                        continue;
                    }
                    if values[a.index()].ty != Type::I128 {
                        let w = debug_width(values[a.index()].ty);
                        let dst = f.slots[ri];
                        let fused = if let Some(&next) = insts.get(idx + 1)
                            && let InstData::Brif { cond: bcond, .. } = insts_data[next.index()]
                        {
                            let rc = if has_alias { body.resolve(bcond) } else { bcond };
                            rc == res
                        } else {
                            false
                        };
                        let lone = rdv.uses == 1 && (rdv.flags & (DV_SHARED | DV_DEF)) == 0;
                        let flags_only = fused && lone;
                        let ra0 = if has_alias { body.resolve(a) } else { a };
                        let rb0 = if has_alias { body.resolve(b) } else { b };
                        let a_is_c = (dvals[ra0.index()].flags & DV_DEF) != 0 && matches!(e.defs[ra0.index()], Def::Const(_));
                        let b_is_c = (dvals[rb0.index()].flags & DV_DEF) != 0 && matches!(e.defs[rb0.index()], Def::Const(_));
                        let (cond, ra, rb) = if a_is_c && !b_is_c {
                            (swap_cond(cond), rb0, ra0)
                        } else {
                            (cond, ra0, rb0)
                        };
                        let cidx = cond_index(cond);
                        let rai = ra.index();
                        let rbi = rb.index();
                        let cmp_imm = if (dvals[rbi].flags & DV_DEF) != 0
                            && let Def::Const(imm) = e.defs[rbi]
                        {
                            let signed = (2..6).contains(&cidx);
                            let adj = match (w, signed) {
                                (0, false) => imm & 0xff,
                                (1, false) => imm & 0xffff,
                                _ => imm,
                            };
                            imm32(adj).map(i64::from)
                        } else {
                            None
                        };
                        if let Some(imm) = cmp_imm {
                            if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                                buf_materialize_cold(
                                    f,
                                    e,
                                    &mut buf,
                                    ra,
                                    &mut rax,
                                    &mut pending,
                                    &mut flags,
                                    &mut zf_slot,
                                    &mut zf_w,
                                    &mut rcx_zero,
                                );
                            }
                            let a_slot = f.slots[rai];
                            if flags_only && imm == 0 && matches!(cond, IntCC::Eq | IntCC::Ne) && zf_slot == a_slot && zf_w == w as u8 {
                                flags = stencil::CONDS[cidx].code();
                                continue;
                            }
                            let in_rax = rax == a_slot;
                            if pending != 0 {
                                if !in_rax || pending != a_slot {
                                    fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                }
                                pending = 0;
                            }
                            let keep = false;
                            fast_x86::buf_icmp_imm(&mut buf, use_rsp, rsp_bias, cidx, w, a_slot, dst, imm, in_rax, keep, flags_only);
                            if flags_only {
                                rax = if w == 3 { a_slot } else { 0 };
                                flags = stencil::CONDS[cidx].code();
                            } else {
                                rax = dst;
                                pending = if keep { dst } else { 0 };
                                flags = if fused { stencil::CONDS[cidx].code() } else { 0xff };
                            }
                            zf_slot = 0;
                            rcx_zero = false;
                            continue;
                        }
                        if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                ra,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        if (dvals[rbi].flags & DV_DEF) != 0 && e.stored[rbi] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                rb,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        let mut a_slot = f.slots[rai];
                        let mut b_slot = f.slots[rbi];
                        let mut cidx = cidx;
                        if rax == b_slot && rax != a_slot {
                            const SWAP_COND: [usize; 10] = [0, 1, 4, 5, 2, 3, 8, 9, 6, 7];
                            std::mem::swap(&mut a_slot, &mut b_slot);
                            cidx = SWAP_COND[cidx];
                        }
                        let in_rax = rax == a_slot;
                        if pending != 0 {
                            if !in_rax || pending != a_slot {
                                fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                            }
                            pending = 0;
                        }
                        let keep = false;
                        fast_x86::buf_icmp_mem(&mut buf, use_rsp, rsp_bias, cidx, w, a_slot, b_slot, dst, in_rax, keep, flags_only);
                        if flags_only {
                            rax = a_slot;
                            flags = stencil::CONDS[cidx].code();
                        } else {
                            rax = dst;
                            pending = if keep { dst } else { 0 };
                            flags = if fused { stencil::CONDS[cidx].code() } else { 0xff };
                        }
                        zf_slot = 0;
                        rcx_zero = false;
                        continue;
                    }
                }
                InstData::Jump { dest } => {
                    if buf_edge_no_cycle(f, dvals, dest, has_alias) {
                        buf_emit_edge_unchecked(
                            &mut buf,
                            f,
                            e,
                            dvals,
                            dest,
                            true,
                            has_alias,
                            use_rsp,
                            rsp_bias,
                            &mut rax,
                            &mut pending,
                            flags,
                            &mut zf_slot,
                            &mut rcx_zero,
                        );
                        continue;
                    }
                }
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } if buf_edge_no_cycle(f, dvals, then_dest, has_alias) && buf_edge_no_cycle(f, dvals, else_dest, has_alias) => {
                    let rcond = if has_alias { body.resolve(cond) } else { cond };
                    let rci = rcond.index();
                    if (dvals[rci].flags & DV_DEF) != 0
                        && let Def::Const(imm) = e.defs[rci]
                    {
                        let target = if imm != 0 { then_dest } else { else_dest };
                        buf_emit_edge_unchecked(
                            &mut buf,
                            f,
                            e,
                            dvals,
                            target,
                            true,
                            has_alias,
                            use_rsp,
                            rsp_bias,
                            &mut rax,
                            &mut pending,
                            flags,
                            &mut zf_slot,
                            &mut rcx_zero,
                        );
                        continue;
                    }
                    let cc = if flags != 0xff {
                        let c = flags;
                        flags = 0xff;
                        if pending != 0 {
                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                            pending = 0;
                        }
                        c
                    } else {
                        let w = debug_width(values[cond.index()].ty);
                        if (dvals[rci].flags & DV_DEF) != 0 && e.stored[rci] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                rcond,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        let cs = f.slots[rci];
                        let in_rax = rax == cs;
                        if pending != 0 && !(in_rax && pending == cs) {
                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                        }
                        pending = 0;
                        fast_x86::buf_test_cond(&mut buf, use_rsp, rsp_bias, w, cs, in_rax);
                        COND_NE
                    };
                    let then_empty = body.block_call(then_dest).args.is_empty();
                    let else_empty = body.block_call(else_dest).args.is_empty();
                    let then_blk = body.block_call(then_dest).block;
                    let else_blk = body.block_call(else_dest).block;
                    if then_empty && else_empty {
                        if next_blk == Some(then_blk) {
                            buf_emit_branch(&mut buf, e, Some(cc ^ 1), else_blk);
                        } else if next_blk == Some(else_blk) {
                            buf_emit_branch(&mut buf, e, Some(cc), then_blk);
                        } else {
                            buf_emit_branch(&mut buf, e, Some(cc), then_blk);
                            buf_emit_branch(&mut buf, e, None, else_blk);
                            rax = 0;
                            zf_slot = 0;
                            rcx_zero = false;
                        }
                    } else if then_empty {
                        buf_emit_branch(&mut buf, e, Some(cc), then_blk);
                        buf_emit_edge_unchecked(
                            &mut buf,
                            f,
                            e,
                            dvals,
                            else_dest,
                            true,
                            has_alias,
                            use_rsp,
                            rsp_bias,
                            &mut rax,
                            &mut pending,
                            flags,
                            &mut zf_slot,
                            &mut rcx_zero,
                        );
                    } else if else_empty {
                        buf_emit_branch(&mut buf, e, Some(cc ^ 1), else_blk);
                        buf_emit_edge_unchecked(
                            &mut buf,
                            f,
                            e,
                            dvals,
                            then_dest,
                            true,
                            has_alias,
                            use_rsp,
                            rsp_bias,
                            &mut rax,
                            &mut pending,
                            flags,
                            &mut zf_slot,
                            &mut rcx_zero,
                        );
                    } else {
                        buf.extend_from_slice(&[0x0f, 0x80 + (cc ^ 1), 0, 0, 0, 0]);
                        let skip_at = buf.len() as u32 - 4;
                        let skip_idx = e.branches.len();
                        e.branches.push((skip_at, 0, 1));
                        buf_emit_edge_unchecked(
                            &mut buf,
                            f,
                            e,
                            dvals,
                            then_dest,
                            false,
                            has_alias,
                            use_rsp,
                            rsp_bias,
                            &mut rax,
                            &mut pending,
                            flags,
                            &mut zf_slot,
                            &mut rcx_zero,
                        );
                        let else_off = buf.len() as u32;
                        e.branches[skip_idx].1 = 0x8000_0000 | else_off;
                        rax = 0;
                        pending = 0;
                        flags = 0xff;
                        zf_slot = 0;
                        rcx_zero = false;
                        buf_emit_edge_unchecked(
                            &mut buf,
                            f,
                            e,
                            dvals,
                            else_dest,
                            true,
                            has_alias,
                            use_rsp,
                            rsp_bias,
                            &mut rax,
                            &mut pending,
                            flags,
                            &mut zf_slot,
                            &mut rcx_zero,
                        );
                    }
                    continue;
                }
                InstData::Cast { op, to, arg } => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    let rdv = dvals[ri];
                    if (rdv.flags & DV_DEF) != 0 {
                        continue;
                    }
                    if rdv.uses == 0
                        && (!matches!(op, CastOp::UtoF | CastOp::StoF | CastOp::FtoUSat | CastOp::FtoSSat)
                            || (values[arg.index()].ty != Type::I128 && to != Type::I128))
                    {
                        continue;
                    }
                    if matches!(op, CastOp::Zext | CastOp::Sext | CastOp::Trunc | CastOp::Bitcast)
                        && !is_wide(to)
                        && !is_wide(values[arg.index()].ty)
                    {
                        let w = debug_width(values[arg.index()].ty);
                        let dst = f.slots[ri];
                        let keep = rdv.uses == 1 && (rdv.flags & DV_SHARED) == 0;
                        let rarg = if has_alias { body.resolve(arg) } else { arg };
                        let rai = rarg.index();
                        if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                rarg,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        let a_slot = f.slots[rai];
                        let in_rax = rax == a_slot;
                        if matches!(op, CastOp::Trunc | CastOp::Bitcast) || w == 3 {
                            if a_slot != dst {
                                if pending != 0 && (!in_rax || pending != a_slot) {
                                    fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                }
                                fast_x86::buf_copy(&mut buf, use_rsp, rsp_bias, a_slot, dst, in_rax, keep);
                                rax = dst;
                                pending = if keep { dst } else { 0 };
                                flags = 0xff;
                                zf_slot = 0;
                                rcx_zero = false;
                            } else if pending == a_slot && !keep {
                                fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                pending = 0;
                            }
                        } else {
                            if pending != 0 && (!in_rax || pending != a_slot) {
                                fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                            }
                            fast_x86::buf_cast_int(&mut buf, use_rsp, rsp_bias, op == CastOp::Sext, w, a_slot, dst, in_rax, keep);
                            rax = dst;
                            pending = if keep { dst } else { 0 };
                            flags = 0xff;
                            zf_slot = 0;
                            rcx_zero = false;
                        }
                        continue;
                    }
                    if matches!(op, CastOp::Zext | CastOp::Sext)
                        && to == Type::I128
                        && !is_wide(values[arg.index()].ty)
                        && !matches!(values[arg.index()].ty, Type::F32 | Type::F64)
                    {
                        let w = debug_width(values[arg.index()].ty);
                        let dst = f.slots[ri];
                        let rarg = if has_alias { body.resolve(arg) } else { arg };
                        let rai = rarg.index();
                        if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                rarg,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        let a_slot = f.slots[rai];
                        let in_rax = rax == a_slot;
                        if pending != 0 && (!in_rax || pending != a_slot) {
                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                        }
                        pending = 0;
                        if op == CastOp::Zext {
                            fast_x86::buf_zext_to_i128(&mut buf, use_rsp, rsp_bias, w, a_slot, dst, in_rax, rcx_zero && flags == 0xff);
                            rcx_zero = true;
                        } else {
                            fast_x86::buf_sext_to_i128(&mut buf, use_rsp, rsp_bias, w, a_slot, dst);
                            rcx_zero = false;
                        }
                        rax = 0;
                        flags = 0xff;
                        zf_slot = 0;
                        continue;
                    }
                    if op == CastOp::Trunc && values[arg.index()].ty == Type::I128 && !is_wide(to) && !matches!(to, Type::F32 | Type::F64) {
                        let dst = f.slots[ri];
                        let keep = rdv.uses == 1 && (rdv.flags & DV_SHARED) == 0;
                        let rarg = if has_alias { body.resolve(arg) } else { arg };
                        let a_slot = f.slots[rarg.index()];
                        if pending != 0 {
                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                        }
                        fast_x86::buf_trunc_from_i128(&mut buf, use_rsp, rsp_bias, a_slot, dst, keep);
                        rax = dst;
                        pending = if keep { dst } else { 0 };
                        flags = 0xff;
                        zf_slot = 0;
                        rcx_zero = false;
                        continue;
                    }
                }
                InstData::Select { args } if !is_wide(values[args[1].index()].ty) => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    let rdv = dvals[ri];
                    if rdv.uses == 0 {
                        continue;
                    }
                    let w = debug_width(values[args[0].index()].ty);
                    let dst = f.slots[ri];
                    let keep = rdv.uses == 1 && (rdv.flags & (DV_SHARED | DV_DEF)) == 0;
                    let r0 = if has_alias { body.resolve(args[0]) } else { args[0] };
                    let r1 = if has_alias { body.resolve(args[1]) } else { args[1] };
                    let r2 = if has_alias { body.resolve(args[2]) } else { args[2] };
                    for rv in [r0, r1, r2] {
                        let rvi = rv.index();
                        if (dvals[rvi].flags & DV_DEF) != 0 && e.stored[rvi] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                rv,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                    }
                    let cond_slot = f.slots[r0.index()];
                    let t_slot = f.slots[r1.index()];
                    let f_slot = f.slots[r2.index()];
                    let cond_in_rax = rax == cond_slot && cond_slot != t_slot && cond_slot != f_slot;
                    if pending != 0 && !(cond_in_rax && pending == cond_slot) {
                        fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                    }
                    fast_x86::buf_select(&mut buf, use_rsp, rsp_bias, w, cond_slot, t_slot, f_slot, dst, cond_in_rax, keep);
                    rax = dst;
                    pending = if keep { dst } else { 0 };
                    flags = 0xff;
                    zf_slot = 0;
                    if !cond_in_rax {
                        rcx_zero = false;
                    }
                    continue;
                }
                InstData::Switch { arg, table } => {
                    let sw = &body.jump_tables[table.index()];
                    if body.block_call_args(sw.default).is_empty()
                        && sw.cases.iter().all(|&(_, call)| body.block_call_args(call).is_empty())
                    {
                        let w = debug_width(values[arg.index()].ty);
                        let rarg = if has_alias { body.resolve(arg) } else { arg };
                        let rai = rarg.index();
                        if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                rarg,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        let slot = f.slots[rai];
                        let in_rax = rax == slot && w == 3;
                        if pending != 0 && !(in_rax && pending == slot) {
                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                        }
                        pending = 0;
                        buf.ensure(&mut e.code, sw.cases.len().saturating_mul(24) + 32);
                        if !in_rax {
                            fast_x86::buf_load_rax(&mut buf, use_rsp, rsp_bias, w, slot);
                        }
                        for &(key, call) in &sw.cases {
                            let rel_at = fast_x86::buf_switch_cmp(&mut buf, key as u64 as i64);
                            let target = body.block_call(call).block;
                            e.branches.push((rel_at, target.index() as u32, 1));
                        }
                        let def_block = body.block_call(sw.default).block;
                        if next_blk != Some(def_block) {
                            buf_emit_branch(&mut buf, e, None, def_block);
                        }
                        rax = 0;
                        flags = 0xff;
                        zf_slot = 0;
                        rcx_zero = false;
                        continue;
                    }
                }
                InstData::DataAddr { data, offset } => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    let dv = dvals[ri];
                    if dv.uses == 0 {
                        continue;
                    }
                    let dst = f.slots[ri];
                    let keep = dv.uses == 1 && (dv.flags & (DV_SHARED | DV_DEF)) == 0;
                    if pending != 0 {
                        fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                    }
                    let sym = SymbolRef::Data(data);
                    fast_x86::buf_symbol_addr(
                        &mut buf,
                        &mut e.relocs,
                        use_rsp,
                        rsp_bias,
                        f.symbol_local(sym),
                        RelocTarget::Symbol(sym),
                        i64::from(offset),
                        dst,
                        keep,
                    );
                    rax = dst;
                    pending = if keep { dst } else { 0 };
                    flags = 0xff;
                    zf_slot = 0;
                    rcx_zero = false;
                    continue;
                }
                InstData::FuncAddr { func } => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    let dv = dvals[ri];
                    if dv.uses == 0 {
                        continue;
                    }
                    let dst = f.slots[ri];
                    let keep = dv.uses == 1 && (dv.flags & (DV_SHARED | DV_DEF)) == 0;
                    if pending != 0 {
                        fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                    }
                    let sym = SymbolRef::Func(func);
                    fast_x86::buf_symbol_addr(
                        &mut buf,
                        &mut e.relocs,
                        use_rsp,
                        rsp_bias,
                        f.symbol_local(sym),
                        RelocTarget::Symbol(sym),
                        0,
                        dst,
                        keep,
                    );
                    rax = dst;
                    pending = if keep { dst } else { 0 };
                    flags = 0xff;
                    zf_slot = 0;
                    rcx_zero = false;
                    continue;
                }
                InstData::Memcpy { args } => {
                    let rlen = if has_alias { body.resolve(args[2]) } else { args[2] };
                    if (dvals[rlen.index()].flags & DV_DEF) != 0
                        && let Def::Const(len) = e.defs[rlen.index()]
                    {
                        if len == 0 {
                            continue;
                        }
                        if (1..=SMALL_COPY_BYTES_MAX).contains(&len) {
                            let r0 = if has_alias { body.resolve(args[0]) } else { args[0] };
                            let r1 = if has_alias { body.resolve(args[1]) } else { args[1] };
                            let r0i = r0.index();
                            let r1i = r1.index();
                            let dst = if (dvals[r0i].flags & DV_DEF) != 0
                                && let Def::Stack(d) = e.defs[r0i]
                            {
                                fast_x86::CopyAddr::Stack(d)
                            } else {
                                if (dvals[r0i].flags & DV_DEF) != 0 && e.stored[r0i] != e.epoch {
                                    buf_materialize_cold(
                                        f,
                                        e,
                                        &mut buf,
                                        r0,
                                        &mut rax,
                                        &mut pending,
                                        &mut flags,
                                        &mut zf_slot,
                                        &mut zf_w,
                                        &mut rcx_zero,
                                    );
                                }
                                fast_x86::CopyAddr::Slot(f.slots[r0i])
                            };
                            let src = if (dvals[r1i].flags & DV_DEF) != 0
                                && let Def::Stack(d) = e.defs[r1i]
                            {
                                fast_x86::CopyAddr::Stack(d)
                            } else {
                                if (dvals[r1i].flags & DV_DEF) != 0 && e.stored[r1i] != e.epoch {
                                    buf_materialize_cold(
                                        f,
                                        e,
                                        &mut buf,
                                        r1,
                                        &mut rax,
                                        &mut pending,
                                        &mut flags,
                                        &mut zf_slot,
                                        &mut zf_w,
                                        &mut rcx_zero,
                                    );
                                }
                                fast_x86::CopyAddr::Slot(f.slots[r1i])
                            };
                            let stack_copy = matches!((dst, src), (fast_x86::CopyAddr::Stack(_), fast_x86::CopyAddr::Stack(_)));
                            if pending != 0 && (!stack_copy || len != 16) {
                                fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                pending = 0;
                            }
                            fast_x86::buf_memcpy_direct(&mut buf, use_rsp, rsp_bias, dst, src, len as usize);
                            if !stack_copy || len != 16 {
                                rax = 0;
                                rcx_zero = false;
                            }
                            flags = 0xff;
                            zf_slot = 0;
                            continue;
                        }
                    }
                    buf_emit_libcall(
                        &mut buf,
                        f,
                        e,
                        dvals,
                        "memcpy",
                        args,
                        false,
                        has_alias,
                        use_rsp,
                        rsp_bias,
                        &mut rax,
                        &mut pending,
                        &mut flags,
                        &mut zf_slot,
                        &mut rcx_zero,
                    )?;
                    continue;
                }
                InstData::Memmove { args } => {
                    buf_emit_libcall(
                        &mut buf,
                        f,
                        e,
                        dvals,
                        "memmove",
                        args,
                        false,
                        has_alias,
                        use_rsp,
                        rsp_bias,
                        &mut rax,
                        &mut pending,
                        &mut flags,
                        &mut zf_slot,
                        &mut rcx_zero,
                    )?;
                    continue;
                }
                InstData::Memset { args } => {
                    let rlen = if has_alias { body.resolve(args[2]) } else { args[2] };
                    if (dvals[rlen.index()].flags & DV_DEF) != 0
                        && let Def::Const(len) = e.defs[rlen.index()]
                    {
                        if len == 0 {
                            continue;
                        }
                        if (1..=SMALL_COPY_BYTES_MAX).contains(&len) {
                            let r0 = if has_alias { body.resolve(args[0]) } else { args[0] };
                            let r1 = if has_alias { body.resolve(args[1]) } else { args[1] };
                            let r0i = r0.index();
                            let r1i = r1.index();
                            let dst = if (dvals[r0i].flags & DV_DEF) != 0
                                && let Def::Stack(d) = e.defs[r0i]
                            {
                                fast_x86::CopyAddr::Stack(d)
                            } else {
                                if (dvals[r0i].flags & DV_DEF) != 0 && e.stored[r0i] != e.epoch {
                                    buf_materialize_cold(
                                        f,
                                        e,
                                        &mut buf,
                                        r0,
                                        &mut rax,
                                        &mut pending,
                                        &mut flags,
                                        &mut zf_slot,
                                        &mut zf_w,
                                        &mut rcx_zero,
                                    );
                                }
                                let s = f.slots[r0i];
                                if rax == s {
                                    fast_x86::CopyAddr::Rax
                                } else {
                                    fast_x86::CopyAddr::Slot(s)
                                }
                            };
                            let (val_imm, val_slot) = if (dvals[r1i].flags & DV_DEF) != 0
                                && let Def::Const(v) = e.defs[r1i]
                            {
                                (Some(v as u8), 0)
                            } else {
                                if (dvals[r1i].flags & DV_DEF) != 0 && e.stored[r1i] != e.epoch {
                                    buf_materialize_cold(
                                        f,
                                        e,
                                        &mut buf,
                                        r1,
                                        &mut rax,
                                        &mut pending,
                                        &mut flags,
                                        &mut zf_slot,
                                        &mut zf_w,
                                        &mut rcx_zero,
                                    );
                                }
                                (None, f.slots[r1i])
                            };
                            let used_rax = matches!(dst, fast_x86::CopyAddr::Rax);
                            if pending != 0 && !used_rax {
                                fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                            }
                            pending = 0;
                            fast_x86::buf_memset_direct(&mut buf, use_rsp, rsp_bias, dst, val_imm, val_slot, len as usize);
                            rax = 0;
                            flags = 0xff;
                            rcx_zero = false;
                            zf_slot = 0;
                            continue;
                        }
                    }
                    buf_emit_libcall(
                        &mut buf,
                        f,
                        e,
                        dvals,
                        "memset",
                        args,
                        true,
                        has_alias,
                        use_rsp,
                        rsp_bias,
                        &mut rax,
                        &mut pending,
                        &mut flags,
                        &mut zf_slot,
                        &mut rcx_zero,
                    )?;
                    continue;
                }
                InstData::Call { callee, args } => {
                    let results = body.inst_results(inst);
                    if try_emit_debug_call_buf(
                        use_rsp,
                        f,
                        e,
                        dvals,
                        &mut buf,
                        callee,
                        body.list(args),
                        results,
                        u32::MAX,
                        has_alias,
                        rsp_bias,
                        &mut rax,
                        &mut pending,
                        &mut flags,
                        &mut zf_slot,
                        &mut zf_w,
                        &mut rcx_zero,
                    )? {
                        continue;
                    }
                }
                InstData::Invoke {
                    callee,
                    args,
                    normal,
                    cleanup,
                } if buf_edge_no_cycle(f, dvals, normal, has_alias) => {
                    let results = body.inst_results(inst);
                    let pad = e.pads.len() as u32;
                    e.pads.push((0, cleanup));
                    if try_emit_debug_call_buf(
                        use_rsp,
                        f,
                        e,
                        dvals,
                        &mut buf,
                        callee,
                        body.list(args),
                        results,
                        pad,
                        has_alias,
                        rsp_bias,
                        &mut rax,
                        &mut pending,
                        &mut flags,
                        &mut zf_slot,
                        &mut zf_w,
                        &mut rcx_zero,
                    )? {
                        if body.block_call(normal).args.is_empty() {
                            let nb = body.block_call(normal).block;
                            if next_blk != Some(nb) {
                                if pending != 0 {
                                    fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                                    pending = 0;
                                }
                                buf_emit_branch(&mut buf, e, None, nb);
                                rax = 0;
                                zf_slot = 0;
                                rcx_zero = false;
                            }
                        } else {
                            buf_emit_edge_unchecked(
                                &mut buf,
                                f,
                                e,
                                dvals,
                                normal,
                                true,
                                has_alias,
                                use_rsp,
                                rsp_bias,
                                &mut rax,
                                &mut pending,
                                flags,
                                &mut zf_slot,
                                &mut rcx_zero,
                            );
                        }
                        continue;
                    }
                    e.pads.pop();
                }
                InstData::Return { args } if args.len == 0 => {
                    if let Some(sret) = f.sret {
                        let from = f.slots[sret.index()];
                        if rax != from {
                            fast_x86::buf_load_slot(&mut buf, use_rsp, rsp_bias, 3, from, from, true);
                        }
                    }
                    if e.frameless {
                        buf.push(0xc3);
                    } else {
                        buf.extend_from_slice(&[0xc9, 0xc3]);
                    }
                    rax = 0;
                    pending = 0;
                    flags = 0xff;
                    zf_slot = 0;
                    rcx_zero = false;
                    continue;
                }
                InstData::Return { args }
                    if args.len == 1
                        && f.signature.returns.len() == 1
                        && matches!(f.signature.returns[0].kind, ParamKind::Plain | ParamKind::Zext | ParamKind::Sext)
                        && !matches!(f.signature.returns[0].ty, Type::F32 | Type::F64 | Type::I128 | Type::V128) =>
                {
                    let arg = body.list(args)[0];
                    let rarg = if has_alias { body.resolve(arg) } else { arg };
                    let rai = rarg.index();
                    let ret_param = &f.signature.returns[0];
                    if (dvals[rai].flags & DV_DEF) != 0 {
                        match e.defs[rai] {
                            Def::Const(imm) => {
                                fast_x86::buf_ret_imm(&mut buf, e.frameless, extend_const(ret_param.kind, ret_param.ty, imm));
                            }
                            Def::Stack(disp) => {
                                fast_x86::buf_ret_stack_addr(&mut buf, use_rsp, rsp_bias, e.frameless, disp);
                            }
                            _ => {
                                buf_materialize_cold(
                                    f,
                                    e,
                                    &mut buf,
                                    rarg,
                                    &mut rax,
                                    &mut pending,
                                    &mut flags,
                                    &mut zf_slot,
                                    &mut zf_w,
                                    &mut rcx_zero,
                                );
                                let from = f.slots[rai];
                                let kind = extend_kind(ret_param.kind, ret_param.ty)?;
                                fast_x86::buf_ret_slot(&mut buf, use_rsp, rsp_bias, e.frameless, kind, from);
                            }
                        }
                    } else {
                        let from = f.slots[rai];
                        let kind = extend_kind(ret_param.kind, ret_param.ty)?;
                        if rax == from {
                            if kind != 3 {
                                fast_x86::buf_arg_from_rax_kind(&mut buf, REG_RAX, kind);
                            }
                            if e.frameless {
                                buf.push(0xc3);
                            } else {
                                buf.extend_from_slice(&[0xc9, 0xc3]);
                            }
                        } else {
                            fast_x86::buf_ret_slot(&mut buf, use_rsp, rsp_bias, e.frameless, kind, from);
                        }
                    }
                    rax = 0;
                    pending = 0;
                    flags = 0xff;
                    zf_slot = 0;
                    rcx_zero = false;
                    continue;
                }
                InstData::Return { args } if args.len == 1 && values[body.list(args)[0].index()].ty == Type::I128 => {
                    let r0 = if has_alias {
                        body.resolve(body.list(args)[0])
                    } else {
                        body.list(args)[0]
                    };
                    let from = f.slots[r0.index()];
                    fast_x86::buf_ret_pair(&mut buf, use_rsp, rsp_bias, e.frameless, 3, from, 3, from + 8);
                    rax = 0;
                    pending = 0;
                    flags = 0xff;
                    zf_slot = 0;
                    rcx_zero = false;
                    continue;
                }
                InstData::Return { args }
                    if args.len == 2
                        && f.signature.returns.len() == 2
                        && matches!(f.signature.returns[0].kind, ParamKind::Plain | ParamKind::Zext | ParamKind::Sext)
                        && matches!(f.signature.returns[1].kind, ParamKind::Plain | ParamKind::Zext | ParamKind::Sext) =>
                {
                    let list = body.list(args);
                    let v0 = list[0];
                    let v1 = list[1];
                    let t0 = values[v0.index()].ty;
                    let t1 = values[v1.index()].ty;
                    if !is_wide(t0) && !is_wide(t1) && !matches!(t0, Type::F32 | Type::F64) && !matches!(t1, Type::F32 | Type::F64) {
                        let r0 = if has_alias { body.resolve(v0) } else { v0 };
                        let r1 = if has_alias { body.resolve(v1) } else { v1 };
                        let r0i = r0.index();
                        let r1i = r1.index();
                        if (dvals[r0i].flags & DV_DEF) == 0 && (dvals[r1i].flags & DV_DEF) == 0 {
                            let k0 = extend_kind(f.signature.returns[0].kind, t0)?;
                            let k1 = extend_kind(f.signature.returns[1].kind, t1)?;
                            let s0 = f.slots[r0i];
                            let s1 = f.slots[r1i];
                            if pending != 0 && (pending == s0 || pending == s1) {
                                fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                            }
                            fast_x86::buf_ret_pair(&mut buf, use_rsp, rsp_bias, e.frameless, k0, s0, k1, s1);
                            rax = 0;
                            pending = 0;
                            flags = 0xff;
                            zf_slot = 0;
                            rcx_zero = false;
                            continue;
                        }
                    }
                }
                InstData::Unary {
                    op: op @ (UnaryOp::Ineg | UnaryOp::Bnot),
                    arg,
                } if values[arg.index()].ty != Type::I128 => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    let rdv = dvals[ri];
                    if (rdv.flags & DV_DEF) != 0 || rdv.uses == 0 {
                        continue;
                    }
                    let dst = f.slots[ri];
                    let keep = rdv.uses == 1 && (rdv.flags & (DV_SHARED | DV_DEF)) == 0;
                    let ra = if has_alias { body.resolve(arg) } else { arg };
                    let rai = ra.index();
                    if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                        buf_materialize_cold(
                            f,
                            e,
                            &mut buf,
                            ra,
                            &mut rax,
                            &mut pending,
                            &mut flags,
                            &mut zf_slot,
                            &mut zf_w,
                            &mut rcx_zero,
                        );
                    }
                    let a_slot = f.slots[rai];
                    let in_rax = rax == a_slot;
                    if pending != 0 && !(in_rax && pending == a_slot) {
                        fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                    }
                    fast_x86::buf_unary_int(&mut buf, use_rsp, rsp_bias, op == UnaryOp::Bnot, a_slot, dst, in_rax, keep);
                    rax = dst;
                    pending = if keep { dst } else { 0 };
                    flags = 0xff;
                    zf_slot = 0;
                    rcx_zero = false;
                    continue;
                }
                InstData::Overflow { op, args: [a, b] } if values[a.index()].ty != Type::I128 => {
                    let w = width(values[a.index()].ty)?;
                    let rs = results_tbl[ii].start as usize;
                    let res0 = pool[rs];
                    let res1 = pool[rs + 1];
                    let dst = f.slots[res0.index()];
                    let flag_slot = f.slots[res1.index()];
                    let fused = insts.get(idx + 1).is_some_and(|&next| {
                        matches!(
                            insts_data[next.index()],
                            InstData::Brif { cond, .. } if (if has_alias { body.resolve(cond) } else { cond }) == res1
                        )
                    });
                    let fdv = dvals[res1.index()];
                    let lone = fdv.uses == 1 && (fdv.flags & DV_SHARED) == 0;
                    let only_flags = (fused && lone) || (!fused && fdv.uses == 0);
                    let op_idx = match op {
                        OverflowOp::Uadd => 0usize,
                        OverflowOp::Sadd => 1,
                        OverflowOp::Usub => 2,
                        OverflowOp::Ssub => 3,
                        OverflowOp::Umul => 4,
                        OverflowOp::Smul => 5,
                    };
                    let ra = if has_alias { body.resolve(a) } else { a };
                    let rb = if has_alias { body.resolve(b) } else { b };
                    let rai = ra.index();
                    let rbi = rb.index();
                    let imm_pair = if op_idx <= 3
                        && (dvals[rbi].flags & DV_DEF) != 0
                        && let Def::Const(imm) = e.defs[rbi]
                        && let Some(small) = imm32(imm)
                    {
                        Some((ra, i64::from(small)))
                    } else if op_idx <= 1
                        && (dvals[rai].flags & DV_DEF) != 0
                        && let Def::Const(imm) = e.defs[rai]
                        && let Some(small) = imm32(imm)
                    {
                        Some((rb, i64::from(small)))
                    } else {
                        None
                    };
                    if let Some((first, imm)) = imm_pair {
                        let fi = first.index();
                        if (dvals[fi].flags & DV_DEF) != 0 && e.stored[fi] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                first,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        let first_slot = f.slots[fi];
                        let in_rax = rax == first_slot;
                        if pending != 0 && !(in_rax && pending == first_slot) {
                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                        }
                        fast_x86::buf_overflow_imm(
                            &mut buf, use_rsp, rsp_bias, op_idx, w, in_rax, only_flags, first_slot, dst, flag_slot, imm,
                        );
                        rax = dst;
                    } else {
                        if (dvals[rai].flags & DV_DEF) != 0 && e.stored[rai] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                ra,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        if (dvals[rbi].flags & DV_DEF) != 0 && e.stored[rbi] != e.epoch {
                            buf_materialize_cold(
                                f,
                                e,
                                &mut buf,
                                rb,
                                &mut rax,
                                &mut pending,
                                &mut flags,
                                &mut zf_slot,
                                &mut zf_w,
                                &mut rcx_zero,
                            );
                        }
                        let mut a_slot = f.slots[rai];
                        let mut b_slot = f.slots[rbi];
                        if op_idx <= 1 && rax == b_slot && rax != a_slot {
                            std::mem::swap(&mut a_slot, &mut b_slot);
                        }
                        let in_rax = rax == a_slot;
                        if pending != 0 && !(in_rax && pending == a_slot) {
                            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
                        }
                        let store_val = dvals[res0.index()].uses != 0;
                        fast_x86::buf_overflow_mem(
                            &mut buf, use_rsp, rsp_bias, op_idx, w, in_rax, only_flags, store_val, a_slot, b_slot, dst, flag_slot,
                        );
                        rax = if store_val { dst } else { 0 };
                    }
                    pending = 0;
                    rcx_zero = false;
                    zf_slot = 0;
                    flags = if fused {
                        if op_idx == 0 || op_idx == 2 {
                            nanorust_x86_64::Cond::B.code()
                        } else {
                            nanorust_x86_64::Cond::O.code()
                        }
                    } else {
                        0xff
                    };
                    continue;
                }
                InstData::StackAddr { .. } | InstData::Unary { .. } => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    if (dvals[ri].flags & DV_DEF) != 0 {
                        continue;
                    }
                }
                _ => {}
            }
            let results = body.inst_results(inst);
            if let [res] = results
                && dvals[res.index()].uses == 0
                && is_pure_skippable(inst_data, body)
            {
                continue;
            }
            buf.sync(&mut e.code);
            e.rax = (rax != 0).then_some(rax);
            e.pending = (pending != 0).then_some(pending);
            e.flags = (flags != 0xff).then_some(flags);
            e.zf_slot = (zf_slot != 0).then_some((zf_slot, zf_w));
            e.rcx_imm = rcx_zero.then_some(0);
            if results.is_empty() {
                e.keep = None;
                e.fuse = None;
                e.lone = false;
            } else {
                let single = match results {
                    [result] => {
                        let ri = result.index();
                        let dv = dvals[ri];
                        dv.uses == 1 && (dv.flags & (DV_SHARED | DV_DEF)) == 0 && !is_wide(values[ri].ty)
                    }
                    _ => false,
                };
                let mut lone = single;
                if matches!(inst_data, InstData::Overflow { .. }) {
                    e.keep = None;
                    e.fuse = if let InstData::Overflow { args, .. } = inst_data
                        && values[args[0].index()].ty != Type::I128
                        && let Some(&next) = insts.get(idx + 1)
                        && let InstData::Brif { cond, .. } = insts_data[next.index()]
                        && (if has_alias { body.resolve(cond) } else { cond }) == results[1]
                    {
                        let flag = results[1];
                        let fdv = dvals[flag.index()];
                        lone = fdv.uses == 1 && (fdv.flags & DV_SHARED) == 0;
                        Some(f.slots[flag.index()])
                    } else {
                        None
                    };
                } else {
                    e.keep = (single && !matches!(inst_data, InstData::Icmp { .. })).then(|| f.slots[results[0].index()]);
                    e.fuse = None;
                }
                e.lone = lone;
            }
            if !try_emit_inst_debug(f, e, dvals, inst_data, results, use_rsp, rsp_bias)? {
                body.for_each_arg(inst, |val| {
                    let rv = if has_alias { body.resolve(val) } else { val };
                    let vi = rv.index();
                    if (dvals[vi].flags & DV_DEF) != 0 {
                        sync_debug_def_stamp(e, dvals, vi);
                    }
                });
                f.prepare(e, inst).and_then(|()| f.inst(e, inst))?;
            }
            e.keep = None;
            e.fuse = None;
            rax = e.rax.unwrap_or(0);
            pending = e.pending.unwrap_or(0);
            flags = e.flags.unwrap_or(0xff);
            (zf_slot, zf_w) = e.zf_slot.unwrap_or((0, 0));
            rcx_zero = e.rcx_imm == Some(0);
            buf = fast_x86::DebugBuf::open(&mut e.code, 128);
        }
        if pending != 0 {
            buf.ensure(&mut e.code, 16);
            fast_x86::buf_spill_rax(&mut buf, use_rsp, rsp_bias, pending);
        }
    }
    buf.sync(&mut e.code);
    Ok(())
}

struct DebugPass2Out {
    pos: u32,
    calls: bool,
    outgoing_align: u32,
    outgoing_words: usize,
    params_max: u64,
    any_slot_uses: bool,
    any_ubd: bool,
    has_non_rpo: bool,
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn debug_pass2_alias(module: &Module, body: &Body, entry_block: Block, e: &mut Emitter, dvals: &mut [DebugVal]) -> DebugPass2Out {
    debug_pass2_inner(true, module, body, entry_block, e, dvals)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn debug_pass2_no_alias(module: &Module, body: &Body, entry_block: Block, e: &mut Emitter, dvals: &mut [DebugVal]) -> DebugPass2Out {
    debug_pass2_inner(false, module, body, entry_block, e, dvals)
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn debug_pass2_inner(
    has_alias: bool,
    module: &Module,
    body: &Body,
    _entry_block: Block,
    e: &mut Emitter,
    dvals: &mut [DebugVal],
) -> DebugPass2Out {
    let insts_data = body.insts.as_slice();
    let values = body.values.as_slice();
    let results_tbl = body.results.as_slice();
    let pool = body.pool.as_slice();
    let block_count = body.blocks.len();
    let mut order = std::mem::take(&mut e.order);
    let mut defs = std::mem::take(&mut e.defs);
    let mut stacks = std::mem::take(&mut e.stacks);
    let mut slot_uses = std::mem::take(&mut e.slot_uses);
    let mut back_edges = std::mem::take(&mut e.back_edges);
    let block_start = &mut e.block_start[..block_count];
    let fwd_reach = &mut e.has_fwd_pred[..block_count];

    let mut calls = false;
    let mut outgoing_align = 16u32;
    let mut outgoing_words = 0usize;
    let mut params_max = 0u64;
    let mut any_slot_uses = false;
    let mut any_ubd = false;
    let mut has_non_rpo = false;
    let mut pos = 1u32;

    for &block in &body.layout {
        let bi = block.index();
        let bi_u32 = bi as u32;
        let reach = fwd_reach[bi] & 1;
        let mut blk_ubd = false;
        let mut blk_cross = false;
        let b_start = pos;
        block_start[bi] = b_start;
        let mut blk_param_words = 0u64;
        for &param in &body.blocks[bi].params {
            let pi = param.index();
            let dv = &mut dvals[pi];
            dv.def_block = bi_u32;
            dv.flags |= DV_SHARED;
            let was_unset = dv.born == u32::MAX;
            if was_unset {
                dv.born = b_start;
            }
            dv.last = b_start;
            order.push(param);
            blk_param_words += if (dv.flags & DV_WIDE) != 0 { 2 } else { 1 };
        }
        if blk_param_words > params_max {
            params_max = blk_param_words;
        }
        pos += 1;
        for &inst in &body.blocks[bi].insts {
            let ii = inst.index();
            let inst_data = insts_data[ii];
            match inst_data {
                InstData::Iconst { ty, imm } if !is_wide(ty) => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    if (dvals[ri].flags & DV_DEF) == 0 {
                        defs[ri] = Def::Const(signed_bits(ty, imm as u64));
                        dvals[ri].flags |= DV_DEF;
                    }
                    dvals[ri].def_block = bi_u32;
                    continue;
                }
                InstData::Fconst { ty, bits } => {
                    let ri = pool[results_tbl[ii].start as usize].index();
                    if (dvals[ri].flags & DV_DEF) == 0 {
                        defs[ri] = Def::Const(signed_bits(ty, bits));
                        dvals[ri].flags |= DV_DEF;
                    }
                    dvals[ri].def_block = bi_u32;
                    continue;
                }
                InstData::StackAddr { slot: stack, offset } if body.slots[stack.index()].align <= 16 => {
                    let res = pool[results_tbl[ii].start as usize];
                    let ri = res.index();
                    if (dvals[ri].flags & DV_DEF) == 0 {
                        let idx = stacks.len() as i32;
                        stacks.push((res, stack.index(), offset));
                        defs[ri] = Def::Stack(idx);
                        dvals[ri].flags |= DV_DEF;
                    }
                    dvals[ri].def_block = bi_u32;
                    continue;
                }
                InstData::Load { offset, addr, .. } => {
                    let (ra, da) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        addr,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    if da != Def::None && !(matches!(da, Def::Stack(_)) && offset.abs() <= 0x1000_0000) {
                        debug_mark_mat(ra, pos, dvals, &mut order);
                    }
                    let res = pool[results_tbl[ii].start as usize];
                    let dv = &mut dvals[res.index()];
                    dv.def_block = bi_u32;
                    if dv.born == u32::MAX {
                        dv.born = pos;
                    }
                    dv.last = pos;
                    order.push(res);
                    pos += 1;
                    continue;
                }
                InstData::Store { offset, args, .. } => {
                    let (rv, dv) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[0],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    let (ra, da) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[1],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    if da != Def::None && !(matches!(da, Def::Stack(_)) && offset.abs() <= 0x1000_0000) {
                        debug_mark_mat(ra, pos, dvals, &mut order);
                    }
                    if dv != Def::None
                        && !((dvals[rv.index()].flags & DV_WIDE) == 0 && matches!(dv, Def::Const(imm) if imm32(imm).is_some()))
                    {
                        debug_mark_mat(rv, pos, dvals, &mut order);
                    }
                    pos += 1;
                    continue;
                }
                InstData::Binary { op, args: [a, b] } => {
                    let ra = if has_alias { body.resolve(a) } else { a };
                    let rb = if has_alias { body.resolve(b) } else { b };
                    let rai = ra.index();
                    let rbi = rb.index();
                    if (dvals[rai].flags & DV_DEF) == 0 && dvals[rai].def_block == u32::MAX {
                        ensure_lazy_def(body, &mut defs, &mut stacks, dvals, rai);
                    }
                    if (dvals[rbi].flags & DV_DEF) == 0 && dvals[rbi].def_block == u32::MAX {
                        ensure_lazy_def(body, &mut defs, &mut stacks, dvals, rbi);
                    }
                    let da = if (dvals[rai].flags & DV_DEF) != 0 { defs[rai] } else { Def::None };
                    let db = if (dvals[rbi].flags & DV_DEF) != 0 { defs[rbi] } else { Def::None };
                    let res = pool[results_tbl[ii].start as usize];
                    let ri = res.index();
                    if (da != Def::None || db != Def::None) && dvals[ri].uses == 0 {
                        if op == BinaryOp::Iadd && (dvals[ri].flags & DV_I64_PTR) != 0 {
                            let folded = match (da, db) {
                                (Def::Stack(idx), Def::Const(c)) | (Def::Const(c), Def::Stack(idx))
                                    if (-0x1000_0000..=0x1000_0000).contains(&c) =>
                                {
                                    let (_, sidx, off1) = stacks[idx as usize];
                                    off1.checked_add(c as i32).filter(|s| s.abs() <= 0x1000_0000).map(|sum| (sidx, sum))
                                }
                                _ => None,
                            };
                            if let Some((sidx, sum)) = folded {
                                let idx = stacks.len() as i32;
                                stacks.push((res, sidx, sum));
                                defs[ri] = Def::Stack(idx);
                                dvals[ri].flags |= DV_DEF;
                                dvals[ri].def_block = bi_u32;
                                continue;
                            }
                        }
                        if let (Def::Const(ca), Def::Const(cb)) = (da, db)
                            && let Some(val) = fold_const_binary(op, values[ri].ty, ca, cb)
                        {
                            defs[ri] = Def::Const(val);
                            dvals[ri].flags |= DV_DEF;
                            dvals[ri].def_block = bi_u32;
                            continue;
                        }
                    }
                    let wide0 = (dvals[rai].flags & DV_WIDE) != 0;
                    if op == BinaryOp::Frem || (wide0 && matches!(op, BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem)) {
                        calls = true;
                    }
                    for (vi, def_v) in [(rai, da), (rbi, db)] {
                        let dv = &mut dvals[vi];
                        dv.uses = dv.uses.saturating_add(1);
                        if def_v == Def::None {
                            let db_blk = dv.def_block;
                            if db_blk == bi_u32 {
                                dv.last = pos;
                            } else {
                                if db_blk == u32::MAX {
                                    dv.flags |= DV_SHARED | DV_USE_BEFORE_DEF;
                                    if dv.born == u32::MAX {
                                        dv.born = pos;
                                    }
                                    blk_ubd = true;
                                } else {
                                    dv.flags |= DV_SHARED;
                                }
                                if (dv.flags & DV_WIDE) == 0 {
                                    blk_cross = true;
                                }
                                dv.last = pos;
                            }
                        } else {
                            if dv.def_block != bi_u32 {
                                dv.flags |= DV_SHARED;
                            }
                            if let Def::Stack(sidx) = def_v {
                                let slot_i = stacks[sidx as usize].1;
                                slot_uses[slot_i] = slot_uses[slot_i].saturating_add(1);
                                any_slot_uses = true;
                            }
                        }
                    }
                    if da != Def::None || db != Def::None {
                        if !wide0 {
                            if (matches!(
                                op,
                                BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr
                            ) && matches!(db, Def::Const(_)))
                                || (matches!(
                                    op,
                                    BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
                                ) && matches!(db, Def::Const(imm) if imm32(imm).is_some()))
                            {
                                debug_mark_mat(ra, pos, dvals, &mut order);
                            } else if matches!(
                                op,
                                BinaryOp::Iadd | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
                            ) && matches!(da, Def::Const(imm) if imm32(imm).is_some())
                            {
                                debug_mark_mat(rb, pos, dvals, &mut order);
                            } else {
                                debug_mark_mat(ra, pos, dvals, &mut order);
                                debug_mark_mat(rb, pos, dvals, &mut order);
                            }
                        } else {
                            debug_mark_mat(ra, pos, dvals, &mut order);
                            debug_mark_mat(rb, pos, dvals, &mut order);
                        }
                    }
                    let dv = &mut dvals[ri];
                    dv.def_block = bi_u32;
                    if dv.born == u32::MAX {
                        dv.born = pos;
                    }
                    dv.last = pos;
                    order.push(res);
                    pos += 1;
                    continue;
                }
                InstData::Icmp { args: [a, b], .. } => {
                    let (ra, d0) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        a,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    let (rb, d1) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        b,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    if d0 != Def::None || d1 != Def::None {
                        if (dvals[ra.index()].flags & DV_WIDE) == 0 {
                            if matches!(d1, Def::Const(imm) if imm32(imm).is_some()) {
                                debug_mark_mat(ra, pos, dvals, &mut order);
                            } else if !matches!(d1, Def::Const(_)) && matches!(d0, Def::Const(imm) if imm32(imm).is_some()) {
                                debug_mark_mat(rb, pos, dvals, &mut order);
                            } else {
                                debug_mark_mat(ra, pos, dvals, &mut order);
                                debug_mark_mat(rb, pos, dvals, &mut order);
                            }
                        } else {
                            debug_mark_mat(ra, pos, dvals, &mut order);
                            debug_mark_mat(rb, pos, dvals, &mut order);
                        }
                    }
                    let res = pool[results_tbl[ii].start as usize];
                    let dv = &mut dvals[res.index()];
                    dv.def_block = bi_u32;
                    if dv.born == u32::MAX {
                        dv.born = pos;
                    }
                    dv.last = pos;
                    order.push(res);
                    pos += 1;
                    continue;
                }
                InstData::Overflow { op, args: [a, b] } => {
                    let (ra, d0) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        a,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    let (rb, d1) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        b,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    if d0 != Def::None || d1 != Def::None {
                        if (dvals[ra.index()].flags & DV_WIDE) == 0 {
                            if matches!(op, OverflowOp::Uadd | OverflowOp::Sadd | OverflowOp::Usub | OverflowOp::Ssub)
                                && matches!(d1, Def::Const(imm) if imm32(imm).is_some())
                            {
                                debug_mark_mat(ra, pos, dvals, &mut order);
                            } else if matches!(op, OverflowOp::Uadd | OverflowOp::Sadd)
                                && matches!(d0, Def::Const(imm) if imm32(imm).is_some())
                            {
                                debug_mark_mat(rb, pos, dvals, &mut order);
                            } else {
                                debug_mark_mat(ra, pos, dvals, &mut order);
                                debug_mark_mat(rb, pos, dvals, &mut order);
                            }
                        } else {
                            debug_mark_mat(ra, pos, dvals, &mut order);
                            debug_mark_mat(rb, pos, dvals, &mut order);
                        }
                    }
                    let rs = results_tbl[ii].start as usize;
                    for result in [pool[rs], pool[rs + 1]] {
                        let dv = &mut dvals[result.index()];
                        dv.def_block = bi_u32;
                        if dv.born == u32::MAX {
                            dv.born = pos;
                        }
                        dv.last = pos;
                        order.push(result);
                    }
                    pos += 1;
                    continue;
                }
                InstData::DataAddr { .. } | InstData::FuncAddr { .. } => {
                    let res = pool[results_tbl[ii].start as usize];
                    let dv = &mut dvals[res.index()];
                    dv.def_block = bi_u32;
                    if dv.born == u32::MAX {
                        dv.born = pos;
                    }
                    dv.last = pos;
                    order.push(res);
                    pos += 1;
                    continue;
                }
                InstData::Select { args: [c, t, fv] } => {
                    debug_use_mat_fast(
                        has_alias,
                        body,
                        c,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut order,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    debug_use_mat_fast(
                        has_alias,
                        body,
                        t,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut order,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    debug_use_mat_fast(
                        has_alias,
                        body,
                        fv,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut order,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    let res = pool[results_tbl[ii].start as usize];
                    let dv = &mut dvals[res.index()];
                    dv.def_block = bi_u32;
                    if dv.born == u32::MAX {
                        dv.born = pos;
                    }
                    dv.last = pos;
                    order.push(res);
                    pos += 1;
                    continue;
                }
                InstData::Cast { op, to, arg } => {
                    let ra = if has_alias { body.resolve(arg) } else { arg };
                    let rai = ra.index();
                    if (dvals[rai].flags & DV_DEF) == 0 && dvals[rai].def_block == u32::MAX {
                        ensure_lazy_def(body, &mut defs, &mut stacks, dvals, rai);
                    }
                    let res = pool[results_tbl[ii].start as usize];
                    let ri = res.index();
                    if (dvals[rai].flags & DV_DEF) != 0
                        && let Def::Const(c) = defs[rai]
                        && dvals[ri].uses == 0
                        && let Some(val) = fold_const_cast(op, values[rai].ty, to, c)
                    {
                        defs[ri] = Def::Const(val);
                        dvals[ri].flags |= DV_DEF;
                        dvals[ri].def_block = bi_u32;
                        continue;
                    }
                    if matches!(op, CastOp::UtoF | CastOp::StoF | CastOp::FtoUSat | CastOp::FtoSSat)
                        && (values[arg.index()].ty == Type::I128 || to == Type::I128)
                    {
                        calls = true;
                    }
                    debug_use_mat_fast(
                        false,
                        body,
                        ra,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut order,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    let dv = &mut dvals[ri];
                    dv.def_block = bi_u32;
                    if dv.born == u32::MAX {
                        dv.born = pos;
                    }
                    dv.last = pos;
                    order.push(res);
                    pos += 1;
                    continue;
                }
                InstData::Unary { op, arg } => {
                    let ra = if has_alias { body.resolve(arg) } else { arg };
                    let rai = ra.index();
                    if (dvals[rai].flags & DV_DEF) == 0 && dvals[rai].def_block == u32::MAX {
                        ensure_lazy_def(body, &mut defs, &mut stacks, dvals, rai);
                    }
                    let res = pool[results_tbl[ii].start as usize];
                    let ri = res.index();
                    if (dvals[rai].flags & DV_DEF) != 0
                        && let Def::Const(c) = defs[rai]
                        && dvals[ri].uses == 0
                        && let Some(val) = fold_const_unary(op, values[rai].ty, c)
                    {
                        defs[ri] = Def::Const(val);
                        dvals[ri].flags |= DV_DEF;
                        dvals[ri].def_block = bi_u32;
                        continue;
                    }
                    if matches!(op, UnaryOp::Floor | UnaryOp::Ceil | UnaryOp::Ftrunc | UnaryOp::Nearest) {
                        calls = true;
                    }
                    debug_use_mat_fast(
                        false,
                        body,
                        ra,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut order,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    let dv = &mut dvals[ri];
                    dv.def_block = bi_u32;
                    if dv.born == u32::MAX {
                        dv.born = pos;
                    }
                    dv.last = pos;
                    order.push(res);
                    pos += 1;
                    continue;
                }
                InstData::Call { callee, args } => {
                    calls = true;
                    let sig = match callee {
                        Callee::Direct(target) => &module.func(target).sig,
                        Callee::Indirect(sig) => module.sig(sig),
                    };
                    if sig.params.len() > 3 || sig.params.iter().any(|p| matches!(p.kind, ParamKind::ByVal { .. })) {
                        let (mut ints, mut floats, mut stack) = (0usize, 0usize, 0usize);
                        for param in &sig.params {
                            if let ParamKind::ByVal { size, align } = param.kind {
                                let align_words = (align.max(8) as usize) / 8;
                                stack = stack.next_multiple_of(align_words) + (size.next_multiple_of(8) as usize) / 8;
                                if align > outgoing_align {
                                    outgoing_align = align;
                                }
                            } else if param.kind == ParamKind::Vector || param.ty == Type::V128 {
                                if floats < FLOAT_ARG_REGS {
                                    floats += 1;
                                } else if matches!(param.ty, Type::V128 | Type::I128) {
                                    stack = stack.next_multiple_of(2) + 2;
                                } else {
                                    stack += 1;
                                }
                            } else if param.ty.is_float() {
                                if floats < FLOAT_ARG_REGS {
                                    floats += 1;
                                } else {
                                    stack += 1;
                                }
                            } else if param.ty == Type::I128 {
                                if ints + 2 <= INT_ARG_REGS {
                                    ints += 2;
                                } else {
                                    stack = stack.next_multiple_of(2) + 2;
                                }
                            } else if ints < INT_ARG_REGS {
                                ints += 1;
                            } else {
                                stack += 1;
                            }
                        }
                        if stack > outgoing_words {
                            outgoing_words = stack;
                        }
                    }
                    let list = body.list(args);
                    let skip = usize::from(matches!(callee, Callee::Indirect(_)));
                    if skip == 1 {
                        debug_use_mat_fast(
                            has_alias,
                            body,
                            list[0],
                            bi_u32,
                            pos,
                            dvals,
                            &mut defs,
                            &mut stacks,
                            &mut slot_uses,
                            &mut order,
                            &mut any_slot_uses,
                            &mut blk_ubd,
                            &mut blk_cross,
                        );
                    }
                    for &arg in &list[skip..] {
                        let (rv, def) = debug_touch_arg_fast(
                            has_alias,
                            body,
                            arg,
                            bi_u32,
                            pos,
                            dvals,
                            &mut defs,
                            &mut stacks,
                            &mut slot_uses,
                            &mut any_slot_uses,
                            &mut blk_ubd,
                            &mut blk_cross,
                        );
                        if def != Def::None && (dvals[rv.index()].flags & (DV_WIDE | DV_FLOAT)) != 0 {
                            debug_mark_mat(rv, pos, dvals, &mut order);
                        }
                    }
                }
                InstData::Invoke {
                    callee,
                    args,
                    normal,
                    cleanup,
                } => {
                    calls = true;
                    let sig = match callee {
                        Callee::Direct(target) => &module.func(target).sig,
                        Callee::Indirect(sig) => module.sig(sig),
                    };
                    if sig.params.len() > 3 || sig.params.iter().any(|p| matches!(p.kind, ParamKind::ByVal { .. })) {
                        let (mut ints, mut floats, mut stack) = (0usize, 0usize, 0usize);
                        for param in &sig.params {
                            if let ParamKind::ByVal { size, align } = param.kind {
                                let align_words = (align.max(8) as usize) / 8;
                                stack = stack.next_multiple_of(align_words) + (size.next_multiple_of(8) as usize) / 8;
                                if align > outgoing_align {
                                    outgoing_align = align;
                                }
                            } else if param.kind == ParamKind::Vector || param.ty == Type::V128 {
                                if floats < FLOAT_ARG_REGS {
                                    floats += 1;
                                } else if matches!(param.ty, Type::V128 | Type::I128) {
                                    stack = stack.next_multiple_of(2) + 2;
                                } else {
                                    stack += 1;
                                }
                            } else if param.ty.is_float() {
                                if floats < FLOAT_ARG_REGS {
                                    floats += 1;
                                } else {
                                    stack += 1;
                                }
                            } else if param.ty == Type::I128 {
                                if ints + 2 <= INT_ARG_REGS {
                                    ints += 2;
                                } else {
                                    stack = stack.next_multiple_of(2) + 2;
                                }
                            } else if ints < INT_ARG_REGS {
                                ints += 1;
                            } else {
                                stack += 1;
                            }
                        }
                        if stack > outgoing_words {
                            outgoing_words = stack;
                        }
                    }
                    let list = body.list(args);
                    let skip = usize::from(matches!(callee, Callee::Indirect(_)));
                    if skip == 1 {
                        debug_use_mat_fast(
                            has_alias,
                            body,
                            list[0],
                            bi_u32,
                            pos,
                            dvals,
                            &mut defs,
                            &mut stacks,
                            &mut slot_uses,
                            &mut order,
                            &mut any_slot_uses,
                            &mut blk_ubd,
                            &mut blk_cross,
                        );
                    }
                    for &arg in &list[skip..] {
                        let (rv, def) = debug_touch_arg_fast(
                            has_alias,
                            body,
                            arg,
                            bi_u32,
                            pos,
                            dvals,
                            &mut defs,
                            &mut stacks,
                            &mut slot_uses,
                            &mut any_slot_uses,
                            &mut blk_ubd,
                            &mut blk_cross,
                        );
                        if def != Def::None && (dvals[rv.index()].flags & (DV_WIDE | DV_FLOAT)) != 0 {
                            debug_mark_mat(rv, pos, dvals, &mut order);
                        }
                    }
                    for call in [normal, cleanup] {
                        for &arg in body.block_call_args(call) {
                            let (rv, def) = debug_touch_arg_fast(
                                has_alias,
                                body,
                                arg,
                                bi_u32,
                                pos,
                                dvals,
                                &mut defs,
                                &mut stacks,
                                &mut slot_uses,
                                &mut any_slot_uses,
                                &mut blk_ubd,
                                &mut blk_cross,
                            );
                            if def != Def::None && (dvals[rv.index()].flags & DV_WIDE) != 0 {
                                debug_mark_mat(rv, pos, dvals, &mut order);
                            }
                        }
                        debug_record_edge_fast(
                            body,
                            call,
                            reach,
                            pos,
                            dvals,
                            block_start,
                            fwd_reach,
                            &mut back_edges,
                            &mut has_non_rpo,
                        );
                    }
                }
                InstData::Return { args } => {
                    for &arg in body.list(args) {
                        let (rv, def) = debug_touch_arg_fast(
                            has_alias,
                            body,
                            arg,
                            bi_u32,
                            pos,
                            dvals,
                            &mut defs,
                            &mut stacks,
                            &mut slot_uses,
                            &mut any_slot_uses,
                            &mut blk_ubd,
                            &mut blk_cross,
                        );
                        if def != Def::None && (dvals[rv.index()].flags & (DV_WIDE | DV_FLOAT)) != 0 {
                            debug_mark_mat(rv, pos, dvals, &mut order);
                        }
                    }
                    pos += 1;
                    continue;
                }
                InstData::Jump { dest } => {
                    for &arg in body.block_call_args(dest) {
                        let (rv, def) = debug_touch_arg_fast(
                            has_alias,
                            body,
                            arg,
                            bi_u32,
                            pos,
                            dvals,
                            &mut defs,
                            &mut stacks,
                            &mut slot_uses,
                            &mut any_slot_uses,
                            &mut blk_ubd,
                            &mut blk_cross,
                        );
                        if def != Def::None && (dvals[rv.index()].flags & DV_WIDE) != 0 {
                            debug_mark_mat(rv, pos, dvals, &mut order);
                        }
                    }
                    debug_record_edge_fast(
                        body,
                        dest,
                        reach,
                        pos,
                        dvals,
                        block_start,
                        fwd_reach,
                        &mut back_edges,
                        &mut has_non_rpo,
                    );
                    pos += 1;
                    continue;
                }
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    debug_use_mat_fast(
                        has_alias,
                        body,
                        cond,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut order,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    for call in [then_dest, else_dest] {
                        for &arg in body.block_call_args(call) {
                            let (rv, def) = debug_touch_arg_fast(
                                has_alias,
                                body,
                                arg,
                                bi_u32,
                                pos,
                                dvals,
                                &mut defs,
                                &mut stacks,
                                &mut slot_uses,
                                &mut any_slot_uses,
                                &mut blk_ubd,
                                &mut blk_cross,
                            );
                            if def != Def::None && (dvals[rv.index()].flags & DV_WIDE) != 0 {
                                debug_mark_mat(rv, pos, dvals, &mut order);
                            }
                        }
                        debug_record_edge_fast(
                            body,
                            call,
                            reach,
                            pos,
                            dvals,
                            block_start,
                            fwd_reach,
                            &mut back_edges,
                            &mut has_non_rpo,
                        );
                    }
                    pos += 1;
                    continue;
                }
                InstData::Switch { arg, table } => {
                    debug_use_mat_fast(
                        has_alias,
                        body,
                        arg,
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut order,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    let sw = &body.jump_tables[table.index()];
                    for &a in body.block_call_args(sw.default) {
                        let (rv, def) = debug_touch_arg_fast(
                            has_alias,
                            body,
                            a,
                            bi_u32,
                            pos,
                            dvals,
                            &mut defs,
                            &mut stacks,
                            &mut slot_uses,
                            &mut any_slot_uses,
                            &mut blk_ubd,
                            &mut blk_cross,
                        );
                        if def != Def::None && (dvals[rv.index()].flags & DV_WIDE) != 0 {
                            debug_mark_mat(rv, pos, dvals, &mut order);
                        }
                    }
                    debug_record_edge_fast(
                        body,
                        sw.default,
                        reach,
                        pos,
                        dvals,
                        block_start,
                        fwd_reach,
                        &mut back_edges,
                        &mut has_non_rpo,
                    );
                    for &(_, call) in &sw.cases {
                        for &a in body.block_call_args(call) {
                            let (rv, def) = debug_touch_arg_fast(
                                has_alias,
                                body,
                                a,
                                bi_u32,
                                pos,
                                dvals,
                                &mut defs,
                                &mut stacks,
                                &mut slot_uses,
                                &mut any_slot_uses,
                                &mut blk_ubd,
                                &mut blk_cross,
                            );
                            if def != Def::None && (dvals[rv.index()].flags & DV_WIDE) != 0 {
                                debug_mark_mat(rv, pos, dvals, &mut order);
                            }
                        }
                        debug_record_edge_fast(
                            body,
                            call,
                            reach,
                            pos,
                            dvals,
                            block_start,
                            fwd_reach,
                            &mut back_edges,
                            &mut has_non_rpo,
                        );
                    }
                    pos += 1;
                    continue;
                }
                InstData::Memcpy { args } => {
                    calls = true;
                    let (r0, d0) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[0],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    let (r1, d1) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[1],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[2],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    if d0 != Def::None && !matches!(d0, Def::Stack(_)) {
                        debug_mark_mat(r0, pos, dvals, &mut order);
                    }
                    if d1 != Def::None && !matches!(d1, Def::Stack(_)) {
                        debug_mark_mat(r1, pos, dvals, &mut order);
                    }
                    pos += 1;
                    continue;
                }
                InstData::Memset { args } => {
                    calls = true;
                    let (r0, d0) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[0],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    let (r1, d1) = debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[1],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[2],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    if d0 != Def::None && !matches!(d0, Def::Stack(_)) {
                        debug_mark_mat(r0, pos, dvals, &mut order);
                    }
                    if d1 != Def::None && !matches!(d1, Def::Const(_)) {
                        debug_mark_mat(r1, pos, dvals, &mut order);
                    }
                    pos += 1;
                    continue;
                }
                InstData::Memmove { args } => {
                    calls = true;
                    debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[0],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[1],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    debug_touch_arg_fast(
                        has_alias,
                        body,
                        args[2],
                        bi_u32,
                        pos,
                        dvals,
                        &mut defs,
                        &mut stacks,
                        &mut slot_uses,
                        &mut any_slot_uses,
                        &mut blk_ubd,
                        &mut blk_cross,
                    );
                    pos += 1;
                    continue;
                }
                InstData::Trap | InstData::Unreachable => {
                    pos += 1;
                    continue;
                }
                _ => {
                    calls |= inst_needs_call(inst_data, body);
                    body.for_each_arg(inst, |value| {
                        debug_use_mat_fast(
                            has_alias,
                            body,
                            value,
                            bi_u32,
                            pos,
                            dvals,
                            &mut defs,
                            &mut stacks,
                            &mut slot_uses,
                            &mut order,
                            &mut any_slot_uses,
                            &mut blk_ubd,
                            &mut blk_cross,
                        );
                    });
                }
            }
            for &result in body.inst_results(inst) {
                let ri = result.index();
                let dv = &mut dvals[ri];
                dv.def_block = bi_u32;
                if dv.born == u32::MAX {
                    dv.born = pos;
                }
                dv.last = pos;
                order.push(result);
            }
            pos += 1;
        }
        if blk_ubd {
            any_ubd = true;
            fwd_reach[bi] |= 8;
        }
        if !blk_ubd && let Some(&last_inst) = body.blocks[bi].insts.last() {
            let dead_kind: u8 = match insts_data[last_inst.index()] {
                InstData::Trap | InstData::Unreachable | InstData::Return { .. } | InstData::TailCall { .. } => 2,
                InstData::Jump { dest } => {
                    let ti = body.block_call(dest).block.index();
                    if block_start[ti] != u32::MAX {
                        let f = fwd_reach[ti];
                        if (f & 2) != 0 {
                            2
                        } else if (f & 4) != 0 {
                            4
                        } else {
                            0
                        }
                    } else {
                        0
                    }
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    let t0 = body.block_call(then_dest).block.index();
                    let t1 = body.block_call(else_dest).block.index();
                    if block_start[t0] != u32::MAX && block_start[t1] != u32::MAX {
                        let f0 = fwd_reach[t0];
                        let f1 = fwd_reach[t1];
                        if (f0 & 2) != 0 && (f1 & 2) != 0 {
                            2
                        } else if (f0 & 6) != 0 && (f1 & 6) != 0 {
                            4
                        } else {
                            0
                        }
                    } else {
                        0
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    let t0 = body.block_call(normal).block.index();
                    let t1 = body.block_call(cleanup).block.index();
                    if block_start[t0] != u32::MAX && block_start[t1] != u32::MAX {
                        let f0 = fwd_reach[t0];
                        let f1 = fwd_reach[t1];
                        if (f0 & 2) != 0 && (f1 & 2) != 0 {
                            2
                        } else if (f0 & 6) != 0 && (f1 & 6) != 0 {
                            4
                        } else {
                            0
                        }
                    } else {
                        0
                    }
                }
                _ => 0,
            };
            if dead_kind == 2 && !blk_cross {
                fwd_reach[bi] |= 2;
            } else if dead_kind != 0 {
                fwd_reach[bi] |= 4;
            }
        }
    }

    e.order = order;
    e.defs = defs;
    e.stacks = stacks;
    e.slot_uses = slot_uses;
    e.back_edges = back_edges;

    DebugPass2Out {
        pos,
        calls,
        outgoing_align,
        outgoing_words,
        params_max,
        any_slot_uses,
        any_ubd,
        has_non_rpo,
    }
}

#[inline(never)]
fn apply_debug_top16(
    locals: i32,
    sret_param: Option<Value>,
    order: &[Value],
    dvals: &[DebugVal],
    scc_min: &mut Vec<u32>,
    scc_max: &mut Vec<u32>,
    slots: &mut [i32],
) {
    let n_slots = locals as usize;
    scc_min.clear();
    scc_min.resize(n_slots + 1, 0);
    for &value in order {
        let vi = value.index();
        let dv = dvals[vi];
        if (dv.flags & DV_WIDE) != 0 {
            continue;
        }
        let s = slots[vi];
        if s < 0 {
            let idx = (-s >> 3) as usize;
            let w = if dv.uses == 0 {
                0
            } else if (dv.flags & DV_DEF) != 0 {
                1
            } else if (dv.flags & DV_SHARED) != 0 {
                u32::from(dv.uses) + 1
            } else if dv.uses == 1 {
                if dv.last <= dv.born + 1 { 0 } else { 2 }
            } else {
                u32::from(dv.uses)
            };
            scc_min[idx] = scc_min[idx].saturating_add(w);
        }
    }
    if let Some(sret) = sret_param {
        let s = slots[sret.index()];
        if s < 0 {
            let idx = (-s >> 3) as usize;
            scc_min[idx] = scc_min[idx].saturating_add(2048);
        }
    }
    let mut top_idx = [0usize; 16];
    let mut top_cnt = [0u32; 16];
    let mut min_p = 0usize;
    let mut min_c = 0u32;
    for (idx, &c) in scc_min.iter().enumerate().take(n_slots + 1).skip(1) {
        if c > min_c {
            top_idx[min_p] = idx;
            top_cnt[min_p] = c;
            let mut mp = 0usize;
            let mut mc = top_cnt[0];
            for (k, &v) in top_cnt.iter().enumerate().skip(1) {
                if v < mc {
                    mc = v;
                    mp = k;
                }
            }
            min_p = mp;
            min_c = mc;
        }
    }
    scc_max.clear();
    scc_max.resize(n_slots + 1, 0);
    let mut next_lo = 1u32;
    for &idx in &top_idx {
        if idx != 0 {
            scc_max[idx] = next_lo;
            next_lo += 1;
        }
    }
    let mut next_hi = next_lo;
    for entry in scc_max.iter_mut().take(n_slots + 1).skip(1) {
        if *entry == 0 {
            *entry = next_hi;
            next_hi += 1;
        }
    }
    for &value in order {
        let vi = value.index();
        if (dvals[vi].flags & DV_WIDE) == 0 {
            let s = slots[vi];
            if s < 0 {
                let idx = (-s >> 3) as usize;
                slots[vi] = -8 * (scc_max[idx] as i32);
            }
        }
    }
}

#[inline]
fn alloc_shared_slots_heap(
    live_list: &[u64],
    dvals: &[DebugVal],
    max_blk_locals: i32,
    heap: &mut Vec<(u32, u32)>,
    free: &mut Vec<i32>,
    slots: &mut [i32],
) -> i32 {
    heap.clear();
    free.clear();
    let mut free_low = 0u64;
    let mut shared_locals = 0i32;
    for &key in live_list {
        let born = (key >> 32) as u32;
        let vi = (key & 0xffff_ffff) as usize;
        while let Some(&(top_last, top_slot)) = heap.first() {
            if top_last >= born {
                break;
            }
            let s = top_slot as i32;
            if s <= 64 {
                free_low |= 1u64 << (s - 1);
            } else {
                free.push(s);
            }
            let last_item = heap.pop().unwrap();
            let hlen = heap.len();
            if hlen != 0 {
                let mut i = 0usize;
                loop {
                    let l = (i << 1) + 1;
                    if l >= hlen {
                        break;
                    }
                    let r = l + 1;
                    let c = if r < hlen && heap[r].0 < heap[l].0 { r } else { l };
                    if heap[c].0 >= last_item.0 {
                        break;
                    }
                    heap[i] = heap[c];
                    i = c;
                }
                heap[i] = last_item;
            }
        }
        let slot = if free_low != 0 {
            let tz = free_low.trailing_zeros();
            free_low &= !(1u64 << tz);
            (tz + 1) as i32
        } else if let Some(slot) = free.pop() {
            slot
        } else {
            shared_locals += 1;
            shared_locals
        };
        let item = (dvals[vi].last, slot as u32);
        let mut i = heap.len();
        heap.push(item);
        while i > 0 {
            let p = (i - 1) >> 1;
            if heap[p].0 <= item.0 {
                break;
            }
            heap[i] = heap[p];
            i = p;
        }
        heap[i] = item;
        slots[vi] = -8 * (max_blk_locals + slot);
    }
    shared_locals
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn refine_debug_shared_liveness(
    body: &Body,
    entry_block: Block,
    max_pos: u32,
    max_blk_locals: i32,
    min_back_dst: u32,
    max_back_src: u32,
    e: &mut Emitter,
    dvals: &mut [DebugVal],
    slots: &mut [i32],
) -> i32 {
    e.scc_work.clear();
    for &block in &body.layout {
        let bi_u32 = block.index() as u32;
        for &inst in &body.blocks[block.index()].insts {
            body.for_each_arg(inst, |val| {
                let rv = body.resolve(val);
                let vi = rv.index();
                let dv = dvals[vi];
                if (dv.flags & (DV_DEF | DV_WIDE)) == 0 && dv.def_block != bi_u32 {
                    e.scc_work.push((vi as u32, bi_u32));
                }
            });
        }
    }
    let mut any_overlap = false;
    for &(vi_u32, _) in &e.scc_work {
        let dv = dvals[vi_u32 as usize];
        if (dv.flags & DV_USE_BEFORE_DEF) != 0 || (dv.last >= min_back_dst && dv.born <= max_back_src) {
            any_overlap = true;
            break;
        }
    }
    if !any_overlap {
        e.live_list.clear();
        for &value in &e.param_order {
            let vi = value.index();
            let dv = dvals[vi];
            if dv.born <= dv.last {
                e.live_list.push((u64::from(dv.born) << 32) | (vi as u64));
            }
        }
        e.live_list.sort_unstable();
        return alloc_shared_slots_heap(&e.live_list, dvals, max_blk_locals, &mut e.scc_work, &mut e.free, slots);
    }
    let block_count = body.blocks.len();
    let layout = body.layout.as_slice();
    let insts_data = body.insts.as_slice();
    if e.block_new_off.len() < block_count {
        e.block_new_off.resize(block_count, 0);
    }
    let block_end = &mut e.block_new_off[..block_count];
    for i in 0..layout.len() {
        let bi = layout[i].index();
        let end = if i + 1 < layout.len() {
            e.block_start[layout[i + 1].index()].saturating_sub(1)
        } else {
            max_pos
        };
        block_end[bi] = end.max(e.block_start[bi]);
    }
    e.scc_min.clear();
    e.scc_min.resize(block_count + 1, 0);
    for &block in layout {
        let bi = block.index();
        if let Some(&last_inst) = body.blocks[bi].insts.last() {
            match insts_data[last_inst.index()] {
                InstData::Jump { dest } => {
                    e.scc_min[body.block_call(dest).block.index() + 1] += 1;
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    e.scc_min[body.block_call(then_dest).block.index() + 1] += 1;
                    e.scc_min[body.block_call(else_dest).block.index() + 1] += 1;
                }
                InstData::Switch { table, .. } => {
                    let sw = &body.jump_tables[table.index()];
                    e.scc_min[body.block_call(sw.default).block.index() + 1] += 1;
                    for &(_, call) in &sw.cases {
                        e.scc_min[body.block_call(call).block.index() + 1] += 1;
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    e.scc_min[body.block_call(normal).block.index() + 1] += 1;
                    e.scc_min[body.block_call(cleanup).block.index() + 1] += 1;
                }
                _ => {}
            }
        }
    }
    for i in 1..=block_count {
        e.scc_min[i] += e.scc_min[i - 1];
    }
    let total_edges = e.scc_min[block_count] as usize;
    e.scc_max.clear();
    e.scc_max.resize(total_edges, 0);
    e.branch_prefix.clear();
    e.branch_prefix.extend_from_slice(&e.scc_min[..block_count]);
    for &block in layout {
        let bi = block.index();
        let bi_u32 = bi as u32;
        if let Some(&last_inst) = body.blocks[bi].insts.last() {
            match insts_data[last_inst.index()] {
                InstData::Jump { dest } => {
                    let ti = body.block_call(dest).block.index();
                    let p = e.branch_prefix[ti] as usize;
                    e.scc_max[p] = bi_u32;
                    e.branch_prefix[ti] = (p + 1) as u32;
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    for call in [then_dest, else_dest] {
                        let ti = body.block_call(call).block.index();
                        let p = e.branch_prefix[ti] as usize;
                        e.scc_max[p] = bi_u32;
                        e.branch_prefix[ti] = (p + 1) as u32;
                    }
                }
                InstData::Switch { table, .. } => {
                    let sw = &body.jump_tables[table.index()];
                    let ti = body.block_call(sw.default).block.index();
                    let p = e.branch_prefix[ti] as usize;
                    e.scc_max[p] = bi_u32;
                    e.branch_prefix[ti] = (p + 1) as u32;
                    for &(_, call) in &sw.cases {
                        let ti = body.block_call(call).block.index();
                        let p = e.branch_prefix[ti] as usize;
                        e.scc_max[p] = bi_u32;
                        e.branch_prefix[ti] = (p + 1) as u32;
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    for call in [normal, cleanup] {
                        let ti = body.block_call(call).block.index();
                        let p = e.branch_prefix[ti] as usize;
                        e.scc_max[p] = bi_u32;
                        e.branch_prefix[ti] = (p + 1) as u32;
                    }
                }
                _ => {}
            }
        }
    }
    let block_start = &e.block_start[..block_count];
    let block_end = &e.block_new_off[..block_count];
    let cross_uses = &mut e.scc_work;
    cross_uses.sort_unstable();
    e.branch_prefix[..block_count].fill(0);
    let visit_stamp = &mut e.branch_prefix[..block_count];
    let pred_off = &e.scc_min[..=block_count];
    let preds = &e.scc_max[..total_edges];
    let dfs_stack = &mut e.scc_stack;
    let entry_u32 = entry_block.index() as u32;
    let mut stamp = 0u32;
    let step_budget = (block_count * 8).clamp(8_192, 65_536);
    let mut steps = 0usize;
    let mut idx = 0usize;
    let cu_len = cross_uses.len();
    while idx < cu_len {
        let vi = cross_uses[idx].0 as usize;
        let mut end = idx + 1;
        while end < cu_len && cross_uses[end].0 as usize == vi {
            end += 1;
        }
        let dv0 = dvals[vi];
        if (dv0.flags & DV_USE_BEFORE_DEF) == 0 && (dv0.last < min_back_dst || dv0.born > max_back_src) {
            idx = end;
            continue;
        }
        let def_b = dv0.def_block;
        if def_b == u32::MAX || steps >= step_budget || (def_b == entry_u32 && end - idx >= 4) {
            dvals[vi].born = 0;
            dvals[vi].last = max_pos;
        } else {
            let mut need_dfs = false;
            for &(_, use_bi) in &cross_uses[idx..end] {
                if use_bi == def_b {
                    if (dv0.flags & DV_USE_BEFORE_DEF) != 0 {
                        need_dfs = true;
                        break;
                    }
                } else {
                    let ps = pred_off[use_bi as usize] as usize;
                    let pe = pred_off[use_bi as usize + 1] as usize;
                    if pe != ps + 1 || preds[ps] != def_b {
                        need_dfs = true;
                        break;
                    }
                }
            }
            if !need_dfs {
                idx = end;
                continue;
            }
            stamp = stamp.wrapping_add(1);
            if stamp == 0 {
                visit_stamp.fill(0);
                stamp = 1;
            }
            dfs_stack.clear();
            let mut b = dv0.born;
            let mut l = dv0.last;
            for &(_, use_bi) in &cross_uses[idx..end] {
                if use_bi != def_b {
                    if visit_stamp[use_bi as usize] != stamp {
                        visit_stamp[use_bi as usize] = stamp;
                        dfs_stack.push(use_bi);
                    }
                } else if (dv0.flags & DV_USE_BEFORE_DEF) != 0 {
                    let p_start = pred_off[def_b as usize] as usize;
                    let p_end = pred_off[def_b as usize + 1] as usize;
                    for &pred in &preds[p_start..p_end] {
                        let pe = block_end[pred as usize];
                        if pe < b {
                            b = pe;
                        }
                        if pe > l {
                            l = pe;
                        }
                        if pred != def_b && visit_stamp[pred as usize] != stamp {
                            visit_stamp[pred as usize] = stamp;
                            dfs_stack.push(pred);
                        }
                    }
                }
            }
            while let Some(cur) = dfs_stack.pop() {
                let cs = block_start[cur as usize];
                if cs < b {
                    b = cs;
                }
                if cs > l {
                    l = cs;
                }
                steps += 1;
                if steps >= step_budget {
                    b = 0;
                    l = max_pos;
                    dfs_stack.clear();
                    break;
                }
                let p_start = pred_off[cur as usize] as usize;
                let p_end = pred_off[cur as usize + 1] as usize;
                for &pred in &preds[p_start..p_end] {
                    let pe = block_end[pred as usize];
                    if pe < b {
                        b = pe;
                    }
                    if pe > l {
                        l = pe;
                    }
                    if pred != def_b && visit_stamp[pred as usize] != stamp {
                        visit_stamp[pred as usize] = stamp;
                        dfs_stack.push(pred);
                    }
                }
            }
            dvals[vi].born = b;
            dvals[vi].last = l;
        }
        idx = end;
    }
    e.live_list.clear();
    for &value in &e.param_order {
        let vi = value.index();
        let dv = dvals[vi];
        if dv.born <= dv.last {
            e.live_list.push((u64::from(dv.born) << 32) | (vi as u64));
        }
    }
    e.live_list.sort_unstable();
    alloc_shared_slots_heap(&e.live_list, dvals, max_blk_locals, &mut e.scc_work, &mut e.free, slots)
}

fn compile_into_emitter_debug(e: &mut Emitter, module: &Module, func: FuncId) -> Result<()> {
    let canary = nanorust_sim_core::armed_canary();
    let back_edge_canary = canary == nanorust_sim_core::Canary::TemplateDebugBackEdgeLiveness;
    if canary != nanorust_sim_core::Canary::None && !back_edge_canary {
        return compile_into_emitter(e, module, func);
    }
    let function = module.func(func);
    let Some(body) = &function.body else {
        return unsupported("function without a body");
    };
    if !back_edge_canary && fast_x86::try_compile_fast_leaf(&mut e.fast_leaf, &mut e.code, body, &function.sig) {
        e.frameless = true;
        e.relocs.clear();
        e.calls.clear();
        e.pads.clear();
        return Ok(());
    }
    if !back_edge_canary {
        e.code.clear();
        if fast_x86::try_compile_direct_single_pass(&mut e.direct, &mut e.code, &mut e.relocs, &mut e.calls, &mut e.pads, module, func) {
            e.frameless = false;
            return Ok(());
        }
    }
    compile_into_emitter_debug_general(e, module, func, back_edge_canary)
}

fn compile_into_emitter_debug_general(e: &mut Emitter, module: &Module, func: FuncId, back_edge_canary: bool) -> Result<()> {
    let canary = nanorust_sim_core::armed_canary();
    if canary != nanorust_sim_core::Canary::None && !back_edge_canary {
        return compile_into_emitter(e, module, func);
    }
    let function = module.func(func);
    let Some(body) = &function.body else {
        return unsupported("function without a body");
    };
    if function.sig.call_conv != nanorust_ir::CallConv::C {
        return unsupported("non-C calling convention");
    }
    if function.sig.variadic.is_some() {
        return unsupported("variadic function");
    }

    let value_count = body.values.len();
    let mut dvals = std::mem::take(&mut e.dvals);
    if dvals.len() < value_count {
        ensure_cap(&mut dvals, value_count, 128);
        dvals.resize(value_count, EMPTY_DEBUG_VAL);
    }
    let mut has_alias = false;
    for (dv, value) in dvals[..value_count].iter_mut().zip(&body.values) {
        let ty = value.ty;
        if !value_supported(ty) {
            e.dvals = dvals;
            return unsupported("a value wider than 64 bits");
        }
        has_alias |= matches!(value.def, ValueDef::Alias(_));
        *dv = DebugVal {
            born: u32::MAX,
            last: 0,
            def_block: u32::MAX,
            uses: 0,
            flags: match ty {
                Type::I8 | Type::I16 | Type::I32 => 0,
                Type::I64 | Type::Ptr => DV_I64_PTR,
                Type::F32 | Type::F64 => DV_FLOAT,
                Type::I128 | Type::V128 => DV_WIDE,
            },
        };
    }
    let inst_count = body.insts.len();
    e.debug_mode = true;
    e.track_branches = true;
    e.const_canary = 0;
    e.careless = false;
    e.serial = e.serial.wrapping_add(1);
    if e.serial == 0 {
        e.def_stamps.fill(0);
        e.shared.fill(0);
        e.may_mat.fill(0);
        e.serial = 1;
    }
    if e.defs.len() < value_count {
        let cap = value_count.max(128);
        ensure_cap(&mut e.defs, value_count, cap);
        ensure_cap(&mut e.stored, value_count, cap);
        e.defs.resize(value_count, Def::None);
        e.stored.resize(value_count, 0);
    }
    let slot_count = body.slots.len();
    if e.slot_uses.len() < slot_count {
        e.slot_uses.resize(slot_count, 0);
    }
    if slot_count > 0 {
        e.slot_uses[..slot_count].fill(0);
    }
    let block_count = body.blocks.len();
    if e.block_start.len() < block_count {
        e.block_start.resize(block_count, u32::MAX);
        e.has_fwd_pred.resize(block_count, 0);
    }
    e.block_start[..block_count].fill(u32::MAX);
    e.has_fwd_pred[..block_count].fill(0);
    let entry_block = body.entry();
    if !body.layout.is_empty() && body.layout[0] == entry_block {
        e.has_fwd_pred[entry_block.index()] = 1;
    }
    let mut slots = std::mem::take(&mut e.slots);
    if slots.len() < value_count {
        ensure_cap(&mut slots, value_count, 128);
        slots.resize(value_count, 0);
    }
    e.stacks.clear();
    e.home_count = 0;
    e.rbp_slots = false;
    e.zf_slot = None;
    e.rcx_imm = None;

    e.order.clear();
    if e.order.capacity() < value_count {
        e.order.reserve(value_count - e.order.len());
    }
    e.param_order.clear();
    e.back_edges.clear();
    e.live_list.clear();
    e.wide_vals.clear();
    let p2 = if has_alias {
        debug_pass2_alias(module, body, entry_block, e, &mut dvals)
    } else {
        debug_pass2_no_alias(module, body, entry_block, e, &mut dvals)
    };
    let pos = p2.pos;
    let calls = p2.calls;
    let outgoing_align = p2.outgoing_align;
    let outgoing_words = p2.outgoing_words;
    let params_max = p2.params_max;
    let any_slot_uses = p2.any_slot_uses;
    let any_ubd = p2.any_ubd;
    let has_non_rpo = p2.has_non_rpo;
    let max_pos = pos;
    let entry_params = &body.blocks[entry_block.index()].params;
    let sret_param = (function.sig.returns.is_empty() && function.sig.params.first().is_some_and(|param| param.kind == ParamKind::Sret))
        .then(|| entry_params[0]);
    if let Some(sret) = sret_param {
        let si = sret.index();
        dvals[si].born = 0;
        dvals[si].last = max_pos;
    }
    for &param in entry_params {
        dvals[param.index()].born = 0;
    }
    let mut all_slot_align_le_8 = true;
    let mut total_slot_bytes = 0u64;
    for s in &body.slots {
        if s.align > 8 {
            all_slot_align_le_8 = false;
        }
        total_slot_bytes += u64::from(s.size) + u64::from(s.align);
    }
    let mut locals = 0i32;
    let mut wide_words = 0i32;
    let total_order_len = e.order.len();
    let fast_small_slots = !back_edge_canary
        && total_order_len <= 16
        && 8 * (total_order_len as u64) + total_slot_bytes <= 128
        && (calls || 8 * (total_order_len as u64 + params_max.max(1)) + total_slot_bytes <= 128);
    if fast_small_slots {
        for &value in &e.order {
            let vi = value.index();
            if (dvals[vi].flags & DV_WIDE) != 0 {
                wide_words += 2;
                slots[vi] = wide_words;
                e.wide_vals.push(vi as u32);
            } else {
                locals += 1;
                slots[vi] = -8 * locals;
            }
        }
        if wide_words > 0 {
            for &vi in &e.wide_vals {
                let slot = &mut slots[vi as usize];
                *slot = -8 * (locals + *slot);
            }
        }
    } else {
        let mut max_blk_locals = 0i32;
        let mut cur_blk = u32::MAX;
        e.scc_stack.clear();
        e.param_order.clear();
        for &value in &e.order {
            let vi = value.index();
            let dv = dvals[vi];
            if (dv.flags & DV_WIDE) != 0 {
                wide_words += 2;
                slots[vi] = wide_words;
                e.wide_vals.push(vi as u32);
                continue;
            }
            if (dv.flags & DV_SHARED) != 0 || back_edge_canary {
                e.param_order.push(value);
                continue;
            }
            let born = dv.born;
            let last = dv.last;
            if born > last {
                continue;
            }
            if dv.def_block != cur_blk {
                cur_blk = dv.def_block;
                e.scc_stack.clear();
            }
            let mut chosen = 0i32;
            for (s, end_pos) in e.scc_stack.iter_mut().enumerate() {
                if *end_pos < born {
                    *end_pos = last;
                    chosen = (s + 1) as i32;
                    break;
                }
            }
            if chosen == 0 {
                e.scc_stack.push(last);
                chosen = e.scc_stack.len() as i32;
                if chosen > max_blk_locals {
                    max_blk_locals = chosen;
                }
            }
            slots[vi] = -8 * chosen;
        }
        locals = max_blk_locals;
        let shared_len = e.param_order.len();
        if !back_edge_canary
            && max_blk_locals + (shared_len as i32) <= 16
            && (total_slot_bytes == 0 || 8 * (max_blk_locals as u64 + shared_len as u64) + total_slot_bytes <= 128)
        {
            for &value in &e.param_order {
                locals += 1;
                slots[value.index()] = -8 * locals;
            }
        } else if shared_len > 0 && !back_edge_canary && !e.back_edges.is_empty() && (has_non_rpo || any_ubd) {
            for edge in &mut e.back_edges {
                edge.0 &= !(1u32 << 31);
            }
            if e.back_edges.len() > 1 {
                e.back_edges.sort_unstable_by(|a, b| a.1.cmp(&b.1).then_with(|| b.0.cmp(&a.0)));
                let mut w = 0usize;
                for r in 1..e.back_edges.len() {
                    let (rs, rd) = e.back_edges[r];
                    if rd <= e.back_edges[w].0 {
                        if rs > e.back_edges[w].0 {
                            e.back_edges[w].0 = rs;
                        }
                    } else {
                        w += 1;
                        e.back_edges[w] = (rs, rd);
                    }
                }
                e.back_edges.truncate(w + 1);
            }
            let spans = e.back_edges.as_slice();
            let mn = spans.len();
            let min_back_dst = spans[0].1;
            let max_back_src = spans[mn - 1].0;
            let mut live_sorted = true;
            let mut prev_born = 0u32;
            for &value in &e.param_order {
                let vi = value.index();
                let dv = dvals[vi];
                let mut b = dv.born;
                let mut l = dv.last;
                if b <= l {
                    if (dv.flags & DV_DEF) == 0 && l >= min_back_dst && b <= max_back_src {
                        let mut j = if mn <= 8 { 0 } else { spans.partition_point(|&(s, _)| s < b) };
                        while j < mn {
                            let (s, d) = spans[j];
                            if d > l {
                                break;
                            }
                            if s >= b {
                                if d < b {
                                    b = d;
                                }
                                if s > l {
                                    l = s;
                                }
                            }
                            j += 1;
                        }
                        dvals[vi].born = b;
                        dvals[vi].last = l;
                    }
                    if b < prev_born {
                        live_sorted = false;
                    }
                    prev_born = b;
                    e.live_list.push((u64::from(b) << 32) | (vi as u64));
                }
            }
            if !live_sorted {
                e.live_list.sort_unstable();
            }
            let mut shared_locals = alloc_shared_slots_heap(&e.live_list, &dvals, max_blk_locals, &mut e.scc_work, &mut e.free, &mut slots);
            if 8 * (max_blk_locals as u64 + shared_locals as u64) + total_slot_bytes > FRAME_BYTES_MAX {
                shared_locals = refine_debug_shared_liveness(
                    body,
                    entry_block,
                    max_pos,
                    max_blk_locals,
                    min_back_dst,
                    max_back_src,
                    e,
                    &mut dvals,
                    &mut slots,
                );
            }
            locals = max_blk_locals + shared_locals;
            if locals > 16 {
                apply_debug_top16(locals, sret_param, &e.order, &dvals, &mut e.scc_min, &mut e.scc_max, &mut slots);
            }
        } else if shared_len > 0 {
            let mut has_rpo = false;
            let mut rpo_min_dst = u32::MAX;
            let mut rpo_max_dst = 0u32;
            let mut rpo_max_src = 0u32;
            if !back_edge_canary && !e.back_edges.is_empty() {
                if e.back_edges.len() > 1 {
                    e.back_edges.sort_unstable_by(|a, b| a.1.cmp(&b.1).then_with(|| b.0.cmp(&a.0)));
                    let mut w = 0usize;
                    for r in 1..e.back_edges.len() {
                        if e.back_edges[r].1 != e.back_edges[w].1 {
                            w += 1;
                            e.back_edges[w] = e.back_edges[r];
                        }
                    }
                    e.back_edges.truncate(w + 1);
                }
                let rn = e.back_edges.len();
                rpo_min_dst = e.back_edges[0].1;
                rpo_max_dst = e.back_edges[rn - 1].1;
                if rn > 8 {
                    if e.block_new_off.len() < 2 * rn {
                        e.block_new_off.resize(2 * rn, 0);
                    }
                    for i in 0..rn {
                        e.block_new_off[rn + i] = e.back_edges[i].0;
                    }
                    for i in (1..rn).rev() {
                        let a = e.block_new_off[i << 1];
                        let b = e.block_new_off[(i << 1) | 1];
                        e.block_new_off[i] = if a > b { a } else { b };
                    }
                    rpo_max_src = e.block_new_off[1];
                } else {
                    for &(s, _) in &e.back_edges {
                        if s > rpo_max_src {
                            rpo_max_src = s;
                        }
                    }
                }
                has_rpo = true;
            }
            let rpo_edges = e.back_edges.as_slice();
            let rn = rpo_edges.len();
            let rpo_seg = e.block_new_off.as_slice();
            let mut live_sorted = true;
            let mut prev_born = 0u32;
            let mut extended_cnt = 0u32;
            for &value in &e.param_order {
                let vi = value.index();
                let dv = dvals[vi];
                let b = dv.born;
                let mut l = dv.last;
                if b <= l {
                    if (dv.flags & DV_DEF) == 0 && has_rpo && l < rpo_max_src && b < rpo_max_dst && l >= rpo_min_dst {
                        if rn <= 8 {
                            for &(src_end, dst_start) in rpo_edges {
                                if dst_start > l {
                                    break;
                                }
                                if b < dst_start && l < src_end {
                                    l = src_end;
                                }
                            }
                        } else {
                            let lo = rpo_edges.partition_point(|&(_, d)| d <= b);
                            if lo < rn && rpo_edges[lo].1 <= l {
                                loop {
                                    let mx = if lo + 1 == rn || rpo_edges[lo + 1].1 > l {
                                        rpo_edges[lo].0
                                    } else {
                                        let hi = rpo_edges[lo..].partition_point(|&(_, d)| d <= l) + lo;
                                        let mut m = l;
                                        let mut a_i = lo + rn;
                                        let mut b_i = hi + rn;
                                        while a_i < b_i {
                                            if (a_i & 1) != 0 {
                                                let v = rpo_seg[a_i];
                                                if v > m {
                                                    m = v;
                                                }
                                                a_i += 1;
                                            }
                                            if (b_i & 1) != 0 {
                                                b_i -= 1;
                                                let v = rpo_seg[b_i];
                                                if v > m {
                                                    m = v;
                                                }
                                            }
                                            a_i >>= 1;
                                            b_i >>= 1;
                                        }
                                        m
                                    };
                                    if mx <= l {
                                        break;
                                    }
                                    l = mx;
                                    if l >= rpo_max_src {
                                        break;
                                    }
                                }
                            }
                        }
                        if l != dv.last {
                            extended_cnt += 1;
                            dvals[vi].last = l;
                        }
                    }
                    if b < prev_born {
                        live_sorted = false;
                    }
                    prev_born = b;
                    e.live_list.push((u64::from(b) << 32) | (vi as u64));
                }
            }
            if back_edge_canary && !e.back_edges.is_empty() && !e.live_list.is_empty() {
                let mut changed = true;
                while changed {
                    changed = false;
                    for entry in &mut e.live_list {
                        let vi = (*entry & 0xffff_ffff) as usize;
                        let mut b = dvals[vi].born;
                        let mut l = dvals[vi].last;
                        for &(src_end_tag, dst_start) in &e.back_edges {
                            let src_end = src_end_tag & !(1u32 << 31);
                            if b <= dst_start && l >= dst_start && l < src_end {
                                l = src_end;
                                changed = true;
                            }
                            if b <= src_end && l >= src_end && b > dst_start {
                                b = dst_start;
                                changed = true;
                            }
                        }
                        dvals[vi].born = b;
                        dvals[vi].last = l;
                        *entry = (u64::from(b) << 32) | (vi as u64);
                    }
                }
            }
            if !live_sorted || back_edge_canary {
                e.live_list.sort_unstable();
            }
            let has_back = !e.back_edges.is_empty();
            let mut shared_locals =
                alloc_shared_slots_heap(&e.live_list, &dvals, max_blk_locals, &mut e.back_edges, &mut e.free, &mut slots);
            let _ = extended_cnt;
            if !back_edge_canary && has_back && 8 * (max_blk_locals as u64 + shared_locals as u64) + total_slot_bytes > FRAME_BYTES_MAX {
                shared_locals = refine_debug_shared_liveness(
                    body,
                    entry_block,
                    max_pos,
                    max_blk_locals,
                    rpo_min_dst,
                    rpo_max_src,
                    e,
                    &mut dvals,
                    &mut slots,
                );
            }
            locals = max_blk_locals + shared_locals;
            if locals > 16 {
                apply_debug_top16(locals, sret_param, &e.order, &dvals, &mut e.scc_min, &mut e.scc_max, &mut slots);
            }
        }
        if wide_words > 0 {
            for &vi in &e.wide_vals {
                let slot = &mut slots[vi as usize];
                *slot = -8 * (locals + *slot);
            }
        }
    }
    let count = locals + wide_words;
    let n_body_slots = body.slots.len();
    let mut stack_slots = std::mem::take(&mut e.stack_slots);
    stack_slots.clear();
    stack_slots.resize(n_body_slots, (0, 0));
    let mut frame_cursor = 8 * count as u64;
    let mut slot_order = std::mem::take(&mut e.slot_order);
    slot_order.clear();
    let tail_budget = if outgoing_align <= 16 {
        112u64.saturating_sub(8 * outgoing_words as u64)
    } else {
        0
    };
    let use_sorted_slots =
        n_body_slots > 1 && any_slot_uses && (frame_cursor < 128 || tail_budget >= 8) && frame_cursor + total_slot_bytes > 128;
    if use_sorted_slots {
        slot_order.extend(0..n_body_slots);
        slot_order.sort_unstable_by(|&a, &b| {
            let sa = &body.slots[a];
            let sb = &body.slots[b];
            let big_a = sa.align > 16 || sa.size > 64;
            let big_b = sb.align > 16 || sb.size > 64;
            big_a
                .cmp(&big_b)
                .then_with(|| e.slot_uses[b].cmp(&e.slot_uses[a]))
                .then_with(|| sa.size.cmp(&sb.size))
                .then_with(|| a.cmp(&b))
        });
    }
    if frame_cursor < 128 {
        #[allow(clippy::needless_range_loop)]
        for pos_i in 0..n_body_slots {
            let idx = if use_sorted_slots { slot_order[pos_i] } else { pos_i };
            let s = &body.slots[idx];
            if s.align <= 16 && s.size > 0 && s.size <= 32 {
                let align = u64::from(s.align.max(1));
                let next = (frame_cursor + u64::from(s.size)).div_ceil(align) * align;
                if next <= 128 {
                    frame_cursor = next;
                    stack_slots[idx] = (-(frame_cursor as i64) as i32, 0);
                }
            }
        }
    }
    let mut tail_used = 0u64;
    let mut tail_slots: [usize; 16] = [0; 16];
    let mut tail_len = 0usize;
    if tail_budget >= 8 && frame_cursor >= 128 {
        #[allow(clippy::needless_range_loop)]
        for pos_i in 0..n_body_slots {
            if tail_len == tail_slots.len() {
                break;
            }
            let idx = if use_sorted_slots { slot_order[pos_i] } else { pos_i };
            if stack_slots[idx] != (0, 0) {
                continue;
            }
            let s = &body.slots[idx];
            if s.align <= 16 && s.size > 0 && s.size <= 64 && e.slot_uses[idx] >= 1 {
                let align = u64::from(s.align.max(1));
                let next = (tail_used + u64::from(s.size)).div_ceil(align) * align;
                if next <= tail_budget {
                    tail_used = next;
                    tail_slots[tail_len] = idx;
                    tail_len += 1;
                    stack_slots[idx] = (1, 0);
                }
            }
        }
    }
    for pos_i in 0..n_body_slots {
        let idx = if use_sorted_slots { slot_order[pos_i] } else { pos_i };
        if stack_slots[idx] != (0, 0) {
            continue;
        }
        let slot = &body.slots[idx];
        let align = u64::from(slot.align.max(1));
        if align > 16 {
            frame_cursor += u64::from(slot.size) + align - 1;
            stack_slots[idx] = ((align as i64 - 1 - frame_cursor as i64) as i32, align as u32);
        } else {
            frame_cursor = (frame_cursor + u64::from(slot.size)).div_ceil(align) * align;
            stack_slots[idx] = (-(frame_cursor as i64) as i32, 0);
        }
        if frame_cursor > FRAME_BYTES_MAX {
            e.dvals = dvals;
            e.slot_order = slot_order;
            e.slots = slots;
            return unsupported("frame too large");
        }
    }
    let scratch_off = frame_cursor;
    frame_cursor += 8 * params_max.max(1);
    for ti in (0..tail_len).rev() {
        let idx = tail_slots[ti];
        let slot = &body.slots[idx];
        let align = u64::from(slot.align.max(1));
        frame_cursor = (frame_cursor + u64::from(slot.size)).div_ceil(align) * align;
        stack_slots[idx] = (-(frame_cursor as i64) as i32, 0);
        if frame_cursor > FRAME_BYTES_MAX {
            e.dvals = dvals;
            e.slot_order = slot_order;
            e.slots = slots;
            return unsupported("frame too large");
        }
    }
    e.slot_order = slot_order;
    let frame = Frame {
        scratch: scratch_off as i64,
        slots: stack_slots,
        bytes: frame_cursor,
    };
    e.frameless = !calls && frame.bytes <= RED_ZONE_BYTES && all_slot_align_le_8;
    for &(value, stack, offset) in &e.stacks {
        e.defs[value.index()] = Def::Stack(frame.slots[stack].0 + offset);
    }

    let entry = body.entry();
    let params = &body.blocks[entry.index()].params;
    let sret = (function.sig.returns.is_empty() && function.sig.params.first().is_some_and(|param| param.kind == ParamKind::Sret))
        .then(|| params[0]);
    let mut f = Function {
        module,
        body,
        signature: &function.sig,
        features: function.target_features,
        frame,
        sret,
        next: None,
        has_alias,
        slots,
    };
    e.code.clear();
    e.code.reserve(inst_count.saturating_mul(16).max(128));
    e.relocs.clear();
    e.fixups.clear();
    e.branches.clear();
    e.calls.clear();
    e.pads.clear();
    e.pad_offsets.clear();
    e.block_offsets.clear();
    e.block_offsets.resize(body.blocks.len(), u32::MAX);
    e.outgoing = 0;
    e.rax = None;
    e.pending = None;
    e.keep = None;
    e.reg_cache = [None; 4];
    e.reg_cache_mask = 0;
    e.reg_cache_dirty = 0;
    e.reg_lru = 0;
    e.pinned_inv_count = 0;
    e.pinned_params = [None; 2];
    e.pinned_params_mask = 0;
    let precomputed_bytes = (f.frame.bytes + 8 * outgoing_words as u64).div_ceil(16) * 16;
    if precomputed_bytes > FRAME_BYTES_MAX || u64::from(outgoing_align) > STACK_PROBE_PAGE_BYTES {
        e.dvals = dvals;
        e.slots = f.slots;
        e.stack_slots = f.frame.slots;
        return unsupported("frame too large");
    }
    e.rsp_bias = if !e.frameless && outgoing_align <= 16 && precomputed_bytes > 0 && precomputed_bytes <= i32::MAX as u64 {
        precomputed_bytes as i32
    } else {
        0
    };
    if !e.frameless {
        if precomputed_bytes >= STACK_PROBE_PAGE_BYTES {
            emit_probed_prologue(&mut e.code, precomputed_bytes);
        } else if precomputed_bytes == 0 {
            e.code.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5]);
        } else if precomputed_bytes <= 127 {
            e.code
                .extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, precomputed_bytes as u8]);
        } else {
            e.code.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec]);
            e.code.extend_from_slice(&(precomputed_bytes as u32).to_le_bytes());
        }
        if outgoing_align > 16 {
            e.put(Shape::AlignRsp, 0, 0, [0; 4], -i64::from(outgoing_align), None);
            if precomputed_bytes + u64::from(outgoing_align) >= STACK_PROBE_PAGE_BYTES {
                e.code.extend_from_slice(&[0x48, 0xc7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00]);
            }
        }
    }
    let incoming = if e.frameless { 8 } else { 16 };
    let mut locs = std::mem::take(&mut e.locs);
    classify(&function.sig.params, INT_ARG_REGS, FLOAT_ARG_REGS, &mut locs);
    let mut promoted_params: u8 = 0;
    let mut direct_stores: [(usize, usize, i32); 6] = [(0, 0, 0); 6];
    let mut elided_store_insts: [u32; 6] = [u32::MAX; 6];
    let mut direct_store_len = 0usize;
    for &inst in &body.blocks[entry.index()].insts {
        match body.insts[inst.index()] {
            InstData::Iconst { ty, .. } if !is_wide(ty) => {}
            InstData::Fconst { .. } | InstData::StackAddr { .. } => {}
            InstData::Store { flags, offset, args } if !flags.volatile => {
                let val = f.resolve(args[0]);
                let addr = f.resolve(args[1]);
                let mut matched = false;
                let vdv = dvals[val.index()];
                if (dvals[addr.index()].flags & DV_DEF) != 0
                    && let Def::Stack(base_disp) = e.defs[addr.index()]
                    && let Ok(disp) = i32::try_from(i64::from(base_disp) + i64::from(offset))
                    && vdv.uses == 1
                    && (vdv.flags & DV_SHARED) == 0
                    && sret != Some(val)
                    && let Ok(w) = width(body.value_type(val))
                {
                    for (pi, (&param, &loc)) in params.iter().zip(&locs).enumerate() {
                        if param == val
                            && let Loc::Int(r) = loc
                            && r < 6
                            && (promoted_params & (1u8 << r)) == 0
                            && direct_store_len < 6
                            && pi < 64
                        {
                            promoted_params |= 1u8 << r;
                            direct_stores[direct_store_len] = (r, w, disp);
                            elided_store_insts[direct_store_len] = inst.index() as u32;
                            direct_store_len += 1;
                            matched = true;
                            break;
                        }
                    }
                }
                if !matched {
                    break;
                }
            }
            _ => break,
        }
    }
    let use_rsp = e.frameless;
    let rsp_bias = e.rsp_bias;
    for &(r, w, disp) in &direct_stores[..direct_store_len] {
        fast_x86::emit_store_arg_mem(&mut e.code, use_rsp, rsp_bias, r, w, disp);
    }
    for (param, loc) in params.iter().zip(&locs) {
        if dvals[param.index()].uses == 0 && sret != Some(*param) {
            continue;
        }
        let dst = f.slot(*param);
        match *loc {
            Loc::Int(r) => {
                if r < 6 && (promoted_params & (1u8 << r)) != 0 {
                    continue;
                }
                let pw = if matches!(body.values[param.index()].ty, Type::I8 | Type::I16 | Type::I32) {
                    2
                } else {
                    3
                };
                fast_x86::emit_store_arg_mem(&mut e.code, use_rsp, rsp_bias, r, pw, dst);
            }
            Loc::IntPair(r0, r1) => {
                fast_x86::emit_store_arg_mem(&mut e.code, use_rsp, rsp_bias, r0, 3, dst);
                fast_x86::emit_store_arg_mem(&mut e.code, use_rsp, rsp_bias, r1, 3, dst + 8);
            }
            Loc::Float(x) => e.put(Shape::FloatStore, x, 0, [0, 0, dst, 0], 0, None),
            Loc::Vector(x) => e.put(Shape::VecStore, x, 0, [0, 0, dst, 0], 0, None),
            Loc::Stack(_) | Loc::StackPair(_) | Loc::StackVector(_) | Loc::ByVal { .. } => {}
        }
    }
    for (param, loc) in params.iter().zip(&locs) {
        if dvals[param.index()].uses == 0 && sret != Some(*param) {
            continue;
        }
        let dst = f.slot(*param);
        match *loc {
            Loc::Int(_) | Loc::IntPair(_, _) | Loc::Float(_) | Loc::Vector(_) => {}
            Loc::Stack(k) => e.copy(incoming + 8 * k as i32, dst),
            Loc::StackPair(k) | Loc::StackVector(k) => e.copy128(incoming + 8 * k as i32, dst),
            Loc::ByVal { offset, .. } => {
                e.put(Shape::StackAddr, 0, 0, [incoming + 8 * offset as i32, 0, dst, 0], 0, None);
            }
        }
    }
    e.locs = locs;
    let emit_res = if use_rsp {
        emit_debug_blocks_rsp(
            &mut f,
            e,
            &dvals,
            entry,
            &elided_store_insts[..direct_store_len],
            has_alias,
            rsp_bias,
        )
    } else {
        emit_debug_blocks_rbp(
            &mut f,
            e,
            &dvals,
            entry,
            &elided_store_insts[..direct_store_len],
            has_alias,
            rsp_bias,
        )
    };
    if let Err(err) = emit_res {
        e.dvals = dvals;
        e.slots = f.slots;
        e.stack_slots = f.frame.slots;
        e.track_branches = false;
        e.rsp_bias = 0;
        return Err(err);
    }
    e.rax = None;
    e.pending = None;
    f.next = None;
    for index in 0..e.pads.len() {
        let call = e.pads[index].1;
        let offset = e.code.len() as u32;
        e.pads[index].0 = offset;
        let target = body.block_call(call).block;
        let exception = body.blocks[target.index()].params[0];
        e.rax = None;
        e.epoch += 1;
        fast_x86::emit_debug_spill_rax(&mut e.code, use_rsp, rsp_bias, f.slots[exception.index()]);
        for &arg in body.block_call_args(call) {
            let r = f.resolve(arg);
            if (dvals[r.index()].flags & DV_DEF) != 0 {
                sync_debug_def_stamp(e, &dvals, r.index());
            }
        }
        f.edge(e, call, 1, false);
    }
    e.dvals = dvals;
    e.slots = std::mem::take(&mut f.slots);
    e.stack_slots = std::mem::take(&mut f.frame.slots);
    assert!(e.outgoing <= outgoing_words);
    let bytes = (f.frame.bytes + 8 * e.outgoing as u64).div_ceil(16) * 16;
    if bytes > FRAME_BYTES_MAX {
        e.track_branches = false;
        e.rsp_bias = 0;
        return unsupported("frame too large");
    }
    e.relax_branches(&body.layout);
    e.track_branches = false;
    e.rsp_bias = 0;
    Ok(())
}

fn inst_needs_call(inst_data: InstData, body: &Body) -> bool {
    matches!(
        inst_data,
        InstData::Call { .. }
            | InstData::Invoke { .. }
            | InstData::Memcpy { .. }
            | InstData::Memmove { .. }
            | InstData::Memset { .. }
            | InstData::TlsAddr { .. }
    ) || matches!(
        inst_data,
        InstData::Binary {
            op: BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem,
            args,
        } if body.value_type(args[0]) == Type::I128
    ) || matches!(
        inst_data,
        InstData::Binary { op: BinaryOp::Frem, .. }
            | InstData::Unary {
                op: UnaryOp::Floor | UnaryOp::Ceil | UnaryOp::Ftrunc | UnaryOp::Nearest,
                ..
            }
    ) || matches!(
        inst_data,
        InstData::Cast {
            op: CastOp::UtoF | CastOp::StoF | CastOp::FtoUSat | CastOp::FtoSSat,
            to,
            arg,
        } if body.value_type(arg) == Type::I128 || to == Type::I128
    ) || matches!(
        inst_data,
        InstData::AtomicLoad { ty: Type::I128, .. }
            | InstData::AtomicRmw { ty: Type::I128, .. }
            | InstData::AtomicCas { ty: Type::I128, .. }
    ) || matches!(
        inst_data,
        InstData::AtomicStore { args, .. } if body.value_type(args[0]) == Type::I128
    ) || matches!(
        inst_data,
        InstData::X86 {
            op: X86Op::Fmadd32 | X86Op::Fmadd64,
            ..
        }
    )
}

fn compile_into_emitter(e: &mut Emitter, module: &Module, func: FuncId) -> Result<()> {
    e.debug_mode = false;
    e.track_branches = false;
    e.rsp_bias = 0;
    let function = module.func(func);
    let Some(body) = &function.body else {
        return unsupported("function without a body");
    };
    let canary = nanorust_sim_core::armed_canary();
    if canary == nanorust_sim_core::Canary::None && fast_x86::try_compile_fast_leaf(&mut e.fast_leaf, &mut e.code, body, &function.sig) {
        e.frameless = true;
        e.relocs.clear();
        e.calls.clear();
        e.pads.clear();
        return Ok(());
    }
    signature_supported(&function.sig)?;
    let mut has_alias = false;
    let mut has_wide = false;
    for value in &body.values {
        if !value_supported(value.ty) {
            return unsupported("a value wider than 64 bits");
        }
        if is_wide(value.ty) {
            has_wide = true;
        }
        if matches!(value.def, ValueDef::Alias(_)) {
            has_alias = true;
        }
    }
    e.const_canary = i64::from(canary == nanorust_sim_core::Canary::TemplateConstOffByOne);
    e.serial = e.serial.wrapping_add(1).max(1);
    if e.defs.len() < body.values.len() {
        e.defs.resize(body.values.len(), Def::None);
        e.def_stamps.resize(body.values.len(), 0);
        e.stored.resize(body.values.len(), 0);
    }
    if e.home.len() < body.values.len() {
        e.home.resize(body.values.len(), 0);
        e.shared.resize(body.values.len(), 0);
        e.born.resize(body.values.len(), 0);
        e.last.resize(body.values.len(), 0);
    }
    if e.uses.len() < body.values.len() {
        e.uses.resize(body.values.len(), 0);
    }
    let mut slots = std::mem::take(&mut e.slots);
    slots.clear();
    slots.resize(body.values.len(), 0);
    e.order.clear();
    e.starts.clear();
    let value_count = body.values.len();
    let inst_count = body.insts.len();
    e.uses[..value_count].fill(0);
    if e.forwarded_stamps.len() < value_count {
        e.forwarded_stamps.resize(value_count, 0);
        e.stack_addr_stamps.resize(value_count, 0);
        e.stack_addr_vals.resize(value_count, (0, 0));
        e.alias_ok_stamps.resize(value_count, 0);
        e.no_keep_stamps.resize(value_count, 0);
        e.value_home_read_bad_stamps.resize(value_count, 0);
        e.value_home_write_ok_stamps.resize(value_count, 0);
        e.scale_cand_stamps.resize(value_count, 0);
        e.scale_cand_vals.resize(value_count, (Value(0), 0));
        e.edge_arg_stamps.resize(value_count, 0);
    }
    if e.elided_store_stamps.len() < inst_count {
        e.elided_store_stamps.resize(inst_count, 0);
    }
    let has_slots = !body.slots.is_empty();
    let slot_count = body.slots.len();
    e.stacks.clear();
    if has_slots {
        e.slot_escaped.clear();
        e.slot_escaped.resize(slot_count, false);
        e.slot_home.clear();
        e.slot_home.resize(slot_count, u8::MAX);
        e.slot_home_ok.clear();
        e.slot_home_ok.resize(slot_count, true);
        e.slot_accesses.clear();
        e.slot_accesses.resize(slot_count, 0);
        e.slot_store_blocks.clear();
        e.slot_sblk_head.clear();
        e.slot_sblk_head.resize(slot_count, u32::MAX);
        e.slot_sblk_next.clear();
        e.slot_store_pairs.clear();
        e.slot_store_head.clear();
        e.slot_store_head.resize(slot_count, u32::MAX);
        e.slot_store_next.clear();
        e.slot_load_pairs.clear();
        e.slot_load_head.clear();
        e.slot_load_head.resize(slot_count, u32::MAX);
        e.slot_load_next.clear();
        e.slot_fwd_ranges.clear();
        e.slot_fwd_head.clear();
        e.slot_fwd_head.resize(slot_count, u32::MAX);
        e.slot_fwd_next.clear();
        e.slot_aliased_stores.clear();
        e.slot_alias_head.clear();
        e.slot_alias_head.resize(slot_count, u32::MAX);
        e.slot_alias_next.clear();
        e.load_candidates.clear();
        e.store_candidates.clear();
    } else {
        e.load_candidates.clear();
        e.store_candidates.clear();
    }
    e.add_cands.clear();
    e.idx_cands.clear();
    e.edge_arg_param.clear();
    if e.add_useful.len() < value_count {
        e.add_useful.resize(value_count, 0);
    }
    e.zf_slot = None;
    e.rcx_imm = None;
    if e.block_has_pred_stamps.len() < body.blocks.len() {
        e.block_has_pred_stamps.resize(body.blocks.len(), 0);
    }
    e.block_succ.clear();
    e.block_succ.resize(body.blocks.len(), u32::MAX);
    e.home_count = 0;
    let serial = e.serial;
    let mut pos = 0u32;
    let mut calls = false;
    let mut has_invoke = false;
    let mut clean_leaf = true;
    let mut outgoing_align = 16u32;
    let mut outgoing_words = 0usize;
    for block in &body.layout {
        e.block_serial = e.block_serial.wrapping_add(1).max(1);
        e.starts.push((e.order.len() as u32, pos + 1));
        let here = e.block_serial;
        let block_idx = block.index();
        for param in &body.blocks[block_idx].params {
            e.shared[param.index()] = serial;
            e.order.push(*param);
        }
        let block_insts = &body.blocks[block_idx].insts;
        for (inst_pos_in_block, inst) in block_insts.iter().enumerate() {
            pos += 1;
            let inst_data = body.insts[inst.index()];
            if let InstData::Iconst { ty, imm } = inst_data
                && !is_wide(ty)
            {
                let res = body.inst_results(*inst)[0];
                let idx = res.index();
                e.defs[idx] = Def::Const(signed_bits(ty, imm as u64));
                e.def_stamps[idx] = serial;
                e.home[idx] = here;
                e.born[idx] = pos;
                e.uses[idx] = 0;
                e.last[idx] = pos;
                e.order.push(res);
                continue;
            }
            if let InstData::Fconst { ty, bits } = inst_data {
                let res = body.inst_results(*inst)[0];
                let idx = res.index();
                e.defs[idx] = Def::Const(signed_bits(ty, bits));
                e.def_stamps[idx] = serial;
                e.home[idx] = here;
                e.born[idx] = pos;
                e.uses[idx] = 0;
                e.last[idx] = pos;
                e.order.push(res);
                continue;
            }
            match inst_data {
                InstData::Jump { dest } => {
                    let dst = body.block_call(dest).block.index();
                    e.block_has_pred_stamps[dst] = serial;
                    e.block_succ[block_idx] = dst as u32;
                    let args = body.block_call_args(dest);
                    let params = &body.blocks[dst].params;
                    for (arg, param) in args.iter().zip(params.iter()) {
                        let r_arg = if has_alias { body.resolve(*arg) } else { *arg };
                        e.edge_arg_stamps[r_arg.index()] = serial;
                        e.edge_arg_param.push((r_arg, *param));
                    }
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    for call in [then_dest, else_dest] {
                        let dst = body.block_call(call).block.index();
                        e.block_has_pred_stamps[dst] = serial;
                        let args = body.block_call_args(call);
                        let params = &body.blocks[dst].params;
                        for (arg, param) in args.iter().zip(params.iter()) {
                            let r_arg = if has_alias { body.resolve(*arg) } else { *arg };
                            e.edge_arg_stamps[r_arg.index()] = serial;
                            e.edge_arg_param.push((r_arg, *param));
                        }
                    }
                }
                InstData::Switch { table, .. } => {
                    let sw = &body.jump_tables[table.index()];
                    e.block_has_pred_stamps[body.block_call(sw.default).block.index()] = serial;
                    for &(_, call) in &sw.cases {
                        e.block_has_pred_stamps[body.block_call(call).block.index()] = serial;
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    has_invoke = true;
                    e.block_has_pred_stamps[body.block_call(normal).block.index()] = serial;
                    e.block_has_pred_stamps[body.block_call(cleanup).block.index()] = serial;
                }
                InstData::Load { addr, .. } | InstData::AtomicLoad { addr, .. } => {
                    let r_addr = if has_alias { body.resolve(addr) } else { addr };
                    e.add_useful[r_addr.index()] = serial;
                }
                InstData::Store { args, .. } => {
                    let r_addr = if has_alias { body.resolve(args[1]) } else { args[1] };
                    e.add_useful[r_addr.index()] = serial;
                    if e.stack_addr_stamps[r_addr.index()] == serial {
                        let r_val = if has_alias { body.resolve(args[0]) } else { args[0] };
                        e.add_useful[r_val.index()] = serial;
                    }
                }
                InstData::AtomicStore { args, .. } => {
                    let r_addr = if has_alias { body.resolve(args[1]) } else { args[1] };
                    e.add_useful[r_addr.index()] = serial;
                }
                InstData::AtomicRmw { args, .. } => {
                    let r_addr = if has_alias { body.resolve(args[0]) } else { args[0] };
                    e.add_useful[r_addr.index()] = serial;
                }
                InstData::AtomicCas { args, .. } => {
                    let r_addr = if has_alias { body.resolve(args[0]) } else { args[0] };
                    e.add_useful[r_addr.index()] = serial;
                }
                _ => {}
            }
            if let InstData::Call { callee, .. } | InstData::Invoke { callee, .. } = inst_data {
                let sig = match callee {
                    Callee::Direct(target) => &module.func(target).sig,
                    Callee::Indirect(sig) => module.sig(sig),
                };
                outgoing_words = outgoing_words.max(outgoing_stack_words(&sig.params, INT_ARG_REGS, FLOAT_ARG_REGS));
                for param in &sig.params {
                    if let ParamKind::ByVal { align, .. } = param.kind
                        && align > outgoing_align
                    {
                        outgoing_align = align;
                    }
                }
            }
            calls |= matches!(
                inst_data,
                InstData::Call { .. }
                    | InstData::Invoke { .. }
                    | InstData::Memcpy { .. }
                    | InstData::Memmove { .. }
                    | InstData::Memset { .. }
                    | InstData::TlsAddr { .. }
            ) || matches!(
                inst_data,
                InstData::Binary {
                    op: BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem,
                    args,
                } if body.value_type(args[0]) == Type::I128
            ) || matches!(
                inst_data,
                InstData::Binary { op: BinaryOp::Frem, .. }
                    | InstData::Unary {
                        op: UnaryOp::Floor | UnaryOp::Ceil | UnaryOp::Ftrunc | UnaryOp::Nearest,
                        ..
                    }
            ) || matches!(
                inst_data,
                InstData::Cast {
                    op: CastOp::UtoF | CastOp::StoF | CastOp::FtoUSat | CastOp::FtoSSat,
                    to,
                    arg,
                } if body.value_type(arg) == Type::I128 || to == Type::I128
            ) || matches!(
                inst_data,
                InstData::AtomicLoad { ty: Type::I128, .. }
                    | InstData::AtomicRmw { ty: Type::I128, .. }
                    | InstData::AtomicCas { ty: Type::I128, .. }
            ) || matches!(
                inst_data,
                InstData::AtomicStore { args, .. } if body.value_type(args[0]) == Type::I128
            ) || matches!(
                inst_data,
                InstData::X86 {
                    op: X86Op::Fmadd32 | X86Op::Fmadd64,
                    ..
                }
            );
            body.for_each_arg(*inst, |value| {
                let value = if has_alias { body.resolve(value) } else { value };
                if e.home[value.index()] != here {
                    e.shared[value.index()] = serial;
                }
                e.last[value.index()] = pos;
                e.uses[value.index()] += 1;
                if has_slots {
                    if e.stack_addr_stamps[value.index()] == serial {
                        let (slot_idx, _) = e.stack_addr_vals[value.index()];
                        let ok = match inst_data {
                            InstData::Load { flags, addr, .. } => {
                                let r = if has_alias { body.resolve(addr) } else { addr };
                                !flags.volatile && r == value
                            }
                            InstData::Store { flags, args, .. } => {
                                let r_val = if has_alias { body.resolve(args[0]) } else { args[0] };
                                let r_addr = if has_alias { body.resolve(args[1]) } else { args[1] };
                                !flags.volatile && r_addr == value && r_val != value
                            }
                            _ => false,
                        };
                        if !ok {
                            e.slot_escaped[slot_idx] = true;
                        }
                    }
                    if e.value_home_read_bad_stamps[value.index()] != serial {
                        let read_ok = match inst_data {
                            InstData::Binary {
                                op: BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul,
                                args,
                            } => matches!(body.value_type(args[0]), Type::I64 | Type::Ptr),
                            InstData::Binary {
                                op: BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr,
                                args,
                            } => {
                                let lhs = if has_alias { body.resolve(args[0]) } else { args[0] };
                                let rhs = if has_alias { body.resolve(args[1]) } else { args[1] };
                                matches!(body.value_type(lhs), Type::I64 | Type::Ptr)
                                    && value == lhs
                                    && matches!(e.def_of(rhs), Def::Const(_))
                            }
                            InstData::Icmp { args, .. } => {
                                let ty_ok = matches!(body.value_type(args[0]), Type::I64 | Type::Ptr);
                                let fused_next = block_insts
                                    .get(inst_pos_in_block + 1)
                                    .is_some_and(|next| matches!(body.insts[next.index()], InstData::Brif { .. }));
                                ty_ok && fused_next
                            }
                            InstData::Load { ty, addr, .. } => {
                                let r = if has_alias { body.resolve(addr) } else { addr };
                                !is_wide(ty) && !ty.is_float() && r == value
                            }
                            InstData::Store { args, .. } => {
                                let r_val = if has_alias { body.resolve(args[0]) } else { args[0] };
                                let r_addr = if has_alias { body.resolve(args[1]) } else { args[1] };
                                !is_wide(body.value_type(r_val))
                                    && !body.value_type(r_val).is_float()
                                    && (r_addr == value || (r_val == value && matches!(body.value_type(r_val), Type::I64 | Type::Ptr)))
                            }
                            InstData::Return { .. } => matches!(body.value_type(value), Type::I64 | Type::Ptr),
                            _ => false,
                        };
                        if !read_ok {
                            e.value_home_read_bad_stamps[value.index()] = serial;
                        }
                    }
                }
            });
            let results = body.inst_results(*inst);
            if clean_leaf {
                let touches_arg_regs = matches!(
                    inst_data,
                    InstData::AtomicLoad { .. }
                        | InstData::AtomicStore { .. }
                        | InstData::AtomicRmw { .. }
                        | InstData::AtomicCas { .. }
                        | InstData::X86 { .. }
                        | InstData::Vector { .. }
                        | InstData::Splat { .. }
                        | InstData::ExtractLane { .. }
                        | InstData::InsertLane { .. }
                        | InstData::Shuffle { .. }
                        | InstData::Switch { .. }
                ) || results.iter().any(|r| is_wide(body.value_type(*r)));
                if touches_arg_regs {
                    clean_leaf = false;
                }
            }
            if has_slots
                && let [res] = results
                && matches!(body.value_type(*res), Type::I64 | Type::Ptr | Type::F64)
                && matches!(
                    inst_data,
                    InstData::Binary { .. }
                        | InstData::Unary { .. }
                        | InstData::Cast { .. }
                        | InstData::Select { .. }
                        | InstData::Load { .. }
                        | InstData::Icmp { .. }
                )
            {
                e.alias_ok_stamps[res.index()] = serial;
                if matches!(body.value_type(*res), Type::I64 | Type::Ptr)
                    && matches!(
                        inst_data,
                        InstData::Binary {
                            op: BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul,
                            ..
                        }
                    )
                {
                    e.value_home_write_ok_stamps[res.index()] = serial;
                }
            }
            if has_slots {
                match inst_data {
                    InstData::Store { flags, offset, args } if !flags.volatile => {
                        let r_addr = if has_alias { body.resolve(args[1]) } else { args[1] };
                        if e.stack_addr_stamps[r_addr.index()] == serial {
                            let (slot_idx, base_off) = e.stack_addr_vals[r_addr.index()];
                            let sp_idx = e.slot_store_pairs.len() as u32;
                            e.slot_store_pairs.push((slot_idx as u32, pos));
                            e.slot_store_next.push(e.slot_store_head[slot_idx]);
                            e.slot_store_head[slot_idx] = sp_idx;
                            let sb_idx = e.slot_store_blocks.len() as u32;
                            e.slot_store_blocks.push((slot_idx as u32, pos, block_idx as u32));
                            e.slot_sblk_next.push(e.slot_sblk_head[slot_idx]);
                            e.slot_sblk_head[slot_idx] = sb_idx;
                            let r_val = if has_alias { body.resolve(args[0]) } else { args[0] };
                            let total_off_opt = i32::try_from(i64::from(base_off) + i64::from(offset)).ok();
                            if matches!(body.value_type(r_val), Type::I64 | Type::Ptr) && total_off_opt == Some(0) {
                                e.slot_accesses[slot_idx] += 1;
                            } else {
                                e.slot_home_ok[slot_idx] = false;
                            }
                            if matches!(body.value_type(r_val), Type::I64 | Type::Ptr | Type::F64)
                                && let Some(total_off) = total_off_opt
                                && total_off >= 0
                                && (total_off as u64).saturating_add(8) <= u64::from(body.slots[slot_idx].size)
                                && body.slots[slot_idx].align <= 16
                            {
                                e.store_candidates.push((*inst, r_val, slot_idx, total_off, pos, here));
                            }
                        }
                    }
                    InstData::Load { ty, flags, offset, addr } if !flags.volatile => {
                        let r_addr = if has_alias { body.resolve(addr) } else { addr };
                        if e.stack_addr_stamps[r_addr.index()] == serial {
                            let (slot_idx, base_off) = e.stack_addr_vals[r_addr.index()];
                            let lp_idx = e.slot_load_pairs.len() as u32;
                            e.slot_load_pairs.push((slot_idx as u32, pos));
                            e.slot_load_next.push(e.slot_load_head[slot_idx]);
                            e.slot_load_head[slot_idx] = lp_idx;
                            let total_off_opt = i32::try_from(i64::from(base_off) + i64::from(offset)).ok();
                            if matches!(ty, Type::I64 | Type::Ptr) && total_off_opt == Some(0) {
                                e.slot_accesses[slot_idx] += 1;
                            } else {
                                e.slot_home_ok[slot_idx] = false;
                            }
                            if matches!(ty, Type::I64 | Type::Ptr | Type::F64)
                                && let Some(total_off) = total_off_opt
                                && total_off >= 0
                                && (total_off as u64).saturating_add(8) <= u64::from(body.slots[slot_idx].size)
                                && body.slots[slot_idx].align <= 16
                            {
                                e.load_candidates
                                    .push((results[0], slot_idx, total_off, pos, block_idx as u32, inst_pos_in_block == 0));
                            }
                        }
                    }
                    _ => {}
                }
            }
            let def = match inst_data {
                InstData::Iconst { ty, imm } if !is_wide(ty) => Def::Const(signed_bits(ty, imm as u64)),
                InstData::Fconst { ty, bits } => Def::Const(signed_bits(ty, bits)),
                InstData::StackAddr { slot: stack, offset } if body.slots[stack.index()].align <= 16 => {
                    e.stacks.push((results[0], stack.index(), offset));
                    e.stack_addr_stamps[results[0].index()] = serial;
                    e.stack_addr_vals[results[0].index()] = (stack.index(), offset);
                    Def::Stack(0)
                }
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [a, b],
                } if matches!(body.value_type(a), Type::I64 | Type::Ptr) => {
                    let r_a = if has_alias { body.resolve(a) } else { a };
                    let r_b = if has_alias { body.resolve(b) } else { b };
                    let pair = if let Def::Const(imm) = e.def_of(r_b)
                        && let Some(small) = imm32(imm)
                    {
                        Some((r_a, small))
                    } else if let Def::Const(imm) = e.def_of(r_a)
                        && let Some(small) = imm32(imm)
                    {
                        Some((r_b, small))
                    } else {
                        None
                    };
                    if let Some((base, small)) = pair {
                        let res_val = results[0];
                        if body.value_type(res_val) == Type::Ptr || matches!(e.def_of(base), Def::Stack(_) | Def::Add(_, _)) {
                            e.shared[base.index()] = serial;
                            Def::Add(base, small)
                        } else {
                            e.add_cands.push((res_val, base, small));
                            Def::None
                        }
                    } else if body.value_type(results[0]) == Type::Ptr
                        && matches!(e.def_of(r_a), Def::None)
                        && matches!(e.def_of(r_b), Def::None)
                    {
                        e.idx_cands.push((results[0], r_a, r_b));
                        Def::None
                    } else {
                        Def::None
                    }
                }
                InstData::Binary {
                    op: BinaryOp::Ishl,
                    args: [a, b],
                } if matches!(body.value_type(a), Type::I64 | Type::Ptr) => {
                    let r_a = if has_alias { body.resolve(a) } else { a };
                    let r_b = if has_alias { body.resolve(b) } else { b };
                    if let Def::Const(imm) = e.def_of(r_b)
                        && (1..=3).contains(&imm)
                        && matches!(e.def_of(r_a), Def::None)
                    {
                        e.scale_cand_stamps[results[0].index()] = serial;
                        e.scale_cand_vals[results[0].index()] = (r_a, imm as u8);
                    }
                    Def::None
                }
                InstData::Binary {
                    op: BinaryOp::Imul,
                    args: [a, b],
                } if matches!(body.value_type(a), Type::I64 | Type::Ptr) => {
                    let r_a = if has_alias { body.resolve(a) } else { a };
                    let r_b = if has_alias { body.resolve(b) } else { b };
                    let shift_opt = match (e.def_of(r_a), e.def_of(r_b)) {
                        (Def::None, Def::Const(2)) => Some((r_a, 1u8)),
                        (Def::None, Def::Const(4)) => Some((r_a, 2u8)),
                        (Def::None, Def::Const(8)) => Some((r_a, 3u8)),
                        (Def::Const(2), Def::None) => Some((r_b, 1u8)),
                        (Def::Const(4), Def::None) => Some((r_b, 2u8)),
                        (Def::Const(8), Def::None) => Some((r_b, 3u8)),
                        _ => None,
                    };
                    if let Some((idx, shift)) = shift_opt {
                        e.scale_cand_stamps[results[0].index()] = serial;
                        e.scale_cand_vals[results[0].index()] = (idx, shift);
                    }
                    Def::None
                }
                _ => Def::None,
            };
            if def != Def::None {
                e.defs[results[0].index()] = def;
                e.def_stamps[results[0].index()] = serial;
            }
            for result in results {
                e.home[result.index()] = here;
                if is_wide(body.value_type(*result)) {
                    e.shared[result.index()] = serial;
                }
                e.born[result.index()] = pos;
                e.uses[result.index()] = 0;
                e.last[result.index()] = pos;
                e.order.push(*result);
            }
        }
    }
    for i in (0..e.add_cands.len()).rev() {
        let (res_val, base, small) = e.add_cands[i];
        let self_edge =
            e.edge_arg_stamps[res_val.index()] == serial && e.edge_arg_param.iter().any(|&(arg, param)| arg == res_val && param == base);
        if self_edge || e.add_useful[res_val.index()] == serial {
            e.defs[res_val.index()] = Def::Add(base, small);
            e.def_stamps[res_val.index()] = serial;
            e.shared[base.index()] = serial;
            e.add_useful[base.index()] = serial;
        }
    }
    for i in 0..e.idx_cands.len() {
        let (res_val, r_a, r_b) = e.idx_cands[i];
        if e.uses[res_val.index()] != 1 || e.shared[res_val.index()] == serial || e.add_useful[res_val.index()] != serial {
            continue;
        }
        if !matches!(e.def_of(r_a), Def::None) || !matches!(e.def_of(r_b), Def::None) {
            continue;
        }
        let mut promoted = false;
        if e.scale_cand_stamps[r_b.index()] == serial && e.uses[r_b.index()] == 1 && e.shared[r_b.index()] != serial {
            let (s_idx, shift) = e.scale_cand_vals[r_b.index()];
            if matches!(e.def_of(s_idx), Def::None) {
                e.defs[r_b.index()] = Def::Scaled(s_idx, shift);
                e.def_stamps[r_b.index()] = serial;
                e.defs[res_val.index()] = Def::Indexed(r_a, s_idx, shift, 0);
                e.def_stamps[res_val.index()] = serial;
                e.shared[r_a.index()] = serial;
                e.shared[s_idx.index()] = serial;
                promoted = true;
            }
        }
        if !promoted && e.scale_cand_stamps[r_a.index()] == serial && e.uses[r_a.index()] == 1 && e.shared[r_a.index()] != serial {
            let (s_idx, shift) = e.scale_cand_vals[r_a.index()];
            if matches!(e.def_of(s_idx), Def::None) {
                e.defs[r_a.index()] = Def::Scaled(s_idx, shift);
                e.def_stamps[r_a.index()] = serial;
                e.defs[res_val.index()] = Def::Indexed(r_b, s_idx, shift, 0);
                e.def_stamps[res_val.index()] = serial;
                e.shared[r_b.index()] = serial;
                e.shared[s_idx.index()] = serial;
                promoted = true;
            }
        }
        if !promoted {
            let (base, idx) = if body.value_type(r_b) == Type::Ptr && body.value_type(r_a) != Type::Ptr {
                (r_b, r_a)
            } else {
                (r_a, r_b)
            };
            e.defs[res_val.index()] = Def::Indexed(base, idx, 0, 0);
            e.def_stamps[res_val.index()] = serial;
            e.shared[base.index()] = serial;
            e.shared[idx.index()] = serial;
        }
    }
    e.starts.push((e.order.len() as u32, pos + 1));
    if e.dies.len() < pos as usize + 2 {
        e.dies.resize(pos as usize + 2, 0);
    }
    let careless = canary == nanorust_sim_core::Canary::TemplateKeepIgnoresUses;
    e.careless = careless;
    let mut hoisted_insts: [(Inst, Value); 4] = [(Inst(0), Value(0)); 4];
    let mut hoisted_count = 0usize;
    let entry_block = body.entry();
    let has_sret = function.sig.returns.is_empty() && function.sig.params.first().is_some_and(|param| param.kind == ParamKind::Sret);
    if clean_leaf
        && !calls
        && !has_invoke
        && !has_sret
        && !careless
        && body.layout.len() >= 2
        && e.block_has_pred_stamps[entry_block.index()] != serial
        && !has_wide
    {
        if e.block_pos.len() < body.blocks.len() {
            e.block_pos.resize(body.blocks.len(), u32::MAX);
        }
        if e.in_loop_stamps.len() < body.layout.len() {
            e.in_loop_stamps.resize(body.layout.len(), 0);
        }
        if e.inv_ready_stamps.len() < body.values.len() {
            e.inv_ready_stamps.resize(body.values.len(), 0);
        }
        if e.hoisted_stamps.len() < body.insts.len() {
            e.hoisted_stamps.resize(body.insts.len(), 0);
        }
        let mut all_safe = true;
        for (bpos, block) in body.layout.iter().enumerate() {
            e.block_pos[block.index()] = bpos as u32;
            for &inst in &body.blocks[block.index()].insts {
                let safe = match body.insts[inst.index()] {
                    InstData::Iconst { .. }
                    | InstData::StackAddr { .. }
                    | InstData::Jump { .. }
                    | InstData::Brif { .. }
                    | InstData::Return { .. }
                    | InstData::Icmp { .. }
                    | InstData::Load { .. }
                    | InstData::Store { .. }
                    | InstData::Select { .. } => true,
                    InstData::Binary { op, .. } => matches!(
                        op,
                        BinaryOp::Iadd
                            | BinaryOp::Isub
                            | BinaryOp::Band
                            | BinaryOp::Bor
                            | BinaryOp::Bxor
                            | BinaryOp::Imul
                            | BinaryOp::Ishl
                            | BinaryOp::Ushr
                            | BinaryOp::Sshr
                            | BinaryOp::Rotl
                            | BinaryOp::Rotr
                    ),
                    InstData::Unary { op, .. } => matches!(op, UnaryOp::Ineg | UnaryOp::Bnot),
                    _ => false,
                };
                if !safe {
                    all_safe = false;
                    break;
                }
            }
            if !all_safe {
                break;
            }
        }
        if all_safe {
            let mut has_loop = false;
            for (bpos, block) in body.layout.iter().enumerate() {
                if let Some(&last_inst) = body.blocks[block.index()].insts.last() {
                    let mut mark_target = |dest: BlockCall| {
                        let target = body.block_call(dest).block;
                        let tpos = e.block_pos[target.index()] as usize;
                        if tpos <= bpos && tpos < body.layout.len() {
                            has_loop = true;
                            e.in_loop_stamps[tpos..=bpos].fill(serial);
                        }
                    };
                    match body.insts[last_inst.index()] {
                        InstData::Jump { dest } => mark_target(dest),
                        InstData::Brif { then_dest, else_dest, .. } => {
                            mark_target(then_dest);
                            mark_target(else_dest);
                        }
                        _ => {}
                    }
                }
            }
            if has_loop {
                let inv_limit = if function.sig.returns.len() > 1 { 3 } else { 4 };
                for &p in &body.blocks[entry_block.index()].params {
                    if matches!(body.value_type(p), Type::I64 | Type::Ptr) {
                        e.inv_ready_stamps[p.index()] = serial;
                    }
                }
                for (bpos, block) in body.layout.iter().enumerate() {
                    if e.in_loop_stamps[bpos] != serial || hoisted_count >= inv_limit {
                        continue;
                    }
                    for &inst in &body.blocks[block.index()].insts {
                        if hoisted_count >= inv_limit {
                            break;
                        }
                        let [val] = body.inst_results(inst) else { continue };
                        let val = *val;
                        if !matches!(body.value_type(val), Type::I64 | Type::Ptr)
                            || e.uses[val.index()] == 0
                            || e.def_stamps[val.index()] == serial
                        {
                            continue;
                        }
                        let is_inv = |v: Value| {
                            let rv = if has_alias { body.resolve(v) } else { v };
                            matches!(e.def_of(rv), Def::Const(_)) || e.inv_ready_stamps[rv.index()] == serial
                        };
                        let hoistable = match body.insts[inst.index()] {
                            InstData::Binary {
                                op: BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul,
                                args: [a, b],
                            } => is_inv(a) && is_inv(b),
                            InstData::Binary {
                                op: BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr,
                                args: [a, b],
                            } => {
                                let rb = if has_alias { body.resolve(b) } else { b };
                                is_inv(a) && matches!(e.def_of(rb), Def::Const(_))
                            }
                            InstData::Unary {
                                op: UnaryOp::Ineg | UnaryOp::Bnot,
                                arg,
                            } => is_inv(arg),
                            _ => false,
                        };
                        if hoistable {
                            hoisted_insts[hoisted_count] = (inst, val);
                            hoisted_count += 1;
                            e.inv_ready_stamps[val.index()] = serial;
                            e.shared[val.index()] = serial;
                            e.hoisted_stamps[inst.index()] = serial;
                        }
                    }
                }
            }
        }
    }
    let early = canary == nanorust_sim_core::Canary::TemplateSlotEarlyReuse;
    let mut locals_max = 0i32;
    let mut globals = 0i32;
    for window in 0..e.starts.len() - 1 {
        let mut locals = 0i32;
        e.free.clear();
        let (first, mut cursor) = e.starts[window];
        let (end, stop) = e.starts[window + 1];
        for index in first as usize..end as usize {
            let value = e.order[index];
            if e.shared[value.index()] == serial {
                if e.def_stamps[value.index()] != serial {
                    let words = if is_wide(body.value_type(value)) { 2 } else { 1 };
                    globals += words;
                    slots[value.index()] = globals;
                }
                continue;
            }
            let born = e.born[value.index()];
            while cursor < born {
                let mut slot = std::mem::take(&mut e.dies[cursor as usize]);
                while slot != 0 {
                    e.free.push(slot);
                    slot = e.link[slot as usize];
                }
                cursor += 1;
            }
            let slot = match e.free.pop() {
                Some(slot) => slot,
                None => {
                    locals += 1;
                    if e.link.len() <= locals as usize {
                        e.link.resize(locals as usize + 1, 0);
                    }
                    locals
                }
            };
            let last = if early { born } else { e.last[value.index()] } as usize;
            e.link[slot as usize] = e.dies[last];
            e.dies[last] = slot;
            slots[value.index()] = -8 * slot;
        }
        e.dies[cursor as usize..stop as usize].fill(0);
        locals_max = locals_max.max(locals);
    }
    for value in &e.order {
        if e.shared[value.index()] == serial && e.def_stamps[value.index()] == serial {
            globals += 1;
            slots[value.index()] = globals;
        }
    }
    if globals > 0 {
        for value in &e.order {
            let slot = &mut slots[value.index()];
            if *slot > 0 {
                *slot = -8 * (locals_max + *slot);
            }
        }
    }
    let count = locals_max + globals;
    let stack_slots = std::mem::take(&mut e.stack_slots);
    let frame = match layout(body, 8 * count as u64, stack_slots) {
        Ok(frame) => frame,
        Err(err) => {
            e.slots = slots;
            return Err(err);
        }
    };
    e.rbp_slots = canary == nanorust_sim_core::Canary::TemplateRedZoneRbpSlots;
    e.frameless = !calls && frame.bytes <= RED_ZONE_BYTES && body.slots.iter().all(|slot| slot.align <= 8);
    for &(value, stack, offset) in &e.stacks {
        e.defs[value.index()] = Def::Stack(frame.slots[stack].0 + offset);
    }
    if !early && !e.rbp_slots && !has_invoke {
        let mut best: [(u32, usize); 5] = [(0, usize::MAX); 5];
        for (slot_idx, slot) in body.slots.iter().enumerate() {
            if e.slot_escaped[slot_idx]
                || !e.slot_home_ok[slot_idx]
                || slot.size != 8
                || slot.align > 8
                || frame.slots[slot_idx].1 != 0
                || e.slot_accesses[slot_idx] < 2
            {
                continue;
            }
            let score = e.slot_accesses[slot_idx];
            for pos_idx in 0..5 {
                if score > best[pos_idx].0 || (score == best[pos_idx].0 && slot_idx < best[pos_idx].1) {
                    for shift in (pos_idx + 1..5).rev() {
                        best[shift] = best[shift - 1];
                    }
                    best[pos_idx] = (score, slot_idx);
                    break;
                }
            }
        }
        for &(score, slot_idx) in &best {
            if score == 0 || slot_idx == usize::MAX {
                break;
            }
            let h = e.home_count;
            e.slot_home[slot_idx] = h as u8;
            e.home_save_disps[h] = frame.slots[slot_idx].0;
            e.home_count += 1;
        }
    }
    if !early {
        let entry_idx = body.entry().index() as u32;
        let entry_no_pred = e.block_has_pred_stamps[entry_idx as usize] != serial;
        for i in 0..e.load_candidates.len() {
            let (value, slot_idx, total_off, born_pos, load_block, is_head) = e.load_candidates[i];
            if e.slot_escaped[slot_idx] || e.uses[value.index()] == 0 || frame.slots[slot_idx].1 != 0 {
                continue;
            }
            let home_reg = e.slot_home[slot_idx];
            if home_reg < 5 {
                if e.value_home_read_bad_stamps[value.index()] == serial || total_off != 0 {
                    continue;
                }
                let last_pos = e.last[value.index()];
                let target_slot = slot_idx as u32;
                let ok = if e.shared[value.index()] != serial {
                    let mut clobbered = false;
                    let mut cur = e.slot_store_head[slot_idx];
                    while cur != u32::MAX {
                        let (_, p) = e.slot_store_pairs[cur as usize];
                        if p > born_pos && p < last_pos {
                            clobbered = true;
                            break;
                        }
                        cur = e.slot_store_next[cur as usize];
                    }
                    !clobbered
                } else if is_head && entry_no_pred {
                    let mut all_ok = true;
                    let mut cur = e.slot_sblk_head[slot_idx];
                    while cur != u32::MAX {
                        let (_, store_pos, store_block) = e.slot_store_blocks[cur as usize];
                        if !(store_block == entry_idx && store_block != load_block)
                            && !(e.block_succ[store_block as usize] == load_block && store_pos > last_pos)
                        {
                            all_ok = false;
                            break;
                        }
                        cur = e.slot_sblk_next[cur as usize];
                    }
                    all_ok
                } else {
                    false
                };
                if ok {
                    slots[value.index()] = home_disp(home_reg as usize);
                    e.forwarded_stamps[value.index()] = serial;
                    let f_idx = e.slot_fwd_ranges.len() as u32;
                    e.slot_fwd_ranges.push((target_slot, born_pos, last_pos));
                    e.slot_fwd_next.push(e.slot_fwd_head[slot_idx]);
                    e.slot_fwd_head[slot_idx] = f_idx;
                }
                continue;
            }
            if e.shared[value.index()] == serial {
                continue;
            }
            let last_pos = e.last[value.index()];
            let target_slot = slot_idx as u32;
            let mut clobbered = false;
            let mut cur = e.slot_store_head[slot_idx];
            while cur != u32::MAX {
                let (_, p) = e.slot_store_pairs[cur as usize];
                if p > born_pos && p < last_pos {
                    clobbered = true;
                    break;
                }
                cur = e.slot_store_next[cur as usize];
            }
            if clobbered {
                continue;
            }
            if let Some(disp) = frame.slots[slot_idx].0.checked_add(total_off) {
                slots[value.index()] = disp;
                e.forwarded_stamps[value.index()] = serial;
                let f_idx = e.slot_fwd_ranges.len() as u32;
                e.slot_fwd_ranges.push((target_slot, born_pos, last_pos));
                e.slot_fwd_next.push(e.slot_fwd_head[slot_idx]);
                e.slot_fwd_head[slot_idx] = f_idx;
            }
        }
        for i in 0..e.store_candidates.len() {
            let (store_inst, val, slot_idx, total_off, store_pos, store_block_serial) = e.store_candidates[i];
            if e.slot_escaped[slot_idx]
                || frame.slots[slot_idx].1 != 0
                || e.uses[val.index()] != 1
                || e.shared[val.index()] == serial
                || e.home[val.index()] != store_block_serial
                || e.def_stamps[val.index()] == serial
                || e.forwarded_stamps[val.index()] == serial
                || e.alias_ok_stamps[val.index()] != serial
            {
                continue;
            }
            let home_reg = e.slot_home[slot_idx];
            if home_reg < 5 && (e.value_home_write_ok_stamps[val.index()] != serial || total_off != 0) {
                continue;
            }
            let def_pos = e.born[val.index()];
            if def_pos >= store_pos {
                continue;
            }
            let target_slot = slot_idx as u32;
            let mut conflict = false;
            let mut cur = e.slot_store_head[slot_idx];
            while cur != u32::MAX {
                let (_, p) = e.slot_store_pairs[cur as usize];
                if p >= def_pos && p < store_pos {
                    conflict = true;
                    break;
                }
                cur = e.slot_store_next[cur as usize];
            }
            if conflict {
                continue;
            }
            let mut cur = e.slot_load_head[slot_idx];
            while cur != u32::MAX {
                let (_, p) = e.slot_load_pairs[cur as usize];
                if p > def_pos && p < store_pos {
                    conflict = true;
                    break;
                }
                cur = e.slot_load_next[cur as usize];
            }
            if conflict {
                continue;
            }
            let mut cur = e.slot_fwd_head[slot_idx];
            while cur != u32::MAX {
                let (_, fb, fl) = e.slot_fwd_ranges[cur as usize];
                if fb < store_pos && fl > def_pos {
                    conflict = true;
                    break;
                }
                cur = e.slot_fwd_next[cur as usize];
            }
            if conflict {
                continue;
            }
            let mut cur = e.slot_alias_head[slot_idx];
            while cur != u32::MAX {
                let (_, ad, ast) = e.slot_aliased_stores[cur as usize];
                if ad < store_pos && ast > def_pos {
                    conflict = true;
                    break;
                }
                cur = e.slot_alias_next[cur as usize];
            }
            if conflict {
                continue;
            }
            if home_reg < 5 {
                let hdisp = home_disp(home_reg as usize);
                slots[val.index()] = hdisp;
                e.no_keep_stamps[val.index()] = serial;
                e.elided_store_stamps[store_inst.index()] = serial;
                let mut chain_start = def_pos;
                if let ValueDef::Result(val_inst, _) = body.values[val.index()].def
                    && let InstData::Binary { op, args: [x, y] } = body.insts[val_inst.index()]
                {
                    let rx = if has_alias { body.resolve(x) } else { x };
                    let ry = if has_alias { body.resolve(y) } else { y };
                    let comm = matches!(
                        op,
                        BinaryOp::Iadd | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
                    );
                    let candidates = if comm { [Some(rx), Some(ry)] } else { [Some(rx), None] };
                    for cand in candidates.into_iter().flatten() {
                        if e.uses[cand.index()] == 1
                            && e.shared[cand.index()] != serial
                            && e.home[cand.index()] == store_block_serial
                            && e.def_stamps[cand.index()] != serial
                            && e.forwarded_stamps[cand.index()] != serial
                            && e.value_home_write_ok_stamps[cand.index()] == serial
                            && e.born[cand.index()] < def_pos
                            && let ValueDef::Result(c_inst, _) = body.values[cand.index()].def
                            && let InstData::Binary { op: c_op, args: [ca, cb] } = body.insts[c_inst.index()]
                        {
                            let rca = if has_alias { body.resolve(ca) } else { ca };
                            let rcb = if has_alias { body.resolve(cb) } else { cb };
                            let c_comm = matches!(
                                c_op,
                                BinaryOp::Iadd | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
                            );
                            let reads_home = slots[rca.index()] == hdisp || (c_comm && slots[rcb.index()] == hdisp);
                            if reads_home {
                                let c_pos = e.born[cand.index()];
                                let mut safe_mid = true;
                                let mut c2 = e.slot_store_head[slot_idx];
                                while c2 != u32::MAX {
                                    let (_, p) = e.slot_store_pairs[c2 as usize];
                                    if p >= c_pos && p < store_pos {
                                        safe_mid = false;
                                        break;
                                    }
                                    c2 = e.slot_store_next[c2 as usize];
                                }
                                if safe_mid {
                                    let mut c2 = e.slot_load_head[slot_idx];
                                    while c2 != u32::MAX {
                                        let (_, p) = e.slot_load_pairs[c2 as usize];
                                        if p > c_pos && p < store_pos {
                                            safe_mid = false;
                                            break;
                                        }
                                        c2 = e.slot_load_next[c2 as usize];
                                    }
                                }
                                if safe_mid {
                                    let mut c2 = e.slot_fwd_head[slot_idx];
                                    while c2 != u32::MAX {
                                        let (_, fb, fl) = e.slot_fwd_ranges[c2 as usize];
                                        if fb < store_pos && fl > c_pos {
                                            safe_mid = false;
                                            break;
                                        }
                                        c2 = e.slot_fwd_next[c2 as usize];
                                    }
                                }
                                if safe_mid {
                                    let mut c2 = e.slot_alias_head[slot_idx];
                                    while c2 != u32::MAX {
                                        let (_, ad, ast) = e.slot_aliased_stores[c2 as usize];
                                        if ad < store_pos && ast > c_pos {
                                            safe_mid = false;
                                            break;
                                        }
                                        c2 = e.slot_alias_next[c2 as usize];
                                    }
                                }
                                if safe_mid {
                                    slots[cand.index()] = hdisp;
                                    e.no_keep_stamps[cand.index()] = serial;
                                    chain_start = c_pos;
                                    break;
                                }
                            }
                        }
                    }
                }
                let a_idx = e.slot_aliased_stores.len() as u32;
                e.slot_aliased_stores.push((target_slot, chain_start, store_pos));
                e.slot_alias_next.push(e.slot_alias_head[slot_idx]);
                e.slot_alias_head[slot_idx] = a_idx;
            } else if let Some(disp) = frame.slots[slot_idx].0.checked_add(total_off) {
                slots[val.index()] = disp;
                e.no_keep_stamps[val.index()] = serial;
                e.elided_store_stamps[store_inst.index()] = serial;
                let a_idx = e.slot_aliased_stores.len() as u32;
                e.slot_aliased_stores.push((target_slot, def_pos, store_pos));
                e.slot_alias_next.push(e.slot_alias_head[slot_idx]);
                e.slot_alias_head[slot_idx] = a_idx;
            }
        }
    }
    let entry = body.entry();
    let params = &body.blocks[entry.index()].params;
    let sret = (function.sig.returns.is_empty() && function.sig.params.first().is_some_and(|param| param.kind == ParamKind::Sret))
        .then(|| params[0]);
    let mut f = Function {
        module,
        body,
        signature: &function.sig,
        features: function.target_features,
        frame,
        sret,
        next: None,
        has_alias,
        slots,
    };
    e.code.clear();
    e.code.reserve(inst_count.saturating_mul(16).max(128));
    e.relocs.clear();
    e.fixups.clear();
    e.calls.clear();
    e.pads.clear();
    e.pad_offsets.clear();
    e.block_offsets.clear();
    e.block_offsets.resize(body.blocks.len(), u32::MAX);
    e.outgoing = 0;
    e.rax = None;
    e.pending = None;
    e.keep = None;
    e.reg_cache = [None; 4];
    e.reg_cache_mask = 0;
    e.reg_cache_dirty = 0;
    e.reg_lru = 0;
    e.pinned_inv_count = 0;
    e.pinned_params = [None; 2];
    e.pinned_params_mask = 0;
    let precomputed_bytes = (f.frame.bytes + 8 * outgoing_words as u64).div_ceil(16) * 16;
    if precomputed_bytes > FRAME_BYTES_MAX || u64::from(outgoing_align) > STACK_PROBE_PAGE_BYTES {
        e.slots = f.slots;
        e.stack_slots = f.frame.slots;
        return unsupported("frame too large");
    }
    let frame_hole = (!e.frameless)
        .then(|| {
            let hole = if precomputed_bytes >= STACK_PROBE_PAGE_BYTES {
                emit_probed_prologue(&mut e.code, precomputed_bytes);
                None
            } else {
                e.put(Shape::Prologue, 0, 0, [0; 4], 0, None);
                Some(e.code.len() - 4)
            };
            if outgoing_align > 16 {
                e.put(Shape::AlignRsp, 0, 0, [0; 4], -i64::from(outgoing_align), None);
                if precomputed_bytes + u64::from(outgoing_align) >= STACK_PROBE_PAGE_BYTES {
                    e.code.extend_from_slice(&[0x48, 0xc7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00]);
                }
            }
            hole
        })
        .flatten();
    for h in 0..e.home_count {
        let save_disp = e.home_save_disps[h];
        e.put(Shape::RegSave, 6 + h, 0, [0, 0, save_disp, 0], 0, None);
    }
    let incoming = if e.frameless { 8 } else { 16 };
    let mut locs = std::mem::take(&mut e.locs);
    classify(&function.sig.params, INT_ARG_REGS, FLOAT_ARG_REGS, &mut locs);
    let can_pin_params = clean_leaf && !calls && sret.is_none() && !e.rbp_slots && !has_wide;
    for (param, loc) in params.iter().zip(&locs) {
        let dst = f.slot(*param);
        match *loc {
            Loc::Int(r) => {
                e.put(Shape::RegStore, r, 0, [0, 0, dst, 0], 0, None);
                if can_pin_params && r < 2 && matches!(body.value_type(*param), Type::I64 | Type::Ptr) {
                    e.pinned_params[r] = Some(dst);
                    e.pinned_params_mask |= 1u8 << r;
                }
            }
            Loc::IntPair(r0, r1) => {
                e.put(Shape::RegStore, r0, 0, [0, 0, dst, 0], 0, None);
                e.put(Shape::RegStore, r1, 0, [0, 0, dst + 8, 0], 0, None);
            }
            Loc::Float(x) => e.put(Shape::FloatStore, x, 0, [0, 0, dst, 0], 0, None),
            Loc::Vector(x) => e.put(Shape::VecStore, x, 0, [0, 0, dst, 0], 0, None),
            Loc::Stack(_) | Loc::StackPair(_) | Loc::StackVector(_) | Loc::ByVal { .. } => {}
        }
    }
    for (param, loc) in params.iter().zip(&locs) {
        let dst = f.slot(*param);
        match *loc {
            Loc::Int(_) | Loc::IntPair(_, _) | Loc::Float(_) | Loc::Vector(_) => {}
            Loc::Stack(k) => e.copy(incoming + 8 * k as i32, dst),
            Loc::StackPair(k) | Loc::StackVector(k) => {
                e.copy128(incoming + 8 * k as i32, dst);
            }
            Loc::ByVal { offset, .. } => {
                e.put(Shape::StackAddr, 0, 0, [incoming + 8 * offset as i32, 0, dst, 0], 0, None);
            }
        }
    }
    e.locs = locs;
    if e.rbp_slots {
        hoisted_count = 0;
    }
    if hoisted_count > 0 {
        e.epoch += 1;
        for k in 0..hoisted_count {
            let (h_inst, h_val) = hoisted_insts[k];
            e.keep = None;
            e.fuse = None;
            e.lone = false;
            f.prepare(e, h_inst)?;
            f.inst(e, h_inst)?;
            let dst = f.slot(h_val);
            if e.rax != Some(dst) {
                e.put(Shape::LoadRax, 0, 3, [dst, 0, 0, 0], 0, None);
            }
            e.put(Shape::RegCacheStore, k, 0, [0; 4], 0, None);
            e.reg_cache[k] = Some(dst);
            e.reg_cache_mask |= 1u8 << k;
            e.pinned_inv_count = k + 1;
        }
        e.rax = None;
        e.flags = None;
        e.zf_slot = None;
        e.rcx_imm = None;
        e.pending = None;
        e.keep = None;
    }
    for (position, block) in body.layout.iter().enumerate() {
        e.rax = None;
        e.flags = None;
        e.zf_slot = None;
        e.rcx_imm = None;
        e.clear_volatile_cache();
        e.reg_lru = 0;
        e.epoch += 1;
        e.block_offsets[block.index()] = e.code.len() as u32;
        f.next = body.layout.get(position + 1).copied();
        let insts = &body.blocks[block.index()].insts;
        let mut index = 0usize;
        while index < insts.len() {
            let inst = &insts[index];
            let inst_data = body.insts[inst.index()];
            if matches!(inst_data, InstData::Iconst { ty, .. } if !is_wide(ty)) || matches!(inst_data, InstData::Fconst { .. }) {
                index += 1;
                continue;
            }
            if hoisted_count > 0 && e.hoisted_stamps[inst.index()] == serial {
                index += 1;
                continue;
            }
            if e.home_count > 0
                && index + 1 < insts.len()
                && !(hoisted_count > 0 && e.hoisted_stamps[insts[index + 1].index()] == serial)
                && f.try_fuse_load_bin(e, *inst, insts[index + 1], serial)
            {
                index += 2;
                continue;
            }
            let results = body.inst_results(*inst);
            let single = match results {
                [result] => {
                    !is_wide(body.value_type(*result))
                        && (careless || e.uses[result.index()] == 1 && e.shared[result.index()] != serial)
                        && e.def_stamps[result.index()] != serial
                        && e.no_keep_stamps[result.index()] != serial
                }
                _ => false,
            };
            let cache_dirty = !single
                && e.pinned_inv_count < 4
                && match results {
                    [result] => {
                        matches!(body.value_type(*result), Type::I64 | Type::Ptr)
                            && e.uses[result.index()] >= 2
                            && e.shared[result.index()] != serial
                            && e.def_stamps[result.index()] != serial
                            && e.no_keep_stamps[result.index()] != serial
                            && e.forwarded_stamps[result.index()] != serial
                            && !is_home_disp(f.slot(*result))
                            && matches!(
                                body.insts[inst.index()],
                                InstData::Binary {
                                    op: BinaryOp::Iadd
                                        | BinaryOp::Isub
                                        | BinaryOp::Band
                                        | BinaryOp::Bor
                                        | BinaryOp::Bxor
                                        | BinaryOp::Imul
                                        | BinaryOp::Ishl
                                        | BinaryOp::Ushr
                                        | BinaryOp::Sshr
                                        | BinaryOp::Rotl
                                        | BinaryOp::Rotr,
                                    ..
                                }
                            )
                    }
                    _ => false,
                };
            e.keep = (single || cache_dirty).then(|| f.slot(results[0]));
            let mut lone = single;
            e.fuse = match (body.insts[inst.index()], insts.get(index + 1).map(|next| body.insts[next.index()])) {
                (InstData::Icmp { args, .. }, Some(InstData::Brif { cond, .. })) if body.value_type(args[0]) != Type::I128 => {
                    let result = results[0];
                    (f.resolve(cond) == result).then_some(f.slot(result))
                }
                (InstData::Overflow { args, .. }, Some(InstData::Brif { cond, .. })) if body.value_type(args[0]) != Type::I128 => {
                    let flag = results[1];
                    if f.resolve(cond) == flag {
                        lone = careless || e.uses[flag.index()] == 1 && e.shared[flag.index()] != serial;
                        Some(f.slot(flag))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            e.lone = lone;
            f.prepare(e, *inst)?;
            f.inst(e, *inst)?;
            if let [result] = results
                && matches!(body.value_type(*result), Type::I64 | Type::Ptr)
                && e.uses[result.index()] >= 2
                && e.def_stamps[result.index()] != serial
                && e.forwarded_stamps[result.index()] != serial
            {
                let dst = f.slot(*result);
                if cache_dirty && e.rax == Some(dst) && e.pending == Some(dst) {
                    e.cache_rax_slot_dirty(dst);
                } else if e.rax == Some(dst) && e.pending != Some(dst) {
                    e.cache_rax_slot(dst);
                }
            }
            e.keep = None;
            e.fuse = None;
            index += 1;
        }
        e.settle();
    }
    e.rax = None;
    f.next = None;
    for index in 0..e.pads.len() {
        let call = e.pads[index].1;
        let offset = e.code.len() as u32;
        e.pads[index].0 = offset;
        let target = body.block_call(call).block;
        let exception = body.blocks[target.index()].params[0];
        e.rax = None;
        e.epoch += 1;
        e.put(Shape::RegStore, STORE_RAX, 0, [0, 0, f.slot(exception), 0], 0, None);
        f.edge(e, call, 1, false);
    }
    e.slots = std::mem::take(&mut f.slots);
    e.stack_slots = std::mem::take(&mut f.frame.slots);
    assert!(e.outgoing <= outgoing_words);
    let bytes = (f.frame.bytes + 8 * e.outgoing as u64).div_ceil(16) * 16;
    if bytes > FRAME_BYTES_MAX {
        return unsupported("frame too large");
    }
    if let Some(hole) = frame_hole {
        assert!(bytes < STACK_PROBE_PAGE_BYTES);
        e.code[hole..hole + 4].copy_from_slice(&(bytes as u32).to_le_bytes());
    }
    for index in 0..e.fixups.len() {
        let (at, block) = e.fixups[index];
        let target = e.block_offsets[block.index()];
        assert!(target != u32::MAX, "branch to a block outside the layout");
        e.patch(at, target);
    }
    Ok(())
}
