pub mod a64;
mod fast_x86;
mod stencil;
mod stencil_vec;

pub use stencil::{Shape, Table};

use nanorust_index::{DenseBitSet, IndexSlice, IndexVec};
use nanorust_ir::{
    AbiParam, AtomicOrdering, BinaryOp, Block, BlockCall, Body, Callee, CastOp, FloatCC, FuncId, Inst, InstData, IntCC, Lanes, Linkage,
    Module, OverflowOp, ParamKind, RmwOp, Signature, StackSlot, SymbolRef, Type, UnaryOp, Value, ValueDef, VectorOp, VectorShiftOp,
    Visibility, X86Op,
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
    slots: IndexVec<StackSlot, (i32, u32)>,
    bytes: u64,
}

fn layout(body: &Body, values: u64, mut slots: IndexVec<StackSlot, (i32, u32)>) -> Result<Frame> {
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
            body.blocks[*block]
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
    block_offsets: IndexVec<Block, u32>,
    fixups: Vec<(u32, Block)>,
    calls: Vec<(u32, u32, u32)>,
    pads: Vec<(u32, BlockCall)>,
    pad_offsets: Vec<u32>,
    locs: Vec<Loc>,
    outgoing: usize,
    rax: Option<i32>,
    pending: Option<i32>,
    keep: Option<i32>,
    uses: IndexVec<Value, u32>,
    defs: IndexVec<Value, Def>,
    def_stamps: IndexVec<Value, u32>,
    stored: IndexVec<Value, u32>,
    epoch: u32,
    serial: u32,
    fuse: Option<i32>,
    lone: bool,
    flags: Option<u8>,
    slots: IndexVec<Value, i32>,
    order: Vec<Value>,
    starts: Vec<(u32, u32)>,
    stacks: Vec<(Value, StackSlot, i32)>,
    home: IndexVec<Value, u32>,
    shared: IndexVec<Value, u32>,
    born: IndexVec<Value, u32>,
    last: IndexVec<Value, u32>,
    dies: Vec<i32>,
    link: Vec<i32>,
    free: Vec<i32>,
    stack_slots: IndexVec<StackSlot, (i32, u32)>,
    switch_pending: Vec<(u32, BlockCall)>,
    const_canary: i64,
    careless: bool,
    block_serial: u32,
    forwarded_stamps: IndexVec<Value, u32>,
    reg_cache: [Option<i32>; 4],
    reg_cache_mask: u8,
    reg_cache_dirty: u8,
    reg_lru: u8,
    pinned_inv_count: usize,
    pinned_params: [Option<i32>; 2],
    pinned_params_mask: u8,
    home_count: usize,
    home_save_disps: [i32; 5],
    hoisted_stamps: IndexVec<Inst, u32>,
    block_pos: IndexVec<Block, u32>,
    in_loop_stamps: Vec<u32>,
    inv_ready_stamps: IndexVec<Value, u32>,
    slot_home: IndexVec<StackSlot, u8>,
    slot_home_ok: DenseBitSet<StackSlot>,
    slot_accesses: IndexVec<StackSlot, u32>,
    value_home_read_bad_stamps: IndexVec<Value, u32>,
    value_home_write_ok_stamps: IndexVec<Value, u32>,
    slot_store_blocks: Vec<(u32, u32, u32)>,
    slot_sblk_head: IndexVec<StackSlot, u32>,
    slot_sblk_next: Vec<u32>,
    block_has_pred_stamps: IndexVec<Block, u32>,
    block_succ: Vec<u32>,
    slot_escaped: DenseBitSet<StackSlot>,
    slot_store_pairs: Vec<(u32, u32)>,
    slot_store_head: IndexVec<StackSlot, u32>,
    slot_store_next: Vec<u32>,
    slot_load_pairs: Vec<(u32, u32)>,
    slot_load_head: IndexVec<StackSlot, u32>,
    slot_load_next: Vec<u32>,
    slot_fwd_ranges: Vec<(u32, u32, u32)>,
    slot_fwd_head: IndexVec<StackSlot, u32>,
    slot_fwd_next: Vec<u32>,
    slot_aliased_stores: Vec<(u32, u32, u32)>,
    slot_alias_head: IndexVec<StackSlot, u32>,
    slot_alias_next: Vec<u32>,
    stack_addr_stamps: IndexVec<Value, u32>,
    stack_addr_vals: IndexVec<Value, (StackSlot, i32)>,
    load_candidates: Vec<(Value, StackSlot, i32, u32, u32, bool)>,
    store_candidates: Vec<(Inst, Value, StackSlot, i32, u32, u32)>,
    alias_ok_stamps: IndexVec<Value, u32>,
    no_keep_stamps: IndexVec<Value, u32>,
    elided_store_stamps: IndexVec<Inst, u32>,
    add_cands: Vec<(Value, Value, i32)>,
    scale_cand_stamps: IndexVec<Value, u32>,
    scale_cand_vals: IndexVec<Value, (Value, u8)>,
    idx_cands: Vec<(Value, Value, Value)>,
    add_useful: IndexVec<Value, u32>,
    edge_arg_stamps: IndexVec<Value, u32>,
    edge_arg_param: Vec<(Value, Value)>,
    zf_slot: Option<(i32, u8)>,
    rcx_imm: Option<u64>,
    may_mat: IndexVec<Value, u32>,
    def_pos: IndexVec<Value, u32>,
    def_block: IndexVec<Value, u32>,
    last_use_blk: IndexVec<Value, u32>,
    cross_uses: Vec<(Value, u32)>,
    pred_off: Vec<u32>,
    pred_cursor: Vec<u32>,
    preds: Vec<u32>,
    visit_stamp: Vec<u32>,
    visit_serial: u32,
    dfs_stack: Vec<u32>,
    back_edges: Vec<(u32, u32)>,
    block_start: IndexVec<Block, u32>,
    block_end: IndexVec<Block, u32>,
    live_list: Vec<(u32, Value)>,
    call_sites_buf: Vec<CallSite>,
    fast_leaf: fast_x86::FastLeafState,
}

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
            block_offsets: IndexVec::new(),
            fixups: Vec::new(),
            calls: Vec::new(),
            pads: Vec::new(),
            pad_offsets: Vec::new(),
            locs: Vec::new(),
            outgoing: 0,
            rax: None,
            pending: None,
            keep: None,
            uses: IndexVec::new(),
            defs: IndexVec::new(),
            def_stamps: IndexVec::new(),
            stored: IndexVec::new(),
            epoch: 0,
            serial: 0,
            fuse: None,
            lone: false,
            flags: None,
            slots: IndexVec::new(),
            order: Vec::new(),
            starts: Vec::new(),
            stacks: Vec::new(),
            home: IndexVec::new(),
            shared: IndexVec::new(),
            born: IndexVec::new(),
            last: IndexVec::new(),
            dies: Vec::new(),
            link: Vec::new(),
            free: Vec::new(),
            stack_slots: IndexVec::new(),
            switch_pending: Vec::new(),
            const_canary: 0,
            careless: false,
            block_serial: 0,
            forwarded_stamps: IndexVec::new(),
            reg_cache: [None; 4],
            reg_cache_mask: 0,
            reg_cache_dirty: 0,
            reg_lru: 0,
            pinned_inv_count: 0,
            pinned_params: [None; 2],
            pinned_params_mask: 0,
            home_count: 0,
            home_save_disps: [0; 5],
            hoisted_stamps: IndexVec::new(),
            block_pos: IndexVec::new(),
            in_loop_stamps: Vec::new(),
            inv_ready_stamps: IndexVec::new(),
            slot_home: IndexVec::new(),
            slot_home_ok: DenseBitSet::new_empty(0),
            slot_accesses: IndexVec::new(),
            value_home_read_bad_stamps: IndexVec::new(),
            value_home_write_ok_stamps: IndexVec::new(),
            slot_store_blocks: Vec::new(),
            slot_sblk_head: IndexVec::new(),
            slot_sblk_next: Vec::new(),
            block_has_pred_stamps: IndexVec::new(),
            block_succ: Vec::new(),
            slot_escaped: DenseBitSet::new_empty(0),
            slot_store_pairs: Vec::new(),
            slot_store_head: IndexVec::new(),
            slot_store_next: Vec::new(),
            slot_load_pairs: Vec::new(),
            slot_load_head: IndexVec::new(),
            slot_load_next: Vec::new(),
            slot_fwd_ranges: Vec::new(),
            slot_fwd_head: IndexVec::new(),
            slot_fwd_next: Vec::new(),
            slot_aliased_stores: Vec::new(),
            slot_alias_head: IndexVec::new(),
            slot_alias_next: Vec::new(),
            stack_addr_stamps: IndexVec::new(),
            stack_addr_vals: IndexVec::new(),
            load_candidates: Vec::new(),
            store_candidates: Vec::new(),
            alias_ok_stamps: IndexVec::new(),
            no_keep_stamps: IndexVec::new(),
            elided_store_stamps: IndexVec::new(),
            add_cands: Vec::new(),
            scale_cand_stamps: IndexVec::new(),
            scale_cand_vals: IndexVec::new(),
            idx_cands: Vec::new(),
            add_useful: IndexVec::new(),
            edge_arg_stamps: IndexVec::new(),
            edge_arg_param: Vec::new(),
            zf_slot: None,
            rcx_imm: None,
            may_mat: IndexVec::new(),
            def_pos: IndexVec::new(),
            def_block: IndexVec::new(),
            last_use_blk: IndexVec::new(),
            cross_uses: Vec::new(),
            pred_off: Vec::new(),
            pred_cursor: Vec::new(),
            preds: Vec::new(),
            visit_stamp: Vec::new(),
            visit_serial: 0,
            dfs_stack: Vec::new(),
            back_edges: Vec::new(),
            block_start: IndexVec::new(),
            block_end: IndexVec::new(),
            live_list: Vec::new(),
            call_sites_buf: Vec::new(),
            fast_leaf: fast_x86::FastLeafState::new(),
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
                let disps = [0, 0, disp, 0];
                let narrow = ((disp.wrapping_add(128)) as u32) < 256;
                let variant = usize::from(narrow) * stencil::DISP8;
                let baked = stencil::shared_get(self.frameless && !self.rbp_slots, Shape::RegSave, idx, 0, variant);
                let base = self.code.len();
                self.code.extend_from_slice(baked.bytes());
                for hole in baked.holes() {
                    let at = base + hole.at as usize;
                    match hole.kind {
                        HoleKind::Disp(k) => self.code[at..at + 4].copy_from_slice(&disps[k as usize].to_le_bytes()),
                        HoleKind::Disp8(k) => self.code[at] = disps[k as usize] as u8,
                        _ => {}
                    }
                }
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
        let take = stencil::chain_in(shape, a, b) && self.rax == Some(chain);
        if self.debug_mode {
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
            let use_rsp = self.frameless && !self.rbp_slots;
            let variant = usize::from(take) * stencil::IN_RAX;
            if fast_x86::try_emit_hot_shape(
                &mut self.code,
                &mut self.relocs,
                use_rsp,
                shape,
                a,
                b,
                variant,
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
            } else if take || matches!(shape, Shape::ZextRax | Shape::SextRax) {
                if matches!(
                    shape,
                    Shape::Store | Shape::StoreSlot | Shape::StoreSib | Shape::StoreSibReg0 | Shape::StoreSibReg
                ) {
                    d[1] = 0;
                } else {
                    d[0] = 0;
                }
            }
            let narrow = ((d[0].wrapping_add(128) | d[1].wrapping_add(128) | d[2].wrapping_add(128) | d[3].wrapping_add(128)) as u32) < 256;
            let variant = variant + usize::from(narrow) * stencil::DISP8;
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
        ) || (shape == Shape::HomeBinSlot && self.pending != Some(disps[0]))
            || (matches!(shape, Shape::RegMovReg | Shape::HomeBinReg) && b < 11)
            || (shape == Shape::ArgFromRax && b > 0)
            || (shape == Shape::StoreImm && a >= 2)
            || (shape == Shape::RegSave && self.pending != Some(disps[2]))
            || (shape == Shape::RegLoad && self.pending != Some(disps[0]))
            || (shape == Shape::LoadCacheReg && self.pending != Some(disps[0]))
            || (shape == Shape::Const32 && self.pending != Some(disps[2]))
            || (shape == Shape::Const64 && a == 1 && self.pending != Some(disps[2]))
            || (matches!(shape, Shape::ArgImm | Shape::ArgStackAddr) && a < 6)
            || (matches!(shape, Shape::FloatLoad | Shape::VecLoad) && self.pending != Some(disps[0]))
            || (shape == Shape::ArgLoad && a < 6 && self.pending != Some(disps[0]))
            || (shape == Shape::TestMem && self.pending != Some(disps[0]))
            || (matches!(shape, Shape::ZextRax | Shape::SextRax) && self.pending == Some(disps[0]));
        if !preserves_pending
            && let Some(pending) = self.pending.take()
            && !(take && pending == chain)
        {
            self.spill(pending);
        }
        if matches!(shape, Shape::ZextRax | Shape::SextRax) && self.pending == Some(disps[0]) {
            self.pending = None;
        }
        let keep = self.keep == Some(disps[2]) && stencil::chain_keep(shape, a);
        if keep {
            self.pending = Some(disps[2]);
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
        let variant = usize::from(take) * stencil::IN_RAX + usize::from(keep) * stencil::KEEP + usize::from(narrow) * stencil::DISP8;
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
        if self.reg_cache_dirty != 0 {
            if !cache_safe {
                self.flush_all_dirty_cache();
            } else {
                if matches!(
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
                ) {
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
        }
        if !cache_safe {
            self.clear_volatile_cache();
        } else {
            if matches!(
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
            ) {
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
            }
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
            || matches!(
                shape,
                Shape::HomeCmpReg | Shape::HomeCmp32 | Shape::StoreSibImm0 | Shape::StoreSibImm
            )
        {
            self.rax
        } else if shape == Shape::RegMovReg && a >= 6 && b == 11 {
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
        };
        if !matches!(
            shape,
            Shape::BinImm8 | Shape::BinImm | Shape::ShiftImm | Shape::LoadRax | Shape::LoadRaxFromReg | Shape::RegStore
        ) {
            self.rcx_imm = None;
        }
        if !matches!(shape, Shape::RegCacheStore)
            && !(shape == Shape::RegStore && matches!(self.zf_slot, Some((s, _)) if s == disps[2]))
            && !(shape == Shape::RegMovReg && a >= 6 && b == 11 && matches!(self.zf_slot, Some((s, _)) if s == home_disp(a - 6)))
        {
            self.zf_slot = None;
        }
        if matches!(shape, Shape::HomeBinImm8 | Shape::HomeBinImm) && a < 5 {
            self.zf_slot = Some((home_disp(b), 3));
        } else if (matches!(shape, Shape::HomeBinReg | Shape::HomeLoadBin0 | Shape::HomeLoadBin) || (shape == Shape::HomeBinSlot && b == 0))
            && a / 5 < 5
        {
            self.zf_slot = Some((home_disp(a % 5), 3));
        } else if matches!(shape, Shape::HomeLoadSibBin0 | Shape::HomeLoadSibBin) {
            self.zf_slot = Some((home_disp(a / 5), 3));
        }
        let use_rsp = self.frameless && !self.rbp_slots;
        if fast_x86::try_emit_hot_shape(
            &mut self.code,
            &mut self.relocs,
            use_rsp,
            shape,
            a,
            b,
            variant,
            disps,
            imm,
            target,
            extra,
        ) {
            return;
        }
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

    fn def_of(&self, value: Value) -> Def {
        if self.def_stamps[value] == self.serial {
            self.defs[value]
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
        if cond.is_none() {
            self.rax = None;
            self.zf_slot = None;
            self.rcx_imm = None;
            self.clear_volatile_cache();
        }
        at
    }

    fn patch(&mut self, at: u32, target: u32) {
        let rel = target as i64 - (at as i64 + 4);
        self.code[at as usize..at as usize + 4].copy_from_slice(&(rel as i32).to_le_bytes());
    }

    fn copy(&mut self, from: i32, to: i32) {
        if from != to {
            self.put(Shape::Copy, 0, 0, [from, 0, to, 0], 0, None);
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
    slots: IndexVec<Value, i32>,
}

impl Function<'_> {
    #[inline]
    fn resolve(&self, value: Value) -> Value {
        if self.has_alias { self.body.resolve(value) } else { value }
    }

    #[inline]
    fn slot(&self, value: Value) -> i32 {
        self.slots[value]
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
        let params = &self.body.blocks[data.block].params[skip..];
        let args = self.body.list(data.args);
        let cyclic = args.iter().any(|arg| params.contains(&self.resolve(*arg)));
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
            for (param, arg) in params.iter().zip(args) {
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
            let target_off = e.block_offsets[data.block];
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
            let at = e.jump(None);
            e.fixups.push((at, data.block));
        }
    }

    #[inline]
    fn def(&self, e: &Emitter, value: Value) -> Def {
        e.def_of(self.resolve(value))
    }

    fn materialize(&self, e: &mut Emitter, value: Value) {
        let value = self.resolve(value);
        if e.stored[value] == e.epoch {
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
        e.stored[value] = e.epoch;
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
        let InstData::Load { ty, offset, addr, .. } = self.body.insts[load_inst] else {
            return false;
        };
        if !matches!(ty, Type::I64 | Type::Ptr) {
            return false;
        }
        let [lv] = self.body.inst_results(load_inst) else {
            return false;
        };
        let lv = *lv;
        if e.uses[lv] != 1 || e.shared[lv] == serial || e.def_stamps[lv] == serial || e.forwarded_stamps.get(lv).copied() == Some(serial) {
            return false;
        }
        let InstData::Binary { op, args } = self.body.insts[bin_inst] else {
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
        if e.def_stamps[bv] == serial {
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
        if !e.debug_mode && e.elided_store_stamps.get(inst).copied() == Some(e.serial) {
            return Ok(());
        }
        let data = self.body.insts[inst];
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
            InstData::Memcpy { args } | InstData::Memset { args } if self.small_len(e, args[2]).is_none() => {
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
        if !self.has_args(call) {
            let target = self.body.block_call(call).block;
            let target_off = e.block_offsets[target];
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
            e.fixups.push((at, self.body.block_call(call).block));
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
        if e.rax == Some(from) && kind == 3 {
            if reg == REG_RAX {
                if e.pending == Some(from) {
                    e.pending = None;
                }
            } else {
                if e.pending == Some(from) {
                    e.pending = None;
                }
                e.put(Shape::ArgFromRax, reg, 0, [0; 4], 0, None);
            }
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
        let data = self.body.insts[inst];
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
                        if !e.debug_mode && e.uses[rhs_r] >= 3 && e.pending != Some(b) && e.rax != Some(b) {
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
                let index = match op {
                    OverflowOp::Uadd => 0,
                    OverflowOp::Sadd => 1,
                    OverflowOp::Usub => 2,
                    OverflowOp::Ssub => 3,
                    OverflowOp::Umul => 4,
                    OverflowOp::Smul => 5,
                };
                let flag_slot = self.slot(results[1]);
                let fused = e.fuse == Some(flag_slot);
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
                    e.put(
                        Shape::Select,
                        0,
                        w,
                        [self.v(args[1]), self.v(args[2]), result, self.v(args[0])],
                        0,
                        None,
                    );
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
                if !e.debug_mode && e.forwarded_stamps.get(results[0]).copied() == Some(e.serial) {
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
                if !e.debug_mode && e.elided_store_stamps.get(inst).copied() == Some(e.serial) {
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
                            if e.rax != Some(vs) && is_home_disp(vs) {
                                e.put(Shape::LoadRaxFromReg, 6 + home_idx_of(vs), 0, [vs, 0, 0, 0], 0, None);
                            }
                            e.put(Shape::Store, usize::from(offset == 0), w, [self.slot(base), vs, 0, offset], 0, None);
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
                let (disp, over) = self.frame.slots[stack];
                if over == 0 && e.def_of(results[0]) != Def::None {
                } else if over == 0 {
                    e.put(Shape::StackAddr, 0, 0, [disp + offset, 0, result, 0], 0, None);
                } else {
                    e.put(Shape::StackAddrAligned, 0, 0, [disp, offset, result, 0], -i64::from(over), None);
                }
            }
            InstData::DataAddr { data, offset } => self.address(e, SymbolRef::Data(data), offset, result),
            InstData::FuncAddr { func } => self.address(e, SymbolRef::Func(func), 0, result),
            InstData::Memcpy { args } if self.small_len(e, args[2]).is_some() => {
                let len = self.small_len(e, args[2]).expect("checked");
                e.put(
                    Shape::CopySmall,
                    len / 8,
                    len % 8,
                    [self.v(args[0]), self.v(args[1]), 0, 0],
                    0,
                    None,
                );
            }
            InstData::Memset { args } if self.small_len(e, args[2]).is_some() => {
                let len = self.small_len(e, args[2]).expect("checked");
                if matches!(self.def(e, args[1]), Def::Const(0)) {
                    e.put(Shape::SetZeroSmall, len / 8, len % 8, [self.v(args[0]), 0, 0, 0], 0, None);
                } else {
                    e.put(Shape::SetSmall, len / 8, len % 8, [self.v(args[0]), self.v(args[1]), 0, 0], 0, None);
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
                let data = &self.body.jump_tables[table];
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
                            if e.rax == Some(from) && kind == 3 {
                                e.pending = None;
                                e.reg_cache_dirty = 0;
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
                if lanes == Lanes::I8x16 {
                    return unsupported("i8x16 vector shift");
                }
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
            InstData::VectorReduce { .. } => return unsupported("vector reduce"),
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

const STANDARD_CFI: [(u32, Cfi); 3] = [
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
                let catch = body.blocks[body.block_call(call).block].catch;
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
    if function.sig.call_conv != nanorust_ir::CallConv::C {
        return unsupported("non-C calling convention");
    }
    if function.sig.variadic.is_some() {
        return unsupported("variadic function");
    }
    let value_count = body.values.len();
    let mut has_alias = false;
    for value in &body.values {
        if !value_supported(value.ty) {
            return unsupported("a value wider than 64 bits");
        }
        has_alias |= matches!(value.def, ValueDef::Alias(_));
    }
    let inst_count = body.insts.len();
    e.debug_mode = true;
    e.const_canary = 0;
    e.careless = false;
    e.serial = e.serial.wrapping_add(1);
    if e.serial == 0 {
        e.def_stamps.raw.fill(0);
        e.shared.raw.fill(0);
        e.may_mat.raw.fill(0);
        e.serial = 1;
    }
    let serial = e.serial;
    if e.defs.len() < value_count {
        let cap = value_count.max(128);
        ensure_cap(&mut e.defs.raw, value_count, cap);
        ensure_cap(&mut e.def_stamps.raw, value_count, cap);
        ensure_cap(&mut e.stored.raw, value_count, cap);
        e.defs.resize(value_count, Def::None);
        e.def_stamps.resize(value_count, 0);
        e.stored.resize(value_count, 0);
    }
    if e.born.len() < value_count {
        ensure_cap(&mut e.born.raw, value_count, 128);
        e.born.resize(value_count, u32::MAX);
    }
    if e.last.len() < value_count {
        ensure_cap(&mut e.last.raw, value_count, 128);
        e.last.resize(value_count, 0);
    }
    if e.def_pos.len() < value_count {
        ensure_cap(&mut e.def_pos.raw, value_count, 128);
        e.def_pos.resize(value_count, u32::MAX);
    }
    if e.def_block.len() < value_count {
        ensure_cap(&mut e.def_block.raw, value_count, 128);
        e.def_block.resize(value_count, u32::MAX);
    }
    if e.last_use_blk.len() < value_count {
        ensure_cap(&mut e.last_use_blk.raw, value_count, 128);
        e.last_use_blk.resize(value_count, u32::MAX);
    }
    if e.may_mat.len() < value_count {
        ensure_cap(&mut e.may_mat.raw, value_count, 128);
        e.may_mat.resize(value_count, 0);
    }
    ensure_cap(&mut e.code, inst_count.saturating_mul(16) + 64, 1024);
    e.born.raw[..value_count].fill(u32::MAX);
    e.last.raw[..value_count].fill(0);
    e.def_pos.raw[..value_count].fill(u32::MAX);
    e.def_block.raw[..value_count].fill(u32::MAX);
    e.last_use_blk.raw[..value_count].fill(u32::MAX);
    e.cross_uses.clear();
    let block_count = body.blocks.len();
    if e.block_start.len() < block_count {
        e.block_start.resize(block_count, u32::MAX);
        e.block_end.resize(block_count, 0);
    }
    e.block_start.raw[..block_count].fill(u32::MAX);
    if e.pred_off.len() < block_count + 1 {
        e.pred_off.resize(block_count + 1, 0);
    }
    e.pred_off[..=block_count].fill(0);
    let mut slots = std::mem::take(&mut e.slots);
    slots.clear();
    slots.resize(value_count, 0);
    e.stacks.clear();
    e.home_count = 0;
    e.rbp_slots = false;
    e.zf_slot = None;
    e.rcx_imm = None;

    let mut calls = false;
    let mut outgoing_align = 16u32;
    let mut outgoing_words = 0usize;
    e.order.clear();
    e.back_edges.clear();
    e.live_list.clear();
    for block in &body.layout {
        let bi = block.index();
        for &inst in &body.blocks[Block::new(bi)].insts {
            let inst_data = body.insts[inst];
            let def = match inst_data {
                InstData::Iconst { ty, imm } if !is_wide(ty) => Def::Const(signed_bits(ty, imm as u64)),
                InstData::Fconst { ty, bits } => Def::Const(signed_bits(ty, bits)),
                InstData::StackAddr { slot: stack, offset } if body.slots[stack].align <= 16 => {
                    let idx = e.stacks.len() as i32;
                    e.stacks.push((body.inst_results(inst)[0], stack, offset));
                    Def::Stack(idx)
                }
                _ => Def::None,
            };
            if def != Def::None {
                let ri = body.inst_results(inst)[0].index();
                e.defs[Value::new(ri)] = def;
                e.def_stamps[Value::new(ri)] = serial;
            }
        }
    }
    let mut pos = 1u32;
    for block in &body.layout {
        let bi = block.index();
        let bi_u32 = bi as u32;
        let b_start = pos;
        e.block_start[*block] = b_start;
        for &param in &body.blocks[*block].params {
            e.def_block[param] = bi_u32;
            e.def_pos[param] = b_start;
            e.born[param] = e.born[param].min(b_start);
            e.last[param] = e.last[param].max(b_start);
            e.order.push(param);
        }
        pos += 1;
        for &inst in &body.blocks[*block].insts {
            let inst_data = body.insts[inst];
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
            calls |= inst_needs_call(inst_data, body);
            let results = body.inst_results(inst);
            let is_deferred = if let Some(&res) = results.first()
                && e.def_stamps[res] == serial
            {
                true
            } else if let InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            } = inst_data
                && matches!(body.value_type(results[0]), Type::Ptr | Type::I64)
            {
                let ra = if has_alias { body.resolve(a) } else { a };
                let rb = if has_alias { body.resolve(b) } else { b };
                let da = if e.def_stamps[ra] == serial { e.defs[ra] } else { Def::None };
                let db = if e.def_stamps[rb] == serial { e.defs[rb] } else { Def::None };
                let folded = match (da, db) {
                    (Def::Stack(idx), Def::Const(c)) | (Def::Const(c), Def::Stack(idx)) if (-0x1000_0000..=0x1000_0000).contains(&c) => {
                        let (_, sidx, off1) = e.stacks[idx as usize];
                        off1.checked_add(c as i32).filter(|s| s.abs() <= 0x1000_0000).map(|sum| (sidx, sum))
                    }
                    _ => None,
                };
                if let Some((sidx, sum)) = folded {
                    let ri = results[0].index();
                    let idx = e.stacks.len() as i32;
                    e.stacks.push((results[0], sidx, sum));
                    e.defs[Value::new(ri)] = Def::Stack(idx);
                    e.def_stamps[Value::new(ri)] = serial;
                    true
                } else {
                    false
                }
            } else {
                false
            };
            if is_deferred {
                let ri = results[0].index();
                e.def_block[Value::new(ri)] = bi_u32;
                e.def_pos[Value::new(ri)] = pos;
                e.order.push(results[0]);
            } else {
                body.for_each_arg(inst, |value| {
                    let value = if has_alias { body.resolve(value) } else { value };
                    if e.def_stamps[value] != serial {
                        e.born[value] = e.born[value].min(pos);
                        e.last[value] = e.last[value].max(pos);
                        if e.def_block[value] != bi_u32 && e.last_use_blk[value] != bi_u32 {
                            e.last_use_blk[value] = bi_u32;
                            e.cross_uses.push((value, bi_u32));
                        }
                    }
                });
                let mut mark_mat = |value: Value| {
                    let value = if has_alias { body.resolve(value) } else { value };
                    e.may_mat[value] = serial;
                    e.born[value] = e.born[value].min(pos);
                    e.last[value] = e.last[value].max(pos);
                };
                let def_of = |value: Value, def_stamps: &IndexSlice<Value, u32>, defs: &IndexSlice<Value, Def>| -> Def {
                    let value = if has_alias { body.resolve(value) } else { value };
                    if def_stamps[value] == serial { defs[value] } else { Def::None }
                };
                match inst_data {
                    InstData::Load { offset, addr, .. } => {
                        let folded_addr = matches!(def_of(addr, &e.def_stamps, &e.defs), Def::Stack(_)) && offset.abs() <= 0x1000_0000;
                        if !folded_addr {
                            mark_mat(addr);
                        }
                    }
                    InstData::Store { offset, args, .. } => {
                        let folded_addr = matches!(def_of(args[1], &e.def_stamps, &e.defs), Def::Stack(_)) && offset.abs() <= 0x1000_0000;
                        if !folded_addr {
                            mark_mat(args[1]);
                        }
                        let imm_val = !is_wide(body.value_type(args[0]))
                            && matches!(def_of(args[0], &e.def_stamps, &e.defs), Def::Const(imm) if imm32(imm).is_some());
                        if !imm_val {
                            mark_mat(args[0]);
                        }
                    }
                    InstData::Binary { op, args } if body.value_type(args[0]) != Type::I128 => {
                        let d0 = def_of(args[0], &e.def_stamps, &e.defs);
                        let d1 = def_of(args[1], &e.def_stamps, &e.defs);
                        if (matches!(
                            op,
                            BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr
                        ) && matches!(d1, Def::Const(_)))
                            || (matches!(
                                op,
                                BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
                            ) && matches!(d1, Def::Const(imm) if imm32(imm).is_some()))
                        {
                            mark_mat(args[0]);
                        } else if matches!(
                            op,
                            BinaryOp::Iadd | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
                        ) && matches!(d0, Def::Const(imm) if imm32(imm).is_some())
                        {
                            mark_mat(args[1]);
                        } else {
                            mark_mat(args[0]);
                            mark_mat(args[1]);
                        }
                    }
                    InstData::Icmp { args, .. } if body.value_type(args[0]) != Type::I128 => {
                        let d0 = def_of(args[0], &e.def_stamps, &e.defs);
                        let d1 = def_of(args[1], &e.def_stamps, &e.defs);
                        if matches!(d1, Def::Const(imm) if imm32(imm).is_some()) {
                            mark_mat(args[0]);
                        } else if !matches!(d1, Def::Const(_)) && matches!(d0, Def::Const(imm) if imm32(imm).is_some()) {
                            mark_mat(args[1]);
                        } else {
                            mark_mat(args[0]);
                            mark_mat(args[1]);
                        }
                    }
                    InstData::Call { callee, args } => {
                        let list = body.list(args);
                        let skip = usize::from(matches!(callee, Callee::Indirect(_)));
                        if skip == 1 {
                            mark_mat(list[0]);
                        }
                        for &arg in &list[skip..] {
                            let ty = body.value_type(arg);
                            if is_wide(ty) || matches!(ty, Type::F32 | Type::F64) {
                                mark_mat(arg);
                            }
                        }
                    }
                    InstData::Invoke {
                        callee,
                        args,
                        normal,
                        cleanup,
                    } => {
                        let list = body.list(args);
                        let skip = usize::from(matches!(callee, Callee::Indirect(_)));
                        if skip == 1 {
                            mark_mat(list[0]);
                        }
                        for &arg in &list[skip..] {
                            let ty = body.value_type(arg);
                            if is_wide(ty) || matches!(ty, Type::F32 | Type::F64) {
                                mark_mat(arg);
                            }
                        }
                        for call in [normal, cleanup] {
                            for &arg in body.block_call_args(call) {
                                if is_wide(body.value_type(arg)) {
                                    mark_mat(arg);
                                }
                            }
                        }
                    }
                    InstData::Return { args } => {
                        for &arg in body.list(args) {
                            let ty = body.value_type(arg);
                            if is_wide(ty) || matches!(ty, Type::F32 | Type::F64) {
                                mark_mat(arg);
                            }
                        }
                    }
                    InstData::Jump { dest } => {
                        for &arg in body.block_call_args(dest) {
                            if is_wide(body.value_type(arg)) {
                                mark_mat(arg);
                            }
                        }
                    }
                    InstData::Brif {
                        cond,
                        then_dest,
                        else_dest,
                    } => {
                        mark_mat(cond);
                        for call in [then_dest, else_dest] {
                            for &arg in body.block_call_args(call) {
                                if is_wide(body.value_type(arg)) {
                                    mark_mat(arg);
                                }
                            }
                        }
                    }
                    InstData::Switch { arg, table } => {
                        mark_mat(arg);
                        let sw = &body.jump_tables[table];
                        for &a in body.block_call_args(sw.default) {
                            if is_wide(body.value_type(a)) {
                                mark_mat(a);
                            }
                        }
                        for &(_, call) in &sw.cases {
                            for &a in body.block_call_args(call) {
                                if is_wide(body.value_type(a)) {
                                    mark_mat(a);
                                }
                            }
                        }
                    }
                    InstData::Memmove { .. } => {}
                    InstData::Memcpy { args } | InstData::Memset { args } => {
                        let is_small =
                            matches!(def_of(args[2], &e.def_stamps, &e.defs), Def::Const(n) if (1..=SMALL_COPY_BYTES_MAX).contains(&n));
                        if is_small {
                            for &arg in &args {
                                mark_mat(arg);
                            }
                        }
                    }
                    _ => {
                        body.for_each_arg(inst, mark_mat);
                    }
                }
                for &result in results {
                    e.def_block[result] = bi_u32;
                    e.def_pos[result] = pos;
                    e.born[result] = e.born[result].min(pos);
                    e.last[result] = e.last[result].max(pos);
                    e.order.push(result);
                }
            }
            pos += 1;
        }
        e.block_end[*block] = (pos - 1).max(b_start);
    }
    let max_pos = pos;
    let entry_block = body.entry();
    let entry_params = &body.blocks[entry_block].params;
    if function.sig.returns.is_empty() && function.sig.params.first().is_some_and(|param| param.kind == ParamKind::Sret) {
        e.born[entry_params[0]] = 0;
        e.last[entry_params[0]] = max_pos;
    }
    for &param in entry_params {
        e.born[param] = 0;
        e.def_pos[param] = 0;
    }
    for block in &body.layout {
        let Some(&term_inst) = body.blocks[*block].insts.last() else {
            continue;
        };
        let term_pos = e.block_end[*block];
        let mut handle_edge = |call: BlockCall| {
            let target = body.block_call(call).block;
            let ti = target.index();
            let dst_start = e.block_start[target];
            if dst_start != u32::MAX {
                if dst_start <= term_pos {
                    e.back_edges.push((term_pos, dst_start));
                }
                e.pred_off[ti + 1] += 1;
                for &param in &body.blocks[target].params {
                    e.born[param] = e.born[param].min(term_pos);
                    e.last[param] = e.last[param].max(term_pos);
                }
            }
        };
        match body.insts[term_inst] {
            InstData::Jump { dest } => handle_edge(dest),
            InstData::Brif { then_dest, else_dest, .. } => {
                handle_edge(then_dest);
                handle_edge(else_dest);
            }
            InstData::Switch { table, .. } => {
                let sw = &body.jump_tables[table];
                handle_edge(sw.default);
                for &(_, call) in &sw.cases {
                    handle_edge(call);
                }
            }
            InstData::Invoke { normal, cleanup, .. } => {
                handle_edge(normal);
                handle_edge(cleanup);
            }
            _ => {}
        }
    }
    if !e.back_edges.is_empty() && !e.cross_uses.is_empty() && !back_edge_canary {
        let mut sum = 0u32;
        for slot in &mut e.pred_off[..=block_count] {
            sum += *slot;
            *slot = sum;
        }
        e.preds.resize(sum as usize, 0);
        e.pred_cursor.clear();
        e.pred_cursor.extend_from_slice(&e.pred_off[..block_count]);
        for block in &body.layout {
            let bi = block.index();
            let Some(&term_inst) = body.blocks[*block].insts.last() else {
                continue;
            };
            let bi_u32 = bi as u32;
            let mut add_pred = |call: BlockCall| {
                let target = body.block_call(call).block;
                let ti = target.index();
                if e.block_start[target] != u32::MAX {
                    let idx = e.pred_cursor[ti] as usize;
                    e.pred_cursor[ti] = (idx + 1) as u32;
                    e.preds[idx] = bi_u32;
                }
            };
            match body.insts[term_inst] {
                InstData::Jump { dest } => add_pred(dest),
                InstData::Brif { then_dest, else_dest, .. } => {
                    add_pred(then_dest);
                    add_pred(else_dest);
                }
                InstData::Switch { table, .. } => {
                    let sw = &body.jump_tables[table];
                    add_pred(sw.default);
                    for &(_, call) in &sw.cases {
                        add_pred(call);
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    add_pred(normal);
                    add_pred(cleanup);
                }
                _ => {}
            }
        }
        e.cross_uses.sort_unstable();
        if e.visit_stamp.len() < block_count {
            e.visit_stamp.resize(block_count, 0);
        }
        let step_budget = (block_count * 64).max(1 << 20);
        let mut steps = 0usize;
        let mut idx = 0usize;
        while idx < e.cross_uses.len() {
            let v = e.cross_uses[idx].0;
            let mut end = idx + 1;
            while end < e.cross_uses.len() && e.cross_uses[end].0 == v {
                end += 1;
            }
            if e.def_stamps[v] != serial && !is_wide(body.values[v].ty) && !(e.born[v] == 0 && e.last[v] == max_pos) {
                let def_b = e.def_block[v];
                if def_b == u32::MAX || steps >= step_budget {
                    e.born[v] = 0;
                    e.last[v] = max_pos;
                } else {
                    e.visit_serial = e.visit_serial.wrapping_add(1);
                    if e.visit_serial == 0 {
                        e.visit_stamp.fill(0);
                        e.visit_serial = 1;
                    }
                    let stamp = e.visit_serial;
                    e.dfs_stack.clear();
                    for &(_, use_bi) in &e.cross_uses[idx..end] {
                        if use_bi != def_b && e.visit_stamp[use_bi as usize] != stamp {
                            e.visit_stamp[use_bi as usize] = stamp;
                            e.dfs_stack.push(use_bi);
                        }
                    }
                    let mut b = e.born[v];
                    let mut l = e.last[v];
                    while let Some(cur) = e.dfs_stack.pop() {
                        let cs = e.block_start[Block::new(cur as usize)];
                        b = b.min(cs);
                        l = l.max(cs);
                        steps += 1;
                        if steps >= step_budget {
                            b = 0;
                            l = max_pos;
                            e.dfs_stack.clear();
                            break;
                        }
                        let p_start = e.pred_off[cur as usize] as usize;
                        let p_end = e.pred_off[cur as usize + 1] as usize;
                        for p_i in p_start..p_end {
                            let pred = e.preds[p_i];
                            let pe = e.block_end[Block::new(pred as usize)];
                            b = b.min(pe);
                            l = l.max(pe);
                            if pred != def_b && e.visit_stamp[pred as usize] != stamp {
                                e.visit_stamp[pred as usize] = stamp;
                                e.dfs_stack.push(pred);
                            }
                        }
                    }
                    e.born[v] = b;
                    e.last[v] = l;
                }
            }
            idx = end;
        }
    } else if e.back_edges.is_empty() {
        for &value in &e.order {
            if e.def_stamps[value] != serial && e.born[value] < e.def_pos[value] {
                e.born[value] = 0;
                e.last[value] = max_pos;
            }
        }
    }
    let mut wide_words = 0i32;
    for &value in &e.order {
        if e.def_stamps[value] == serial && e.may_mat[value] != serial {
            continue;
        }
        if is_wide(body.value_type(value)) {
            wide_words += 2;
            slots[value] = wide_words;
            continue;
        }
        if e.born[value] <= e.last[value] {
            e.live_list.push((e.born[value], value));
        }
    }
    if back_edge_canary && !e.back_edges.is_empty() && !e.live_list.is_empty() {
        let mut changed = true;
        while changed {
            changed = false;
            for entry in &mut e.live_list {
                let mut b = e.born[entry.1];
                let mut l = e.last[entry.1];
                for &(src_end, dst_start) in &e.back_edges {
                    if b <= dst_start && l >= dst_start && l < src_end {
                        l = src_end;
                        changed = true;
                    }
                    if b <= src_end && l >= src_end && b > dst_start {
                        b = dst_start;
                        changed = true;
                    }
                }
                e.born[entry.1] = b;
                e.last[entry.1] = l;
                entry.0 = b;
            }
        }
    }
    e.live_list.sort_unstable_by_key(|&(born, value)| (born, value.index()));
    if e.dies.len() <= max_pos as usize {
        e.dies.resize(max_pos as usize + 1, 0);
    }
    let mut locals = 0i32;
    let mut cursor = 0u32;
    e.free.clear();
    for index in 0..e.live_list.len() {
        let (born, value) = e.live_list[index];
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
        let last = e.last[value] as usize;
        e.link[slot as usize] = e.dies[last];
        e.dies[last] = slot;
        slots[value] = -8 * slot;
    }
    e.dies[cursor as usize..=max_pos as usize].fill(0);
    if wide_words > 0 {
        for &value in &e.order {
            let slot = &mut slots[value];
            if *slot > 0 {
                *slot = -8 * (locals + *slot);
            }
        }
    }
    let count = locals + wide_words;

    let stack_slots = std::mem::take(&mut e.stack_slots);
    let frame = match layout(body, 8 * count as u64, stack_slots) {
        Ok(frame) => frame,
        Err(err) => {
            e.slots = slots;
            return Err(err);
        }
    };
    e.frameless = !calls && frame.bytes <= RED_ZONE_BYTES && body.slots.iter().all(|slot| slot.align <= 8);
    for &(value, stack, offset) in &e.stacks {
        e.defs[value] = Def::Stack(frame.slots[stack].0 + offset);
    }

    let entry = body.entry();
    let params = &body.blocks[entry].params;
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
    let incoming = if e.frameless { 8 } else { 16 };
    let mut locs = std::mem::take(&mut e.locs);
    classify(&function.sig.params, INT_ARG_REGS, FLOAT_ARG_REGS, &mut locs);
    for (param, loc) in params.iter().zip(&locs) {
        let dst = f.slot(*param);
        match *loc {
            Loc::Int(r) => e.put(Shape::RegStore, r, 0, [0, 0, dst, 0], 0, None),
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
            Loc::StackPair(k) | Loc::StackVector(k) => e.copy128(incoming + 8 * k as i32, dst),
            Loc::ByVal { offset, .. } => {
                e.put(Shape::StackAddr, 0, 0, [incoming + 8 * offset as i32, 0, dst, 0], 0, None);
            }
        }
    }
    e.locs = locs;
    for (position, block) in body.layout.iter().enumerate() {
        e.rax = None;
        e.flags = None;
        e.epoch += 1;
        e.block_offsets[*block] = e.code.len() as u32;
        f.next = body.layout.get(position + 1).copied();
        let insts = &body.blocks[*block].insts;
        for (idx, &inst) in insts.iter().enumerate() {
            let inst_data = body.insts[inst];
            match inst_data {
                InstData::Iconst { ty, .. } if !is_wide(ty) => continue,
                InstData::Fconst { .. } => continue,
                InstData::Trap => {
                    e.code.extend_from_slice(&[0x0f, 0x0b]);
                    continue;
                }
                InstData::Jump { dest } => {
                    let target = body.block_call(dest);
                    if target.args.is_empty() {
                        if f.next != Some(target.block) {
                            let dest = e.block_offsets[target.block];
                            if dest != u32::MAX {
                                e.code.push(0xe9);
                                let rel = dest as i64 - (e.code.len() as i64 + 4);
                                e.code.extend_from_slice(&(rel as i32).to_le_bytes());
                            } else {
                                e.code.push(0xe9);
                                let at = e.code.len() as u32;
                                e.code.extend_from_slice(&[0; 4]);
                                e.fixups.push((at, target.block));
                            }
                            e.rax = None;
                        }
                        continue;
                    }
                }
                InstData::StackAddr { .. } | InstData::Binary { op: BinaryOp::Iadd, .. } => {
                    let res = body.inst_results(inst)[0];
                    if e.def_stamps[res] == serial {
                        continue;
                    }
                }
                _ => {}
            }
            e.keep = None;
            e.fuse = if matches!(inst_data, InstData::Icmp { .. })
                && let Some(&next) = insts.get(idx + 1)
                && let InstData::Brif { cond, .. } = body.insts[next]
                && f.resolve(cond) == body.inst_results(inst)[0]
            {
                Some(f.slot(body.inst_results(inst)[0]))
            } else {
                None
            };
            e.lone = false;
            f.prepare(e, inst)?;
            f.inst(e, inst)?;
        }
    }
    e.rax = None;
    f.next = None;
    for index in 0..e.pads.len() {
        let call = e.pads[index].1;
        let offset = e.code.len() as u32;
        e.pads[index].0 = offset;
        let target = body.block_call(call).block;
        let exception = body.blocks[target].params[0];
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
        let target = e.block_offsets[block];
        assert!(target != u32::MAX, "branch to a block outside the layout");
        e.patch(at, target);
    }
    Ok(())
}

#[inline]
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
    if function.sig.call_conv == nanorust_ir::CallConv::PreserveMost {
        return unsupported("preserve_most definition");
    }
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
    e.uses.raw[..value_count].fill(0);
    if e.forwarded_stamps.len() < value_count {
        e.forwarded_stamps.resize(value_count, 0);
        e.stack_addr_stamps.resize(value_count, 0);
        e.stack_addr_vals.resize(value_count, (StackSlot::new(0), 0));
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
        e.slot_escaped.clear_to(slot_count);
        e.slot_home.clear();
        e.slot_home.resize(slot_count, u8::MAX);
        e.slot_home_ok.clear_to(slot_count);
        e.slot_home_ok.insert_all();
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
        for param in &body.blocks[*block].params {
            e.shared[*param] = serial;
            e.order.push(*param);
        }
        let block_insts = &body.blocks[*block].insts;
        for (inst_pos_in_block, inst) in block_insts.iter().enumerate() {
            pos += 1;
            let inst_data = body.insts[*inst];
            if let InstData::Iconst { ty, imm } = inst_data
                && !is_wide(ty)
            {
                let res = body.inst_results(*inst)[0];
                e.defs[res] = Def::Const(signed_bits(ty, imm as u64));
                e.def_stamps[res] = serial;
                e.home[res] = here;
                e.born[res] = pos;
                e.uses[res] = 0;
                e.last[res] = pos;
                e.order.push(res);
                continue;
            }
            if let InstData::Fconst { ty, bits } = inst_data {
                let res = body.inst_results(*inst)[0];
                e.defs[res] = Def::Const(signed_bits(ty, bits));
                e.def_stamps[res] = serial;
                e.home[res] = here;
                e.born[res] = pos;
                e.uses[res] = 0;
                e.last[res] = pos;
                e.order.push(res);
                continue;
            }
            match inst_data {
                InstData::Jump { dest } => {
                    let dst = body.block_call(dest).block;
                    e.block_has_pred_stamps[dst] = serial;
                    e.block_succ[block_idx] = dst.index() as u32;
                    let args = body.block_call_args(dest);
                    let params = &body.blocks[dst].params;
                    for (arg, param) in args.iter().zip(params.iter()) {
                        let r_arg = if has_alias { body.resolve(*arg) } else { *arg };
                        e.edge_arg_stamps[r_arg] = serial;
                        e.edge_arg_param.push((r_arg, *param));
                    }
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    for call in [then_dest, else_dest] {
                        let dst = body.block_call(call).block;
                        e.block_has_pred_stamps[dst] = serial;
                        let args = body.block_call_args(call);
                        let params = &body.blocks[dst].params;
                        for (arg, param) in args.iter().zip(params.iter()) {
                            let r_arg = if has_alias { body.resolve(*arg) } else { *arg };
                            e.edge_arg_stamps[r_arg] = serial;
                            e.edge_arg_param.push((r_arg, *param));
                        }
                    }
                }
                InstData::Switch { table, .. } => {
                    let sw = &body.jump_tables[table];
                    e.block_has_pred_stamps[body.block_call(sw.default).block] = serial;
                    for &(_, call) in &sw.cases {
                        e.block_has_pred_stamps[body.block_call(call).block] = serial;
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    has_invoke = true;
                    e.block_has_pred_stamps[body.block_call(normal).block] = serial;
                    e.block_has_pred_stamps[body.block_call(cleanup).block] = serial;
                }
                InstData::Load { addr, .. } | InstData::AtomicLoad { addr, .. } => {
                    let r_addr = if has_alias { body.resolve(addr) } else { addr };
                    e.add_useful[r_addr] = serial;
                }
                InstData::Store { args, .. } => {
                    let r_addr = if has_alias { body.resolve(args[1]) } else { args[1] };
                    e.add_useful[r_addr] = serial;
                    if e.stack_addr_stamps[r_addr] == serial {
                        let r_val = if has_alias { body.resolve(args[0]) } else { args[0] };
                        e.add_useful[r_val] = serial;
                    }
                }
                InstData::AtomicStore { args, .. } => {
                    let r_addr = if has_alias { body.resolve(args[1]) } else { args[1] };
                    e.add_useful[r_addr] = serial;
                }
                InstData::AtomicRmw { args, .. } => {
                    let r_addr = if has_alias { body.resolve(args[0]) } else { args[0] };
                    e.add_useful[r_addr] = serial;
                }
                InstData::AtomicCas { args, .. } => {
                    let r_addr = if has_alias { body.resolve(args[0]) } else { args[0] };
                    e.add_useful[r_addr] = serial;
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
                if e.home[value] != here {
                    e.shared[value] = serial;
                }
                e.last[value] = pos;
                e.uses[value] += 1;
                if has_slots {
                    if e.stack_addr_stamps[value] == serial {
                        let (slot_idx, _) = e.stack_addr_vals[value];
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
                            e.slot_escaped.insert(slot_idx);
                        }
                    }
                    if e.value_home_read_bad_stamps[value] != serial {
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
                                    .is_some_and(|next| matches!(body.insts[*next], InstData::Brif { .. }));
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
                            e.value_home_read_bad_stamps[value] = serial;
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
                e.alias_ok_stamps[*res] = serial;
                if matches!(body.value_type(*res), Type::I64 | Type::Ptr)
                    && matches!(
                        inst_data,
                        InstData::Binary {
                            op: BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul,
                            ..
                        }
                    )
                {
                    e.value_home_write_ok_stamps[*res] = serial;
                }
            }
            if has_slots {
                match inst_data {
                    InstData::Store { flags, offset, args } if !flags.volatile => {
                        let r_addr = if has_alias { body.resolve(args[1]) } else { args[1] };
                        if e.stack_addr_stamps[r_addr] == serial {
                            let (slot_idx, base_off) = e.stack_addr_vals[r_addr];
                            let sp_idx = e.slot_store_pairs.len() as u32;
                            e.slot_store_pairs.push((slot_idx.index() as u32, pos));
                            e.slot_store_next.push(e.slot_store_head[slot_idx]);
                            e.slot_store_head[slot_idx] = sp_idx;
                            let sb_idx = e.slot_store_blocks.len() as u32;
                            e.slot_store_blocks.push((slot_idx.index() as u32, pos, block_idx as u32));
                            e.slot_sblk_next.push(e.slot_sblk_head[slot_idx]);
                            e.slot_sblk_head[slot_idx] = sb_idx;
                            let r_val = if has_alias { body.resolve(args[0]) } else { args[0] };
                            let total_off_opt = i32::try_from(i64::from(base_off) + i64::from(offset)).ok();
                            if matches!(body.value_type(r_val), Type::I64 | Type::Ptr) && total_off_opt == Some(0) {
                                e.slot_accesses[slot_idx] += 1;
                            } else {
                                e.slot_home_ok.remove(slot_idx);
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
                        if e.stack_addr_stamps[r_addr] == serial {
                            let (slot_idx, base_off) = e.stack_addr_vals[r_addr];
                            let lp_idx = e.slot_load_pairs.len() as u32;
                            e.slot_load_pairs.push((slot_idx.index() as u32, pos));
                            e.slot_load_next.push(e.slot_load_head[slot_idx]);
                            e.slot_load_head[slot_idx] = lp_idx;
                            let total_off_opt = i32::try_from(i64::from(base_off) + i64::from(offset)).ok();
                            if matches!(ty, Type::I64 | Type::Ptr) && total_off_opt == Some(0) {
                                e.slot_accesses[slot_idx] += 1;
                            } else {
                                e.slot_home_ok.remove(slot_idx);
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
                InstData::StackAddr { slot: stack, offset } if body.slots[stack].align <= 16 => {
                    e.stacks.push((results[0], stack, offset));
                    e.stack_addr_stamps[results[0]] = serial;
                    e.stack_addr_vals[results[0]] = (stack, offset);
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
                            e.shared[base] = serial;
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
                        e.scale_cand_stamps[results[0]] = serial;
                        e.scale_cand_vals[results[0]] = (r_a, imm as u8);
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
                        e.scale_cand_stamps[results[0]] = serial;
                        e.scale_cand_vals[results[0]] = (idx, shift);
                    }
                    Def::None
                }
                _ => Def::None,
            };
            if def != Def::None {
                e.defs[results[0]] = def;
                e.def_stamps[results[0]] = serial;
            }
            for result in results {
                e.home[*result] = here;
                if is_wide(body.value_type(*result)) {
                    e.shared[*result] = serial;
                }
                e.born[*result] = pos;
                e.uses[*result] = 0;
                e.last[*result] = pos;
                e.order.push(*result);
            }
        }
    }
    for i in (0..e.add_cands.len()).rev() {
        let (res_val, base, small) = e.add_cands[i];
        let self_edge =
            e.edge_arg_stamps[res_val] == serial && e.edge_arg_param.iter().any(|&(arg, param)| arg == res_val && param == base);
        if self_edge || e.add_useful[res_val] == serial {
            e.defs[res_val] = Def::Add(base, small);
            e.def_stamps[res_val] = serial;
            e.shared[base] = serial;
            e.add_useful[base] = serial;
        }
    }
    for i in 0..e.idx_cands.len() {
        let (res_val, r_a, r_b) = e.idx_cands[i];
        if e.uses[res_val] != 1 || e.shared[res_val] == serial || e.add_useful[res_val] != serial {
            continue;
        }
        if !matches!(e.def_of(r_a), Def::None) || !matches!(e.def_of(r_b), Def::None) {
            continue;
        }
        let mut promoted = false;
        if e.scale_cand_stamps[r_b] == serial && e.uses[r_b] == 1 && e.shared[r_b] != serial {
            let (s_idx, shift) = e.scale_cand_vals[r_b];
            if matches!(e.def_of(s_idx), Def::None) {
                e.defs[r_b] = Def::Scaled(s_idx, shift);
                e.def_stamps[r_b] = serial;
                e.defs[res_val] = Def::Indexed(r_a, s_idx, shift, 0);
                e.def_stamps[res_val] = serial;
                e.shared[r_a] = serial;
                e.shared[s_idx] = serial;
                promoted = true;
            }
        }
        if !promoted && e.scale_cand_stamps[r_a] == serial && e.uses[r_a] == 1 && e.shared[r_a] != serial {
            let (s_idx, shift) = e.scale_cand_vals[r_a];
            if matches!(e.def_of(s_idx), Def::None) {
                e.defs[r_a] = Def::Scaled(s_idx, shift);
                e.def_stamps[r_a] = serial;
                e.defs[res_val] = Def::Indexed(r_b, s_idx, shift, 0);
                e.def_stamps[res_val] = serial;
                e.shared[r_b] = serial;
                e.shared[s_idx] = serial;
                promoted = true;
            }
        }
        if !promoted {
            let (base, idx) = if body.value_type(r_b) == Type::Ptr && body.value_type(r_a) != Type::Ptr {
                (r_b, r_a)
            } else {
                (r_a, r_b)
            };
            e.defs[res_val] = Def::Indexed(base, idx, 0, 0);
            e.def_stamps[res_val] = serial;
            e.shared[base] = serial;
            e.shared[idx] = serial;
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
        && e.block_has_pred_stamps[entry_block] != serial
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
            e.block_pos[*block] = bpos as u32;
            for &inst in &body.blocks[*block].insts {
                let safe = match body.insts[inst] {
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
                if let Some(&last_inst) = body.blocks[*block].insts.last() {
                    let mut mark_target = |dest: BlockCall| {
                        let target = body.block_call(dest).block;
                        let tpos = e.block_pos[target] as usize;
                        if tpos <= bpos && tpos < body.layout.len() {
                            has_loop = true;
                            e.in_loop_stamps[tpos..=bpos].fill(serial);
                        }
                    };
                    match body.insts[last_inst] {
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
                for &p in &body.blocks[entry_block].params {
                    if matches!(body.value_type(p), Type::I64 | Type::Ptr) {
                        e.inv_ready_stamps[p] = serial;
                    }
                }
                for (bpos, block) in body.layout.iter().enumerate() {
                    if e.in_loop_stamps[bpos] != serial || hoisted_count >= inv_limit {
                        continue;
                    }
                    for &inst in &body.blocks[*block].insts {
                        if hoisted_count >= inv_limit {
                            break;
                        }
                        let [val] = body.inst_results(inst) else { continue };
                        let val = *val;
                        if !matches!(body.value_type(val), Type::I64 | Type::Ptr) || e.uses[val] == 0 || e.def_stamps[val] == serial {
                            continue;
                        }
                        let is_inv = |v: Value| {
                            let rv = if has_alias { body.resolve(v) } else { v };
                            matches!(e.def_of(rv), Def::Const(_)) || e.inv_ready_stamps[rv] == serial
                        };
                        let hoistable = match body.insts[inst] {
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
                            e.inv_ready_stamps[val] = serial;
                            e.shared[val] = serial;
                            e.hoisted_stamps[inst] = serial;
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
            if e.shared[value] == serial {
                if e.def_stamps[value] != serial {
                    let words = if is_wide(body.value_type(value)) { 2 } else { 1 };
                    globals += words;
                    slots[value] = globals;
                }
                continue;
            }
            let born = e.born[value];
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
            let last = if early { born } else { e.last[value] } as usize;
            e.link[slot as usize] = e.dies[last];
            e.dies[last] = slot;
            slots[value] = -8 * slot;
        }
        e.dies[cursor as usize..stop as usize].fill(0);
        locals_max = locals_max.max(locals);
    }
    for value in &e.order {
        if e.shared[*value] == serial && e.def_stamps[*value] == serial {
            globals += 1;
            slots[*value] = globals;
        }
    }
    if globals > 0 {
        for value in &e.order {
            let slot = &mut slots[*value];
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
        e.defs[value] = Def::Stack(frame.slots[stack].0 + offset);
    }
    if !early && !e.rbp_slots && !has_invoke {
        let mut best: [(u32, StackSlot); 5] = [(0, StackSlot(u32::MAX)); 5];
        for (slot_idx, slot) in body.slots.iter_enumerated() {
            if e.slot_escaped.contains(slot_idx)
                || !e.slot_home_ok.contains(slot_idx)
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
            if score == 0 || slot_idx == StackSlot(u32::MAX) {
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
        let entry_no_pred = e.block_has_pred_stamps[body.entry()] != serial;
        for i in 0..e.load_candidates.len() {
            let (value, slot_idx, total_off, born_pos, load_block, is_head) = e.load_candidates[i];
            if e.slot_escaped.contains(slot_idx) || e.uses[value] == 0 || frame.slots[slot_idx].1 != 0 {
                continue;
            }
            let home_reg = e.slot_home[slot_idx];
            if home_reg < 5 {
                if e.value_home_read_bad_stamps[value] == serial || total_off != 0 {
                    continue;
                }
                let last_pos = e.last[value];
                let target_slot = slot_idx.index() as u32;
                let ok = if e.shared[value] != serial {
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
                    slots[value] = home_disp(home_reg as usize);
                    e.forwarded_stamps[value] = serial;
                    let f_idx = e.slot_fwd_ranges.len() as u32;
                    e.slot_fwd_ranges.push((target_slot, born_pos, last_pos));
                    e.slot_fwd_next.push(e.slot_fwd_head[slot_idx]);
                    e.slot_fwd_head[slot_idx] = f_idx;
                }
                continue;
            }
            if e.shared[value] == serial {
                continue;
            }
            let last_pos = e.last[value];
            let target_slot = slot_idx.index() as u32;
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
                slots[value] = disp;
                e.forwarded_stamps[value] = serial;
                let f_idx = e.slot_fwd_ranges.len() as u32;
                e.slot_fwd_ranges.push((target_slot, born_pos, last_pos));
                e.slot_fwd_next.push(e.slot_fwd_head[slot_idx]);
                e.slot_fwd_head[slot_idx] = f_idx;
            }
        }
        for i in 0..e.store_candidates.len() {
            let (store_inst, val, slot_idx, total_off, store_pos, store_block_serial) = e.store_candidates[i];
            if e.slot_escaped.contains(slot_idx)
                || frame.slots[slot_idx].1 != 0
                || e.uses[val] != 1
                || e.shared[val] == serial
                || e.home[val] != store_block_serial
                || e.def_stamps[val] == serial
                || e.forwarded_stamps[val] == serial
                || e.alias_ok_stamps[val] != serial
            {
                continue;
            }
            let home_reg = e.slot_home[slot_idx];
            if home_reg < 5 && (e.value_home_write_ok_stamps[val] != serial || total_off != 0) {
                continue;
            }
            let def_pos = e.born[val];
            if def_pos >= store_pos {
                continue;
            }
            let target_slot = slot_idx.index() as u32;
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
                slots[val] = hdisp;
                e.no_keep_stamps[val] = serial;
                e.elided_store_stamps[store_inst] = serial;
                let mut chain_start = def_pos;
                if let ValueDef::Result(val_inst, _) = body.values[val].def
                    && let InstData::Binary { op, args: [x, y] } = body.insts[val_inst]
                {
                    let rx = if has_alias { body.resolve(x) } else { x };
                    let ry = if has_alias { body.resolve(y) } else { y };
                    let comm = matches!(
                        op,
                        BinaryOp::Iadd | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
                    );
                    let candidates = if comm { [Some(rx), Some(ry)] } else { [Some(rx), None] };
                    for cand in candidates.into_iter().flatten() {
                        if e.uses[cand] == 1
                            && e.shared[cand] != serial
                            && e.home[cand] == store_block_serial
                            && e.def_stamps[cand] != serial
                            && e.forwarded_stamps[cand] != serial
                            && e.value_home_write_ok_stamps[cand] == serial
                            && e.born[cand] < def_pos
                            && let ValueDef::Result(c_inst, _) = body.values[cand].def
                            && let InstData::Binary { op: c_op, args: [ca, cb] } = body.insts[c_inst]
                        {
                            let rca = if has_alias { body.resolve(ca) } else { ca };
                            let rcb = if has_alias { body.resolve(cb) } else { cb };
                            let c_comm = matches!(
                                c_op,
                                BinaryOp::Iadd | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
                            );
                            let reads_home = slots[rca] == hdisp || (c_comm && slots[rcb] == hdisp);
                            if reads_home {
                                let c_pos = e.born[cand];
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
                                    slots[cand] = hdisp;
                                    e.no_keep_stamps[cand] = serial;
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
                slots[val] = disp;
                e.no_keep_stamps[val] = serial;
                e.elided_store_stamps[store_inst] = serial;
                let a_idx = e.slot_aliased_stores.len() as u32;
                e.slot_aliased_stores.push((target_slot, def_pos, store_pos));
                e.slot_alias_next.push(e.slot_alias_head[slot_idx]);
                e.slot_alias_head[slot_idx] = a_idx;
            }
        }
    }
    let entry = body.entry();
    let params = &body.blocks[entry].params;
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
        e.block_offsets[*block] = e.code.len() as u32;
        f.next = body.layout.get(position + 1).copied();
        let insts = &body.blocks[*block].insts;
        let mut index = 0usize;
        while index < insts.len() {
            let inst = &insts[index];
            let inst_data = body.insts[*inst];
            if matches!(inst_data, InstData::Iconst { ty, .. } if !is_wide(ty)) || matches!(inst_data, InstData::Fconst { .. }) {
                index += 1;
                continue;
            }
            if hoisted_count > 0 && e.hoisted_stamps[*inst] == serial {
                index += 1;
                continue;
            }
            if e.home_count > 0
                && index + 1 < insts.len()
                && !(hoisted_count > 0 && e.hoisted_stamps[insts[index + 1]] == serial)
                && f.try_fuse_load_bin(e, *inst, insts[index + 1], serial)
            {
                index += 2;
                continue;
            }
            let results = body.inst_results(*inst);
            let single = match results {
                [result] => {
                    !is_wide(body.value_type(*result))
                        && (careless || e.uses[*result] == 1 && e.shared[*result] != serial)
                        && e.def_stamps[*result] != serial
                        && e.no_keep_stamps[*result] != serial
                }
                _ => false,
            };
            let cache_dirty = !single
                && e.pinned_inv_count < 4
                && match results {
                    [result] => {
                        matches!(body.value_type(*result), Type::I64 | Type::Ptr)
                            && e.uses[*result] >= 2
                            && e.shared[*result] != serial
                            && e.def_stamps[*result] != serial
                            && e.no_keep_stamps[*result] != serial
                            && e.forwarded_stamps[*result] != serial
                            && !is_home_disp(f.slot(*result))
                            && matches!(
                                body.insts[*inst],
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
            e.fuse = match (body.insts[*inst], insts.get(index + 1).map(|next| body.insts[*next])) {
                (InstData::Icmp { args, .. }, Some(InstData::Brif { cond, .. })) if body.value_type(args[0]) != Type::I128 => {
                    let result = results[0];
                    (f.resolve(cond) == result).then_some(f.slot(result))
                }
                (InstData::Overflow { args, .. }, Some(InstData::Brif { cond, .. })) if body.value_type(args[0]) != Type::I128 => {
                    let flag = results[1];
                    if f.resolve(cond) == flag {
                        lone = careless || e.uses[flag] == 1 && e.shared[flag] != serial;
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
                && e.uses[*result] >= 2
                && e.def_stamps[*result] != serial
                && e.forwarded_stamps[*result] != serial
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
        let exception = body.blocks[target].params[0];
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
        let target = e.block_offsets[block];
        assert!(target != u32::MAX, "branch to a block outside the layout");
        e.patch(at, target);
    }
    Ok(())
}
