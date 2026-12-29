use crate::util::{def_data, def_inst, iconst_of, new_value};
use nanorust_ir::{
    BinaryOp, Block, Body, CastOp, FloatCC, Inst, InstData, Lanes, MemFlags, Type, UnaryOp, Value, ValueDef, VectorOp, VectorShiftOp,
};
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeMap;

const SLOT_TRACK_BYTES_MAX: usize = 256;

fn has_avx512(target_features: u64) -> bool {
    const REQ: u64 = nanorust_ir::features::AVX2
        | nanorust_ir::features::FMA
        | nanorust_ir::features::BMI1
        | nanorust_ir::features::BMI2
        | nanorust_ir::features::LZCNT
        | nanorust_ir::features::POPCNT;
    if (target_features & REQ) != REQ {
        return false;
    }
    #[cfg(target_arch = "x86_64")]
    {
        std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512vl")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

fn has_avx512_ifma(target_features: u64) -> bool {
    if !has_avx512(target_features) {
        return false;
    }
    #[cfg(target_arch = "x86_64")]
    {
        std::arch::is_x86_feature_detected!("avx512ifma")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

struct VecOptScratch {
    defined_in: Vec<u32>,
    touched: Vec<bool>,
    pred_count: Vec<u32>,
    inst_pos: Vec<u32>,
    layout: Vec<Block>,
}

impl VecOptScratch {
    const fn new() -> Self {
        Self {
            defined_in: Vec::new(),
            touched: Vec::new(),
            pred_count: Vec::new(),
            inst_pos: Vec::new(),
            layout: Vec::new(),
        }
    }
}

thread_local! {
    static VECOPT_SCRATCH: std::cell::RefCell<VecOptScratch> = const { std::cell::RefCell::new(VecOptScratch::new()) };
}

fn put_vecopt_scratch(defined_in: Vec<u32>, touched: Vec<bool>) {
    VECOPT_SCRATCH.with(|c| {
        let mut s = c.borrow_mut();
        s.defined_in = defined_in;
        s.touched = touched;
    });
}

fn fill_defined_in(body: &Body, defined_in: &mut Vec<u32>) {
    defined_in.clear();
    defined_in.resize(body.values.len(), u32::MAX);
    for &block in &body.layout {
        for &param in &body.blocks[block].params {
            defined_in[param.index()] = block.0;
        }
        for &inst in &body.blocks[block].insts {
            for &v in body.inst_results(inst) {
                defined_in[v.index()] = block.0;
            }
        }
    }
}

#[derive(Clone, Copy)]
enum LaneSource {
    VecLane { vec: Value, ty: Type, lane: u8 },
    Scalar(Value),
    Const(u128),
}

#[derive(Clone, Copy)]
struct LaneStore {
    offset: usize,
    ty: Type,
    val: Value,
}

#[derive(Clone)]
struct SlotState {
    bytes: Vec<Option<u8>>,
    vec_stores: Vec<(usize, Value)>,
    lane_stores: Vec<LaneStore>,
}

impl SlotState {
    fn new(size: usize) -> Self {
        Self {
            bytes: vec![None; size],
            vec_stores: Vec::new(),
            lane_stores: Vec::new(),
        }
    }

    fn clear(&mut self) {
        self.bytes.fill(None);
        self.vec_stores.clear();
        self.lane_stores.clear();
    }

    fn invalidate(&mut self, start: usize, len: usize) {
        let end = start.saturating_add(len);
        for slot in self.bytes.iter_mut().skip(start).take(len) {
            *slot = None;
        }
        self.vec_stores.retain(|&(off, _)| off + 16 <= start || off >= end);
        self.lane_stores.retain(|entry| {
            let entry_end = entry.offset + entry.ty.bytes() as usize;
            entry_end <= start || entry.offset >= end
        });
    }

    fn write_const(&mut self, start: usize, bytes: &[u8]) {
        self.invalidate(start, bytes.len());
        if start + bytes.len() <= self.bytes.len() {
            for (dst, &byte) in self.bytes[start..start + bytes.len()].iter_mut().zip(bytes) {
                *dst = Some(byte);
            }
        }
    }

    fn read_const_v128(&self, start: usize) -> Option<u128> {
        if start + 16 > self.bytes.len() {
            return None;
        }
        let mut raw = [0u8; 16];
        for (dst, src) in raw.iter_mut().zip(&self.bytes[start..start + 16]) {
            *dst = (*src)?;
        }
        Some(u128::from_le_bytes(raw))
    }

    fn read_const_int(&self, start: usize, size: usize) -> Option<u128> {
        if start + size > self.bytes.len() || size > 16 {
            return None;
        }
        let mut raw = [0u8; 16];
        for (dst, src) in raw.iter_mut().take(size).zip(&self.bytes[start..start + size]) {
            *dst = (*src)?;
        }
        Some(u128::from_le_bytes(raw))
    }

    fn find_vec_at(&self, off: usize, lane_size: usize) -> Option<(Value, u8)> {
        for &(base, vec) in &self.vec_stores {
            if off >= base && off + lane_size <= base + 16 && (off - base).is_multiple_of(lane_size) {
                return Some((vec, ((off - base) / lane_size) as u8));
            }
        }
        None
    }

    fn find_lane_store(&self, off: usize, ty: Type) -> Option<Value> {
        self.lane_stores
            .iter()
            .find(|entry| entry.offset == off && entry.ty == ty)
            .map(|entry| entry.val)
    }
}

fn has_v128_mem(body: &Body) -> bool {
    for block in &body.layout {
        for &inst in &body.blocks[*block].insts {
            match body.insts[inst] {
                InstData::Load { ty: Type::V128, .. } => return true,
                InstData::Store { args, .. } if body.value_type(args[0]) == Type::V128 => return true,
                _ => {}
            }
        }
    }
    false
}

fn resolve_slot_addr(body: &Body, addr: Value, offset: i32) -> Option<(usize, usize)> {
    let mut cur = body.resolve(addr);
    let mut total = i64::from(offset);
    for _ in 0..8 {
        match def_data(body, cur) {
            Some(InstData::StackAddr { slot, offset: base }) => {
                total = total.checked_add(i64::from(base))?;
                return usize::try_from(total).ok().map(|off| (slot.0 as usize, off));
            }
            Some(InstData::Binary { op: BinaryOp::Iadd, args }) => {
                if let Some(k) = iconst_of(body, args[1]) {
                    total = total.checked_add(Type::Ptr.sign_extend(k) as i64)?;
                    cur = body.resolve(args[0]);
                } else {
                    let k = iconst_of(body, args[0])?;
                    total = total.checked_add(Type::Ptr.sign_extend(k) as i64)?;
                    cur = body.resolve(args[1]);
                }
            }
            _ => return None,
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ShiftAmt {
    Const(u128),
    Val(Value),
}

fn resolve_amt(body: &Body, sources: &[Option<LaneSource>], val: Value) -> ShiftAmt {
    let val = body.resolve(val);
    if let Some(k) = iconst_of(body, val) {
        return ShiftAmt::Const(k);
    }
    if let Some(source) = sources.get(val.index()).copied().flatten() {
        match source {
            LaneSource::Const(k) => return ShiftAmt::Const(k),
            LaneSource::Scalar(v) => {
                let v = body.resolve(v);
                if let Some(k) = iconst_of(body, v) {
                    return ShiftAmt::Const(k);
                }
                return ShiftAmt::Val(v);
            }
            LaneSource::VecLane { .. } => {}
        }
    }
    ShiftAmt::Val(val)
}

fn match_vector_shift(
    body: &Body,
    state: &SlotState,
    off: usize,
    sources: &[Option<LaneSource>],
) -> Option<(VectorShiftOp, Lanes, Value, ShiftAmt)> {
    for lanes in [Lanes::I32x4, Lanes::I16x8, Lanes::I64x2, Lanes::I8x16] {
        let count = lanes.count() as usize;
        let lane_ty = lanes.lane();
        let lane_bytes = lane_ty.bytes() as usize;
        let mut expected_op: Option<VectorShiftOp> = None;
        let mut expected_vec: Option<Value> = None;
        let mut expected_amt: Option<ShiftAmt> = None;
        let mut ok = true;
        for lane in 0..count {
            let Some(val) = state.find_lane_store(off + lane * lane_bytes, lane_ty) else {
                ok = false;
                break;
            };
            let Some(InstData::Binary { op, args }) = def_data(body, val) else {
                ok = false;
                break;
            };
            let vop = match op {
                BinaryOp::Ishl => VectorShiftOp::Shl,
                BinaryOp::Ushr => VectorShiftOp::ShrU,
                BinaryOp::Sshr => VectorShiftOp::ShrS,
                _ => {
                    ok = false;
                    break;
                }
            };
            if !vop.legal(lanes) {
                ok = false;
                break;
            }
            let x = body.resolve(args[0]);
            let Some(LaneSource::VecLane { vec, ty, lane: src_lane }) = sources.get(x.index()).copied().flatten() else {
                ok = false;
                break;
            };
            if ty != lane_ty || usize::from(src_lane) != lane {
                ok = false;
                break;
            }
            let amt = resolve_amt(body, sources, args[1]);
            match expected_op {
                None => expected_op = Some(vop),
                Some(prev) if prev != vop => {
                    ok = false;
                    break;
                }
                _ => {}
            }
            match expected_vec {
                None => expected_vec = Some(vec),
                Some(prev) if prev != vec => {
                    ok = false;
                    break;
                }
                _ => {}
            }
            match expected_amt {
                None => expected_amt = Some(amt),
                Some(prev) if prev != amt => {
                    ok = false;
                    break;
                }
                _ => {}
            }
        }
        if ok && let (Some(op), Some(vec), Some(amt)) = (expected_op, expected_vec, expected_amt) {
            return Some((op, lanes, vec, amt));
        }
    }
    None
}

fn match_vector_binop(
    body: &Body,
    state: &SlotState,
    off: usize,
    sources: &[Option<LaneSource>],
) -> Option<(VectorOp, Lanes, Value, Value)> {
    for lanes in [Lanes::I32x4, Lanes::I16x8, Lanes::I64x2, Lanes::I8x16] {
        let count = lanes.count() as usize;
        let lane_ty = lanes.lane();
        let lane_bytes = lane_ty.bytes() as usize;
        let mut expected_op: Option<VectorOp> = None;
        let mut expected_a: Option<Value> = None;
        let mut expected_b: Option<Value> = None;
        let mut ok = true;
        for lane in 0..count {
            let Some(val) = state.find_lane_store(off + lane * lane_bytes, lane_ty) else {
                ok = false;
                break;
            };
            let Some(InstData::Binary { op, args }) = def_data(body, val) else {
                ok = false;
                break;
            };
            let vop = match op {
                BinaryOp::Iadd => VectorOp::Add,
                BinaryOp::Isub => VectorOp::Sub,
                BinaryOp::Band => VectorOp::And,
                BinaryOp::Bor => VectorOp::Or,
                BinaryOp::Bxor => VectorOp::Xor,
                _ => {
                    ok = false;
                    break;
                }
            };
            if !vop.legal(lanes) {
                ok = false;
                break;
            }
            let x = body.resolve(args[0]);
            let y = body.resolve(args[1]);
            let (Some(LaneSource::VecLane { vec: va, ty: ta, lane: la }), Some(LaneSource::VecLane { vec: vb, ty: tb, lane: lb })) =
                (sources.get(x.index()).copied().flatten(), sources.get(y.index()).copied().flatten())
            else {
                ok = false;
                break;
            };
            if ta != lane_ty || tb != lane_ty || usize::from(la) != lane || usize::from(lb) != lane {
                ok = false;
                break;
            }
            match expected_op {
                None => expected_op = Some(vop),
                Some(prev) if prev != vop => {
                    ok = false;
                    break;
                }
                _ => {}
            }
            match expected_a {
                None => expected_a = Some(va),
                Some(prev) if prev != va => {
                    ok = false;
                    break;
                }
                _ => {}
            }
            match expected_b {
                None => expected_b = Some(vb),
                Some(prev) if prev != vb => {
                    ok = false;
                    break;
                }
                _ => {}
            }
        }
        if ok && let (Some(op), Some(va), Some(vb)) = (expected_op, expected_a, expected_b) {
            return Some((op, lanes, va, vb));
        }
    }
    None
}

fn emit_inst(body: &mut Body, out: &mut Vec<Inst>, ty: Type, data: InstData) -> Value {
    new_value(body, out, data, ty)
}

fn combine_zero_check_branches(body: &mut Body) -> bool {
    if body.layout.len() < 3 {
        return false;
    }
    let mut changed = false;
    let mut pred_count = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().pred_count));
    let mut layout_buf = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().layout));
    loop {
        pred_count.clear();
        pred_count.resize(body.blocks.len(), 0);
        for &b in &body.layout {
            let Some(term) = body.terminator(b) else { continue };
            match body.insts[term] {
                InstData::Jump { dest } => pred_count[body.block_call(dest).block.index()] += 1,
                InstData::Brif { then_dest, else_dest, .. } => {
                    pred_count[body.block_call(then_dest).block.index()] += 1;
                    pred_count[body.block_call(else_dest).block.index()] += 1;
                }
                InstData::Switch { table, .. } => {
                    let data = &body.jump_tables[table];
                    pred_count[body.block_call(data.default).block.index()] += 1;
                    for &(_, dest) in &data.cases {
                        pred_count[body.block_call(dest).block.index()] += 1;
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    pred_count[body.block_call(normal).block.index()] += 1;
                    pred_count[body.block_call(cleanup).block.index()] += 1;
                }
                _ => {}
            }
        }
        let mut step = false;
        layout_buf.clear();
        layout_buf.extend_from_slice(&body.layout);
        for &b in &layout_buf {
            let Some(term) = body.terminator(b) else { continue };
            let InstData::Brif {
                cond: c1,
                then_dest: fail1,
                else_dest: next_call,
            } = body.insts[term]
            else {
                continue;
            };
            let next_data = body.block_call(next_call);
            let next = next_data.block;
            if next == b
                || pred_count[next.index()] != 1
                || !body.block_call_args(next_call).is_empty()
                || !body.blocks[next].params.is_empty()
                || body.blocks[next].insts.len() != 1
            {
                continue;
            }
            let next_term = body.blocks[next].insts[0];
            let InstData::Brif {
                cond: c2,
                then_dest: fail2,
                else_dest: next2,
            } = body.insts[next_term]
            else {
                continue;
            };
            let f1 = body.block_call(fail1);
            let f2 = body.block_call(fail2);
            if f1.block != f2.block {
                continue;
            }
            let a1: Vec<Value> = body.block_call_args(fail1).iter().map(|&v| body.resolve(v)).collect();
            let a2: Vec<Value> = body.block_call_args(fail2).iter().map(|&v| body.resolve(v)).collect();
            if a1 != a2 {
                continue;
            }
            let c1r = body.resolve(c1);
            let c2r = body.resolve(c2);
            let ty = body.value_type(c1r);
            if ty != body.value_type(c2r) || !matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64) {
                continue;
            }
            body.blocks[b].insts.pop();
            let or_inst = body.append_inst(
                b,
                InstData::Binary {
                    op: BinaryOp::Bor,
                    args: [c1r, c2r],
                },
                &[ty],
            );
            let combined = body.inst_results(or_inst)[0];
            body.insts[term] = InstData::Brif {
                cond: combined,
                then_dest: fail1,
                else_dest: next2,
            };
            body.blocks[b].insts.push(term);
            body.blocks[next].insts.clear();
            body.layout.retain(|&blk| blk != next);
            step = true;
            changed = true;
            break;
        }
        if !step {
            break;
        }
    }
    VECOPT_SCRATCH.with(|c| {
        let mut s = c.borrow_mut();
        s.pred_count = pred_count;
        s.layout = layout_buf;
    });
    changed
}

pub fn run(body: &mut Body) -> bool {
    run_with_noalias(body, &[])
}

pub fn run_with_noalias(body: &mut Body, noalias: &[Option<u32>]) -> bool {
    let mut changed = combine_zero_check_branches(body);
    if run_fp_slp(body, noalias) {
        changed = true;
    }
    if body.slots.is_empty() || !has_v128_mem(body) {
        return changed;
    }
    let slot_sizes: Vec<usize> = body
        .slots
        .iter()
        .map(|slot| (slot.size as usize).min(SLOT_TRACK_BYTES_MAX))
        .collect();
    let mut states: Vec<SlotState> = slot_sizes.iter().map(|&sz| SlotState::new(sz)).collect();
    let mut sources: Vec<Option<LaneSource>> = vec![None; body.values.len()];

    for block in body.layout.clone() {
        for state in &mut states {
            state.clear();
        }
        let insts = std::mem::take(&mut body.blocks[block].insts);
        let mut out: Vec<Inst> = Vec::with_capacity(insts.len());
        for inst in insts {
            let data = body.insts[inst];
            match data {
                InstData::Store { flags, offset, args } if !flags.volatile => {
                    let val = body.resolve(args[0]);
                    let ty = body.value_type(val);
                    if let Some((slot, off)) = resolve_slot_addr(body, args[1], offset)
                        && slot < states.len()
                        && off < slot_sizes[slot]
                    {
                        let state = &mut states[slot];
                        let size = ty.bytes() as usize;
                        if let Some(imm) = iconst_of(body, val)
                            && size <= 16
                        {
                            let raw = imm.to_le_bytes();
                            state.write_const(off, &raw[..size]);
                        } else if ty == Type::V128 {
                            state.invalidate(off, 16);
                            if let Some(InstData::Splat { lanes, arg }) = def_data(body, val)
                                && let Some(k) = iconst_of(body, arg)
                            {
                                let lb = lanes.lane().bytes() as usize;
                                let raw = k.to_le_bytes();
                                let mut full = [0u8; 16];
                                for chunk in full.chunks_exact_mut(lb) {
                                    chunk.copy_from_slice(&raw[..lb]);
                                }
                                state.write_const(off, &full);
                            }
                            state.vec_stores.push((off, val));
                        } else {
                            state.invalidate(off, size);
                            if matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64) {
                                state.lane_stores.push(LaneStore { offset: off, ty, val });
                            }
                        }
                    } else {
                        for state in &mut states {
                            state.clear();
                        }
                    }
                    out.push(inst);
                }
                InstData::Memset { args } => {
                    if let Some((slot, off)) = resolve_slot_addr(body, args[0], 0)
                        && let (Some(byte), Some(len)) = (iconst_of(body, args[1]), iconst_of(body, args[2]))
                        && slot < states.len()
                        && len <= SLOT_TRACK_BYTES_MAX as u128
                        && off + len as usize <= slot_sizes[slot]
                    {
                        let fill = vec![byte as u8; len as usize];
                        states[slot].write_const(off, &fill);
                    } else {
                        for state in &mut states {
                            state.clear();
                        }
                    }
                    out.push(inst);
                }
                InstData::Load { ty, flags, offset, addr } if !flags.volatile => {
                    let result = body.inst_results(inst)[0];
                    if result.index() >= sources.len() {
                        sources.resize(result.index() + 1, None);
                    }
                    let mut rewritten = false;
                    if let Some((slot, off)) = resolve_slot_addr(body, addr, offset)
                        && slot < states.len()
                    {
                        if ty == Type::V128 {
                            if let Some(bits) = states[slot].read_const_v128(off) {
                                body.insts[inst] = InstData::Iconst { ty: Type::V128, imm: bits };
                                changed = true;
                                rewritten = true;
                            } else if let Some((op, lanes, vec, amt)) = match_vector_shift(body, &states[slot], off, &sources) {
                                let lane_bits = u128::from(lanes.lane().bits());
                                let amt_val = match amt {
                                    ShiftAmt::Const(k) => {
                                        let masked = k & (lane_bits - 1);
                                        emit_inst(
                                            body,
                                            &mut out,
                                            Type::I32,
                                            InstData::Iconst {
                                                ty: Type::I32,
                                                imm: masked,
                                            },
                                        )
                                    }
                                    ShiftAmt::Val(v) => {
                                        let vty = body.value_type(v);
                                        let mask = emit_inst(
                                            body,
                                            &mut out,
                                            vty,
                                            InstData::Iconst {
                                                ty: vty,
                                                imm: lane_bits - 1,
                                            },
                                        );
                                        emit_inst(
                                            body,
                                            &mut out,
                                            vty,
                                            InstData::Binary {
                                                op: BinaryOp::Band,
                                                args: [v, mask],
                                            },
                                        )
                                    }
                                };
                                body.insts[inst] = InstData::VectorShift {
                                    op,
                                    lanes,
                                    args: [vec, amt_val],
                                };
                                changed = true;
                                rewritten = true;
                            } else if let Some((op, lanes, va, vb)) = match_vector_binop(body, &states[slot], off, &sources) {
                                body.insts[inst] = InstData::Vector { op, lanes, args: [va, vb] };
                                changed = true;
                                rewritten = true;
                            }
                        } else if ty.is_int() && ty != Type::Ptr {
                            let size = ty.bytes() as usize;
                            if let Some(k) = states[slot].read_const_int(off, size) {
                                sources[result.index()] = Some(LaneSource::Const(k & ty.mask()));
                            } else if let Some((vec, lane)) = states[slot].find_vec_at(off, size) {
                                if let Some(InstData::Splat { lanes, arg }) = def_data(body, vec)
                                    && lanes.lane() == ty
                                {
                                    sources[result.index()] = Some(LaneSource::Scalar(arg));
                                } else {
                                    sources[result.index()] = Some(LaneSource::VecLane { vec, ty, lane });
                                }
                            }
                        }
                    }
                    let _ = rewritten;
                    out.push(inst);
                }
                InstData::Store { .. }
                | InstData::Memcpy { .. }
                | InstData::Memmove { .. }
                | InstData::Call { .. }
                | InstData::TailCall { .. }
                | InstData::Invoke { .. }
                | InstData::AtomicLoad { .. }
                | InstData::AtomicStore { .. }
                | InstData::AtomicRmw { .. }
                | InstData::AtomicCas { .. }
                | InstData::Fence { .. } => {
                    for state in &mut states {
                        state.clear();
                    }
                    out.push(inst);
                }
                _ => out.push(inst),
            }
        }
        body.blocks[block].insts = out;
    }
    changed
}

const VEC_LOOPS_MAX: usize = 4;

#[derive(Clone, Copy)]
enum VecAddr {
    PtrIv,
    Indexed { base: Value, elem_bytes: u32 },
}

#[derive(Clone, Copy)]
enum ReduceOp {
    Bin(nanorust_ir::BinaryOp),
    MinMax(nanorust_ir::IntCC),
}

enum VecKind {
    Reduce { op: ReduceOp, vec_op: VectorOp, lanes: Lanes },
    ByteCount { needle: Value, acc_ty: Type },
}

struct VecLoopPlan {
    header: Block,
    entry_call: nanorust_ir::BlockCall,
    exit_call: nanorust_ir::BlockCall,
    iv_index: usize,
    acc_index: usize,
    iv_ty: Type,
    limit: Value,
    is_ne: bool,
    post_test: bool,
    iv_next: Value,
    acc_next: Value,
    addr: VecAddr,
    load_offset: i32,
    kind: VecKind,
}

fn invert_vec_cc(cc: nanorust_ir::IntCC) -> nanorust_ir::IntCC {
    use nanorust_ir::IntCC;
    match cc {
        IntCC::Eq => IntCC::Ne,
        IntCC::Ne => IntCC::Eq,
        IntCC::Slt => IntCC::Sge,
        IntCC::Sle => IntCC::Sgt,
        IntCC::Sgt => IntCC::Sle,
        IntCC::Sge => IntCC::Slt,
        IntCC::Ult => IntCC::Uge,
        IntCC::Ule => IntCC::Ugt,
        IntCC::Ugt => IntCC::Ule,
        IntCC::Uge => IntCC::Ult,
    }
}

fn lanes_for_int(ty: Type) -> Option<Lanes> {
    match ty {
        Type::I8 => Some(Lanes::I8x16),
        Type::I16 => Some(Lanes::I16x8),
        Type::I32 => Some(Lanes::I32x4),
        Type::I64 => Some(Lanes::I64x2),
        _ => None,
    }
}

fn vec_op_for_reduce(op: nanorust_ir::BinaryOp) -> Option<VectorOp> {
    match op {
        nanorust_ir::BinaryOp::Iadd => Some(VectorOp::Add),
        nanorust_ir::BinaryOp::Bxor => Some(VectorOp::Xor),
        nanorust_ir::BinaryOp::Bor => Some(VectorOp::Or),
        nanorust_ir::BinaryOp::Band => Some(VectorOp::And),
        _ => None,
    }
}

fn match_minmax_reduce(body: &Body, acc: Value, loaded: Value, acc_next: Value, lanes: Lanes) -> Option<(nanorust_ir::IntCC, VectorOp)> {
    use nanorust_ir::IntCC;
    let Some(InstData::Select { args: [cond, t, f] }) = def_data(body, acc_next) else {
        return None;
    };
    if !((t == acc && f == loaded) || (t == loaded && f == acc)) {
        return None;
    }
    let Some(InstData::Icmp {
        cond: mut cc,
        args: [x, y],
    }) = def_data(body, cond)
    else {
        return None;
    };
    if x == f && y == t {
        cc = invert_vec_cc(cc);
    } else if !(x == t && y == f) {
        return None;
    }
    match (cc, lanes) {
        (IntCC::Ugt | IntCC::Uge, Lanes::I8x16) => Some((IntCC::Ugt, VectorOp::MaxU)),
        (IntCC::Ult | IntCC::Ule, Lanes::I8x16) => Some((IntCC::Ult, VectorOp::MinU)),
        (IntCC::Sgt | IntCC::Sge, Lanes::I16x8) => Some((IntCC::Sgt, VectorOp::MaxS)),
        (IntCC::Slt | IntCC::Sle, Lanes::I16x8) => Some((IntCC::Slt, VectorOp::MinS)),
        _ => None,
    }
}

fn unwrap_zext_iv(body: &Body, val: Value, iv: Value) -> bool {
    if val == iv {
        return true;
    }
    match def_data(body, val) {
        Some(InstData::Cast {
            op: nanorust_ir::CastOp::Zext,
            arg,
            ..
        }) => arg == iv,
        Some(InstData::Cast {
            op: nanorust_ir::CastOp::Bitcast,
            arg,
            ..
        }) => body.value_type(arg) == Type::I64 && unwrap_zext_iv(body, arg, iv),
        _ => false,
    }
}

fn match_scaled_iv(body: &Body, val: Value, iv: Value, elem_bytes: u32) -> bool {
    let mut val = body.resolve(val);
    if let Some(InstData::Cast {
        op: nanorust_ir::CastOp::Bitcast,
        to: Type::Ptr,
        arg,
    }) = def_data(body, val)
    {
        val = body.resolve(arg);
    }
    if elem_bytes == 1 {
        return unwrap_zext_iv(body, val, iv);
    }
    match def_data(body, val) {
        Some(InstData::Binary {
            op: nanorust_ir::BinaryOp::Imul,
            args: [a, b],
        }) => {
            (unwrap_zext_iv(body, a, iv) && iconst_of(body, b) == Some(u128::from(elem_bytes)))
                || (unwrap_zext_iv(body, b, iv) && iconst_of(body, a) == Some(u128::from(elem_bytes)))
        }
        Some(InstData::Binary {
            op: nanorust_ir::BinaryOp::Ishl,
            args: [a, b],
        }) => {
            elem_bytes.is_power_of_two()
                && unwrap_zext_iv(body, a, iv)
                && iconst_of(body, b) == Some(u128::from(elem_bytes.trailing_zeros()))
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn match_vec_addr(
    body: &Body,
    cfg: &crate::cfg::Cfg,
    defined_in: &[u32],
    header: Block,
    latch: Block,
    addr: Value,
    iv: Value,
    iv_ty: Type,
    step: u128,
    elem_bytes: u32,
) -> Option<VecAddr> {
    if iv_ty == Type::Ptr && addr == iv && step == u128::from(elem_bytes) {
        return Some(VecAddr::PtrIv);
    }
    if !matches!(iv_ty, Type::I32 | Type::I64) || step != 1 {
        return None;
    }
    let Some(InstData::Binary {
        op: nanorust_ir::BinaryOp::Iadd,
        args: [a, b],
    }) = def_data(body, addr)
    else {
        return None;
    };
    let try_pair = |base: Value, off: Value| -> Option<VecAddr> {
        if body.value_type(base) != Type::Ptr {
            return None;
        }
        let def_b = defined_in.get(base.index()).copied().unwrap_or(u32::MAX);
        if def_b == header.0 || def_b == latch.0 {
            return None;
        }
        if def_b != u32::MAX && !cfg.dominates(Block(def_b), header) {
            return None;
        }
        if match_scaled_iv(body, off, iv, elem_bytes) {
            Some(VecAddr::Indexed { base, elem_bytes })
        } else {
            None
        }
    };
    try_pair(a, b).or_else(|| try_pair(b, a))
}

#[allow(clippy::too_many_arguments)]
fn match_byte_count(
    body: &Body,
    cfg: &crate::cfg::Cfg,
    defined_in: &[u32],
    header: Block,
    latch: Block,
    acc: Value,
    acc_next: Value,
    loaded: Value,
) -> Option<Value> {
    let acc_ty = body.value_type(acc);
    if !matches!(acc_ty, Type::I32 | Type::I64) {
        return None;
    }
    let eq_needle = |cmp_v: Value| -> Option<Value> {
        let Some(InstData::Icmp {
            cond: nanorust_ir::IntCC::Eq,
            args: [a, b],
        }) = def_data(body, cmp_v)
        else {
            return None;
        };
        let needle = if a == loaded {
            b
        } else if b == loaded {
            a
        } else {
            return None;
        };
        if body.value_type(needle) != Type::I8 {
            return None;
        }
        let def_b = defined_in.get(needle.index()).copied().unwrap_or(u32::MAX);
        if def_b == header.0 || def_b == latch.0 {
            return None;
        }
        if def_b != u32::MAX && !cfg.dominates(Block(def_b), header) {
            return None;
        }
        Some(needle)
    };
    match def_data(body, acc_next) {
        Some(InstData::Binary {
            op: nanorust_ir::BinaryOp::Iadd,
            args: [a, b],
        }) => {
            let inc = if a == acc {
                b
            } else if b == acc {
                a
            } else {
                return None;
            };
            if let Some(InstData::Cast {
                op: nanorust_ir::CastOp::Zext,
                to,
                arg,
            }) = def_data(body, inc)
                && to == acc_ty
            {
                return eq_needle(arg);
            }
            None
        }
        Some(InstData::Select {
            args: [cond, t_val, f_val],
        }) if f_val == acc => {
            if let Some(InstData::Binary {
                op: nanorust_ir::BinaryOp::Iadd,
                args: [a, b],
            }) = def_data(body, t_val)
                && ((a == acc && iconst_of(body, b) == Some(1)) || (b == acc && iconst_of(body, a) == Some(1)))
            {
                return eq_needle(cond);
            }
            None
        }
        _ => None,
    }
}

fn emit_vec_addr(body: &mut Body, blk: Block, addr: &VecAddr, iv: Value, iv_ty: Type) -> Value {
    match *addr {
        VecAddr::PtrIv => iv,
        VecAddr::Indexed { base, elem_bytes } => {
            let wide = if iv_ty == Type::I64 {
                iv
            } else {
                let z = body.append_inst(
                    blk,
                    InstData::Cast {
                        op: nanorust_ir::CastOp::Zext,
                        to: Type::I64,
                        arg: iv,
                    },
                    &[Type::I64],
                );
                body.inst_results(z)[0]
            };
            let byte_off = if elem_bytes == 1 {
                wide
            } else {
                let sh = body.append_inst(
                    blk,
                    InstData::Iconst {
                        ty: Type::I64,
                        imm: u128::from(elem_bytes.trailing_zeros()),
                    },
                    &[Type::I64],
                );
                let sh = body.inst_results(sh)[0];
                let s = body.append_inst(
                    blk,
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Ishl,
                        args: [wide, sh],
                    },
                    &[Type::I64],
                );
                body.inst_results(s)[0]
            };
            let ptr_off = body.append_inst(
                blk,
                InstData::Cast {
                    op: nanorust_ir::CastOp::Bitcast,
                    to: Type::Ptr,
                    arg: byte_off,
                },
                &[Type::Ptr],
            );
            let ptr_off = body.inst_results(ptr_off)[0];
            let p = body.append_inst(
                blk,
                InstData::Binary {
                    op: nanorust_ir::BinaryOp::Iadd,
                    args: [base, ptr_off],
                },
                &[Type::Ptr],
            );
            body.inst_results(p)[0]
        }
    }
}

fn apply_vec_loop(body: &mut Body, plan: &VecLoopPlan) {
    use nanorust_ir::{BinaryOp, IntCC, MemFlags, UnaryOp};
    let hdr_params = body.blocks[plan.header].params.clone();
    let param_types: Vec<Type> = hdr_params.iter().map(|&p| body.value_type(p)).collect();
    let init_args = body.block_call_args(plan.entry_call).to_vec();
    let exit_block = body.block_call(plan.exit_call).block;
    let exit_args = body.block_call_args(plan.exit_call).to_vec();
    let guard = body.make_block();
    let check_v = body.make_block();
    let vloop = body.make_block();
    let mut guard_params = Vec::with_capacity(2);
    for &ty in &param_types {
        guard_params.push(body.append_block_param(guard, ty));
    }
    let guard_iv = guard_params[plan.iv_index];
    let guard_acc = guard_params[plan.acc_index];
    let c_any = body.append_inst(
        guard,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [guard_iv, plan.limit],
        },
        &[Type::I8],
    );
    let c_any = body.inst_results(c_any)[0];
    let guard_else = if plan.is_ne || plan.post_test {
        body.make_block_call(plan.header, &guard_params)
    } else {
        let subst: Vec<Value> = exit_args
            .iter()
            .map(|&v| hdr_params.iter().position(|&p| p == v).map_or(v, |i| guard_params[i]))
            .collect();
        body.make_block_call(exit_block, &subst)
    };
    let to_check = body.make_block_call(check_v, &[]);
    body.append_inst(
        guard,
        InstData::Brif {
            cond: c_any,
            then_dest: to_check,
            else_dest: guard_else,
        },
        &[],
    );
    let vec_step: u128 = match plan.addr {
        VecAddr::PtrIv => 16,
        VecAddr::Indexed { elem_bytes, .. } => u128::from(16 / elem_bytes),
    };
    let rem = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [plan.limit, guard_iv],
        },
        &[plan.iv_ty],
    );
    let rem = body.inst_results(rem)[0];
    let step_val = body.append_inst(
        check_v,
        InstData::Iconst {
            ty: plan.iv_ty,
            imm: vec_step,
        },
        &[plan.iv_ty],
    );
    let step_val = body.inst_results(step_val)[0];
    let c_vec = body.append_inst(
        check_v,
        InstData::Icmp {
            cond: IntCC::Uge,
            args: [rem, step_val],
        },
        &[Type::I8],
    );
    let c_vec = body.inst_results(c_vec)[0];
    let limit_v = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [plan.limit, step_val],
        },
        &[plan.iv_ty],
    );
    let limit_v = body.inst_results(limit_v)[0];
    let to_scalar = body.make_block_call(plan.header, &guard_params);
    let at = body.layout.iter().position(|&b| b == plan.header).expect("header in layout");
    match plan.kind {
        VecKind::Reduce { op, vec_op, lanes } => {
            let reduce_blk = body.make_block();
            let id_vec = match op {
                ReduceOp::MinMax(_) => {
                    let sp = body.append_inst(check_v, InstData::Splat { lanes, arg: guard_acc }, &[Type::V128]);
                    body.inst_results(sp)[0]
                }
                ReduceOp::Bin(bin_op) => {
                    let id_imm = if bin_op == BinaryOp::Band { u128::MAX } else { 0u128 };
                    let ic = body.append_inst(
                        check_v,
                        InstData::Iconst {
                            ty: Type::V128,
                            imm: id_imm,
                        },
                        &[Type::V128],
                    );
                    body.inst_results(ic)[0]
                }
            };
            let to_vloop = body.make_block_call(vloop, &[guard_iv, id_vec]);
            body.append_inst(
                check_v,
                InstData::Brif {
                    cond: c_vec,
                    then_dest: to_vloop,
                    else_dest: to_scalar,
                },
                &[],
            );
            let v_iv = body.append_block_param(vloop, plan.iv_ty);
            let v_acc = body.append_block_param(vloop, Type::V128);
            let v_addr = emit_vec_addr(body, vloop, &plan.addr, v_iv, plan.iv_ty);
            let v_ld = body.append_inst(
                vloop,
                InstData::Load {
                    ty: Type::V128,
                    flags: MemFlags::aligned(1),
                    offset: plan.load_offset,
                    addr: v_addr,
                },
                &[Type::V128],
            );
            let v_ld = body.inst_results(v_ld)[0];
            let v_acc_next = body.append_inst(
                vloop,
                InstData::Vector {
                    op: vec_op,
                    lanes,
                    args: [v_acc, v_ld],
                },
                &[Type::V128],
            );
            let v_acc_next = body.inst_results(v_acc_next)[0];
            let v_iv_next = body.append_inst(
                vloop,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [v_iv, step_val],
                },
                &[plan.iv_ty],
            );
            let v_iv_next = body.inst_results(v_iv_next)[0];
            let c_more = body.append_inst(
                vloop,
                InstData::Icmp {
                    cond: IntCC::Ule,
                    args: [v_iv_next, limit_v],
                },
                &[Type::I8],
            );
            let c_more = body.inst_results(c_more)[0];
            let back = body.make_block_call(vloop, &[v_iv_next, v_acc_next]);
            let to_red = body.make_block_call(reduce_blk, &[v_iv_next, v_acc_next]);
            body.append_inst(
                vloop,
                InstData::Brif {
                    cond: c_more,
                    then_dest: back,
                    else_dest: to_red,
                },
                &[],
            );
            let r_iv = body.append_block_param(reduce_blk, plan.iv_ty);
            let r_vec = body.append_block_param(reduce_blk, Type::V128);
            let mut s_acc = guard_acc;
            let elem_ty = lanes.lane();
            for lane in 0..lanes.count() {
                let el = body.append_inst(
                    reduce_blk,
                    InstData::ExtractLane {
                        lanes,
                        lane: lane as u8,
                        arg: r_vec,
                    },
                    &[elem_ty],
                );
                let el = body.inst_results(el)[0];
                s_acc = match op {
                    ReduceOp::Bin(bin_op) => {
                        let comb = body.append_inst(
                            reduce_blk,
                            InstData::Binary {
                                op: bin_op,
                                args: [s_acc, el],
                            },
                            &[elem_ty],
                        );
                        body.inst_results(comb)[0]
                    }
                    ReduceOp::MinMax(cc) => {
                        let cmp = body.append_inst(
                            reduce_blk,
                            InstData::Icmp {
                                cond: cc,
                                args: [s_acc, el],
                            },
                            &[Type::I8],
                        );
                        let cmp_v = body.inst_results(cmp)[0];
                        let sel = body.append_inst(reduce_blk, InstData::Select { args: [cmp_v, s_acc, el] }, &[elem_ty]);
                        body.inst_results(sel)[0]
                    }
                };
            }
            let mut tail_args = [r_iv; 2];
            tail_args[plan.iv_index] = r_iv;
            tail_args[plan.acc_index] = s_acc;
            let to_tail = body.make_block_call(plan.header, &tail_args);
            if plan.post_test {
                let c_done = body.append_inst(
                    reduce_blk,
                    InstData::Icmp {
                        cond: IntCC::Uge,
                        args: [r_iv, plan.limit],
                    },
                    &[Type::I8],
                );
                let c_done = body.inst_results(c_done)[0];
                let subst: Vec<Value> = exit_args
                    .iter()
                    .map(|&v| {
                        if v == plan.acc_next {
                            s_acc
                        } else if v == plan.iv_next {
                            r_iv
                        } else {
                            v
                        }
                    })
                    .collect();
                let to_exit = body.make_block_call(exit_block, &subst);
                body.append_inst(
                    reduce_blk,
                    InstData::Brif {
                        cond: c_done,
                        then_dest: to_exit,
                        else_dest: to_tail,
                    },
                    &[],
                );
            } else {
                body.append_inst(reduce_blk, InstData::Jump { dest: to_tail }, &[]);
            }
            crate::util::set_call(body, plan.entry_call, guard, &init_args);
            body.layout.insert(at, reduce_blk);
            body.layout.insert(at, vloop);
            body.layout.insert(at, check_v);
            body.layout.insert(at, guard);
        }
        VecKind::ByteCount { needle, acc_ty } => {
            let splat = body.append_inst(
                check_v,
                InstData::Splat {
                    lanes: Lanes::I8x16,
                    arg: needle,
                },
                &[Type::V128],
            );
            let splat = body.inst_results(splat)[0];
            let to_vloop = body.make_block_call(vloop, &[guard_iv, guard_acc]);
            body.append_inst(
                check_v,
                InstData::Brif {
                    cond: c_vec,
                    then_dest: to_vloop,
                    else_dest: to_scalar,
                },
                &[],
            );
            let v_iv = body.append_block_param(vloop, plan.iv_ty);
            let v_acc = body.append_block_param(vloop, acc_ty);
            let v_addr = emit_vec_addr(body, vloop, &plan.addr, v_iv, plan.iv_ty);
            let v_ld = body.append_inst(
                vloop,
                InstData::Load {
                    ty: Type::V128,
                    flags: MemFlags::aligned(1),
                    offset: plan.load_offset,
                    addr: v_addr,
                },
                &[Type::V128],
            );
            let v_ld = body.inst_results(v_ld)[0];
            let veq = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [v_ld, splat],
                },
                &[Type::V128],
            );
            let veq = body.inst_results(veq)[0];
            let mask = body.append_inst(
                vloop,
                InstData::Movemask {
                    lanes: Lanes::I8x16,
                    arg: veq,
                },
                &[Type::I32],
            );
            let mask = body.inst_results(mask)[0];
            let pop = body.append_inst(
                vloop,
                InstData::Unary {
                    op: UnaryOp::Popcnt,
                    arg: mask,
                },
                &[Type::I32],
            );
            let pop = body.inst_results(pop)[0];
            let pop_wide = if acc_ty == Type::I64 {
                let z = body.append_inst(
                    vloop,
                    InstData::Cast {
                        op: nanorust_ir::CastOp::Zext,
                        to: Type::I64,
                        arg: pop,
                    },
                    &[Type::I64],
                );
                body.inst_results(z)[0]
            } else {
                pop
            };
            let v_acc_next = body.append_inst(
                vloop,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [v_acc, pop_wide],
                },
                &[acc_ty],
            );
            let v_acc_next = body.inst_results(v_acc_next)[0];
            let v_iv_next = body.append_inst(
                vloop,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [v_iv, step_val],
                },
                &[plan.iv_ty],
            );
            let v_iv_next = body.inst_results(v_iv_next)[0];
            let c_more = body.append_inst(
                vloop,
                InstData::Icmp {
                    cond: IntCC::Ule,
                    args: [v_iv_next, limit_v],
                },
                &[Type::I8],
            );
            let c_more = body.inst_results(c_more)[0];
            let back = body.make_block_call(vloop, &[v_iv_next, v_acc_next]);
            if plan.post_test {
                let after_blk = body.make_block();
                let a_iv = body.append_block_param(after_blk, plan.iv_ty);
                let a_acc = body.append_block_param(after_blk, acc_ty);
                let to_after = body.make_block_call(after_blk, &[v_iv_next, v_acc_next]);
                body.append_inst(
                    vloop,
                    InstData::Brif {
                        cond: c_more,
                        then_dest: back,
                        else_dest: to_after,
                    },
                    &[],
                );
                let c_done = body.append_inst(
                    after_blk,
                    InstData::Icmp {
                        cond: IntCC::Uge,
                        args: [a_iv, plan.limit],
                    },
                    &[Type::I8],
                );
                let c_done = body.inst_results(c_done)[0];
                let subst: Vec<Value> = exit_args
                    .iter()
                    .map(|&v| {
                        if v == plan.acc_next {
                            a_acc
                        } else if v == plan.iv_next {
                            a_iv
                        } else {
                            v
                        }
                    })
                    .collect();
                let to_exit = body.make_block_call(exit_block, &subst);
                let mut tail_args = [a_iv; 2];
                tail_args[plan.iv_index] = a_iv;
                tail_args[plan.acc_index] = a_acc;
                let to_tail = body.make_block_call(plan.header, &tail_args);
                body.append_inst(
                    after_blk,
                    InstData::Brif {
                        cond: c_done,
                        then_dest: to_exit,
                        else_dest: to_tail,
                    },
                    &[],
                );
                crate::util::set_call(body, plan.entry_call, guard, &init_args);
                body.layout.insert(at, after_blk);
                body.layout.insert(at, vloop);
                body.layout.insert(at, check_v);
                body.layout.insert(at, guard);
            } else {
                let mut tail_args = [v_iv_next; 2];
                tail_args[plan.iv_index] = v_iv_next;
                tail_args[plan.acc_index] = v_acc_next;
                let to_tail = body.make_block_call(plan.header, &tail_args);
                body.append_inst(
                    vloop,
                    InstData::Brif {
                        cond: c_more,
                        then_dest: back,
                        else_dest: to_tail,
                    },
                    &[],
                );
                crate::util::set_call(body, plan.entry_call, guard, &init_args);
                body.layout.insert(at, vloop);
                body.layout.insert(at, check_v);
                body.layout.insert(at, guard);
            }
        }
    }
}

fn known_trip_count(body: &Body, iv_init: Value, limit: Value, iv_ty: Type, step: u128, is_ne: bool) -> Option<u128> {
    if step == 0 {
        return None;
    }
    if let (Some(init), Some(lim)) = (iconst_of(body, iv_init), iconst_of(body, limit)) {
        let mask = iv_ty.mask();
        let init_m = init & mask;
        let lim_m = lim & mask;
        if !is_ne && init_m >= lim_m {
            return Some(0);
        }
        let diff = lim_m.wrapping_sub(init_m) & mask;
        if is_ne && !diff.is_multiple_of(step) {
            return None;
        }
        let trips = if diff == 0 { 0 } else { (diff - 1) / step + 1 };
        return Some(trips);
    }
    let (r_init, o_init) = crate::alias::root_of(body, iv_init, 0);
    let (r_lim, o_lim) = crate::alias::root_of(body, limit, 0);
    if r_init == r_lim && o_lim >= o_init {
        let diff = (o_lim - o_init) as u128;
        if is_ne && !diff.is_multiple_of(step) {
            return None;
        }
        let trips = if diff == 0 { 0 } else { (diff - 1) / step + 1 };
        return Some(trips);
    }
    None
}

fn vectorize_fixed_zero_check(body: &mut Body) -> bool {
    use nanorust_ir::{BlockCall, CastOp, IntCC, MemFlags};
    let mut changed = false;
    loop {
        let mut preds: Vec<Vec<(Block, BlockCall)>> = vec![Vec::new(); body.blocks.len()];
        for &b in &body.layout {
            let Some(term) = body.terminator(b) else { continue };
            match body.insts[term] {
                InstData::Jump { dest } => preds[body.block_call(dest).block.index()].push((b, dest)),
                InstData::Brif { then_dest, else_dest, .. } => {
                    preds[body.block_call(then_dest).block.index()].push((b, then_dest));
                    preds[body.block_call(else_dest).block.index()].push((b, else_dest));
                }
                InstData::Switch { table, .. } => {
                    let data = &body.jump_tables[table];
                    preds[body.block_call(data.default).block.index()].push((b, data.default));
                    for &(_, dest) in &data.cases {
                        preds[body.block_call(dest).block.index()].push((b, dest));
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    preds[body.block_call(normal).block.index()].push((b, normal));
                    preds[body.block_call(cleanup).block.index()].push((b, cleanup));
                }
                _ => {}
            }
        }
        let mut found: Option<(Block, Value, u64, BlockCall, BlockCall)> = None;
        for &hdr in &body.layout {
            if body.blocks[hdr].params.len() != 1 || preds[hdr.index()].len() != 2 {
                continue;
            }
            let p = body.blocks[hdr].params[0];
            if body.value_type(p) != Type::Ptr {
                continue;
            }
            let Some(hdr_term) = body.terminator(hdr) else { continue };
            let mut check_blk = hdr;
            let mut extra_chk: Option<Block> = None;
            if let InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } = body.insts[hdr_term]
            {
                let cr = body.resolve(cond);
                let td = body.block_call(then_dest).block;
                let ed = body.block_call(else_dest).block;
                let is_unreach = |blk: Block| {
                    let ins = &body.blocks[blk].insts;
                    ins.len() == 1 && matches!(body.insts[ins[0]], InstData::Unreachable)
                };
                if (cr == p
                    || matches!(def_data(body, cr), Some(InstData::Icmp { cond: IntCC::Ne, args: [a, b] }) if body.resolve(a) == p && iconst_of(body, b) == Some(0)))
                    && is_unreach(ed)
                    && body.block_call_args(then_dest).is_empty()
                    && preds[td.index()].len() == 1
                {
                    check_blk = td;
                    extra_chk = Some(td);
                }
            }
            let pure_block = |blk: Block| -> bool {
                body.blocks[blk].insts.iter().all(|&i| {
                    matches!(
                        body.insts[i],
                        InstData::Iconst { .. }
                            | InstData::Fconst { .. }
                            | InstData::StackAddr { .. }
                            | InstData::DataAddr { .. }
                            | InstData::Binary { .. }
                            | InstData::Unary { .. }
                            | InstData::Cast { .. }
                            | InstData::Icmp { .. }
                            | InstData::Select { .. }
                            | InstData::Brif { .. }
                            | InstData::Jump { .. }
                    )
                })
            };
            if !pure_block(hdr) || !pure_block(check_blk) {
                continue;
            }
            let Some(chk_term) = body.terminator(check_blk) else { continue };
            let InstData::Brif {
                cond: eq_cond,
                then_dest,
                else_dest,
            } = body.insts[chk_term]
            else {
                continue;
            };
            let Some(InstData::Icmp { cond: cc, args: [ca, cb] }) = def_data(body, eq_cond) else {
                continue;
            };
            let (ca, cb) = (body.resolve(ca), body.resolve(cb));
            let end_val = if ca == p {
                cb
            } else if cb == p {
                ca
            } else {
                continue;
            };
            let (all_zero_dest, body_call) = match cc {
                IntCC::Eq => (then_dest, else_dest),
                IntCC::Ne => (else_dest, then_dest),
                _ => continue,
            };
            if !body.block_call_args(body_call).is_empty() {
                continue;
            }
            let body_blk = body.block_call(body_call).block;
            if body_blk == hdr || body_blk == check_blk || preds[body_blk.index()].len() != 1 {
                continue;
            }
            let mut load_val: Option<Value> = None;
            let mut next_ptr: Option<Value> = None;
            let mut body_ok = true;
            for &i in &body.blocks[body_blk].insts {
                match body.insts[i] {
                    InstData::Iconst { .. } | InstData::Cast { .. } | InstData::Icmp { .. } | InstData::Brif { .. } => {}
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [a, b],
                    } => {
                        let (a, b) = (body.resolve(a), body.resolve(b));
                        if (a == p && iconst_of(body, b) == Some(1)) || (b == p && iconst_of(body, a) == Some(1)) {
                            next_ptr = Some(body.inst_results(i)[0]);
                        }
                    }
                    InstData::Load {
                        ty: Type::I8,
                        offset: 0,
                        addr,
                        flags,
                    } if !flags.volatile && body.resolve(addr) == p => {
                        if load_val.is_some() {
                            body_ok = false;
                            break;
                        }
                        load_val = Some(body.inst_results(i)[0]);
                    }
                    _ => {
                        body_ok = false;
                        break;
                    }
                }
            }
            let (Some(lv), Some(np)) = (load_val, next_ptr) else { continue };
            if !body_ok {
                continue;
            }
            let Some(body_term) = body.terminator(body_blk) else { continue };
            let InstData::Brif {
                cond: zc,
                then_dest: bt,
                else_dest: be,
            } = body.insts[body_term]
            else {
                continue;
            };
            let zcr = body.resolve(zc);
            let (cont_call, non_zero_dest) = if zcr == lv {
                (be, bt)
            } else if let Some(InstData::Icmp { cond: zcc, args: [za, zb] }) = def_data(body, zcr) {
                let (za, zb) = (body.resolve(za), body.resolve(zb));
                let is_cmp_zero = (za == lv && iconst_of(body, zb) == Some(0)) || (zb == lv && iconst_of(body, za) == Some(0));
                if !is_cmp_zero {
                    continue;
                }
                match zcc {
                    IntCC::Eq => (bt, be),
                    IntCC::Ne => (be, bt),
                    _ => continue,
                }
            } else {
                continue;
            };
            if body.block_call(cont_call).block != hdr {
                continue;
            }
            let cargs = body.block_call_args(cont_call);
            if cargs.len() != 1 || body.resolve(cargs[0]) != np {
                continue;
            }
            let mut start_val: Option<Value> = None;
            for &(pb, pc) in &preds[hdr.index()] {
                if pb != body_blk {
                    let pa = body.block_call_args(pc);
                    if pa.len() == 1 {
                        start_val = Some(body.resolve(pa[0]));
                    }
                }
            }
            let Some(start) = start_val else { continue };
            let Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [ea, eb],
            }) = def_data(body, end_val)
            else {
                continue;
            };
            let (ea, eb) = (body.resolve(ea), body.resolve(eb));
            let len = if ea == start {
                iconst_of(body, eb)
            } else if eb == start {
                iconst_of(body, ea)
            } else {
                None
            };
            let Some(n) = len.filter(|&n| (2..=64).contains(&n)).map(|n| n as u64) else {
                continue;
            };
            let deref_ok = match def_data(body, start) {
                Some(InstData::StackAddr { slot, offset }) => {
                    offset >= 0 && u64::from(offset as u32) + n <= u64::from(body.slots[slot].size)
                }
                _ => false,
            };
            if !deref_ok {
                continue;
            }
            let mut loop_defs: Vec<Value> = Vec::new();
            for blk in [Some(hdr), Some(body_blk), extra_chk].into_iter().flatten() {
                for &param in &body.blocks[blk].params {
                    loop_defs.push(body.resolve(param));
                }
                for &i in &body.blocks[blk].insts {
                    for &r in body.inst_results(i) {
                        loop_defs.push(body.resolve(r));
                    }
                }
            }
            let mut p_escaped = body
                .block_call_args(all_zero_dest)
                .iter()
                .chain(body.block_call_args(non_zero_dest).iter())
                .any(|&u| loop_defs.contains(&body.resolve(u)));
            for &b in &body.layout {
                if b == hdr || b == body_blk || Some(b) == extra_chk {
                    continue;
                }
                for &i in &body.blocks[b].insts {
                    body.for_each_arg(i, |u| {
                        if loop_defs.contains(&body.resolve(u)) {
                            p_escaped = true;
                        }
                    });
                }
            }
            if p_escaped {
                continue;
            }
            found = Some((hdr, start, n, all_zero_dest, non_zero_dest));
            break;
        }
        let Some((hdr, start, n, all_zero_dest, non_zero_dest)) = found else {
            break;
        };
        body.blocks[hdr].insts.clear();
        let acc_ty = if n >= 8 {
            Type::I64
        } else if n >= 4 {
            Type::I32
        } else if n >= 2 {
            Type::I16
        } else {
            Type::I8
        };
        let mut off = 0u64;
        let mut acc: Option<Value> = None;
        while off < n {
            let rem = n - off;
            let (lty, step) = if rem >= 8 {
                (Type::I64, 8u64)
            } else if rem >= 4 {
                (Type::I32, 4u64)
            } else if rem >= 2 {
                (Type::I16, 2u64)
            } else {
                (Type::I8, 1u64)
            };
            let ld = body.append_inst(
                hdr,
                InstData::Load {
                    ty: lty,
                    offset: off as i32,
                    addr: start,
                    flags: MemFlags::aligned(1),
                },
                &[lty],
            );
            let mut v = body.inst_results(ld)[0];
            if lty != acc_ty {
                let z = body.append_inst(
                    hdr,
                    InstData::Cast {
                        op: CastOp::Zext,
                        to: acc_ty,
                        arg: v,
                    },
                    &[acc_ty],
                );
                v = body.inst_results(z)[0];
            }
            acc = Some(match acc {
                None => v,
                Some(prev) => {
                    let or_i = body.append_inst(
                        hdr,
                        InstData::Binary {
                            op: BinaryOp::Bor,
                            args: [prev, v],
                        },
                        &[acc_ty],
                    );
                    body.inst_results(or_i)[0]
                }
            });
            off += step;
        }
        let combined = acc.unwrap();
        body.append_inst(
            hdr,
            InstData::Brif {
                cond: combined,
                then_dest: non_zero_dest,
                else_dest: all_zero_dest,
            },
            &[],
        );
        changed = true;
    }
    changed
}

pub fn vectorize_loops_with_module(
    module: &nanorust_ir::Module,
    func: nanorust_ir::FuncId,
    body: &mut Body,
    noalias: &[Option<u32>],
) -> (bool, bool) {
    let target_features = module.func(func).target_features;
    vectorize_loops_inner(Some(module), target_features, body, noalias)
}

fn vectorize_loops_inner(
    module: Option<&nanorust_ir::Module>,
    target_features: u64,
    body: &mut Body,
    noalias: &[Option<u32>],
) -> (bool, bool) {
    use nanorust_ir::{BinaryOp, IntCC};
    if body.layout.len() < 2 || body.layout.len() > 256 {
        return (false, false);
    }
    let hoisted = hoist_loop_guards(body);
    if vectorize_fixed_zero_check(body) {
        return (true, true);
    }
    if vectorize_byte_class_count_loops(body, target_features) {
        return (true, true);
    }
    if vectorize_elementwise_loops(body, noalias, target_features) {
        return (true, true);
    }
    if vectorize_multi_store_loops(module, body, noalias, target_features) {
        return (true, true);
    }
    if vectorize_ifma_radix52_loops(body, noalias, target_features) {
        return (true, true);
    }
    if vectorize_multi_acc_loops(module, target_features, body) {
        return (true, false);
    }
    if hoisted {
        return (true, false);
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let mut defined_in = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().defined_in));
    let mut touched = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().touched));
    fill_defined_in(body, &mut defined_in);
    touched.clear();
    touched.resize(body.blocks.len(), false);
    let mut plans: Vec<VecLoopPlan> = Vec::new();
    for &header in &cfg.rpo {
        if plans.len() >= VEC_LOOPS_MAX || touched[header.index()] {
            break;
        }
        if body.blocks[header].catch || body.blocks[header].cold {
            continue;
        }
        let hdr_params = &body.blocks[header].params;
        if hdr_params.len() != 2 {
            continue;
        }
        let preds = cfg.preds(header);
        if preds.len() != 2 {
            continue;
        }
        let (pre, latch) = if cfg.dominates(header, preds[0]) && !cfg.dominates(header, preds[1]) {
            (preds[1], preds[0])
        } else if cfg.dominates(header, preds[1]) && !cfg.dominates(header, preds[0]) {
            (preds[0], preds[1])
        } else {
            continue;
        };
        if pre == header || pre == latch {
            continue;
        }
        let post_test = latch == header;
        if !post_test && (cfg.preds(latch).len() != 1 || cfg.preds(latch)[0] != header) {
            continue;
        }
        let Some(pre_term) = body.terminator(pre) else {
            continue;
        };
        if matches!(body.insts[pre_term], InstData::Invoke { .. }) {
            continue;
        }
        let mut entry_call = None;
        let mut entry_count = 0usize;
        crate::cfg::for_each_successor(body, pre_term, |call| {
            if body.block_call(call).block == header {
                entry_call = Some(call);
                entry_count += 1;
            }
        });
        let (Some(entry_call), 1) = (entry_call, entry_count) else {
            continue;
        };
        let Some(hdr_term) = body.terminator(header) else {
            continue;
        };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[hdr_term]
        else {
            continue;
        };
        let (enter_on_true, exit_call, latch_dest) = if post_test {
            if body.block_call(then_dest).block == header && body.block_call(else_dest).block != header {
                (true, else_dest, then_dest)
            } else if body.block_call(else_dest).block == header && body.block_call(then_dest).block != header {
                (false, then_dest, else_dest)
            } else {
                continue;
            }
        } else {
            let Some(latch_term) = body.terminator(latch) else {
                continue;
            };
            let InstData::Jump { dest: back } = body.insts[latch_term] else {
                continue;
            };
            if body.block_call(back).block != header {
                continue;
            }
            if body.block_call(then_dest).block == latch && body.block_call(else_dest).block != latch {
                (true, else_dest, back)
            } else if body.block_call(else_dest).block == latch && body.block_call(then_dest).block != latch {
                (false, then_dest, back)
            } else {
                continue;
            }
        };
        let exit_block = body.block_call(exit_call).block;
        if exit_block == header || exit_block == latch {
            continue;
        }
        let latch_args = body.block_call_args(latch_dest);
        if latch_args.len() != 2 {
            continue;
        }
        if !post_test {
            let hdr_insts = &body.blocks[header].insts;
            if !hdr_insts[..hdr_insts.len() - 1]
                .iter()
                .all(|&i| crate::util::is_pure(&body.insts[i]))
            {
                continue;
            }
        }
        let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) else {
            continue;
        };
        let enter_cc = if enter_on_true { cc } else { invert_vec_cc(cc) };
        let (iv_index, limit, is_ne) = if post_test {
            let (cmp_iv_next, limit, is_ne) = match enter_cc {
                IntCC::Ult => (args[0], args[1], false),
                IntCC::Ugt => (args[1], args[0], false),
                IntCC::Ne => {
                    if latch_args.contains(&args[0]) {
                        (args[0], args[1], true)
                    } else if latch_args.contains(&args[1]) {
                        (args[1], args[0], true)
                    } else {
                        continue;
                    }
                }
                _ => continue,
            };
            let Some(idx) = latch_args.iter().position(|&v| v == cmp_iv_next) else {
                continue;
            };
            (idx, limit, is_ne)
        } else {
            let (iv, limit, is_ne) = match enter_cc {
                IntCC::Ult => (args[0], args[1], false),
                IntCC::Ugt => (args[1], args[0], false),
                IntCC::Ne => {
                    if hdr_params.contains(&args[0]) {
                        (args[0], args[1], true)
                    } else if hdr_params.contains(&args[1]) {
                        (args[1], args[0], true)
                    } else {
                        continue;
                    }
                }
                _ => continue,
            };
            let Some(idx) = hdr_params.iter().position(|&p| p == iv) else {
                continue;
            };
            (idx, limit, is_ne)
        };
        let iv = hdr_params[iv_index];
        let acc_index = 1 - iv_index;
        let acc = hdr_params[acc_index];
        let iv_ty = body.value_type(iv);
        if !matches!(iv_ty, Type::I32 | Type::I64 | Type::Ptr) {
            continue;
        }
        let limit_blk = defined_in.get(limit.index()).copied().unwrap_or(u32::MAX);
        if limit_blk == header.0 || limit_blk == latch.0 {
            continue;
        }
        if limit_blk != u32::MAX && !cfg.dominates(Block(limit_blk), header) {
            continue;
        }
        let iv_next = latch_args[iv_index];
        let acc_next = latch_args[acc_index];
        let step = match def_data(body, iv_next) {
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            }) => {
                if a == iv {
                    iconst_of(body, b)
                } else if b == iv {
                    iconst_of(body, a)
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(step) = step else {
            continue;
        };
        let latch_insts = &body.blocks[latch].insts;
        if latch_insts.len() < 2 || latch_insts.len() > 16 {
            continue;
        }
        let mut load_info: Option<(Inst, Type, i32, Value)> = None;
        let mut body_ok = true;
        for &inst in &latch_insts[..latch_insts.len() - 1] {
            let data = body.insts[inst];
            match data {
                InstData::Load { ty, flags, offset, addr } if !flags.volatile => {
                    if load_info.is_some() {
                        body_ok = false;
                        break;
                    }
                    load_info = Some((inst, ty, offset, addr));
                }
                _ if crate::util::is_pure(&data) => {}
                _ => {
                    body_ok = false;
                    break;
                }
            }
        }
        let Some((load_inst, elem_ty, load_offset, load_addr)) = load_info else {
            continue;
        };
        if !body_ok {
            continue;
        }
        if post_test {
            let mut bad_exit_arg = false;
            for &v in body.block_call_args(exit_call) {
                if defined_in.get(v.index()).copied() == Some(header.0) && v != acc_next && v != iv_next {
                    bad_exit_arg = true;
                }
            }
            if bad_exit_arg {
                continue;
            }
        } else {
            let mut hdr_inst_res_used = false;
            for &inst in latch_insts {
                body.for_each_arg(inst, |v| {
                    if defined_in.get(v.index()).copied() == Some(header.0) && !hdr_params.contains(&v) {
                        hdr_inst_res_used = true;
                    }
                });
            }
            for &v in body.block_call_args(exit_call) {
                if defined_in.get(v.index()).copied() == Some(header.0) && !hdr_params.contains(&v) {
                    hdr_inst_res_used = true;
                }
            }
            if hdr_inst_res_used {
                continue;
            }
        }
        let mut escapes = false;
        for &other in &body.layout {
            if other == header || other == latch {
                continue;
            }
            for &inst in &body.blocks[other].insts {
                body.for_each_arg(inst, |v| {
                    let d = defined_in.get(v.index()).copied().unwrap_or(u32::MAX);
                    if d == header.0 || d == latch.0 {
                        escapes = true;
                    }
                });
            }
        }
        if escapes {
            continue;
        }
        let Some(vec_addr) = match_vec_addr(body, &cfg, &defined_in, header, latch, load_addr, iv, iv_ty, step, elem_ty.bytes()) else {
            continue;
        };
        let loaded = body.inst_results(load_inst)[0];
        let acc_ty = body.value_type(acc);
        let kind = if acc_ty == elem_ty
            && let Some(lanes) = lanes_for_int(elem_ty)
            && let Some(InstData::Binary { op, args: [a, b] }) = def_data(body, acc_next)
            && ((a == acc && b == loaded) || (b == acc && a == loaded))
            && let Some(vec_op) = vec_op_for_reduce(op)
        {
            VecKind::Reduce {
                op: ReduceOp::Bin(op),
                vec_op,
                lanes,
            }
        } else if acc_ty == elem_ty
            && let Some(lanes) = lanes_for_int(elem_ty)
            && let Some((cc, vec_op)) = match_minmax_reduce(body, acc, loaded, acc_next, lanes)
        {
            VecKind::Reduce {
                op: ReduceOp::MinMax(cc),
                vec_op,
                lanes,
            }
        } else if elem_ty == Type::I8
            && let Some(needle) = match_byte_count(body, &cfg, &defined_in, header, latch, acc, acc_next, loaded)
        {
            VecKind::ByteCount { needle, acc_ty }
        } else {
            continue;
        };
        let iv_init = body.block_call_args(entry_call)[iv_index];
        let lanes = u128::from(16 / elem_ty.bytes());
        if let Some(trips) = known_trip_count(body, iv_init, limit, iv_ty, step, is_ne)
            && trips < lanes * 2
        {
            continue;
        }
        touched[header.index()] = true;
        plans.push(VecLoopPlan {
            header,
            entry_call,
            exit_call,
            iv_index,
            acc_index,
            iv_ty,
            limit,
            is_ne,
            post_test,
            iv_next,
            acc_next,
            addr: vec_addr,
            load_offset,
            kind,
        });
    }
    drop(cfg);
    put_vecopt_scratch(defined_in, touched);
    let mut changed = false;
    for plan in &plans {
        apply_vec_loop(body, plan);
        changed = true;
    }
    if vectorize_byte_scans(module, body, noalias, target_features) {
        changed = true;
    }
    (changed, changed)
}

#[derive(Clone)]
enum BytePred {
    Eq(Value),
    EqConst(u8),
    UleConst(u8),
    UgeConst(u8),
    SltConst(i8),
    SgtConst(i8),
    HighBit,
    AddUle { add: u8, bound: u8 },
    AddUge { add: u8, bound: u8 },
    AndEq { mask: u8, eq: u8 },
    Not(Box<BytePred>),
    Or(Box<BytePred>, Box<BytePred>),
    And(Box<BytePred>, Box<BytePred>),
}

impl BytePred {
    fn cost(&self) -> usize {
        match self {
            BytePred::HighBit => 0,
            BytePred::Eq(_) | BytePred::EqConst(_) | BytePred::SltConst(_) | BytePred::SgtConst(_) => 1,
            BytePred::UleConst(_) | BytePred::UgeConst(_) | BytePred::AndEq { .. } => 2,
            BytePred::AddUle { .. } | BytePred::AddUge { .. } => 3,
            BytePred::Not(a) => 1 + a.cost(),
            BytePred::Or(a, b) | BytePred::And(a, b) => 1 + a.cost() + b.cost(),
        }
    }
}

struct LatchStore {
    addr: Value,
    offset: i32,
    flags: nanorust_ir::MemFlags,
}

#[derive(Clone, Copy)]
enum ScanBound {
    FullLimit,
    StaticCap(u64),
    DynamicCap(Value),
}

struct ByteScanPlan {
    header: Block,
    entry_call: nanorust_ir::BlockCall,
    iv_pos: usize,
    dirty_pos: Option<(usize, Value)>,
    post_test: bool,
    iv_ty: Type,
    limit: Value,
    addr: VecAddr,
    load_offset: i32,
    addr2: Option<(VecAddr, i32)>,
    bound1: ScanBound,
    bound2: Option<ScanBound>,
    stop_pred: BytePred,
    latch_store: Option<LatchStore>,
    direct_return_iv: bool,
}

fn splat_u8_imm(b: u8) -> u128 {
    u128::from_le_bytes([b; 16])
}

fn is_inv_in_set(defined_in: &[u32], in_chain: &[bool], v: Value) -> bool {
    let d = defined_in.get(v.index()).copied().unwrap_or(u32::MAX);
    d == u32::MAX || !in_chain[d as usize]
}

fn match_byte_cmp(
    body: &Body,
    cc: nanorust_ir::IntCC,
    x: Value,
    y: Value,
    byte: Value,
    defined_in: &[u32],
    in_chain: &[bool],
) -> Option<BytePred> {
    use nanorust_ir::IntCC;
    let (cc, lhs, rhs) = if x == byte {
        (cc, x, y)
    } else if y == byte {
        let swapped = match cc {
            IntCC::Eq => IntCC::Eq,
            IntCC::Ne => IntCC::Ne,
            IntCC::Ult => IntCC::Ugt,
            IntCC::Ule => IntCC::Uge,
            IntCC::Ugt => IntCC::Ult,
            IntCC::Uge => IntCC::Ule,
            IntCC::Slt => IntCC::Sgt,
            IntCC::Sle => IntCC::Sge,
            IntCC::Sgt => IntCC::Slt,
            IntCC::Sge => IntCC::Sle,
        };
        (swapped, y, x)
    } else if is_inv_in_set(defined_in, in_chain, y) {
        (cc, x, y)
    } else if is_inv_in_set(defined_in, in_chain, x) {
        let swapped = match cc {
            IntCC::Eq => IntCC::Eq,
            IntCC::Ne => IntCC::Ne,
            IntCC::Ult => IntCC::Ugt,
            IntCC::Ule => IntCC::Uge,
            IntCC::Ugt => IntCC::Ult,
            IntCC::Uge => IntCC::Ule,
            IntCC::Slt => IntCC::Sgt,
            IntCC::Sle => IntCC::Sge,
            IntCC::Sgt => IntCC::Slt,
            IntCC::Sge => IntCC::Sle,
        };
        (swapped, y, x)
    } else {
        return None;
    };
    if !is_inv_in_set(defined_in, in_chain, rhs) || body.value_type(lhs) != Type::I8 || body.value_type(rhs) != Type::I8 {
        return None;
    }
    if lhs == byte {
        if let Some(c_raw) = iconst_of(body, rhs) {
            let c = c_raw as u8;
            let cs = c as i8;
            return match cc {
                IntCC::Eq => Some(BytePred::EqConst(c)),
                IntCC::Ne => Some(BytePred::Not(Box::new(BytePred::EqConst(c)))),
                IntCC::Ult => {
                    if c == 0 {
                        None
                    } else if c == 0x80 {
                        Some(BytePred::Not(Box::new(BytePred::HighBit)))
                    } else {
                        Some(BytePred::UleConst(c - 1))
                    }
                }
                IntCC::Ule => {
                    if c == 0xFF {
                        None
                    } else if c == 0x7F {
                        Some(BytePred::Not(Box::new(BytePred::HighBit)))
                    } else {
                        Some(BytePred::UleConst(c))
                    }
                }
                IntCC::Ugt => {
                    if c == 0xFF {
                        None
                    } else if c == 0x7F {
                        Some(BytePred::HighBit)
                    } else {
                        Some(BytePred::UgeConst(c + 1))
                    }
                }
                IntCC::Uge => {
                    if c == 0 {
                        None
                    } else if c == 0x80 {
                        Some(BytePred::HighBit)
                    } else {
                        Some(BytePred::UgeConst(c))
                    }
                }
                IntCC::Slt => {
                    if cs == 0 {
                        Some(BytePred::HighBit)
                    } else {
                        Some(BytePred::SltConst(cs))
                    }
                }
                IntCC::Sle => {
                    if cs == i8::MAX {
                        None
                    } else if cs == -1 {
                        Some(BytePred::HighBit)
                    } else {
                        Some(BytePred::SltConst(cs + 1))
                    }
                }
                IntCC::Sgt => Some(BytePred::SgtConst(cs)),
                IntCC::Sge => {
                    if cs == i8::MIN {
                        None
                    } else if cs == 0 {
                        Some(BytePred::Not(Box::new(BytePred::HighBit)))
                    } else {
                        Some(BytePred::SgtConst(cs - 1))
                    }
                }
            };
        }
        return match cc {
            IntCC::Eq => Some(BytePred::Eq(rhs)),
            IntCC::Ne => Some(BytePred::Not(Box::new(BytePred::Eq(rhs)))),
            _ => None,
        };
    }
    let rhs_c = iconst_of(body, rhs)? as u8;
    match def_data(body, lhs)? {
        InstData::Binary {
            op: BinaryOp::Band,
            args: [a, b],
        } => {
            let m = if a == byte {
                iconst_of(body, b)? as u8
            } else if b == byte {
                iconst_of(body, a)? as u8
            } else {
                return None;
            };
            if m == 0x80 && rhs_c == 0 {
                return match cc {
                    IntCC::Ne => Some(BytePred::HighBit),
                    IntCC::Eq => Some(BytePred::Not(Box::new(BytePred::HighBit))),
                    _ => None,
                };
            }
            if m == 0x80 && rhs_c == 0x80 {
                return match cc {
                    IntCC::Eq => Some(BytePred::HighBit),
                    IntCC::Ne => Some(BytePred::Not(Box::new(BytePred::HighBit))),
                    _ => None,
                };
            }
            match cc {
                IntCC::Eq => Some(BytePred::AndEq { mask: m, eq: rhs_c }),
                IntCC::Ne => Some(BytePred::Not(Box::new(BytePred::AndEq { mask: m, eq: rhs_c }))),
                _ => None,
            }
        }
        InstData::Binary {
            op: BinaryOp::Iadd | BinaryOp::Isub,
            args: [a, b],
        } => {
            let is_sub = matches!(def_data(body, lhs), Some(InstData::Binary { op: BinaryOp::Isub, .. }));
            let add_k = if a == byte {
                let k = iconst_of(body, b)? as u8;
                if is_sub { k.wrapping_neg() } else { k }
            } else if !is_sub && b == byte {
                iconst_of(body, a)? as u8
            } else {
                return None;
            };
            match cc {
                IntCC::Ule if rhs_c < 0xFF => Some(BytePred::AddUle { add: add_k, bound: rhs_c }),
                IntCC::Ult if rhs_c > 0 => Some(BytePred::AddUle {
                    add: add_k,
                    bound: rhs_c - 1,
                }),
                IntCC::Uge if rhs_c > 0 => Some(BytePred::AddUge { add: add_k, bound: rhs_c }),
                IntCC::Ugt if rhs_c < 0xFF => Some(BytePred::AddUge {
                    add: add_k,
                    bound: rhs_c + 1,
                }),
                _ => None,
            }
        }
        _ => None,
    }
}

fn match_byte_pred(body: &Body, val: Value, byte: Value, defined_in: &[u32], in_chain: &[bool], depth: usize) -> Option<BytePred> {
    if depth == 0 {
        return None;
    }
    match def_data(body, val)? {
        InstData::Icmp { cond, args: [x, y] } => match_byte_cmp(body, cond, x, y, byte, defined_in, in_chain),
        InstData::Binary {
            op: BinaryOp::Bor,
            args: [a, b],
        } => {
            let pa = match_byte_pred(body, a, byte, defined_in, in_chain, depth - 1)?;
            let pb = match_byte_pred(body, b, byte, defined_in, in_chain, depth - 1)?;
            Some(BytePred::Or(Box::new(pa), Box::new(pb)))
        }
        InstData::Binary {
            op: BinaryOp::Band,
            args: [a, b],
        } => {
            let pa = match_byte_pred(body, a, byte, defined_in, in_chain, depth - 1)?;
            let pb = match_byte_pred(body, b, byte, defined_in, in_chain, depth - 1)?;
            Some(BytePred::And(Box::new(pa), Box::new(pb)))
        }
        InstData::Binary {
            op: BinaryOp::Bxor,
            args: [a, b],
        } => {
            let inner = if iconst_of(body, b) == Some(1) {
                a
            } else if iconst_of(body, a) == Some(1) {
                b
            } else {
                return None;
            };
            let p = match_byte_pred(body, inner, byte, defined_in, in_chain, depth - 1)?;
            Some(BytePred::Not(Box::new(p)))
        }
        _ => None,
    }
}

fn emit_byte_pred_mask(body: &mut Body, check_v: Block, vloop: Block, vec_val: Value, pred: &BytePred) -> Value {
    match pred {
        BytePred::Eq(scalar) => {
            let splat = body.append_inst(
                check_v,
                InstData::Splat {
                    lanes: Lanes::I8x16,
                    arg: *scalar,
                },
                &[Type::V128],
            );
            let splat = body.inst_results(splat)[0];
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [vec_val, splat],
                },
                &[Type::V128],
            );
            body.inst_results(cmp)[0]
        }
        BytePred::EqConst(c) => {
            let vc = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*c),
                },
                &[Type::V128],
            );
            let vc = body.inst_results(vc)[0];
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [vec_val, vc],
                },
                &[Type::V128],
            );
            body.inst_results(cmp)[0]
        }
        BytePred::UleConst(k) => {
            let vk = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*k),
                },
                &[Type::V128],
            );
            let vk = body.inst_results(vk)[0];
            let mx = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::MaxU,
                    lanes: Lanes::I8x16,
                    args: [vec_val, vk],
                },
                &[Type::V128],
            );
            let mx = body.inst_results(mx)[0];
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [mx, vk],
                },
                &[Type::V128],
            );
            body.inst_results(cmp)[0]
        }
        BytePred::UgeConst(k) => {
            let vk = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*k),
                },
                &[Type::V128],
            );
            let vk = body.inst_results(vk)[0];
            let mn = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::MinU,
                    lanes: Lanes::I8x16,
                    args: [vec_val, vk],
                },
                &[Type::V128],
            );
            let mn = body.inst_results(mn)[0];
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [mn, vk],
                },
                &[Type::V128],
            );
            body.inst_results(cmp)[0]
        }
        BytePred::SltConst(c) => {
            let vc = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*c as u8),
                },
                &[Type::V128],
            );
            let vc = body.inst_results(vc)[0];
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpGtS,
                    lanes: Lanes::I8x16,
                    args: [vc, vec_val],
                },
                &[Type::V128],
            );
            body.inst_results(cmp)[0]
        }
        BytePred::SgtConst(c) => {
            let vc = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*c as u8),
                },
                &[Type::V128],
            );
            let vc = body.inst_results(vc)[0];
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpGtS,
                    lanes: Lanes::I8x16,
                    args: [vec_val, vc],
                },
                &[Type::V128],
            );
            body.inst_results(cmp)[0]
        }
        BytePred::HighBit => {
            let vz = body.append_inst(check_v, InstData::Iconst { ty: Type::V128, imm: 0 }, &[Type::V128]);
            let vz = body.inst_results(vz)[0];
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpGtS,
                    lanes: Lanes::I8x16,
                    args: [vz, vec_val],
                },
                &[Type::V128],
            );
            body.inst_results(cmp)[0]
        }
        BytePred::AddUle { add, bound } => {
            let va = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*add),
                },
                &[Type::V128],
            );
            let va = body.inst_results(va)[0];
            let vk = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*bound),
                },
                &[Type::V128],
            );
            let vk = body.inst_results(vk)[0];
            let sh = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::Add,
                    lanes: Lanes::I8x16,
                    args: [vec_val, va],
                },
                &[Type::V128],
            );
            let sh = body.inst_results(sh)[0];
            let mx = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::MaxU,
                    lanes: Lanes::I8x16,
                    args: [sh, vk],
                },
                &[Type::V128],
            );
            let mx = body.inst_results(mx)[0];
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [mx, vk],
                },
                &[Type::V128],
            );
            body.inst_results(cmp)[0]
        }
        BytePred::AddUge { add, bound } => {
            let va = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*add),
                },
                &[Type::V128],
            );
            let va = body.inst_results(va)[0];
            let vk = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*bound),
                },
                &[Type::V128],
            );
            let vk = body.inst_results(vk)[0];
            let sh = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::Add,
                    lanes: Lanes::I8x16,
                    args: [vec_val, va],
                },
                &[Type::V128],
            );
            let sh = body.inst_results(sh)[0];
            let mn = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::MinU,
                    lanes: Lanes::I8x16,
                    args: [sh, vk],
                },
                &[Type::V128],
            );
            let mn = body.inst_results(mn)[0];
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [mn, vk],
                },
                &[Type::V128],
            );
            body.inst_results(cmp)[0]
        }
        BytePred::AndEq { mask, eq } => {
            let vm = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*mask),
                },
                &[Type::V128],
            );
            let vm = body.inst_results(vm)[0];
            let ve = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*eq),
                },
                &[Type::V128],
            );
            let ve = body.inst_results(ve)[0];
            let masked = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::And,
                    lanes: Lanes::I8x16,
                    args: [vec_val, vm],
                },
                &[Type::V128],
            );
            let masked = body.inst_results(masked)[0];
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [masked, ve],
                },
                &[Type::V128],
            );
            body.inst_results(cmp)[0]
        }
        BytePred::Not(inner) => {
            let m = emit_byte_pred_mask(body, check_v, vloop, vec_val, inner);
            let ones = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: u128::MAX,
                },
                &[Type::V128],
            );
            let ones = body.inst_results(ones)[0];
            let inv = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::Xor,
                    lanes: Lanes::I8x16,
                    args: [m, ones],
                },
                &[Type::V128],
            );
            body.inst_results(inv)[0]
        }
        BytePred::Or(a, b) => {
            let ma = emit_byte_pred_mask(body, check_v, vloop, vec_val, a);
            let mb = emit_byte_pred_mask(body, check_v, vloop, vec_val, b);
            let out = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::Or,
                    lanes: Lanes::I8x16,
                    args: [ma, mb],
                },
                &[Type::V128],
            );
            body.inst_results(out)[0]
        }
        BytePred::And(a, b) => {
            let ma = emit_byte_pred_mask(body, check_v, vloop, vec_val, a);
            let mb = emit_byte_pred_mask(body, check_v, vloop, vec_val, b);
            let out = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::And,
                    lanes: Lanes::I8x16,
                    args: [ma, mb],
                },
                &[Type::V128],
            );
            body.inst_results(out)[0]
        }
    }
}

fn emit_ptr_for_iv(body: &mut Body, blk: Block, addr: VecAddr, iv: Value, iv_ty: Type, load_offset: i32) -> Value {
    let base_ptr = match addr {
        VecAddr::PtrIv => iv,
        VecAddr::Indexed { base, .. } => {
            let idx64 = if iv_ty == Type::I32 {
                let z = body.append_inst(
                    blk,
                    InstData::Cast {
                        op: nanorust_ir::CastOp::Zext,
                        to: Type::I64,
                        arg: iv,
                    },
                    &[Type::I64],
                );
                body.inst_results(z)[0]
            } else {
                iv
            };
            let idx_ptr = body.append_inst(
                blk,
                InstData::Cast {
                    op: nanorust_ir::CastOp::Bitcast,
                    to: Type::Ptr,
                    arg: idx64,
                },
                &[Type::Ptr],
            );
            let idx_ptr = body.inst_results(idx_ptr)[0];
            let p = body.append_inst(
                blk,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [base, idx_ptr],
                },
                &[Type::Ptr],
            );
            body.inst_results(p)[0]
        }
    };
    if load_offset == 0 {
        base_ptr
    } else {
        let off = body.append_inst(
            blk,
            InstData::Iconst {
                ty: Type::Ptr,
                imm: (load_offset as i64) as u128,
            },
            &[Type::Ptr],
        );
        let off = body.inst_results(off)[0];
        let p = body.append_inst(
            blk,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [base_ptr, off],
            },
            &[Type::Ptr],
        );
        body.inst_results(p)[0]
    }
}

fn make_hdr_args(plan: &ByteScanPlan, guard_params: &[Value], iv_val: Value, dirty_val: Option<Value>) -> Vec<Value> {
    let mut out = guard_params.to_vec();
    out[plan.iv_pos] = iv_val;
    if let (Some((dpos, _)), Some(dv)) = (plan.dirty_pos, dirty_val) {
        out[dpos] = dv;
    }
    out
}

fn emit_clamp_scan_bound(
    body: &mut Body,
    blk: Block,
    iv_ty: Type,
    guard_iv: Value,
    cur_limit: Value,
    cur_ok: Option<Value>,
    bound: ScanBound,
) -> (Value, Option<Value>) {
    use nanorust_ir::{CastOp, IntCC};
    let cap_val = match bound {
        ScanBound::FullLimit => return (cur_limit, cur_ok),
        ScanBound::StaticCap(cap) => {
            if iv_ty == Type::I32 && cap >= u64::from(u32::MAX) {
                return (cur_limit, cur_ok);
            }
            if iv_ty == Type::Ptr {
                let c = body.append_inst(
                    blk,
                    InstData::Iconst {
                        ty: Type::Ptr,
                        imm: u128::from(cap),
                    },
                    &[Type::Ptr],
                );
                let c = body.inst_results(c)[0];
                let end = body.append_inst(
                    blk,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [guard_iv, c],
                    },
                    &[Type::Ptr],
                );
                let end = body.inst_results(end)[0];
                let no_wrap = body.append_inst(
                    blk,
                    InstData::Icmp {
                        cond: IntCC::Uge,
                        args: [end, guard_iv],
                    },
                    &[Type::I8],
                );
                let no_wrap = body.inst_results(no_wrap)[0];
                let ok = match cur_ok {
                    None => Some(no_wrap),
                    Some(prev) => {
                        let b = body.append_inst(
                            blk,
                            InstData::Binary {
                                op: BinaryOp::Band,
                                args: [prev, no_wrap],
                            },
                            &[Type::I8],
                        );
                        Some(body.inst_results(b)[0])
                    }
                };
                let lt = body.append_inst(
                    blk,
                    InstData::Icmp {
                        cond: IntCC::Ult,
                        args: [end, cur_limit],
                    },
                    &[Type::I8],
                );
                let lt = body.inst_results(lt)[0];
                let sel = body.append_inst(
                    blk,
                    InstData::Select {
                        args: [lt, end, cur_limit],
                    },
                    &[Type::Ptr],
                );
                return (body.inst_results(sel)[0], ok);
            }
            let c = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: iv_ty,
                    imm: u128::from(cap),
                },
                &[iv_ty],
            );
            body.inst_results(c)[0]
        }
        ScanBound::DynamicCap(v) => {
            if iv_ty == Type::Ptr {
                let sz_ptr = if body.value_type(v) == Type::Ptr {
                    v
                } else {
                    let s64 = if body.value_type(v) == Type::I32 {
                        let z = body.append_inst(
                            blk,
                            InstData::Cast {
                                op: CastOp::Zext,
                                to: Type::I64,
                                arg: v,
                            },
                            &[Type::I64],
                        );
                        body.inst_results(z)[0]
                    } else {
                        v
                    };
                    let p = body.append_inst(
                        blk,
                        InstData::Cast {
                            op: CastOp::Bitcast,
                            to: Type::Ptr,
                            arg: s64,
                        },
                        &[Type::Ptr],
                    );
                    body.inst_results(p)[0]
                };
                let end = body.append_inst(
                    blk,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [guard_iv, sz_ptr],
                    },
                    &[Type::Ptr],
                );
                let end = body.inst_results(end)[0];
                let no_wrap = body.append_inst(
                    blk,
                    InstData::Icmp {
                        cond: IntCC::Uge,
                        args: [end, guard_iv],
                    },
                    &[Type::I8],
                );
                let no_wrap = body.inst_results(no_wrap)[0];
                let ok = match cur_ok {
                    None => Some(no_wrap),
                    Some(prev) => {
                        let b = body.append_inst(
                            blk,
                            InstData::Binary {
                                op: BinaryOp::Band,
                                args: [prev, no_wrap],
                            },
                            &[Type::I8],
                        );
                        Some(body.inst_results(b)[0])
                    }
                };
                let lt = body.append_inst(
                    blk,
                    InstData::Icmp {
                        cond: IntCC::Ult,
                        args: [end, cur_limit],
                    },
                    &[Type::I8],
                );
                let lt = body.inst_results(lt)[0];
                let sel = body.append_inst(
                    blk,
                    InstData::Select {
                        args: [lt, end, cur_limit],
                    },
                    &[Type::Ptr],
                );
                return (body.inst_results(sel)[0], ok);
            }
            v
        }
    };
    let lt = body.append_inst(
        blk,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [cap_val, cur_limit],
        },
        &[Type::I8],
    );
    let lt = body.inst_results(lt)[0];
    let sel = body.append_inst(
        blk,
        InstData::Select {
            args: [lt, cap_val, cur_limit],
        },
        &[iv_ty],
    );
    (body.inst_results(sel)[0], cur_ok)
}

fn peel_scan_ptr_offset(body: &Body, mut value: Value, mut offset: i64) -> Option<(Value, i64)> {
    for _ in 0..16 {
        value = body.resolve(value);
        match def_data(body, value) {
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            }) => {
                if let Some(imm) = iconst_of(body, b) {
                    offset = offset.checked_add(Type::Ptr.sign_extend(imm) as i64)?;
                    value = a;
                } else if let Some(imm) = iconst_of(body, a) {
                    offset = offset.checked_add(Type::Ptr.sign_extend(imm) as i64)?;
                    value = b;
                } else {
                    break;
                }
            }
            Some(InstData::Cast {
                op: nanorust_ir::CastOp::Bitcast,
                arg,
                ..
            }) => {
                value = arg;
            }
            _ => break,
        }
    }
    Some((body.resolve(value), offset))
}

fn alloc_survives_to_header(module: &nanorust_ir::Module, body: &Body, cfg: &crate::cfg::Cfg, header: Block, alloc_blk: Block) -> bool {
    let mut stack = vec![header];
    let mut seen = vec![false; body.blocks.len()];
    seen[header.index()] = true;
    while let Some(b) = stack.pop() {
        for &p in cfg.preds(b) {
            if p == alloc_blk {
                continue;
            }
            if !seen[p.index()] {
                seen[p.index()] = true;
                for &inst in &body.blocks[p].insts {
                    match body.insts[inst] {
                        InstData::Call {
                            callee: nanorust_ir::Callee::Direct(fid),
                            ..
                        }
                        | InstData::Invoke {
                            callee: nanorust_ir::Callee::Direct(fid),
                            ..
                        } => {
                            if crate::alias::is_dealloc_func(module, fid) || crate::alias::is_realloc_func(module, fid) {
                                return false;
                            }
                        }
                        InstData::Call { .. } | InstData::Invoke { .. } => return false,
                        _ => {}
                    }
                }
                stack.push(p);
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn prove_byte_scan_bound(
    module: Option<&nanorust_ir::Module>,
    body: &Body,
    cfg: &crate::cfg::Cfg,
    defined_in: &[u32],
    noalias: &[Option<u32>],
    header: Block,
    vec_addr: VecAddr,
    load_offset: i32,
    init_iv: Value,
    iv_ty: Type,
    limit: Value,
    min_vec_bytes: u64,
) -> Option<ScanBound> {
    use nanorust_ir::{DataInit, ValueDef};
    let (base_ptr, is_ptr_iv) = match vec_addr {
        VecAddr::Indexed { base, .. } => (base, false),
        VecAddr::PtrIv => (init_iv, true),
    };
    let (root, total_off) = peel_scan_ptr_offset(body, base_ptr, i64::from(load_offset))?;
    let static_size = |avail: u64| -> Option<ScanBound> {
        if avail < min_vec_bytes {
            return None;
        }
        if !is_ptr_iv && iconst_of(body, limit).is_some_and(|l| l <= u128::from(avail)) {
            return Some(ScanBound::FullLimit);
        }
        if is_ptr_iv
            && let Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [la, lb],
            }) = def_data(body, limit)
        {
            let (la, lb) = (body.resolve(la), body.resolve(lb));
            let span = if la == init_iv {
                iconst_of(body, lb)
            } else if lb == init_iv {
                iconst_of(body, la)
            } else {
                None
            };
            if let Some(span) = span
                && span <= u128::from(avail)
            {
                return Some(ScanBound::FullLimit);
            }
        }
        Some(ScanBound::StaticCap(avail))
    };

    match def_data(body, root) {
        Some(InstData::StackAddr { slot, offset: base_off }) => {
            let start = i64::from(base_off).checked_add(total_off)?;
            if start < 0 {
                return None;
            }
            let avail = u64::from(body.slots[slot].size).checked_sub(start as u64)?;
            return static_size(avail);
        }
        Some(InstData::DataAddr { data, offset: base_off }) => {
            let module = module?;
            let resolved = module.resolve_data_alias(data);
            let obj = module.data(resolved);
            if obj.tls {
                return None;
            }
            let sz = match obj.init.as_ref()? {
                DataInit::Zeros(n) => *n,
                DataInit::Bytes { bytes, .. } => bytes.len() as u64,
                DataInit::Alias(_) => return None,
            };
            let start = i64::from(base_off).checked_add(total_off)?;
            if start < 0 {
                return None;
            }
            let avail = sz.checked_sub(start as u64)?;
            return static_size(avail);
        }
        Some(InstData::Call {
            callee: nanorust_ir::Callee::Direct(fid),
            args,
        }) => {
            if let Some(module) = module
                && let Some(ak) = crate::alias::alloc_kind(module, fid)
                && total_off >= 0
                && let Some(&alloc_blk_id) = defined_in.get(root.index())
                && alloc_blk_id != u32::MAX
                && cfg.dominates(Block(alloc_blk_id), header)
                && alloc_survives_to_header(module, body, cfg, header, Block(alloc_blk_id))
            {
                let arg_list = body.list(args);
                let sz_val = match ak {
                    crate::alias::AllocKind::Malloc | crate::alias::AllocKind::RustAlloc | crate::alias::AllocKind::RustAllocZeroed => {
                        arg_list.first().copied().map(|v| body.resolve(v))
                    }
                    crate::alias::AllocKind::Calloc => None,
                };
                if let Some(sz_v) = sz_val {
                    if let Some(k) = iconst_of(body, sz_v) {
                        if let Some(k64) = u64::try_from(k).ok().and_then(|v| v.checked_sub(total_off as u64)) {
                            return static_size(k64);
                        }
                    } else if total_off == 0 {
                        if !is_ptr_iv && sz_v == limit {
                            return Some(ScanBound::FullLimit);
                        }
                        let sz_blk = defined_in.get(sz_v.index()).copied().unwrap_or(u32::MAX);
                        let dom = sz_blk == u32::MAX || cfg.dominates(Block(sz_blk), header);
                        if dom && (is_ptr_iv || body.value_type(sz_v) == iv_ty) {
                            return Some(ScanBound::DynamicCap(sz_v));
                        }
                    }
                }
            }
        }
        _ => {}
    }

    if total_off >= 0
        && let ValueDef::Param(pblk, pidx) = body.values[root].def
        && pblk == body.entry()
        && let Some(Some(bytes)) = noalias.get(pidx as usize)
        && *bytes > 0
    {
        let avail = u64::from(*bytes).checked_sub(total_off as u64)?;
        return static_size(avail);
    }

    if total_off >= 0 {
        let mut cur = cfg.idom_of(header);
        let mut steps = 0usize;
        while let Some(dom) = cur {
            if steps >= 16 {
                break;
            }
            steps += 1;
            for &inst in body.blocks[dom].insts.iter().rev() {
                match body.insts[inst] {
                    InstData::Call { .. } | InstData::Invoke { .. } | InstData::TailCall { .. } => return None,
                    InstData::Memcpy { args } | InstData::Memmove { args } => {
                        let len = body.resolve(args[2]);
                        for &ptr in &[args[0], args[1]] {
                            if let Some((r, off)) = peel_scan_ptr_offset(body, ptr, 0)
                                && r == root
                                && off <= total_off
                            {
                                let delta = (total_off - off) as u64;
                                if let Some(k) = iconst_of(body, len)
                                    && let Some(avail) = u64::try_from(k).ok().and_then(|v| v.checked_sub(delta))
                                {
                                    return static_size(avail);
                                }
                                if delta == 0 && !is_ptr_iv && len == limit {
                                    return Some(ScanBound::FullLimit);
                                }
                            }
                        }
                    }
                    InstData::Memset { args } => {
                        let len = body.resolve(args[2]);
                        if let Some((r, off)) = peel_scan_ptr_offset(body, args[0], 0)
                            && r == root
                            && off <= total_off
                        {
                            let delta = (total_off - off) as u64;
                            if let Some(k) = iconst_of(body, len)
                                && let Some(avail) = u64::try_from(k).ok().and_then(|v| v.checked_sub(delta))
                            {
                                return static_size(avail);
                            }
                            if delta == 0 && !is_ptr_iv && len == limit {
                                return Some(ScanBound::FullLimit);
                            }
                        }
                    }
                    _ => {}
                }
            }
            cur = cfg.idom_of(dom);
        }
    }
    None
}

fn emit_scalar_byte_pred(body: &mut Body, blk: Block, byte_val: Value, pred: &BytePred) -> Value {
    use nanorust_ir::IntCC;
    match pred {
        BytePred::Eq(scalar) => {
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Eq,
                    args: [byte_val, *scalar],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::EqConst(k) => {
            let vk = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*k),
                },
                &[Type::I8],
            );
            let vk = body.inst_results(vk)[0];
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Eq,
                    args: [byte_val, vk],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::UleConst(k) => {
            let vk = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*k),
                },
                &[Type::I8],
            );
            let vk = body.inst_results(vk)[0];
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Ule,
                    args: [byte_val, vk],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::UgeConst(k) => {
            let vk = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*k),
                },
                &[Type::I8],
            );
            let vk = body.inst_results(vk)[0];
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Uge,
                    args: [byte_val, vk],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::SltConst(k) => {
            let vk = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*k as u8),
                },
                &[Type::I8],
            );
            let vk = body.inst_results(vk)[0];
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Slt,
                    args: [byte_val, vk],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::SgtConst(k) => {
            let vk = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*k as u8),
                },
                &[Type::I8],
            );
            let vk = body.inst_results(vk)[0];
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Sgt,
                    args: [byte_val, vk],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::HighBit => {
            let vz = body.append_inst(blk, InstData::Iconst { ty: Type::I8, imm: 0 }, &[Type::I8]);
            let vz = body.inst_results(vz)[0];
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Slt,
                    args: [byte_val, vz],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::AddUle { add, bound } => {
            let va = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*add),
                },
                &[Type::I8],
            );
            let va = body.inst_results(va)[0];
            let vb = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*bound),
                },
                &[Type::I8],
            );
            let vb = body.inst_results(vb)[0];
            let s = body.append_inst(
                blk,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [byte_val, va],
                },
                &[Type::I8],
            );
            let s = body.inst_results(s)[0];
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Ule,
                    args: [s, vb],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::AddUge { add, bound } => {
            let va = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*add),
                },
                &[Type::I8],
            );
            let va = body.inst_results(va)[0];
            let vb = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*bound),
                },
                &[Type::I8],
            );
            let vb = body.inst_results(vb)[0];
            let s = body.append_inst(
                blk,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [byte_val, va],
                },
                &[Type::I8],
            );
            let s = body.inst_results(s)[0];
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Uge,
                    args: [s, vb],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::AndEq { mask, eq } => {
            let vm = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*mask),
                },
                &[Type::I8],
            );
            let vm = body.inst_results(vm)[0];
            let ve = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I8,
                    imm: u128::from(*eq),
                },
                &[Type::I8],
            );
            let ve = body.inst_results(ve)[0];
            let m = body.append_inst(
                blk,
                InstData::Binary {
                    op: BinaryOp::Band,
                    args: [byte_val, vm],
                },
                &[Type::I8],
            );
            let m = body.inst_results(m)[0];
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Eq,
                    args: [m, ve],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::Not(inner) => {
            let a = emit_scalar_byte_pred(body, blk, byte_val, inner);
            let vz = body.append_inst(blk, InstData::Iconst { ty: Type::I8, imm: 0 }, &[Type::I8]);
            let vz = body.inst_results(vz)[0];
            let c = body.append_inst(
                blk,
                InstData::Icmp {
                    cond: IntCC::Eq,
                    args: [a, vz],
                },
                &[Type::I8],
            );
            body.inst_results(c)[0]
        }
        BytePred::Or(a, b) => {
            let va = emit_scalar_byte_pred(body, blk, byte_val, a);
            let vb = emit_scalar_byte_pred(body, blk, byte_val, b);
            let r = body.append_inst(
                blk,
                InstData::Binary {
                    op: BinaryOp::Bor,
                    args: [va, vb],
                },
                &[Type::I8],
            );
            body.inst_results(r)[0]
        }
        BytePred::And(a, b) => {
            let va = emit_scalar_byte_pred(body, blk, byte_val, a);
            let vb = emit_scalar_byte_pred(body, blk, byte_val, b);
            let r = body.append_inst(
                blk,
                InstData::Binary {
                    op: BinaryOp::Band,
                    args: [va, vb],
                },
                &[Type::I8],
            );
            body.inst_results(r)[0]
        }
    }
}

fn apply_byte_scan(body: &mut Body, plan: &ByteScanPlan) {
    use nanorust_ir::{CastOp, IntCC, MemFlags, UnaryOp};
    let init_args = body.block_call_args(plan.entry_call).to_vec();
    let hdr_param_tys: Vec<Type> = body.blocks[plan.header].params.iter().map(|&p| body.value_type(p)).collect();
    let guard = body.make_block();
    let check_v = body.make_block();
    let vloop = body.make_block();
    let vstep = body.make_block();
    let vhit = body.make_block();

    let mut guard_params: Vec<Value> = Vec::with_capacity(hdr_param_tys.len());
    for &ty in &hdr_param_tys {
        guard_params.push(body.append_block_param(guard, ty));
    }
    let guard_iv = guard_params[plan.iv_pos];
    let c_any = body.append_inst(
        guard,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [guard_iv, plan.limit],
        },
        &[Type::I8],
    );
    let c_any = body.inst_results(c_any)[0];
    let peel = body.make_block();
    let peeled = !armed(Canary::OptByteScanSkipsPeel);
    let to_check = body.make_block_call(if peeled { peel } else { check_v }, &[]);
    let guard_to_hdr = body.make_block_call(plan.header, &guard_params);
    body.append_inst(
        guard,
        InstData::Brif {
            cond: c_any,
            then_dest: to_check,
            else_dest: guard_to_hdr,
        },
        &[],
    );
    if peeled {
        let peel_ptr = emit_ptr_for_iv(body, peel, plan.addr, guard_iv, plan.iv_ty, 0);
        let peel_load = body.append_inst(
            peel,
            InstData::Load {
                ty: Type::I8,
                addr: peel_ptr,
                offset: plan.load_offset,
                flags: MemFlags::aligned(1),
            },
            &[Type::I8],
        );
        let peel_byte = body.inst_results(peel_load)[0];
        let peel_hit = emit_scalar_byte_pred(body, peel, peel_byte, &plan.stop_pred);
        let peel_to_hdr = body.make_block_call(plan.header, &guard_params);
        let peel_to_check = body.make_block_call(check_v, &[]);
        body.append_inst(
            peel,
            InstData::Brif {
                cond: peel_hit,
                then_dest: peel_to_hdr,
                else_dest: peel_to_check,
            },
            &[],
        );
    }

    let (mut safe_limit, mut bound_ok) = emit_clamp_scan_bound(body, check_v, plan.iv_ty, guard_iv, plan.limit, None, plan.bound1);
    if let Some(b2) = plan.bound2 {
        let (sl2, ok2) = emit_clamp_scan_bound(body, check_v, plan.iv_ty, guard_iv, safe_limit, bound_ok, b2);
        safe_limit = sl2;
        bound_ok = ok2;
    }
    let in_cap = body.append_inst(
        check_v,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [guard_iv, safe_limit],
        },
        &[Type::I8],
    );
    let in_cap = body.inst_results(in_cap)[0];
    let rem = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [safe_limit, guard_iv],
        },
        &[plan.iv_ty],
    );
    let rem = body.inst_results(rem)[0];
    let step_val = body.append_inst(check_v, InstData::Iconst { ty: plan.iv_ty, imm: 16 }, &[plan.iv_ty]);
    let step_val = body.inst_results(step_val)[0];
    let min_rem = if plan.post_test {
        let mr = body.append_inst(check_v, InstData::Iconst { ty: plan.iv_ty, imm: 17 }, &[plan.iv_ty]);
        body.inst_results(mr)[0]
    } else {
        step_val
    };
    let c_vec = body.append_inst(
        check_v,
        InstData::Icmp {
            cond: IntCC::Uge,
            args: [rem, min_rem],
        },
        &[Type::I8],
    );
    let c_vec = body.inst_results(c_vec)[0];
    let c_vec = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Band,
            args: [in_cap, c_vec],
        },
        &[Type::I8],
    );
    let mut c_vec_val = body.inst_results(c_vec)[0];
    if let Some(bok) = bound_ok {
        let b = body.append_inst(
            check_v,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [c_vec_val, bok],
            },
            &[Type::I8],
        );
        c_vec_val = body.inst_results(b)[0];
    }

    if let Some(st) = &plan.latch_store {
        let buf_start = emit_ptr_for_iv(body, check_v, plan.addr, guard_iv, plan.iv_ty, plan.load_offset);
        let buf_end = emit_ptr_for_iv(body, check_v, plan.addr, safe_limit, plan.iv_ty, plan.load_offset);
        let st_lo = if st.offset == 0 {
            st.addr
        } else {
            let off = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::Ptr,
                    imm: (st.offset as i64) as u128,
                },
                &[Type::Ptr],
            );
            let off = body.inst_results(off)[0];
            let p = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [st.addr, off],
                },
                &[Type::Ptr],
            );
            body.inst_results(p)[0]
        };
        let st_sz = body.append_inst(
            check_v,
            InstData::Iconst {
                ty: Type::Ptr,
                imm: u128::from(plan.iv_ty.bytes()),
            },
            &[Type::Ptr],
        );
        let st_sz = body.inst_results(st_sz)[0];
        let st_hi = body.append_inst(
            check_v,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [st_lo, st_sz],
            },
            &[Type::Ptr],
        );
        let st_hi = body.inst_results(st_hi)[0];
        let buf_ok = body.append_inst(
            check_v,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [buf_start, buf_end],
            },
            &[Type::I8],
        );
        let buf_ok = body.inst_results(buf_ok)[0];
        let st_ok = body.append_inst(
            check_v,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [st_lo, st_hi],
            },
            &[Type::I8],
        );
        let st_ok = body.inst_results(st_ok)[0];
        let before = body.append_inst(
            check_v,
            InstData::Icmp {
                cond: IntCC::Ule,
                args: [st_hi, buf_start],
            },
            &[Type::I8],
        );
        let before = body.inst_results(before)[0];
        let after = body.append_inst(
            check_v,
            InstData::Icmp {
                cond: IntCC::Uge,
                args: [st_lo, buf_end],
            },
            &[Type::I8],
        );
        let after = body.inst_results(after)[0];
        let disj = body.append_inst(
            check_v,
            InstData::Binary {
                op: BinaryOp::Bor,
                args: [before, after],
            },
            &[Type::I8],
        );
        let disj = body.inst_results(disj)[0];
        let ok1 = body.append_inst(
            check_v,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [buf_ok, st_ok],
            },
            &[Type::I8],
        );
        let ok1 = body.inst_results(ok1)[0];
        let ok2 = body.append_inst(
            check_v,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [ok1, disj],
            },
            &[Type::I8],
        );
        let ok2 = body.inst_results(ok2)[0];
        let c_vec2 = body.append_inst(
            check_v,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [c_vec_val, ok2],
            },
            &[Type::I8],
        );
        c_vec_val = body.inst_results(c_vec2)[0];
    }

    let limit_v = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [safe_limit, min_rem],
        },
        &[plan.iv_ty],
    );
    let limit_v = body.inst_results(limit_v)[0];

    let v_iv = body.append_block_param(vloop, plan.iv_ty);
    let v_ptr = match plan.addr {
        VecAddr::PtrIv => v_iv,
        VecAddr::Indexed { base, .. } => {
            let idx64 = if plan.iv_ty == Type::I32 {
                let z = body.append_inst(
                    vloop,
                    InstData::Cast {
                        op: CastOp::Zext,
                        to: Type::I64,
                        arg: v_iv,
                    },
                    &[Type::I64],
                );
                body.inst_results(z)[0]
            } else {
                v_iv
            };
            let idx_ptr = body.append_inst(
                vloop,
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg: idx64,
                },
                &[Type::Ptr],
            );
            let idx_ptr = body.inst_results(idx_ptr)[0];
            let p = body.append_inst(
                vloop,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [base, idx_ptr],
                },
                &[Type::Ptr],
            );
            body.inst_results(p)[0]
        }
    };

    let vec_ld = body.append_inst(
        vloop,
        InstData::Load {
            ty: Type::V128,
            addr: v_ptr,
            offset: plan.load_offset,
            flags: MemFlags::aligned(1),
        },
        &[Type::V128],
    );
    let vec_val = body.inst_results(vec_ld)[0];

    let mask_val = if matches!(plan.stop_pred, BytePred::HighBit) {
        let mm = body.append_inst(
            vloop,
            InstData::Movemask {
                lanes: Lanes::I8x16,
                arg: vec_val,
            },
            &[Type::I32],
        );
        body.inst_results(mm)[0]
    } else {
        let stop_vec = emit_byte_pred_mask(body, check_v, vloop, vec_val, &plan.stop_pred);
        let mm = body.append_inst(
            vloop,
            InstData::Movemask {
                lanes: Lanes::I8x16,
                arg: stop_vec,
            },
            &[Type::I32],
        );
        body.inst_results(mm)[0]
    };

    let to_vloop = body.make_block_call(vloop, &[guard_iv]);
    let check_to_hdr = body.make_block_call(plan.header, &guard_params);
    body.append_inst(
        check_v,
        InstData::Brif {
            cond: c_vec_val,
            then_dest: to_vloop,
            else_dest: check_to_hdr,
        },
        &[],
    );

    let to_vhit = body.make_block_call(vhit, &[]);
    let to_vstep = body.make_block_call(vstep, &[]);
    body.append_inst(
        vloop,
        InstData::Brif {
            cond: mask_val,
            then_dest: to_vhit,
            else_dest: to_vstep,
        },
        &[],
    );

    let v_next = body.append_inst(
        vstep,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [v_iv, step_val],
        },
        &[plan.iv_ty],
    );
    let v_next = body.inst_results(v_next)[0];
    let c_more = body.append_inst(
        vstep,
        InstData::Icmp {
            cond: IntCC::Ule,
            args: [v_next, limit_v],
        },
        &[Type::I8],
    );
    let c_more = body.inst_results(c_more)[0];
    let back = body.make_block_call(vloop, &[v_next]);

    let tz = body.append_inst(
        vhit,
        InstData::Unary {
            op: UnaryOp::Ctz,
            arg: mask_val,
        },
        &[Type::I32],
    );
    let tz = body.inst_results(tz)[0];
    let tz_iv = match plan.iv_ty {
        Type::I32 => tz,
        Type::I64 => {
            let z = body.append_inst(
                vhit,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I64,
                    arg: tz,
                },
                &[Type::I64],
            );
            body.inst_results(z)[0]
        }
        Type::Ptr => {
            let z = body.append_inst(
                vhit,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I64,
                    arg: tz,
                },
                &[Type::I64],
            );
            let z = body.inst_results(z)[0];
            let p = body.append_inst(
                vhit,
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg: z,
                },
                &[Type::Ptr],
            );
            body.inst_results(p)[0]
        }
        _ => unreachable!(),
    };
    let hit_iv = body.append_inst(
        vhit,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [v_iv, tz_iv],
        },
        &[plan.iv_ty],
    );
    let hit_iv = body.inst_results(hit_iv)[0];

    let at = body.layout.iter().position(|&b| b == plan.header).unwrap_or(0);
    if plan.latch_store.is_some() || plan.dirty_pos.is_some() {
        let vdone = body.make_block();
        let final_iv = body.append_block_param(vdone, plan.iv_ty);
        let step_to_done = body.make_block_call(vdone, &[v_next]);
        body.append_inst(
            vstep,
            InstData::Brif {
                cond: c_more,
                then_dest: back,
                else_dest: step_to_done,
            },
            &[],
        );
        let hit_to_done = body.make_block_call(vdone, &[hit_iv]);
        body.append_inst(vhit, InstData::Jump { dest: hit_to_done }, &[]);

        let moved = body.append_inst(
            vdone,
            InstData::Icmp {
                cond: IntCC::Ne,
                args: [final_iv, guard_iv],
            },
            &[Type::I8],
        );
        let moved = body.inst_results(moved)[0];
        let final_dirty = if let Some((dpos, back_dirty)) = plan.dirty_pos {
            let sel = body.append_inst(
                vdone,
                InstData::Select {
                    args: [moved, back_dirty, guard_params[dpos]],
                },
                &[body.value_type(guard_params[dpos])],
            );
            Some(body.inst_results(sel)[0])
        } else {
            None
        };
        let hdr_args = make_hdr_args(plan, &guard_params, final_iv, final_dirty);
        if let Some(st) = &plan.latch_store {
            let vstore = body.make_block();
            let to_vstore = body.make_block_call(vstore, &[]);
            let done_to_hdr = body.make_block_call(plan.header, &hdr_args);
            body.append_inst(
                vdone,
                InstData::Brif {
                    cond: moved,
                    then_dest: to_vstore,
                    else_dest: done_to_hdr,
                },
                &[],
            );
            body.append_inst(
                vstore,
                InstData::Store {
                    args: [final_iv, st.addr],
                    offset: st.offset,
                    flags: st.flags,
                },
                &[],
            );
            let store_to_hdr = body.make_block_call(plan.header, &hdr_args);
            body.append_inst(vstore, InstData::Jump { dest: store_to_hdr }, &[]);
            crate::util::set_call(body, plan.entry_call, guard, &init_args);
            body.layout.insert(at, vstore);
            body.layout.insert(at, vdone);
            body.layout.insert(at, vstep);
            body.layout.insert(at, vloop);
            body.layout.insert(at, check_v);
            body.layout.insert(at, guard);
            body.layout.push(vhit);
        } else {
            let done_to_hdr = body.make_block_call(plan.header, &hdr_args);
            body.append_inst(vdone, InstData::Jump { dest: done_to_hdr }, &[]);
            crate::util::set_call(body, plan.entry_call, guard, &init_args);
            body.layout.insert(at, vdone);
            body.layout.insert(at, vstep);
            body.layout.insert(at, vloop);
            body.layout.insert(at, check_v);
            body.layout.insert(at, guard);
            body.layout.push(vhit);
        }
    } else {
        let step_args = make_hdr_args(plan, &guard_params, v_next, None);
        let step_to_hdr = body.make_block_call(plan.header, &step_args);
        body.append_inst(
            vstep,
            InstData::Brif {
                cond: c_more,
                then_dest: back,
                else_dest: step_to_hdr,
            },
            &[],
        );
        let hit_args = make_hdr_args(plan, &guard_params, hit_iv, None);
        let hit_to_hdr = body.make_block_call(plan.header, &hit_args);
        body.append_inst(vhit, InstData::Jump { dest: hit_to_hdr }, &[]);

        crate::util::set_call(body, plan.entry_call, guard, &init_args);
        body.layout.insert(at, vstep);
        body.layout.insert(at, vloop);
        body.layout.insert(at, check_v);
        body.layout.insert(at, guard);
        body.layout.push(vhit);
    }
    if peeled {
        let at_guard = body.layout.iter().position(|&b| b == guard).expect("guard in layout");
        body.layout.insert(at_guard + 1, peel);
    }
}

fn emit_byte_pred_mask_4(body: &mut Body, check_v: Block, vloop: Block, vecs: [Value; 4], pred: &BytePred) -> [Value; 4] {
    let mut out = [Value(0); 4];
    match pred {
        BytePred::Eq(scalar) => {
            let splat = body.append_inst(
                check_v,
                InstData::Splat {
                    lanes: Lanes::I8x16,
                    arg: *scalar,
                },
                &[Type::V128],
            );
            let splat = body.inst_results(splat)[0];
            for k in 0..4 {
                let cmp = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::CmpEq,
                        lanes: Lanes::I8x16,
                        args: [vecs[k], splat],
                    },
                    &[Type::V128],
                );
                out[k] = body.inst_results(cmp)[0];
            }
            out
        }
        BytePred::EqConst(c) => {
            let vc = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*c),
                },
                &[Type::V128],
            );
            let vc = body.inst_results(vc)[0];
            for k in 0..4 {
                let cmp = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::CmpEq,
                        lanes: Lanes::I8x16,
                        args: [vecs[k], vc],
                    },
                    &[Type::V128],
                );
                out[k] = body.inst_results(cmp)[0];
            }
            out
        }
        BytePred::UleConst(k_imm) => {
            let vk = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*k_imm),
                },
                &[Type::V128],
            );
            let vk = body.inst_results(vk)[0];
            let mut mxs = [Value(0); 4];
            for k in 0..4 {
                let mx = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::MaxU,
                        lanes: Lanes::I8x16,
                        args: [vecs[k], vk],
                    },
                    &[Type::V128],
                );
                mxs[k] = body.inst_results(mx)[0];
            }
            for k in 0..4 {
                let cmp = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::CmpEq,
                        lanes: Lanes::I8x16,
                        args: [mxs[k], vk],
                    },
                    &[Type::V128],
                );
                out[k] = body.inst_results(cmp)[0];
            }
            out
        }
        BytePred::UgeConst(k_imm) => {
            let vk = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*k_imm),
                },
                &[Type::V128],
            );
            let vk = body.inst_results(vk)[0];
            let mut mns = [Value(0); 4];
            for k in 0..4 {
                let mn = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::MinU,
                        lanes: Lanes::I8x16,
                        args: [vecs[k], vk],
                    },
                    &[Type::V128],
                );
                mns[k] = body.inst_results(mn)[0];
            }
            for k in 0..4 {
                let cmp = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::CmpEq,
                        lanes: Lanes::I8x16,
                        args: [mns[k], vk],
                    },
                    &[Type::V128],
                );
                out[k] = body.inst_results(cmp)[0];
            }
            out
        }
        BytePred::SltConst(c) => {
            let vc = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*c as u8),
                },
                &[Type::V128],
            );
            let vc = body.inst_results(vc)[0];
            for k in 0..4 {
                let cmp = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::CmpGtS,
                        lanes: Lanes::I8x16,
                        args: [vc, vecs[k]],
                    },
                    &[Type::V128],
                );
                out[k] = body.inst_results(cmp)[0];
            }
            out
        }
        BytePred::SgtConst(c) => {
            let vc = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: splat_u8_imm(*c as u8),
                },
                &[Type::V128],
            );
            let vc = body.inst_results(vc)[0];
            for k in 0..4 {
                let cmp = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::CmpGtS,
                        lanes: Lanes::I8x16,
                        args: [vecs[k], vc],
                    },
                    &[Type::V128],
                );
                out[k] = body.inst_results(cmp)[0];
            }
            out
        }
        BytePred::Not(inner) => {
            let sub = emit_byte_pred_mask_4(body, check_v, vloop, vecs, inner);
            let ones = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: u128::MAX,
                },
                &[Type::V128],
            );
            let ones = body.inst_results(ones)[0];
            for k in 0..4 {
                let inv = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::Xor,
                        lanes: Lanes::I8x16,
                        args: [sub[k], ones],
                    },
                    &[Type::V128],
                );
                out[k] = body.inst_results(inv)[0];
            }
            out
        }
        BytePred::Or(a, b) => {
            let va = emit_byte_pred_mask_4(body, check_v, vloop, vecs, a);
            let vb = emit_byte_pred_mask_4(body, check_v, vloop, vecs, b);
            for k in 0..4 {
                let r = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::Or,
                        lanes: Lanes::I8x16,
                        args: [va[k], vb[k]],
                    },
                    &[Type::V128],
                );
                out[k] = body.inst_results(r)[0];
            }
            out
        }
        BytePred::And(a, b) => {
            let va = emit_byte_pred_mask_4(body, check_v, vloop, vecs, a);
            let vb = emit_byte_pred_mask_4(body, check_v, vloop, vecs, b);
            for k in 0..4 {
                let r = body.append_inst(
                    vloop,
                    InstData::Vector {
                        op: VectorOp::And,
                        lanes: Lanes::I8x16,
                        args: [va[k], vb[k]],
                    },
                    &[Type::V128],
                );
                out[k] = body.inst_results(r)[0];
            }
            out
        }
        _ => {
            for k in 0..4 {
                out[k] = emit_byte_pred_mask(body, check_v, vloop, vecs[k], pred);
            }
            out
        }
    }
}

fn emit_iv_ptr(body: &mut Body, blk: Block, addr: VecAddr, iv: Value, iv_ty: Type) -> Value {
    use nanorust_ir::CastOp;
    match addr {
        VecAddr::PtrIv => iv,
        VecAddr::Indexed { base, .. } => {
            let idx64 = if iv_ty == Type::I32 {
                let z = body.append_inst(
                    blk,
                    InstData::Cast {
                        op: CastOp::Zext,
                        to: Type::I64,
                        arg: iv,
                    },
                    &[Type::I64],
                );
                body.inst_results(z)[0]
            } else {
                iv
            };
            let idx_ptr = body.append_inst(
                blk,
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg: idx64,
                },
                &[Type::Ptr],
            );
            let idx_ptr = body.inst_results(idx_ptr)[0];
            let p = body.append_inst(
                blk,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [base, idx_ptr],
                },
                &[Type::Ptr],
            );
            body.inst_results(p)[0]
        }
    }
}

fn emit_tz_to_iv(body: &mut Body, blk: Block, tz: Value, iv_ty: Type) -> Value {
    use nanorust_ir::CastOp;
    let tz_ty = body.value_type(tz);
    match (tz_ty, iv_ty) {
        (Type::I32, Type::I32) | (Type::I64, Type::I64) => tz,
        (Type::I32, Type::I64) => {
            let z = body.append_inst(
                blk,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I64,
                    arg: tz,
                },
                &[Type::I64],
            );
            body.inst_results(z)[0]
        }
        (Type::I64, Type::I32) => {
            let t = body.append_inst(
                blk,
                InstData::Cast {
                    op: CastOp::Trunc,
                    to: Type::I32,
                    arg: tz,
                },
                &[Type::I32],
            );
            body.inst_results(t)[0]
        }
        (Type::I64, Type::Ptr) => {
            let p = body.append_inst(
                blk,
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg: tz,
                },
                &[Type::Ptr],
            );
            body.inst_results(p)[0]
        }
        (Type::I32, Type::Ptr) => {
            let z = body.append_inst(
                blk,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I64,
                    arg: tz,
                },
                &[Type::I64],
            );
            let z = body.inst_results(z)[0];
            let p = body.append_inst(
                blk,
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg: z,
                },
                &[Type::Ptr],
            );
            body.inst_results(p)[0]
        }
        _ => unreachable!(),
    }
}

fn apply_byte_scan_zmm(body: &mut Body, plan: &ByteScanPlan) {
    use nanorust_ir::{CastOp, IntCC, MemFlags, UnaryOp};
    let init_args = body.block_call_args(plan.entry_call).to_vec();
    let hdr_param_tys: Vec<Type> = body.blocks[plan.header].params.iter().map(|&p| body.value_type(p)).collect();
    let guard = body.make_block();
    let check_v = body.make_block();
    let vloop = body.make_block();
    let vstep = body.make_block();
    let vhit = body.make_block();

    let mut guard_params: Vec<Value> = Vec::with_capacity(hdr_param_tys.len());
    for &ty in &hdr_param_tys {
        guard_params.push(body.append_block_param(guard, ty));
    }
    let guard_iv = guard_params[plan.iv_pos];
    let c_any = body.append_inst(
        guard,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [guard_iv, plan.limit],
        },
        &[Type::I8],
    );
    let c_any = body.inst_results(c_any)[0];
    let to_check = body.make_block_call(check_v, &[]);
    let guard_to_hdr = body.make_block_call(plan.header, &guard_params);
    body.append_inst(
        guard,
        InstData::Brif {
            cond: c_any,
            then_dest: to_check,
            else_dest: guard_to_hdr,
        },
        &[],
    );

    let (mut safe_limit, mut bound_ok) = emit_clamp_scan_bound(body, check_v, plan.iv_ty, guard_iv, plan.limit, None, plan.bound1);
    if let Some(b2) = plan.bound2 {
        let (sl2, ok2) = emit_clamp_scan_bound(body, check_v, plan.iv_ty, guard_iv, safe_limit, bound_ok, b2);
        safe_limit = sl2;
        bound_ok = ok2;
    }
    let in_cap = body.append_inst(
        check_v,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [guard_iv, safe_limit],
        },
        &[Type::I8],
    );
    let in_cap = body.inst_results(in_cap)[0];
    let rem = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [safe_limit, guard_iv],
        },
        &[plan.iv_ty],
    );
    let rem = body.inst_results(rem)[0];
    let step64 = body.append_inst(check_v, InstData::Iconst { ty: plan.iv_ty, imm: 64 }, &[plan.iv_ty]);
    let step64 = body.inst_results(step64)[0];
    let c_vec = body.append_inst(
        check_v,
        InstData::Icmp {
            cond: IntCC::Uge,
            args: [rem, step64],
        },
        &[Type::I8],
    );
    let c_vec = body.inst_results(c_vec)[0];
    let c_vec = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Band,
            args: [in_cap, c_vec],
        },
        &[Type::I8],
    );
    let mut c_vec = body.inst_results(c_vec)[0];
    if let Some(bok) = bound_ok {
        let b = body.append_inst(
            check_v,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [c_vec, bok],
            },
            &[Type::I8],
        );
        c_vec = body.inst_results(b)[0];
    }
    let limit_v = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [safe_limit, step64],
        },
        &[plan.iv_ty],
    );
    let limit_v = body.inst_results(limit_v)[0];
    let sh16 = body.append_inst(check_v, InstData::Iconst { ty: Type::I32, imm: 16 }, &[Type::I32]);
    let sh16 = body.inst_results(sh16)[0];
    let sh32 = body.append_inst(check_v, InstData::Iconst { ty: Type::I64, imm: 32 }, &[Type::I64]);
    let sh32 = body.inst_results(sh32)[0];

    let inner_iv = body.append_block_param(vloop, plan.iv_ty);
    let v_ptr = emit_iv_ptr(body, vloop, plan.addr, inner_iv, plan.iv_ty);
    let mut a_vecs = [Value(0); 4];
    for (k, slot) in a_vecs.iter_mut().enumerate() {
        let ld = body.append_inst(
            vloop,
            InstData::Load {
                ty: Type::V128,
                addr: v_ptr,
                offset: plan.load_offset + (k as i32) * 16,
                flags: MemFlags::aligned(1),
            },
            &[Type::V128],
        );
        *slot = body.inst_results(ld)[0];
    }
    let mut masks = [Value(0); 4];
    if let Some((addr2, off2)) = plan.addr2 {
        let v_ptr2 = emit_iv_ptr(body, vloop, addr2, inner_iv, plan.iv_ty);
        let mut b_vecs = [Value(0); 4];
        for (k, slot) in b_vecs.iter_mut().enumerate() {
            let ld = body.append_inst(
                vloop,
                InstData::Load {
                    ty: Type::V128,
                    addr: v_ptr2,
                    offset: off2 + (k as i32) * 16,
                    flags: MemFlags::aligned(1),
                },
                &[Type::V128],
            );
            *slot = body.inst_results(ld)[0];
        }
        for k in 0..4 {
            let cmp = body.append_inst(
                vloop,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [a_vecs[k], b_vecs[k]],
                },
                &[Type::V128],
            );
            let cmp = body.inst_results(cmp)[0];
            let mm = body.append_inst(
                vloop,
                InstData::Movemask {
                    lanes: Lanes::I8x16,
                    arg: cmp,
                },
                &[Type::I32],
            );
            masks[k] = body.inst_results(mm)[0];
        }
    } else {
        let preds = if matches!(plan.stop_pred, BytePred::HighBit) {
            a_vecs
        } else {
            emit_byte_pred_mask_4(body, check_v, vloop, a_vecs, &plan.stop_pred)
        };
        for k in 0..4 {
            let mm = body.append_inst(
                vloop,
                InstData::Movemask {
                    lanes: Lanes::I8x16,
                    arg: preds[k],
                },
                &[Type::I32],
            );
            masks[k] = body.inst_results(mm)[0];
        }
    }
    let m1s = body.append_inst(
        vloop,
        InstData::Binary {
            op: BinaryOp::Ishl,
            args: [masks[1], sh16],
        },
        &[Type::I32],
    );
    let m1s = body.inst_results(m1s)[0];
    let m01 = body.append_inst(
        vloop,
        InstData::Binary {
            op: BinaryOp::Bor,
            args: [masks[0], m1s],
        },
        &[Type::I32],
    );
    let m01 = body.inst_results(m01)[0];
    let m3s = body.append_inst(
        vloop,
        InstData::Binary {
            op: BinaryOp::Ishl,
            args: [masks[3], sh16],
        },
        &[Type::I32],
    );
    let m3s = body.inst_results(m3s)[0];
    let m23 = body.append_inst(
        vloop,
        InstData::Binary {
            op: BinaryOp::Bor,
            args: [masks[2], m3s],
        },
        &[Type::I32],
    );
    let m23 = body.inst_results(m23)[0];
    let z01 = body.append_inst(
        vloop,
        InstData::Cast {
            op: CastOp::Zext,
            to: Type::I64,
            arg: m01,
        },
        &[Type::I64],
    );
    let z01 = body.inst_results(z01)[0];
    let z23 = body.append_inst(
        vloop,
        InstData::Cast {
            op: CastOp::Zext,
            to: Type::I64,
            arg: m23,
        },
        &[Type::I64],
    );
    let z23 = body.inst_results(z23)[0];
    let z23s = body.append_inst(
        vloop,
        InstData::Binary {
            op: BinaryOp::Ishl,
            args: [z23, sh32],
        },
        &[Type::I64],
    );
    let z23s = body.inst_results(z23s)[0];
    let mask_raw = body.append_inst(
        vloop,
        InstData::Binary {
            op: BinaryOp::Bor,
            args: [z01, z23s],
        },
        &[Type::I64],
    );
    let mask_raw = body.inst_results(mask_raw)[0];
    let mask64 = if plan.addr2.is_some() {
        let inv = body.append_inst(
            vloop,
            InstData::Unary {
                op: UnaryOp::Bnot,
                arg: mask_raw,
            },
            &[Type::I64],
        );
        body.inst_results(inv)[0]
    } else {
        mask_raw
    };

    let to_vloop = body.make_block_call(vloop, &[guard_iv]);
    let check_to_hdr = body.make_block_call(plan.header, &guard_params);
    body.append_inst(
        check_v,
        InstData::Brif {
            cond: c_vec,
            then_dest: to_vloop,
            else_dest: check_to_hdr,
        },
        &[],
    );

    let to_vhit = body.make_block_call(vhit, &[]);
    let to_vstep = body.make_block_call(vstep, &[]);
    body.append_inst(
        vloop,
        InstData::Brif {
            cond: mask64,
            then_dest: to_vhit,
            else_dest: to_vstep,
        },
        &[],
    );

    let next_iv = body.append_inst(
        vstep,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [inner_iv, step64],
        },
        &[plan.iv_ty],
    );
    let next_iv = body.inst_results(next_iv)[0];
    let c_more = body.append_inst(
        vstep,
        InstData::Icmp {
            cond: IntCC::Ule,
            args: [next_iv, limit_v],
        },
        &[Type::I8],
    );
    let c_more = body.inst_results(c_more)[0];
    let back_inner = body.make_block_call(vloop, &[next_iv]);
    let step_args = make_hdr_args(plan, &guard_params, next_iv, None);
    let step_to_hdr = body.make_block_call(plan.header, &step_args);
    body.append_inst(
        vstep,
        InstData::Brif {
            cond: c_more,
            then_dest: back_inner,
            else_dest: step_to_hdr,
        },
        &[],
    );

    let tz = body.append_inst(
        vhit,
        InstData::Unary {
            op: UnaryOp::Ctz,
            arg: mask64,
        },
        &[Type::I64],
    );
    let tz = body.inst_results(tz)[0];
    let tz_iv = emit_tz_to_iv(body, vhit, tz, plan.iv_ty);
    let hit_iv = body.append_inst(
        vhit,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [inner_iv, tz_iv],
        },
        &[plan.iv_ty],
    );
    let hit_iv = body.inst_results(hit_iv)[0];
    if plan.direct_return_iv {
        let args = body.make_list(&[hit_iv]);
        body.append_inst(vhit, InstData::Return { args }, &[]);
    } else {
        let hit_args = make_hdr_args(plan, &guard_params, hit_iv, None);
        let hit_to_hdr = body.make_block_call(plan.header, &hit_args);
        body.append_inst(vhit, InstData::Jump { dest: hit_to_hdr }, &[]);
    }

    let at = body.layout.iter().position(|&b| b == plan.header).unwrap_or(0);
    crate::util::set_call(body, plan.entry_call, guard, &init_args);
    body.layout.insert(at, vstep);
    body.layout.insert(at, vloop);
    body.layout.insert(at, check_v);
    body.layout.insert(at, guard);
    body.layout.push(vhit);
}

fn bound_allows_zmm(b: ScanBound) -> bool {
    match b {
        ScanBound::StaticCap(cap) => cap >= 64,
        ScanBound::FullLimit | ScanBound::DynamicCap(_) => true,
    }
}

fn vectorize_byte_scans(module: Option<&nanorust_ir::Module>, body: &mut Body, noalias: &[Option<u32>], target_features: u64) -> bool {
    use nanorust_ir::IntCC;
    if body.layout.len() < 2 || body.layout.len() > 256 {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let mut defined_in = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().defined_in));
    let mut touched = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().touched));
    fill_defined_in(body, &mut defined_in);
    let mut movemask_blocks: Vec<Block> = Vec::new();
    for &b in &body.layout {
        if body.blocks[b]
            .insts
            .iter()
            .any(|&i| matches!(body.insts[i], InstData::Movemask { .. }))
        {
            movemask_blocks.push(b);
        }
    }
    touched.clear();
    touched.resize(body.blocks.len(), false);
    let mut plans: Vec<ByteScanPlan> = Vec::new();
    for &header in &cfg.rpo {
        if touched[header.index()] {
            continue;
        }
        if movemask_blocks.iter().any(|&mb| cfg.dominates(mb, header)) {
            continue;
        }
        let params = &body.blocks[header].params;
        if params.is_empty() || params.len() > 2 {
            continue;
        }
        let preds = cfg.preds(header);
        if preds.len() != 2 {
            continue;
        }
        let (entry_pred, latch) = if cfg.dominates(header, preds[0]) && !cfg.dominates(header, preds[1]) {
            (preds[1], preds[0])
        } else if cfg.dominates(header, preds[1]) && !cfg.dominates(header, preds[0]) {
            (preds[0], preds[1])
        } else {
            continue;
        };
        if latch == header || touched[latch.index()] {
            continue;
        }
        let Some(&latch_term) = body.blocks[latch].insts.last() else {
            continue;
        };
        let (back_call, post_test, latch_limit_cand) = match body.insts[latch_term] {
            InstData::Jump { dest } if body.block_call(dest).block == header => (dest, false, None),
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                let tb = body.block_call(then_dest).block;
                let eb = body.block_call(else_dest).block;
                if tb == header && eb != header {
                    (then_dest, true, Some((cond, false)))
                } else if eb == header && tb != header {
                    (else_dest, true, Some((cond, true)))
                } else {
                    continue;
                }
            }
            _ => continue,
        };
        let back_args = body.block_call_args(back_call);
        if back_args.len() != params.len() {
            continue;
        }
        let mut iv_info: Option<(usize, Value, Value)> = None;
        for (pi, (&p, &ba)) in params.iter().zip(back_args.iter()).enumerate() {
            if !matches!(body.value_type(p), Type::I64 | Type::I32 | Type::Ptr) {
                continue;
            }
            let step1 = match def_data(body, ba) {
                Some(InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [x, y],
                }) => (x == p && iconst_of(body, y) == Some(1)) || (y == p && iconst_of(body, x) == Some(1)),
                _ => false,
            };
            if step1 {
                if iv_info.is_some() {
                    iv_info = None;
                    break;
                }
                iv_info = Some((pi, p, ba));
            }
        }
        let Some((iv_pos, iv, iv_next)) = iv_info else {
            continue;
        };
        let iv_ty = body.value_type(iv);

        let (limit, chain_start) = if !post_test {
            let Some(&hdr_term) = body.blocks[header].insts.last() else {
                continue;
            };
            let InstData::Brif {
                cond: hdr_cond,
                then_dest,
                else_dest,
            } = body.insts[hdr_term]
            else {
                continue;
            };
            let Some(InstData::Icmp {
                cond: mut cc,
                args: [a, b],
            }) = def_data(body, hdr_cond)
            else {
                continue;
            };
            let (lim, mut body_call) = if a == iv {
                (b, then_dest)
            } else if b == iv {
                cc = match cc {
                    IntCC::Ult => IntCC::Ugt,
                    IntCC::Ule => IntCC::Uge,
                    IntCC::Ugt => IntCC::Ult,
                    IntCC::Uge => IntCC::Ule,
                    IntCC::Eq => IntCC::Eq,
                    IntCC::Ne => IntCC::Ne,
                    _ => continue,
                };
                (a, then_dest)
            } else {
                continue;
            };
            if matches!(cc, IntCC::Uge | IntCC::Eq) {
                cc = invert_vec_cc(cc);
                body_call = else_dest;
            }
            if !matches!(cc, IntCC::Ult | IntCC::Ne) {
                continue;
            }
            let body_first = body.block_call(body_call).block;
            if !body.block_call_args(body_call).is_empty() || body_first == header {
                continue;
            }
            let mut hdr_pure = true;
            for &inst in &body.blocks[header].insts {
                if inst == hdr_term {
                    continue;
                }
                if body.insts[inst].has_side_effects() || matches!(body.insts[inst], InstData::Load { .. }) {
                    hdr_pure = false;
                    break;
                }
            }
            if !hdr_pure {
                continue;
            }
            (lim, body_first)
        } else {
            let Some((lcond, invert)) = latch_limit_cand else {
                continue;
            };
            let Some(InstData::Icmp {
                cond: mut cc,
                args: [a, b],
            }) = def_data(body, lcond)
            else {
                continue;
            };
            let lim = if a == iv_next {
                b
            } else if b == iv_next {
                cc = match cc {
                    IntCC::Ult => IntCC::Ugt,
                    IntCC::Ule => IntCC::Uge,
                    IntCC::Ugt => IntCC::Ult,
                    IntCC::Uge => IntCC::Ule,
                    IntCC::Eq => IntCC::Eq,
                    IntCC::Ne => IntCC::Ne,
                    _ => continue,
                };
                a
            } else {
                continue;
            };
            if invert {
                cc = invert_vec_cc(cc);
            }
            if !matches!(cc, IntCC::Ult | IntCC::Ne) {
                continue;
            }
            (lim, header)
        };

        let mut chain: Vec<Block> = Vec::new();
        let mut cur = chain_start;
        let mut ok_chain = true;
        while chain.len() < 8 {
            if (!post_test && cur == header)
                || (post_test && cur == header && !chain.is_empty())
                || touched[cur.index()]
                || (cur != header && !body.blocks[cur].params.is_empty())
            {
                ok_chain = false;
                break;
            }
            if cur != header {
                let cpreds = cfg.preds(cur);
                let expected_pred = chain.last().copied().unwrap_or(header);
                if cpreds.is_empty() || !cpreds.iter().all(|&p| p == expected_pred) {
                    ok_chain = false;
                    break;
                }
            }
            chain.push(cur);
            if cur == latch {
                break;
            }
            let Some(&term) = body.blocks[cur].insts.last() else {
                ok_chain = false;
                break;
            };
            match body.insts[term] {
                InstData::Jump { dest } => {
                    let jb = body.block_call(dest).block;
                    if cfg.dominates(jb, latch) && body.block_call_args(dest).is_empty() {
                        cur = jb;
                    } else {
                        ok_chain = false;
                        break;
                    }
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    let tb = body.block_call(then_dest).block;
                    let eb = body.block_call(else_dest).block;
                    let t_dom = cfg.dominates(tb, latch);
                    let e_dom = cfg.dominates(eb, latch);
                    if t_dom && !e_dom && body.block_call_args(then_dest).is_empty() {
                        cur = tb;
                    } else if e_dom && !t_dom && body.block_call_args(else_dest).is_empty() {
                        cur = eb;
                    } else {
                        ok_chain = false;
                        break;
                    }
                }
                InstData::Switch { table, .. } => {
                    let jt = &body.jump_tables[table];
                    let default = jt.default;
                    let mut next_blk: Option<Block> = None;
                    let db = body.block_call(default).block;
                    if cfg.dominates(db, latch) && body.block_call_args(default).is_empty() {
                        next_blk = Some(db);
                    }
                    let mut ambig = false;
                    for &(_, call) in &jt.cases {
                        let cb = body.block_call(call).block;
                        if cfg.dominates(cb, latch) {
                            if !body.block_call_args(call).is_empty() {
                                ambig = true;
                                break;
                            }
                            if let Some(prev) = next_blk {
                                if prev != cb {
                                    ambig = true;
                                    break;
                                }
                            } else {
                                next_blk = Some(cb);
                            }
                        }
                    }
                    if ambig {
                        ok_chain = false;
                        break;
                    }
                    let Some(nb) = next_blk else {
                        ok_chain = false;
                        break;
                    };
                    cur = nb;
                }
                _ => {
                    ok_chain = false;
                    break;
                }
            }
        }
        if !ok_chain || chain.last().copied() != Some(latch) {
            continue;
        }
        let mut in_chain = vec![false; body.blocks.len()];
        in_chain[header.index()] = true;
        for &b in &chain {
            in_chain[b.index()] = true;
        }
        if !is_inv_in_set(&defined_in, &in_chain, limit) {
            continue;
        }

        let mut dirty_pos: Option<(usize, Value)> = None;
        if params.len() == 2 {
            let dpos = 1 - iv_pos;
            let dparam = params[dpos];
            let dback = back_args[dpos];
            if !is_inv_in_set(&defined_in, &in_chain, dback) {
                continue;
            }
            let mut used_in_chain = false;
            for &b in &chain {
                for &inst in &body.blocks[b].insts {
                    body.for_each_arg(inst, |arg| {
                        if arg == dparam {
                            used_in_chain = true;
                        }
                    });
                }
            }
            if !post_test {
                for &inst in &body.blocks[header].insts {
                    body.for_each_arg(inst, |arg| {
                        if arg == dparam {
                            used_in_chain = true;
                        }
                    });
                }
            }
            if used_in_chain {
                continue;
            }
            dirty_pos = Some((dpos, dback));
        }

        let mut load_info: Option<(Value, Value, i32)> = None;
        let mut load_info2: Option<(Value, Value, i32)> = None;
        let mut latch_store: Option<LatchStore> = None;
        let mut side_ok = true;
        for (ci, &blk) in chain.iter().enumerate() {
            let is_latch = ci + 1 == chain.len();
            let insts = &body.blocks[blk].insts;
            let term = *insts.last().unwrap();
            for &inst in insts {
                if inst == term {
                    continue;
                }
                match body.insts[inst] {
                    InstData::Load {
                        ty: Type::I8,
                        addr,
                        offset,
                        flags,
                    } if !flags.volatile => {
                        if load_info.is_none() {
                            load_info = Some((body.inst_results(inst)[0], addr, offset));
                        } else if load_info2.is_none() {
                            load_info2 = Some((body.inst_results(inst)[0], addr, offset));
                        } else {
                            side_ok = false;
                            break;
                        }
                    }
                    InstData::Store {
                        args: [val, addr],
                        offset,
                        flags,
                    } if is_latch && !flags.volatile && val == iv_next && is_inv_in_set(&defined_in, &in_chain, addr) => {
                        if latch_store.is_some() {
                            side_ok = false;
                            break;
                        }
                        latch_store = Some(LatchStore { addr, offset, flags });
                    }
                    d if d.has_side_effects() || matches!(d, InstData::Load { .. }) => {
                        side_ok = false;
                        break;
                    }
                    _ => {}
                }
            }
            if !side_ok {
                break;
            }
        }
        if !side_ok {
            continue;
        }
        let Some((byte_val, load_addr, load_offset)) = load_info else {
            continue;
        };
        let Some(vec_addr) = match_vec_addr(body, &cfg, &defined_in, header, latch, load_addr, iv, iv_ty, 1, 1) else {
            continue;
        };
        if let VecAddr::Indexed { base, .. } = vec_addr
            && !is_inv_in_set(&defined_in, &in_chain, base)
        {
            continue;
        }
        let mut addr2: Option<(VecAddr, i32)> = None;
        let mut byte_val2: Option<Value> = None;
        if let Some((bv2, la2, lo2)) = load_info2 {
            if post_test || latch_store.is_some() || dirty_pos.is_some() || !has_avx512(target_features) {
                continue;
            }
            let Some(va2) = match_vec_addr(body, &cfg, &defined_in, header, latch, la2, iv, iv_ty, 1, 1) else {
                continue;
            };
            if let VecAddr::Indexed { base, .. } = va2
                && !is_inv_in_set(&defined_in, &in_chain, base)
            {
                continue;
            }
            addr2 = Some((va2, lo2));
            byte_val2 = Some(bv2);
        }

        let mut combined_stop: Option<BytePred> = None;
        let mut pred_ok = true;
        let mut all_exits_ret_iv = !post_test && latch_store.is_none() && dirty_pos.is_none() && params.len() == 1;
        let is_ret_iv_blk = |b: Block| -> bool {
            let insts = &body.blocks[b].insts;
            if insts.len() != 1 || !body.blocks[b].params.is_empty() {
                return false;
            }
            if let InstData::Return { args } = body.insts[insts[0]] {
                let list = body.list(args);
                list.len() == 1 && body.resolve(list[0]) == iv
            } else {
                false
            }
        };
        for ci in 0..chain.len().saturating_sub(1) {
            let blk = chain[ci];
            let next_blk = chain[ci + 1];
            let term = *body.blocks[blk].insts.last().unwrap();
            let step_stop = match body.insts[term] {
                InstData::Jump { dest } if body.block_call(dest).block == next_blk => {
                    continue;
                }
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    let tb = body.block_call(then_dest).block;
                    let eb = body.block_call(else_dest).block;
                    if let Some(bv2) = byte_val2 {
                        let Some(InstData::Icmp { cond: icc, args: [x, y] }) = def_data(body, cond) else {
                            pred_ok = false;
                            break;
                        };
                        let pair_match = (x == byte_val && y == bv2) || (x == bv2 && y == byte_val);
                        if !pair_match {
                            pred_ok = false;
                            break;
                        }
                        if eb == next_blk && !in_chain[tb.index()] && icc == IntCC::Ne {
                            all_exits_ret_iv &= is_ret_iv_blk(tb);
                            BytePred::HighBit
                        } else if tb == next_blk && !in_chain[eb.index()] && icc == IntCC::Eq {
                            all_exits_ret_iv &= is_ret_iv_blk(eb);
                            BytePred::HighBit
                        } else {
                            pred_ok = false;
                            break;
                        }
                    } else {
                        let Some(p) = match_byte_pred(body, cond, byte_val, &defined_in, &in_chain, 6) else {
                            pred_ok = false;
                            break;
                        };
                        if eb == next_blk && !in_chain[tb.index()] {
                            all_exits_ret_iv &= is_ret_iv_blk(tb);
                            p
                        } else if tb == next_blk && !in_chain[eb.index()] {
                            all_exits_ret_iv &= is_ret_iv_blk(eb);
                            BytePred::Not(Box::new(p))
                        } else {
                            pred_ok = false;
                            break;
                        }
                    }
                }
                InstData::Switch { arg, table } if byte_val2.is_none() && arg == byte_val => {
                    all_exits_ret_iv = false;
                    let jt = &body.jump_tables[table];
                    let db = body.block_call(jt.default).block;
                    let entries = &jt.cases;
                    if db == next_blk {
                        let mut stop_vals: Vec<u8> = Vec::new();
                        for &(v, call) in entries {
                            let cb = body.block_call(call).block;
                            if cb == next_blk {
                                continue;
                            }
                            if in_chain[cb.index()] || v > 255 {
                                pred_ok = false;
                                break;
                            }
                            stop_vals.push(v as u8);
                        }
                        if !pred_ok || stop_vals.is_empty() || stop_vals.len() > 4 {
                            pred_ok = false;
                            break;
                        }
                        let mut acc = BytePred::EqConst(stop_vals[0]);
                        for &sv in &stop_vals[1..] {
                            acc = BytePred::Or(Box::new(acc), Box::new(BytePred::EqConst(sv)));
                        }
                        acc
                    } else if !in_chain[db.index()] {
                        let mut cont_vals: Vec<u8> = Vec::new();
                        for &(v, call) in entries {
                            let cb = body.block_call(call).block;
                            if cb == next_blk {
                                if v > 255 {
                                    pred_ok = false;
                                    break;
                                }
                                cont_vals.push(v as u8);
                            } else if in_chain[cb.index()] {
                                pred_ok = false;
                                break;
                            }
                        }
                        if !pred_ok || cont_vals.is_empty() || cont_vals.len() > 4 {
                            pred_ok = false;
                            break;
                        }
                        let mut acc = BytePred::EqConst(cont_vals[0]);
                        for &cv in &cont_vals[1..] {
                            acc = BytePred::Or(Box::new(acc), Box::new(BytePred::EqConst(cv)));
                        }
                        BytePred::Not(Box::new(acc))
                    } else {
                        pred_ok = false;
                        break;
                    }
                }
                _ => {
                    pred_ok = false;
                    break;
                }
            };
            combined_stop = Some(match combined_stop {
                None => step_stop,
                Some(prev) => BytePred::Or(Box::new(prev), Box::new(step_stop)),
            });
        }
        if !pred_ok {
            continue;
        }
        let Some(stop_pred) = combined_stop else {
            continue;
        };
        if stop_pred.cost() > 10 {
            continue;
        }

        let Some(&entry_term) = body.blocks[entry_pred].insts.last() else {
            continue;
        };
        let mut entry_call = None;
        let mut multi_entry = false;
        crate::cfg::for_each_successor(body, entry_term, |call| {
            if body.block_call(call).block == header {
                if entry_call.is_some() {
                    multi_entry = true;
                }
                entry_call = Some(call);
            }
        });
        let Some(entry_call) = entry_call else {
            continue;
        };
        if multi_entry || body.block_call_args(entry_call).len() != params.len() {
            continue;
        }

        let init_iv = body.resolve(body.block_call_args(entry_call)[iv_pos]);
        let min_vec_bytes = if post_test { 17 } else { 16 };
        let Some(bound1) = prove_byte_scan_bound(
            module,
            body,
            &cfg,
            &defined_in,
            noalias,
            header,
            vec_addr,
            load_offset,
            init_iv,
            iv_ty,
            limit,
            min_vec_bytes,
        ) else {
            continue;
        };
        let bound2 = if let Some((va2, lo2)) = addr2 {
            let Some(b2) = prove_byte_scan_bound(
                module,
                body,
                &cfg,
                &defined_in,
                noalias,
                header,
                va2,
                lo2,
                init_iv,
                iv_ty,
                limit,
                64,
            ) else {
                continue;
            };
            Some(b2)
        } else {
            None
        };
        touched[header.index()] = true;
        for &b in &chain {
            touched[b.index()] = true;
        }
        plans.push(ByteScanPlan {
            header,
            entry_call,
            iv_pos,
            dirty_pos,
            post_test,
            iv_ty,
            limit,
            addr: vec_addr,
            load_offset,
            addr2,
            bound1,
            bound2,
            stop_pred,
            latch_store,
            direct_return_iv: all_exits_ret_iv,
        });
    }
    drop(cfg);
    put_vecopt_scratch(defined_in, touched);
    if plans.is_empty() {
        return false;
    }
    let use_zmm = has_avx512(target_features);
    let mut applied = false;
    for plan in &plans {
        if use_zmm
            && !plan.post_test
            && plan.latch_store.is_none()
            && plan.dirty_pos.is_none()
            && bound_allows_zmm(plan.bound1)
            && plan.bound2.is_none_or(bound_allows_zmm)
        {
            apply_byte_scan_zmm(body, plan);
            applied = true;
        } else if plan.addr2.is_none() {
            apply_byte_scan(body, plan);
            applied = true;
        }
    }
    applied
}

const SLP_DEPTH_MAX: usize = 8;
const SLP_ADDR_STEPS_MAX: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SlpBase {
    Slot(u32),
    Data(u32),
    Val(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct SlpAddrKey {
    base: SlpBase,
    index: Option<(u32, i64)>,
    byte_offset: i64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SlpSignKind {
    Abs,
    Neg,
    NegAbs,
}

enum SlpNode {
    Load {
        load_inst0: Inst,
        addr0: Value,
        offset0: i32,
        align: u32,
    },
    Splat(Value),
    Const(u128),
    SignOp {
        kind: SlpSignKind,
        arg: Box<SlpNode>,
    },
    BinOp {
        op: VectorOp,
        lhs: Box<SlpNode>,
        rhs: Box<SlpNode>,
    },
    FMinMax {
        op: VectorOp,
        lhs: Box<SlpNode>,
        rhs: Box<SlpNode>,
    },
    FcmpSelect {
        cond: FloatCC,
        cmp_a: Box<SlpNode>,
        cmp_b: Box<SlpNode>,
        when_true: Box<SlpNode>,
        when_false: Box<SlpNode>,
    },
    MulSmallConst {
        arg: Box<SlpNode>,
        k: u64,
    },
    ShiftImm {
        op: VectorShiftOp,
        arg: Box<SlpNode>,
        shift: u8,
    },
    RotateImm {
        arg: Box<SlpNode>,
        left: u8,
    },
    IntUnary {
        op: UnaryOp,
        arg: Box<SlpNode>,
    },
}

struct SlpStoreEntry {
    inst: Inst,
    pos: usize,
    val: Value,
    addr: Value,
    offset: i32,
    align: u32,
    key: SlpAddrKey,
}

struct SlpMemOp {
    pos: usize,
    is_barrier: bool,
    is_load: bool,
    mem_key: Option<(SlpAddrKey, i64)>,
}

struct SlpPlan {
    lanes: Lanes,
    store_pos_max: usize,
    store_addr0: Value,
    store_offset0: i32,
    store_align: u32,
    tree: SlpNode,
}

fn peel_idx_add_i64(body: &Body, mut v: Value) -> (Value, i64) {
    let mut addend = 0i64;
    for _ in 0..SLP_ADDR_STEPS_MAX {
        v = body.resolve(v);
        match def_data(body, v) {
            Some(InstData::Binary { op: BinaryOp::Iadd, args }) if matches!(body.value_type(v), Type::I64 | Type::Ptr) => {
                if let Some(k) = iconst_of(body, args[1]) {
                    addend = addend.wrapping_add(k as i64);
                    v = args[0];
                    continue;
                }
                if let Some(k) = iconst_of(body, args[0]) {
                    addend = addend.wrapping_add(k as i64);
                    v = args[1];
                    continue;
                }
            }
            Some(InstData::Binary { op: BinaryOp::Isub, args }) if matches!(body.value_type(v), Type::I64 | Type::Ptr) => {
                if let Some(k) = iconst_of(body, args[1]) {
                    addend = addend.wrapping_sub(k as i64);
                    v = args[0];
                    continue;
                }
            }
            _ => {}
        }
        break;
    }
    (body.resolve(v), addend)
}

fn peel_scaled_term(body: &Body, v: Value) -> Option<(Value, i64, i64)> {
    let mut v = body.resolve(v);
    if let Some(InstData::Cast {
        op: CastOp::Bitcast,
        to: Type::Ptr,
        arg,
    }) = def_data(body, v)
    {
        v = body.resolve(arg);
    }
    match def_data(body, v) {
        Some(InstData::Binary { op: BinaryOp::Ishl, args }) => {
            let sh = iconst_of(body, args[1])?;
            if sh >= 62 {
                return None;
            }
            let scale = 1i64 << sh;
            let raw = body.resolve(args[0]);
            let inner = match def_data(body, raw) {
                Some(InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg,
                }) => body.resolve(arg),
                _ => raw,
            };
            if !matches!(body.value_type(inner), Type::I64 | Type::Ptr) {
                return None;
            }
            let (idx, addend) = peel_idx_add_i64(body, inner);
            let off = addend.checked_mul(scale)?;
            Some((idx, scale, off))
        }
        Some(InstData::Binary { op: BinaryOp::Imul, args }) => {
            for &(raw_a, raw_b) in &[(args[0], args[1]), (args[1], args[0])] {
                if let Some(k) = iconst_of(body, raw_b)
                    && let Ok(scale) = i64::try_from(k)
                    && scale > 0
                {
                    let raw = body.resolve(raw_a);
                    let inner = match def_data(body, raw) {
                        Some(InstData::Cast {
                            op: CastOp::Bitcast,
                            to: Type::Ptr,
                            arg,
                        }) => body.resolve(arg),
                        _ => raw,
                    };
                    if !matches!(body.value_type(inner), Type::I64 | Type::Ptr) {
                        return None;
                    }
                    let (idx, addend) = peel_idx_add_i64(body, inner);
                    let off = addend.checked_mul(scale)?;
                    return Some((idx, scale, off));
                }
            }
            None
        }
        _ => None,
    }
}

fn slp_base_of(body: &Body, mut cur: Value, mut total_off: i64) -> Option<(SlpBase, i64)> {
    for _ in 0..SLP_ADDR_STEPS_MAX {
        cur = body.resolve(cur);
        match def_data(body, cur) {
            Some(InstData::StackAddr { slot, offset }) => {
                total_off = total_off.checked_add(i64::from(offset))?;
                return Some((SlpBase::Slot(slot.0), total_off));
            }
            Some(InstData::DataAddr { data, offset }) => {
                total_off = total_off.checked_add(i64::from(offset))?;
                return Some((SlpBase::Data(data.0), total_off));
            }
            Some(InstData::Binary { op: BinaryOp::Iadd, args }) => {
                if let Some(k) = iconst_of(body, args[1]) {
                    total_off = total_off.checked_add(k as i64)?;
                    cur = args[0];
                    continue;
                }
                if let Some(k) = iconst_of(body, args[0]) {
                    total_off = total_off.checked_add(k as i64)?;
                    cur = args[1];
                    continue;
                }
            }
            Some(InstData::Binary { op: BinaryOp::Isub, args }) => {
                if let Some(k) = iconst_of(body, args[1]) {
                    total_off = total_off.checked_sub(k as i64)?;
                    cur = args[0];
                    continue;
                }
            }
            _ => {}
        }
        break;
    }
    Some((SlpBase::Val(cur.0), total_off))
}

fn decompose_slp_addr(body: &Body, addr: Value, offset: i32) -> Option<SlpAddrKey> {
    let mut cur = body.resolve(addr);
    let mut total_off = i64::from(offset);
    let mut index: Option<(u32, i64)> = None;
    for _ in 0..SLP_ADDR_STEPS_MAX {
        cur = body.resolve(cur);
        match def_data(body, cur) {
            Some(InstData::Binary { op: BinaryOp::Iadd, args }) => {
                if let Some(k) = iconst_of(body, args[1]) {
                    total_off = total_off.checked_add(k as i64)?;
                    cur = args[0];
                    continue;
                }
                if let Some(k) = iconst_of(body, args[0]) {
                    total_off = total_off.checked_add(k as i64)?;
                    cur = args[1];
                    continue;
                }
                if index.is_none() {
                    if let Some((idx, scale, off)) = peel_scaled_term(body, args[1]) {
                        total_off = total_off.checked_add(off)?;
                        index = Some((idx.0, scale));
                        cur = args[0];
                        continue;
                    }
                    if let Some((idx, scale, off)) = peel_scaled_term(body, args[0]) {
                        total_off = total_off.checked_add(off)?;
                        index = Some((idx.0, scale));
                        cur = args[1];
                        continue;
                    }
                }
            }
            Some(InstData::Binary { op: BinaryOp::Isub, args }) => {
                if let Some(k) = iconst_of(body, args[1]) {
                    total_off = total_off.checked_sub(k as i64)?;
                    cur = args[0];
                    continue;
                }
            }
            _ => {}
        }
        break;
    }
    let (base, byte_offset) = slp_base_of(body, cur, total_off)?;
    Some(SlpAddrKey { base, index, byte_offset })
}

fn is_slp_barrier(data: InstData) -> bool {
    matches!(
        data,
        InstData::Call { .. }
            | InstData::TailCall { .. }
            | InstData::Invoke { .. }
            | InstData::Memcpy { .. }
            | InstData::Memmove { .. }
            | InstData::Memset { .. }
            | InstData::AtomicLoad { .. }
            | InstData::AtomicStore { .. }
            | InstData::AtomicRmw { .. }
            | InstData::AtomicCas { .. }
            | InstData::Fence { .. }
            | InstData::Trap
            | InstData::Unreachable
            | InstData::Arm { .. }
            | InstData::X86 { .. }
            | InstData::Binary {
                op: BinaryOp::Sdiv | BinaryOp::Udiv | BinaryOp::Srem | BinaryOp::Urem,
                ..
            }
    ) || matches!(
        data,
        InstData::Load { flags, .. } | InstData::Store { flags, .. } if flags.volatile
    )
}

fn slp_bases_disjoint(body: &Body, noalias: &[Option<u32>], a: SlpBase, b: SlpBase) -> bool {
    if a == b {
        return false;
    }
    match (a, b) {
        (SlpBase::Slot(s1), SlpBase::Slot(s2)) => s1 != s2,
        (SlpBase::Slot(_), SlpBase::Data(_)) | (SlpBase::Data(_), SlpBase::Slot(_)) => true,
        (SlpBase::Slot(_), SlpBase::Val(v)) | (SlpBase::Val(v), SlpBase::Slot(_)) => {
            matches!(body.values[Value::new(v as usize)].def, ValueDef::Param(pblk, _) if pblk == body.entry())
        }
        (SlpBase::Data(_), SlpBase::Val(v)) | (SlpBase::Val(v), SlpBase::Data(_)) => {
            matches!(
                body.values[Value::new(v as usize)].def,
                ValueDef::Param(pblk, pidx)
                    if pblk == body.entry() && noalias.get(pidx as usize).copied().flatten().is_some()
            )
        }
        (SlpBase::Val(v1), SlpBase::Val(v2)) => {
            let entry = body.entry();
            if let (ValueDef::Param(b1, i1), ValueDef::Param(b2, i2)) =
                (body.values[Value::new(v1 as usize)].def, body.values[Value::new(v2 as usize)].def)
                && b1 == entry
                && b2 == entry
                && i1 != i2
            {
                let na1 = noalias.get(i1 as usize).copied().flatten().is_some();
                let na2 = noalias.get(i2 as usize).copied().flatten().is_some();
                na1 || na2
            } else {
                false
            }
        }
        _ => false,
    }
}

fn slp_ranges_disjoint(body: &Body, noalias: &[Option<u32>], a: SlpAddrKey, a_len: i64, b: SlpAddrKey, b_len: i64) -> bool {
    if a.base == b.base && a.index == b.index {
        let Some(a_end) = a.byte_offset.checked_add(a_len) else {
            return false;
        };
        let Some(b_end) = b.byte_offset.checked_add(b_len) else {
            return false;
        };
        return a_end <= b.byte_offset || b_end <= a.byte_offset;
    }
    slp_bases_disjoint(body, noalias, a.base, b.base)
}

#[allow(clippy::too_many_arguments)]
fn slp_has_intervening_conflict(
    body: &Body,
    noalias: &[Option<u32>],
    mem_ops: &[SlpMemOp],
    lo_pos: usize,
    hi_pos: usize,
    target_key: SlpAddrKey,
    target_len: i64,
    ignore_positions: &[usize],
) -> bool {
    for op in mem_ops {
        if op.pos <= lo_pos || op.pos >= hi_pos {
            continue;
        }
        if ignore_positions.contains(&op.pos) {
            continue;
        }
        if op.is_barrier {
            return true;
        }
        if op.is_load {
            continue;
        }
        let Some((skey, slen)) = op.mem_key else {
            return true;
        };
        if !slp_ranges_disjoint(body, noalias, skey, slen, target_key, target_len) {
            return true;
        }
    }
    false
}

fn slp_has_intervening_load_conflict(
    body: &Body,
    noalias: &[Option<u32>],
    mem_ops: &[SlpMemOp],
    group_store_keys: &[(usize, SlpAddrKey, i64)],
    max_spos: usize,
) -> bool {
    for op in mem_ops {
        if !op.is_load || op.pos >= max_spos {
            continue;
        }
        for &(spos, skey, slen) in group_store_keys {
            if spos < op.pos {
                let Some((lkey, llen)) = op.mem_key else {
                    return true;
                };
                if !slp_ranges_disjoint(body, noalias, skey, slen, lkey, llen) {
                    return true;
                }
            }
        }
    }
    false
}

struct SlpBlockCtx<'a> {
    body: &'a Body,
    noalias: &'a [Option<u32>],
    inst_pos: &'a [u32],
    mem_ops: &'a [SlpMemOp],
    group_store_keys: &'a [(usize, SlpAddrKey, i64)],
    max_store_pos: usize,
}

fn match_slp_node(ctx: &SlpBlockCtx<'_>, vals: &[Value], lanes: Lanes, depth: usize) -> Option<SlpNode> {
    if depth >= SLP_DEPTH_MAX {
        return None;
    }
    let count = lanes.count() as usize;
    assert_eq!(vals.len(), count);
    let ty = lanes.lane();
    let lane_bytes = i64::from(ty.bytes());
    let mut resolved = [Value(0); 4];
    for (i, &v) in vals.iter().enumerate() {
        let r = ctx.body.resolve(v);
        if ctx.body.value_type(r) != ty {
            return None;
        }
        resolved[i] = r;
    }
    let rvals = &resolved[..count];

    if rvals.iter().all(|&v| v == rvals[0]) {
        if let Some(InstData::Fconst { bits, .. }) = def_data(ctx.body, rvals[0]) {
            return Some(SlpNode::Const(slp_lane_pattern(lanes, u128::from(bits))));
        }
        if let Some(imm) = iconst_of(ctx.body, rvals[0]) {
            return Some(SlpNode::Const(slp_lane_pattern(lanes, imm & ty.mask())));
        }
        if let Some(def_i) = def_inst(ctx.body, rvals[0]) {
            let p = ctx.inst_pos[def_i.index()];
            if p != u32::MAX && (p as usize) >= ctx.max_store_pos {
                return None;
            }
        }
        return Some(SlpNode::Splat(rvals[0]));
    }

    let mut all_const = true;
    let mut packed = 0u128;
    for (i, &v) in rvals.iter().enumerate() {
        if let Some(InstData::Fconst { ty: cty, bits }) = def_data(ctx.body, v)
            && cty == ty
        {
            packed = lanes.set(packed, i as u32, u128::from(bits));
        } else if !lanes.is_float()
            && let Some(imm) = iconst_of(ctx.body, v)
        {
            packed = lanes.set(packed, i as u32, imm & ty.mask());
        } else {
            all_const = false;
            break;
        }
    }
    if all_const {
        return Some(SlpNode::Const(packed));
    }

    if let Some(node) = match_slp_load(ctx, rvals, lanes, lane_bytes) {
        return Some(node);
    }

    if lanes.is_float() {
        if let Some(node) = match_slp_sign(ctx, rvals, lanes, depth) {
            return Some(node);
        }

        if let Some(node) = match_slp_fcmp_select(ctx, rvals, lanes, depth) {
            return Some(node);
        }
    } else if let Some(node) = match_slp_int_unary(ctx, rvals, lanes, depth) {
        return Some(node);
    }

    if let Some(node) = match_slp_binop(ctx, rvals, lanes, depth) {
        return Some(node);
    }

    None
}

fn match_slp_load(ctx: &SlpBlockCtx<'_>, rvals: &[Value], lanes: Lanes, lane_bytes: i64) -> Option<SlpNode> {
    let count = rvals.len();
    let ty = lanes.lane();
    let mut load_insts = [Inst(0); 4];
    let mut load_positions = [0usize; 4];
    let mut keys = [SlpAddrKey {
        base: SlpBase::Val(0),
        index: None,
        byte_offset: 0,
    }; 4];
    let mut addr0 = Value(0);
    let mut offset0 = 0i32;
    let mut align0 = 1u32;

    for (i, &v) in rvals.iter().enumerate() {
        let inst = def_inst(ctx.body, v)?;
        let pos = ctx.inst_pos[inst.index()];
        if pos == u32::MAX || (pos as usize) >= ctx.max_store_pos {
            return None;
        }
        let InstData::Load {
            ty: lty,
            flags,
            offset,
            addr,
        } = ctx.body.insts[inst]
        else {
            return None;
        };
        if flags.volatile || lty != ty {
            return None;
        }
        let key = decompose_slp_addr(ctx.body, addr, offset)?;
        if i == 0 {
            addr0 = ctx.body.resolve(addr);
            offset0 = offset;
            align0 = flags.align().min(ty.bytes());
        } else {
            if key.base != keys[0].base || key.index != keys[0].index {
                return None;
            }
            let expected_off = keys[0].byte_offset.checked_add((i as i64) * lane_bytes)?;
            if key.byte_offset != expected_off {
                return None;
            }
        }
        load_insts[i] = inst;
        load_positions[i] = pos as usize;
        keys[i] = key;
    }

    let pos0 = load_positions[0];
    let vec_bytes = lane_bytes * (count as i64);
    for i in 0..count {
        let pi = load_positions[i];
        let (lo, hi) = if pos0 <= pi { (pos0, pi) } else { (pi, pos0) };
        if lo < hi && slp_has_intervening_conflict(ctx.body, ctx.noalias, ctx.mem_ops, lo, hi, keys[i], lane_bytes, &[]) {
            return None;
        }
        for &(spos, skey, slen) in ctx.group_store_keys {
            if spos < pi && !slp_ranges_disjoint(ctx.body, ctx.noalias, skey, slen, keys[i], lane_bytes) {
                return None;
            }
        }
    }
    let min_lp = *load_positions[..count].iter().min().unwrap();
    let max_lp = *load_positions[..count].iter().max().unwrap();
    for op in ctx.mem_ops.iter().rev() {
        if op.pos >= max_lp {
            continue;
        }
        if op.is_barrier {
            break;
        }
        if !op.is_load
            && let Some((skey, slen)) = op.mem_key
            && slen < vec_bytes
        {
            for i in 0..count {
                if op.pos < load_positions[i] && !slp_ranges_disjoint(ctx.body, ctx.noalias, skey, slen, keys[i], lane_bytes) {
                    return None;
                }
            }
        }
    }
    if min_lp < max_lp && slp_has_intervening_conflict(ctx.body, ctx.noalias, ctx.mem_ops, min_lp, max_lp, keys[0], vec_bytes, &[]) {
        let mut group_pos = [0usize; 4];
        for (idx, &(spos, _, _)) in ctx.group_store_keys.iter().enumerate() {
            group_pos[idx] = spos;
        }
        if slp_has_intervening_conflict(
            ctx.body,
            ctx.noalias,
            ctx.mem_ops,
            min_lp,
            max_lp,
            keys[0],
            vec_bytes,
            &group_pos[..ctx.group_store_keys.len()],
        ) {
            return None;
        }
        for &(spos, skey, slen) in ctx.group_store_keys {
            if spos > min_lp && spos < max_lp {
                for i in 0..count {
                    if spos < load_positions[i] && !slp_ranges_disjoint(ctx.body, ctx.noalias, skey, slen, keys[i], lane_bytes) {
                        return None;
                    }
                }
            }
        }
    }

    Some(SlpNode::Load {
        load_inst0: load_insts[0],
        addr0,
        offset0,
        align: align0,
    })
}

fn match_slp_sign(ctx: &SlpBlockCtx<'_>, rvals: &[Value], lanes: Lanes, depth: usize) -> Option<SlpNode> {
    let count = rvals.len();
    let mut first_op: Option<UnaryOp> = None;
    let mut inner = [Value(0); 4];
    for (i, &v) in rvals.iter().enumerate() {
        let InstData::Unary { op, arg } = def_data(ctx.body, v)? else {
            return None;
        };
        if !matches!(op, UnaryOp::Fabs | UnaryOp::Fneg) {
            return None;
        }
        match first_op {
            None => first_op = Some(op),
            Some(prev) if prev != op => return None,
            _ => {}
        }
        inner[i] = ctx.body.resolve(arg);
    }
    let op = first_op?;
    let mut inner2 = [Value(0); 4];
    if op == UnaryOp::Fneg {
        let mut all_fabs = true;
        for (i, &iv) in inner[..count].iter().enumerate() {
            if let Some(InstData::Unary { op: UnaryOp::Fabs, arg }) = def_data(ctx.body, iv) {
                inner2[i] = ctx.body.resolve(arg);
            } else {
                all_fabs = false;
                break;
            }
        }
        if all_fabs && let Some(arg_node) = match_slp_node(ctx, &inner2[..count], lanes, depth + 1) {
            return Some(SlpNode::SignOp {
                kind: SlpSignKind::NegAbs,
                arg: Box::new(arg_node),
            });
        }
    } else if op == UnaryOp::Fabs {
        let mut all_fneg = true;
        for (i, &iv) in inner[..count].iter().enumerate() {
            if let Some(InstData::Unary { op: UnaryOp::Fneg, arg }) = def_data(ctx.body, iv) {
                inner2[i] = ctx.body.resolve(arg);
            } else {
                all_fneg = false;
                break;
            }
        }
        if all_fneg && let Some(arg_node) = match_slp_node(ctx, &inner2[..count], lanes, depth + 1) {
            return Some(SlpNode::SignOp {
                kind: SlpSignKind::Abs,
                arg: Box::new(arg_node),
            });
        }
    }
    let arg_node = match_slp_node(ctx, &inner[..count], lanes, depth + 1)?;
    let kind = if op == UnaryOp::Fabs { SlpSignKind::Abs } else { SlpSignKind::Neg };
    Some(SlpNode::SignOp {
        kind,
        arg: Box::new(arg_node),
    })
}

fn match_slp_int_unary(ctx: &SlpBlockCtx<'_>, rvals: &[Value], lanes: Lanes, depth: usize) -> Option<SlpNode> {
    let count = rvals.len();
    let mut first_op: Option<UnaryOp> = None;
    let mut args = [Value(0); 4];
    for (i, &v) in rvals.iter().enumerate() {
        let InstData::Unary { op, arg } = def_data(ctx.body, v)? else {
            return None;
        };
        if !matches!(op, UnaryOp::Bnot | UnaryOp::Ineg) {
            return None;
        }
        match first_op {
            None => first_op = Some(op),
            Some(prev) if prev != op => return None,
            _ => {}
        }
        args[i] = ctx.body.resolve(arg);
    }
    let op = first_op?;
    let arg_node = match_slp_node(ctx, &args[..count], lanes, depth + 1)?;
    Some(SlpNode::IntUnary {
        op,
        arg: Box::new(arg_node),
    })
}

fn match_slp_binop(ctx: &SlpBlockCtx<'_>, rvals: &[Value], lanes: Lanes, depth: usize) -> Option<SlpNode> {
    let count = rvals.len();
    let mut first_bin: Option<BinaryOp> = None;
    let mut lhs = [Value(0); 4];
    let mut rhs = [Value(0); 4];
    for (i, &v) in rvals.iter().enumerate() {
        let InstData::Binary { op, args } = def_data(ctx.body, v)? else {
            return None;
        };
        match first_bin {
            None => first_bin = Some(op),
            Some(prev) if prev != op => return None,
            _ => {}
        }
        lhs[i] = ctx.body.resolve(args[0]);
        rhs[i] = ctx.body.resolve(args[1]);
    }
    let bin = first_bin?;
    if !lanes.is_float() && matches!(bin, BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr) {
        let shift_op = match bin {
            BinaryOp::Ishl => VectorShiftOp::Shl,
            BinaryOp::Ushr => VectorShiftOp::ShrU,
            BinaryOp::Sshr => VectorShiftOp::ShrS,
            _ => unreachable!(),
        };
        if !shift_op.legal(lanes) {
            return None;
        }
        let bits = u128::from(lanes.lane_bits());
        let first_s = iconst_of(ctx.body, rhs[0])? & (bits - 1);
        for &rv in &rhs[1..count] {
            if (iconst_of(ctx.body, rv)? & (bits - 1)) != first_s {
                return None;
            }
        }
        let lhs_node = match_slp_node(ctx, &lhs[..count], lanes, depth + 1)?;
        return Some(SlpNode::ShiftImm {
            op: shift_op,
            arg: Box::new(lhs_node),
            shift: first_s as u8,
        });
    }
    if matches!(lanes, Lanes::I32x4 | Lanes::I64x2) && matches!(bin, BinaryOp::Rotl | BinaryOp::Rotr) {
        let bits = u128::from(lanes.lane_bits());
        let first_s = iconst_of(ctx.body, rhs[0])? & (bits - 1);
        for &rv in &rhs[1..count] {
            if (iconst_of(ctx.body, rv)? & (bits - 1)) != first_s {
                return None;
            }
        }
        let lhs_node = match_slp_node(ctx, &lhs[..count], lanes, depth + 1)?;
        let left = if bin == BinaryOp::Rotl {
            first_s
        } else {
            (bits - first_s) & (bits - 1)
        };
        if left == 0 {
            return Some(lhs_node);
        }
        return Some(SlpNode::RotateImm {
            arg: Box::new(lhs_node),
            left: left as u8,
        });
    }
    let vop = if lanes.is_float() {
        match bin {
            BinaryOp::Fadd => VectorOp::Add,
            BinaryOp::Fsub => VectorOp::Sub,
            BinaryOp::Fmul => VectorOp::Mul,
            BinaryOp::Fdiv => VectorOp::Div,
            _ => return None,
        }
    } else {
        match bin {
            BinaryOp::Iadd => VectorOp::Add,
            BinaryOp::Isub => VectorOp::Sub,
            BinaryOp::Band => VectorOp::And,
            BinaryOp::Bor => VectorOp::Or,
            BinaryOp::Bxor => VectorOp::Xor,
            BinaryOp::Imul => VectorOp::Mul,
            _ => return None,
        }
    };
    if !vop.legal(lanes) {
        return None;
    }
    if !lanes.is_float() && vop == VectorOp::And {
        let all_ones = lanes.lane().mask();
        let peel_not = |v: Value| -> Option<Value> {
            match def_data(ctx.body, v)? {
                InstData::Unary { op: UnaryOp::Bnot, arg } => Some(ctx.body.resolve(arg)),
                InstData::Binary { op: BinaryOp::Bxor, args } if iconst_of(ctx.body, args[1]).map(|k| k & all_ones) == Some(all_ones) => {
                    Some(ctx.body.resolve(args[0]))
                }
                InstData::Binary { op: BinaryOp::Bxor, args } if iconst_of(ctx.body, args[0]).map(|k| k & all_ones) == Some(all_ones) => {
                    Some(ctx.body.resolve(args[1]))
                }
                _ => None,
            }
        };
        let mut inv = [Value(0); 4];
        let mut oth = [Value(0); 4];
        let mut all_not = true;
        for i in 0..count {
            if let Some(x) = peel_not(lhs[i]) {
                inv[i] = x;
                oth[i] = rhs[i];
            } else if let Some(x) = peel_not(rhs[i]) {
                inv[i] = x;
                oth[i] = lhs[i];
            } else {
                all_not = false;
                break;
            }
        }
        if all_not {
            let inv_node = match_slp_node(ctx, &inv[..count], lanes, depth + 1)?;
            let oth_node = match_slp_node(ctx, &oth[..count], lanes, depth + 1)?;
            return Some(SlpNode::BinOp {
                op: VectorOp::AndNot,
                lhs: Box::new(inv_node),
                rhs: Box::new(oth_node),
            });
        }
    }
    if !lanes.is_float() && vop == VectorOp::Mul {
        let mask = lanes.lane().mask();
        let all_rhs_k = iconst_of(ctx.body, rhs[0])
            .map(|k| k & mask)
            .filter(|&k| rhs[1..count].iter().all(|&v| iconst_of(ctx.body, v).map(|x| x & mask) == Some(k)));
        if let Some(k) = all_rhs_k
            && is_fast_small_mul(lanes, k)
        {
            let lhs_node = match_slp_node(ctx, &lhs[..count], lanes, depth + 1)?;
            return Some(SlpNode::MulSmallConst {
                arg: Box::new(lhs_node),
                k: k as u64,
            });
        }
        let all_lhs_k = iconst_of(ctx.body, lhs[0])
            .map(|k| k & mask)
            .filter(|&k| lhs[1..count].iter().all(|&v| iconst_of(ctx.body, v).map(|x| x & mask) == Some(k)));
        if let Some(k) = all_lhs_k
            && is_fast_small_mul(lanes, k)
        {
            let rhs_node = match_slp_node(ctx, &rhs[..count], lanes, depth + 1)?;
            return Some(SlpNode::MulSmallConst {
                arg: Box::new(rhs_node),
                k: k as u64,
            });
        }
    }
    let lhs_node = match_slp_node(ctx, &lhs[..count], lanes, depth + 1)?;
    let rhs_node = match_slp_node(ctx, &rhs[..count], lanes, depth + 1)?;
    Some(SlpNode::BinOp {
        op: vop,
        lhs: Box::new(lhs_node),
        rhs: Box::new(rhs_node),
    })
}

fn match_slp_fcmp_select(ctx: &SlpBlockCtx<'_>, rvals: &[Value], lanes: Lanes, depth: usize) -> Option<SlpNode> {
    let count = rvals.len();
    let ty = lanes.lane();
    let mut expected_cond: Option<FloatCC> = None;
    let mut cmp_a = [Value(0); 4];
    let mut cmp_b = [Value(0); 4];
    let mut when_t = [Value(0); 4];
    let mut when_f = [Value(0); 4];

    for (i, &v) in rvals.iter().enumerate() {
        let InstData::Select { args: [c, t, f] } = def_data(ctx.body, v)? else {
            return None;
        };
        let InstData::Fcmp { cond, args: [a, b] } = def_data(ctx.body, c)? else {
            return None;
        };
        let ra = ctx.body.resolve(a);
        let rb = ctx.body.resolve(b);
        if ctx.body.value_type(ra) != ty || ctx.body.value_type(rb) != ty {
            return None;
        }
        match expected_cond {
            None => expected_cond = Some(cond),
            Some(prev) if prev != cond => return None,
            _ => {}
        }
        cmp_a[i] = ra;
        cmp_b[i] = rb;
        when_t[i] = ctx.body.resolve(t);
        when_f[i] = ctx.body.resolve(f);
    }

    let cond = expected_cond?;
    let t_eq_a = (0..count).all(|i| when_t[i] == cmp_a[i]);
    let f_eq_b = (0..count).all(|i| when_f[i] == cmp_b[i]);
    let t_eq_b = (0..count).all(|i| when_t[i] == cmp_b[i]);
    let f_eq_a = (0..count).all(|i| when_f[i] == cmp_a[i]);

    if cond == FloatCC::Olt && t_eq_a && f_eq_b {
        let a_node = match_slp_node(ctx, &cmp_a[..count], lanes, depth + 1)?;
        let b_node = match_slp_node(ctx, &cmp_b[..count], lanes, depth + 1)?;
        return Some(SlpNode::FMinMax {
            op: VectorOp::FMin,
            lhs: Box::new(a_node),
            rhs: Box::new(b_node),
        });
    }
    if cond == FloatCC::Olt && t_eq_b && f_eq_a {
        let b_node = match_slp_node(ctx, &cmp_b[..count], lanes, depth + 1)?;
        let a_node = match_slp_node(ctx, &cmp_a[..count], lanes, depth + 1)?;
        return Some(SlpNode::FMinMax {
            op: VectorOp::FMax,
            lhs: Box::new(b_node),
            rhs: Box::new(a_node),
        });
    }
    if cond == FloatCC::Ogt && t_eq_a && f_eq_b {
        let a_node = match_slp_node(ctx, &cmp_a[..count], lanes, depth + 1)?;
        let b_node = match_slp_node(ctx, &cmp_b[..count], lanes, depth + 1)?;
        return Some(SlpNode::FMinMax {
            op: VectorOp::FMax,
            lhs: Box::new(a_node),
            rhs: Box::new(b_node),
        });
    }
    if cond == FloatCC::Ogt && t_eq_b && f_eq_a {
        let b_node = match_slp_node(ctx, &cmp_b[..count], lanes, depth + 1)?;
        let a_node = match_slp_node(ctx, &cmp_a[..count], lanes, depth + 1)?;
        return Some(SlpNode::FMinMax {
            op: VectorOp::FMin,
            lhs: Box::new(b_node),
            rhs: Box::new(a_node),
        });
    }

    let a_node = match_slp_node(ctx, &cmp_a[..count], lanes, depth + 1)?;
    let b_node = match_slp_node(ctx, &cmp_b[..count], lanes, depth + 1)?;
    let t_node = match_slp_node(ctx, &when_t[..count], lanes, depth + 1)?;
    let f_node = match_slp_node(ctx, &when_f[..count], lanes, depth + 1)?;
    Some(SlpNode::FcmpSelect {
        cond,
        cmp_a: Box::new(a_node),
        cmp_b: Box::new(b_node),
        when_true: Box::new(t_node),
        when_false: Box::new(f_node),
    })
}

fn slp_tree_is_profitable(node: &SlpNode) -> bool {
    matches!(
        node,
        SlpNode::SignOp { .. }
            | SlpNode::BinOp { .. }
            | SlpNode::FMinMax { .. }
            | SlpNode::FcmpSelect { .. }
            | SlpNode::MulSmallConst { .. }
            | SlpNode::ShiftImm { .. }
            | SlpNode::RotateImm { .. }
            | SlpNode::IntUnary { .. }
    )
}

fn gather_slp_load_keys(body: &Body, node: &SlpNode, out: &mut Vec<SlpAddrKey>) {
    match node {
        SlpNode::Load { addr0, offset0, .. } => {
            if let Some(k) = decompose_slp_addr(body, *addr0, *offset0) {
                out.push(k);
            }
        }
        SlpNode::Splat(_) | SlpNode::Const(_) => {}
        SlpNode::SignOp { arg, .. }
        | SlpNode::MulSmallConst { arg, .. }
        | SlpNode::ShiftImm { arg, .. }
        | SlpNode::RotateImm { arg, .. }
        | SlpNode::IntUnary { arg, .. } => gather_slp_load_keys(body, arg, out),
        SlpNode::BinOp { lhs, rhs, .. } | SlpNode::FMinMax { lhs, rhs, .. } => {
            gather_slp_load_keys(body, lhs, out);
            gather_slp_load_keys(body, rhs, out);
        }
        SlpNode::FcmpSelect {
            cmp_a,
            cmp_b,
            when_true,
            when_false,
            ..
        } => {
            gather_slp_load_keys(body, cmp_a, out);
            gather_slp_load_keys(body, cmp_b, out);
            gather_slp_load_keys(body, when_true, out);
            gather_slp_load_keys(body, when_false, out);
        }
    }
}

fn slp_tree_has_narrow_store_conflict(
    body: &Body,
    node: &SlpNode,
    vec_bytes: i64,
    body_stores: &[(Inst, SlpAddrKey, i64)],
    slice: &[SlpStoreEntry],
) -> bool {
    let mut keys = Vec::new();
    gather_slp_load_keys(body, node, &mut keys);
    for &(sinst, sk, sbytes) in body_stores {
        if sbytes >= vec_bytes || slice.iter().any(|e| e.inst == sinst) {
            continue;
        }
        for &lk in &keys {
            if sk.base == lk.base
                && (sk.index != lk.index || (sk.byte_offset < lk.byte_offset + vec_bytes && lk.byte_offset < sk.byte_offset + sbytes))
            {
                return true;
            }
        }
    }
    false
}

fn slp_tree_has_overlapping_loads(body: &Body, node: &SlpNode, vec_bytes: i64) -> bool {
    let mut keys = Vec::new();
    gather_slp_load_keys(body, node, &mut keys);
    for i in 0..keys.len() {
        for j in (i + 1)..keys.len() {
            let a = keys[i];
            let b = keys[j];
            if a.base == b.base
                && a.index == b.index
                && a.byte_offset != b.byte_offset
                && a.byte_offset < b.byte_offset + vec_bytes
                && b.byte_offset < a.byte_offset + vec_bytes
            {
                return true;
            }
        }
    }
    false
}

fn collect_slp_loads(node: &SlpNode, out: &mut BTreeMap<u32, (Value, i32, u32)>) {
    match node {
        SlpNode::Load {
            load_inst0,
            addr0,
            offset0,
            align,
        } => {
            out.entry(load_inst0.0).or_insert((*addr0, *offset0, *align));
        }
        SlpNode::Splat(_) | SlpNode::Const(_) => {}
        SlpNode::SignOp { arg, .. }
        | SlpNode::MulSmallConst { arg, .. }
        | SlpNode::ShiftImm { arg, .. }
        | SlpNode::RotateImm { arg, .. }
        | SlpNode::IntUnary { arg, .. } => collect_slp_loads(arg, out),
        SlpNode::BinOp { lhs, rhs, .. } | SlpNode::FMinMax { lhs, rhs, .. } => {
            collect_slp_loads(lhs, out);
            collect_slp_loads(rhs, out);
        }
        SlpNode::FcmpSelect {
            cmp_a,
            cmp_b,
            when_true,
            when_false,
            ..
        } => {
            collect_slp_loads(cmp_a, out);
            collect_slp_loads(cmp_b, out);
            collect_slp_loads(when_true, out);
            collect_slp_loads(when_false, out);
        }
    }
}

fn slp_lane_pattern(lanes: Lanes, lane_bits: u128) -> u128 {
    let mut out = 0u128;
    for i in 0..lanes.count() {
        out = lanes.set(out, i, lane_bits);
    }
    out
}

fn emit_slp_node(body: &mut Body, out: &mut Vec<Inst>, lanes: Lanes, loaded: &BTreeMap<u32, Value>, node: &SlpNode) -> Value {
    match node {
        SlpNode::Load { load_inst0, .. } => *loaded.get(&load_inst0.0).expect("emitted vector load"),
        SlpNode::Splat(v) => emit_inst(body, out, Type::V128, InstData::Splat { lanes, arg: *v }),
        SlpNode::Const(bits) => emit_inst(
            body,
            out,
            Type::V128,
            InstData::Iconst {
                ty: Type::V128,
                imm: *bits,
            },
        ),
        SlpNode::SignOp { kind, arg } => {
            let v = emit_slp_node(body, out, lanes, loaded, arg);
            let sign_lane = if lanes == Lanes::F32x4 {
                0x8000_0000u128
            } else {
                0x8000_0000_0000_0000u128
            };
            let abs_lane = if lanes == Lanes::F32x4 {
                0x7fff_ffffu128
            } else {
                0x7fff_ffff_ffff_ffffu128
            };
            let (op, mask_bits) = match kind {
                SlpSignKind::Abs => (VectorOp::And, slp_lane_pattern(lanes, abs_lane)),
                SlpSignKind::Neg => (VectorOp::Xor, slp_lane_pattern(lanes, sign_lane)),
                SlpSignKind::NegAbs => (VectorOp::Or, slp_lane_pattern(lanes, sign_lane)),
            };
            let mask = emit_inst(
                body,
                out,
                Type::V128,
                InstData::Iconst {
                    ty: Type::V128,
                    imm: mask_bits,
                },
            );
            emit_inst(
                body,
                out,
                Type::V128,
                InstData::Vector {
                    op,
                    lanes,
                    args: [v, mask],
                },
            )
        }
        SlpNode::MulSmallConst { arg, k } => {
            let v = emit_slp_node(body, out, lanes, loaded, arg);
            emit_vec_mul_small_const_out(body, out, lanes, v, *k)
        }
        SlpNode::ShiftImm { op, arg, shift } => {
            let v = emit_slp_node(body, out, lanes, loaded, arg);
            let amt = emit_inst(
                body,
                out,
                Type::I32,
                InstData::Iconst {
                    ty: Type::I32,
                    imm: u128::from(*shift),
                },
            );
            emit_inst(
                body,
                out,
                Type::V128,
                InstData::VectorShift {
                    op: *op,
                    lanes,
                    args: [v, amt],
                },
            )
        }
        SlpNode::RotateImm { arg, left } => {
            let v = emit_slp_node(body, out, lanes, loaded, arg);
            let bits = lanes.lane_bits() as u8;
            let amt_l = emit_inst(
                body,
                out,
                Type::I32,
                InstData::Iconst {
                    ty: Type::I32,
                    imm: u128::from(*left),
                },
            );
            let amt_r = emit_inst(
                body,
                out,
                Type::I32,
                InstData::Iconst {
                    ty: Type::I32,
                    imm: u128::from(bits - *left),
                },
            );
            let shl = emit_inst(
                body,
                out,
                Type::V128,
                InstData::VectorShift {
                    op: VectorShiftOp::Shl,
                    lanes,
                    args: [v, amt_l],
                },
            );
            let shr = emit_inst(
                body,
                out,
                Type::V128,
                InstData::VectorShift {
                    op: VectorShiftOp::ShrU,
                    lanes,
                    args: [v, amt_r],
                },
            );
            emit_inst(
                body,
                out,
                Type::V128,
                InstData::Vector {
                    op: VectorOp::Or,
                    lanes,
                    args: [shl, shr],
                },
            )
        }
        SlpNode::IntUnary { op, arg } => {
            let v = emit_slp_node(body, out, lanes, loaded, arg);
            match op {
                UnaryOp::Bnot => {
                    let ones = emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Iconst {
                            ty: Type::V128,
                            imm: u128::MAX,
                        },
                    );
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::Xor,
                            lanes,
                            args: [v, ones],
                        },
                    )
                }
                UnaryOp::Ineg => {
                    let zero = emit_inst(body, out, Type::V128, InstData::Iconst { ty: Type::V128, imm: 0 });
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::Sub,
                            lanes,
                            args: [zero, v],
                        },
                    )
                }
                _ => v,
            }
        }
        SlpNode::BinOp { op, lhs, rhs } | SlpNode::FMinMax { op, lhs, rhs } => {
            let a = emit_slp_node(body, out, lanes, loaded, lhs);
            let b = emit_slp_node(body, out, lanes, loaded, rhs);
            emit_inst(
                body,
                out,
                Type::V128,
                InstData::Vector {
                    op: *op,
                    lanes,
                    args: [a, b],
                },
            )
        }
        SlpNode::FcmpSelect {
            cond,
            cmp_a,
            cmp_b,
            when_true,
            when_false,
        } => {
            let a = emit_slp_node(body, out, lanes, loaded, cmp_a);
            let b = emit_slp_node(body, out, lanes, loaded, cmp_b);
            let t = emit_slp_node(body, out, lanes, loaded, when_true);
            let f = emit_slp_node(body, out, lanes, loaded, when_false);
            let (mask, swap_tf) = match cond {
                FloatCC::Oeq => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpEq,
                            lanes,
                            args: [a, b],
                        },
                    ),
                    false,
                ),
                FloatCC::Une => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpEq,
                            lanes,
                            args: [a, b],
                        },
                    ),
                    true,
                ),
                FloatCC::Olt => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpLt,
                            lanes,
                            args: [a, b],
                        },
                    ),
                    false,
                ),
                FloatCC::Uge => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpLt,
                            lanes,
                            args: [a, b],
                        },
                    ),
                    true,
                ),
                FloatCC::Ole => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpLe,
                            lanes,
                            args: [a, b],
                        },
                    ),
                    false,
                ),
                FloatCC::Ugt => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpLe,
                            lanes,
                            args: [a, b],
                        },
                    ),
                    true,
                ),
                FloatCC::Ogt => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpLt,
                            lanes,
                            args: [b, a],
                        },
                    ),
                    false,
                ),
                FloatCC::Ule => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpLt,
                            lanes,
                            args: [b, a],
                        },
                    ),
                    true,
                ),
                FloatCC::Oge => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpLe,
                            lanes,
                            args: [b, a],
                        },
                    ),
                    false,
                ),
                FloatCC::Ult => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpLe,
                            lanes,
                            args: [b, a],
                        },
                    ),
                    true,
                ),
                FloatCC::Uno => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpUnord,
                            lanes,
                            args: [a, b],
                        },
                    ),
                    false,
                ),
                FloatCC::Ord => (
                    emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpUnord,
                            lanes,
                            args: [a, b],
                        },
                    ),
                    true,
                ),
                FloatCC::Ueq => {
                    let eq = emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpEq,
                            lanes,
                            args: [a, b],
                        },
                    );
                    let uno = emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpUnord,
                            lanes,
                            args: [a, b],
                        },
                    );
                    (
                        emit_inst(
                            body,
                            out,
                            Type::V128,
                            InstData::Vector {
                                op: VectorOp::Or,
                                lanes,
                                args: [eq, uno],
                            },
                        ),
                        false,
                    )
                }
                FloatCC::One => {
                    let eq = emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpEq,
                            lanes,
                            args: [a, b],
                        },
                    );
                    let uno = emit_inst(
                        body,
                        out,
                        Type::V128,
                        InstData::Vector {
                            op: VectorOp::CmpUnord,
                            lanes,
                            args: [a, b],
                        },
                    );
                    (
                        emit_inst(
                            body,
                            out,
                            Type::V128,
                            InstData::Vector {
                                op: VectorOp::Or,
                                lanes,
                                args: [eq, uno],
                            },
                        ),
                        true,
                    )
                }
            };
            let (vt, vf) = if swap_tf { (f, t) } else { (t, f) };
            let sel_t = emit_inst(
                body,
                out,
                Type::V128,
                InstData::Vector {
                    op: VectorOp::And,
                    lanes,
                    args: [mask, vt],
                },
            );
            let sel_f = emit_inst(
                body,
                out,
                Type::V128,
                InstData::Vector {
                    op: VectorOp::AndNot,
                    lanes,
                    args: [mask, vf],
                },
            );
            emit_inst(
                body,
                out,
                Type::V128,
                InstData::Vector {
                    op: VectorOp::Or,
                    lanes,
                    args: [sel_t, sel_f],
                },
            )
        }
    }
}

pub(crate) fn run_fp_slp(body: &mut Body, noalias: &[Option<u32>]) -> bool {
    let mut any_fp_store = false;
    'scan: for &block in &body.layout {
        let block_insts = &body.blocks[block].insts;
        if block_insts.len() < 4 {
            continue;
        }
        for &inst in block_insts {
            if let InstData::Store { flags, args, .. } = body.insts[inst]
                && !flags.volatile
                && matches!(
                    body.value_type(body.resolve(args[0])),
                    Type::F32 | Type::F64 | Type::I32 | Type::I64
                )
            {
                any_fp_store = true;
                break 'scan;
            }
        }
    }
    if !any_fp_store {
        return false;
    }
    let mut changed = false;
    let mut inst_pos = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().inst_pos));
    inst_pos.clear();
    inst_pos.resize(body.insts.len(), u32::MAX);
    let mut layout_buf = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().layout));
    layout_buf.clear();
    layout_buf.extend_from_slice(&body.layout);
    let mut body_stores: Vec<(Inst, SlpAddrKey, i64)> = Vec::new();
    for &blk in &layout_buf {
        for &inst in &body.blocks[blk].insts {
            if let InstData::Store { flags, offset, args } = body.insts[inst]
                && !flags.volatile
                && let Some(k) = decompose_slp_addr(body, args[1], offset)
            {
                let ty = body.value_type(body.resolve(args[0]));
                body_stores.push((inst, k, i64::from(ty.bytes())));
            }
        }
    }

    for &block in &layout_buf {
        let block_insts = &body.blocks[block].insts;
        if block_insts.len() < 4 {
            continue;
        }
        let mut has_fp_store = false;
        for &inst in block_insts {
            if let InstData::Store { flags, args, .. } = body.insts[inst]
                && !flags.volatile
                && matches!(
                    body.value_type(body.resolve(args[0])),
                    Type::F32 | Type::F64 | Type::I32 | Type::I64
                )
            {
                has_fp_store = true;
                break;
            }
        }
        if !has_fp_store {
            continue;
        }

        if inst_pos.len() < body.insts.len() {
            inst_pos.resize(body.insts.len(), u32::MAX);
        }
        for (pos, &inst) in block_insts.iter().enumerate() {
            inst_pos[inst.index()] = pos as u32;
        }

        let mut mem_ops: Vec<SlpMemOp> = Vec::new();
        let mut segments: Vec<Vec<SlpStoreEntry>> = vec![Vec::new()];
        for (pos, &inst) in block_insts.iter().enumerate() {
            let data = body.insts[inst];
            if is_slp_barrier(data) {
                mem_ops.push(SlpMemOp {
                    pos,
                    is_barrier: true,
                    is_load: false,
                    mem_key: None,
                });
                if !segments.last().unwrap().is_empty() {
                    segments.push(Vec::new());
                }
                continue;
            }
            if let InstData::Load { ty, flags, offset, addr } = data
                && !flags.volatile
            {
                let key = decompose_slp_addr(body, addr, offset);
                mem_ops.push(SlpMemOp {
                    pos,
                    is_barrier: false,
                    is_load: true,
                    mem_key: key.map(|k| (k, i64::from(ty.bytes()))),
                });
                continue;
            }
            if let InstData::Store { flags, offset, args } = data
                && !flags.volatile
            {
                let val = body.resolve(args[0]);
                let ty = body.value_type(val);
                let key = decompose_slp_addr(body, args[1], offset);
                mem_ops.push(SlpMemOp {
                    pos,
                    is_barrier: false,
                    is_load: false,
                    mem_key: key.map(|k| (k, i64::from(ty.bytes()))),
                });
                if matches!(ty, Type::F32 | Type::F64 | Type::I32 | Type::I64)
                    && let Some(k) = key
                {
                    segments.last_mut().unwrap().push(SlpStoreEntry {
                        inst,
                        pos,
                        val,
                        addr: body.resolve(args[1]),
                        offset,
                        align: flags.align().min(ty.bytes()),
                        key: k,
                    });
                }
            }
        }

        let mut plans: Vec<SlpPlan> = Vec::new();
        let mut claimed_stores: Vec<Inst> = Vec::new();

        for seg in segments {
            if seg.len() < 2 {
                continue;
            }
            type SlpStoreGroupKey = (Type, SlpBase, Option<(u32, i64)>);
            let mut groups: BTreeMap<SlpStoreGroupKey, Vec<SlpStoreEntry>> = BTreeMap::new();
            for entry in seg {
                let ty = body.value_type(entry.val);
                groups.entry((ty, entry.key.base, entry.key.index)).or_default().push(entry);
            }
            for ((ty, base, _), mut entries) in groups {
                let lanes = match ty {
                    Type::F32 => Lanes::F32x4,
                    Type::F64 => Lanes::F64x2,
                    Type::I32 if !matches!(base, SlpBase::Slot(_)) || entries.len() >= 8 => Lanes::I32x4,
                    Type::I64 if !matches!(base, SlpBase::Slot(_)) || entries.len() >= 4 => Lanes::I64x2,
                    _ => continue,
                };
                let count = lanes.count() as usize;
                let lane_bytes = i64::from(ty.bytes());
                if entries.len() < count {
                    continue;
                }
                entries.sort_by_key(|e| (e.key.byte_offset, e.pos));
                let mut i = 0usize;
                while i + count <= entries.len() {
                    let base_off = entries[i].key.byte_offset;
                    let mut contiguous = true;
                    for lane in 1..count {
                        let Some(expected) = base_off.checked_add((lane as i64) * lane_bytes) else {
                            contiguous = false;
                            break;
                        };
                        if entries[i + lane].key.byte_offset != expected {
                            contiguous = false;
                            break;
                        }
                    }
                    if !contiguous {
                        i += 1;
                        continue;
                    }
                    let slice = &entries[i..i + count];
                    if slice.iter().any(|e| claimed_stores.contains(&e.inst)) {
                        i += 1;
                        continue;
                    }
                    let min_spos = slice.iter().map(|e| e.pos).min().unwrap();
                    let max_spos = slice.iter().map(|e| e.pos).max().unwrap();
                    let store_positions: Vec<usize> = slice.iter().map(|e| e.pos).collect();
                    let vec_bytes = lane_bytes * (count as i64);
                    if slp_has_intervening_conflict(
                        body,
                        noalias,
                        &mem_ops,
                        min_spos,
                        max_spos,
                        slice[0].key,
                        vec_bytes,
                        &store_positions,
                    ) {
                        i += 1;
                        continue;
                    }
                    let mut group_store_keys: Vec<(usize, SlpAddrKey, i64)> = Vec::with_capacity(count);
                    let mut vals = [Value(0); 4];
                    for (lane, e) in slice.iter().enumerate() {
                        group_store_keys.push((e.pos, e.key, lane_bytes));
                        vals[lane] = e.val;
                    }
                    if slp_has_intervening_load_conflict(body, noalias, &mem_ops, &group_store_keys, max_spos) {
                        i += 1;
                        continue;
                    }
                    let ctx = SlpBlockCtx {
                        body,
                        noalias,
                        inst_pos: &inst_pos,
                        mem_ops: &mem_ops,
                        group_store_keys: &group_store_keys,
                        max_store_pos: max_spos,
                    };
                    if let Some(tree) = match_slp_node(&ctx, &vals[..count], lanes, 0)
                        && slp_tree_is_profitable(&tree)
                        && (lanes.is_float()
                            || (!slp_tree_has_overlapping_loads(body, &tree, vec_bytes)
                                && !slp_tree_has_narrow_store_conflict(body, &tree, vec_bytes, &body_stores, slice)))
                    {
                        for e in slice {
                            claimed_stores.push(e.inst);
                        }
                        plans.push(SlpPlan {
                            lanes,
                            store_pos_max: max_spos,
                            store_addr0: slice[0].addr,
                            store_offset0: slice[0].offset,
                            store_align: slice[0].align,
                            tree,
                        });
                        i += count;
                    } else {
                        i += 1;
                    }
                }
            }
        }

        for &inst in block_insts {
            inst_pos[inst.index()] = u32::MAX;
        }

        if plans.is_empty() {
            continue;
        }

        let mut needed_loads: BTreeMap<u32, (Value, i32, u32)> = BTreeMap::new();
        for plan in &plans {
            collect_slp_loads(&plan.tree, &mut needed_loads);
        }
        let mut plan_by_max_pos: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (idx, plan) in plans.iter().enumerate() {
            plan_by_max_pos.entry(plan.store_pos_max).or_default().push(idx);
        }

        let orig_insts = std::mem::take(&mut body.blocks[block].insts);
        let mut out: Vec<Inst> = Vec::with_capacity(orig_insts.len() + plans.len() * 8);
        let mut emitted_loads: BTreeMap<u32, Value> = BTreeMap::new();

        for (pos, inst) in orig_insts.into_iter().enumerate() {
            if let Some(&(addr0, offset0, align)) = needed_loads.get(&inst.0) {
                let vload = emit_inst(
                    body,
                    &mut out,
                    Type::V128,
                    InstData::Load {
                        ty: Type::V128,
                        flags: MemFlags::aligned(align),
                        offset: offset0,
                        addr: addr0,
                    },
                );
                emitted_loads.insert(inst.0, vload);
            }
            if !claimed_stores.contains(&inst) {
                out.push(inst);
            }
            if let Some(plan_indices) = plan_by_max_pos.get(&pos) {
                for &pidx in plan_indices {
                    let plan = &plans[pidx];
                    let res = emit_slp_node(body, &mut out, plan.lanes, &emitted_loads, &plan.tree);
                    let store_inst = Inst::new(body.insts.len());
                    body.insts.push(InstData::Store {
                        flags: MemFlags::aligned(plan.store_align),
                        offset: plan.store_offset0,
                        args: [res, plan.store_addr0],
                    });
                    body.results.push(nanorust_ir::ValueList::EMPTY);
                    out.push(store_inst);
                }
            }
        }
        body.blocks[block].insts = out;
        changed = true;
    }
    VECOPT_SCRATCH.with(|c| {
        let mut s = c.borrow_mut();
        s.inst_pos = inst_pos;
        s.layout = layout_buf;
    });

    if changed {
        crate::dce::run(body);
    }
    changed
}

fn lanes_for_elem_ty(ty: Type) -> Option<Lanes> {
    match ty {
        Type::I8 => Some(Lanes::I8x16),
        Type::I16 => Some(Lanes::I16x8),
        Type::I32 => Some(Lanes::I32x4),
        Type::I64 => Some(Lanes::I64x2),
        Type::F32 => Some(Lanes::F32x4),
        Type::F64 => Some(Lanes::F64x2),
        _ => None,
    }
}

fn is_fast_small_mul(lanes: Lanes, k: u128) -> bool {
    if lanes.is_float() {
        return false;
    }
    if k <= 10 {
        return true;
    }
    if !VectorShiftOp::Shl.legal(lanes) {
        return false;
    }
    let bits = u64::from(lanes.lane_bits());
    let Ok(ku) = u64::try_from(k) else {
        return false;
    };
    if ku.is_power_of_two() && u64::from(ku.trailing_zeros()) < bits {
        return true;
    }
    if ku > 2 {
        let km1 = ku - 1;
        if km1.is_power_of_two() && u64::from(km1.trailing_zeros()) < bits {
            return true;
        }
        if let Some(kp1) = ku.checked_add(1)
            && kp1.is_power_of_two()
            && u64::from(kp1.trailing_zeros()) < bits
        {
            return true;
        }
    }
    false
}

fn emit_vec_mul_small_const_out(body: &mut Body, out: &mut Vec<Inst>, lanes: Lanes, v: Value, k: u64) -> Value {
    let add = |body: &mut Body, out: &mut Vec<Inst>, a: Value, b: Value| -> Value {
        emit_inst(
            body,
            out,
            Type::V128,
            InstData::Vector {
                op: VectorOp::Add,
                lanes,
                args: [a, b],
            },
        )
    };
    let sub = |body: &mut Body, out: &mut Vec<Inst>, a: Value, b: Value| -> Value {
        emit_inst(
            body,
            out,
            Type::V128,
            InstData::Vector {
                op: VectorOp::Sub,
                lanes,
                args: [a, b],
            },
        )
    };
    let shl = |body: &mut Body, out: &mut Vec<Inst>, a: Value, s: u32| -> Value {
        if VectorShiftOp::Shl.legal(lanes) {
            let amt = emit_inst(
                body,
                out,
                Type::I32,
                InstData::Iconst {
                    ty: Type::I32,
                    imm: u128::from(s),
                },
            );
            emit_inst(
                body,
                out,
                Type::V128,
                InstData::VectorShift {
                    op: VectorShiftOp::Shl,
                    lanes,
                    args: [a, amt],
                },
            )
        } else {
            let mut cur = a;
            for _ in 0..s {
                cur = emit_inst(
                    body,
                    out,
                    Type::V128,
                    InstData::Vector {
                        op: VectorOp::Add,
                        lanes,
                        args: [cur, cur],
                    },
                );
            }
            cur
        }
    };
    match k {
        0 => emit_inst(body, out, Type::V128, InstData::Iconst { ty: Type::V128, imm: 0 }),
        1 => v,
        2 => add(body, out, v, v),
        3 => {
            let v2 = add(body, out, v, v);
            add(body, out, v2, v)
        }
        4 => shl(body, out, v, 2),
        5 => {
            let v4 = shl(body, out, v, 2);
            add(body, out, v4, v)
        }
        6 => {
            let v2 = add(body, out, v, v);
            let v3 = add(body, out, v2, v);
            add(body, out, v3, v3)
        }
        7 => {
            let v8 = shl(body, out, v, 3);
            sub(body, out, v8, v)
        }
        8 => shl(body, out, v, 3),
        9 => {
            let v8 = shl(body, out, v, 3);
            add(body, out, v8, v)
        }
        10 => {
            let v4 = shl(body, out, v, 2);
            let v5 = add(body, out, v4, v);
            add(body, out, v5, v5)
        }
        _ => {
            if k.is_power_of_two() {
                shl(body, out, v, k.trailing_zeros())
            } else if (k - 1).is_power_of_two() {
                let s = shl(body, out, v, (k - 1).trailing_zeros());
                add(body, out, s, v)
            } else {
                let s = shl(body, out, v, (k + 1).trailing_zeros());
                sub(body, out, s, v)
            }
        }
    }
}

fn emit_vec_mul_small_const_blk(body: &mut Body, blk: Block, lanes: Lanes, v: Value, k: u64) -> Value {
    let mut out = Vec::new();
    let res = emit_vec_mul_small_const_out(body, &mut out, lanes, v, k);
    body.blocks[blk].insts.extend(out);
    res
}

#[derive(Clone, Copy)]
enum EwUnary {
    Bnot,
    Ineg,
    Fneg,
    Fabs,
}

enum EwNode {
    Load { base: Value, offset: i32, align: u32 },
    Const(u128),
    Splat(Value),
    BinOp { op: VectorOp, lhs: Box<EwNode>, rhs: Box<EwNode> },
    MulSmallConst { arg: Box<EwNode>, k: u64 },
    ShiftImm { op: VectorShiftOp, arg: Box<EwNode>, shift: u8 },
    RotateImm { arg: Box<EwNode>, left: u8 },
    Unary { kind: EwUnary, arg: Box<EwNode> },
}

struct EwLoopPlan {
    header: Block,
    entry_call: nanorust_ir::BlockCall,
    exit_call: nanorust_ir::BlockCall,
    iv_ty: Type,
    limit: Value,
    is_ne: bool,
    post_test: bool,
    lanes: Lanes,
    dst_base: Value,
    dst_offset: i32,
    dst_align: u32,
    unroll_factor: u32,
    tree: EwNode,
    alias_checks: Vec<(Value, i32)>,
}

fn ew_node_stats(node: &EwNode) -> (usize, usize) {
    match node {
        EwNode::Load { .. } => (1, 0),
        EwNode::Const(_) | EwNode::Splat(_) => (0, 0),
        EwNode::Unary { arg, .. } | EwNode::MulSmallConst { arg, .. } | EwNode::ShiftImm { arg, .. } | EwNode::RotateImm { arg, .. } => {
            let (l, a) = ew_node_stats(arg);
            (l, a + 1)
        }
        EwNode::BinOp { lhs, rhs, .. } => {
            let (l1, a1) = ew_node_stats(lhs);
            let (l2, a2) = ew_node_stats(rhs);
            (l1 + l2, a1 + a2 + 1)
        }
    }
}

fn collect_ew_loads(node: &EwNode, out: &mut Vec<(Value, i32, u32)>) {
    match node {
        EwNode::Load { base, offset, align } => {
            if !out.iter().any(|&(b, o, _)| b == *base && o == *offset) {
                out.push((*base, *offset, *align));
            }
        }
        EwNode::Const(_) | EwNode::Splat(_) => {}
        EwNode::Unary { arg, .. } | EwNode::MulSmallConst { arg, .. } | EwNode::ShiftImm { arg, .. } | EwNode::RotateImm { arg, .. } => {
            collect_ew_loads(arg, out);
        }
        EwNode::BinOp { lhs, rhs, .. } => {
            collect_ew_loads(lhs, out);
            collect_ew_loads(rhs, out);
        }
    }
}

fn collect_ew_hoists(node: &EwNode, splats: &mut Vec<Value>, consts: &mut Vec<u128>) {
    match node {
        EwNode::Load { .. } => {}
        EwNode::Splat(v) => {
            if !splats.contains(v) {
                splats.push(*v);
            }
        }
        EwNode::Const(bits) => {
            if !consts.contains(bits) {
                consts.push(*bits);
            }
        }
        EwNode::Unary { arg, .. } | EwNode::MulSmallConst { arg, .. } | EwNode::ShiftImm { arg, .. } | EwNode::RotateImm { arg, .. } => {
            collect_ew_hoists(arg, splats, consts);
        }
        EwNode::BinOp { lhs, rhs, .. } => {
            collect_ew_hoists(lhs, splats, consts);
            collect_ew_hoists(rhs, splats, consts);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn match_ew_node(
    body: &Body,
    cfg: &crate::cfg::Cfg,
    defined_in: &[u32],
    header: Block,
    latch: Block,
    iv: Value,
    iv_ty: Type,
    lanes: Lanes,
    v: Value,
    depth: usize,
    nodes_left: &mut usize,
) -> Option<EwNode> {
    if depth >= 12 || *nodes_left == 0 {
        return None;
    }
    let v = body.resolve(v);
    let ty = lanes.lane();
    if body.value_type(v) != ty {
        return None;
    }
    *nodes_left -= 1;

    if let Some(InstData::Fconst { ty: cty, bits }) = def_data(body, v)
        && cty == ty
    {
        return Some(EwNode::Const(slp_lane_pattern(lanes, u128::from(bits))));
    }
    if !lanes.is_float()
        && let Some(imm) = iconst_of(body, v)
    {
        return Some(EwNode::Const(slp_lane_pattern(lanes, imm & ty.mask())));
    }

    let def_blk = defined_in.get(v.index()).copied().unwrap_or(u32::MAX);
    if def_blk != header.0 && def_blk != latch.0 {
        if def_blk != u32::MAX && !cfg.dominates(Block(def_blk), header) {
            return None;
        }
        return Some(EwNode::Splat(v));
    }

    let data = def_data(body, v)?;
    match data {
        InstData::Load {
            ty: lty,
            flags,
            offset,
            addr,
        } => {
            if flags.volatile || lty != ty || offset.checked_add(16).is_none() {
                return None;
            }
            let step = if iv_ty == Type::Ptr { u128::from(ty.bytes()) } else { 1 };
            let base = match match_vec_addr(body, cfg, defined_in, header, latch, addr, iv, iv_ty, step, ty.bytes())? {
                VecAddr::Indexed { base, .. } => base,
                VecAddr::PtrIv => iv,
            };
            Some(EwNode::Load {
                base,
                offset,
                align: flags.align().min(ty.bytes()),
            })
        }
        InstData::Unary { op, arg } => {
            let kind = match (lanes.is_float(), op) {
                (false, UnaryOp::Bnot) => EwUnary::Bnot,
                (false, UnaryOp::Ineg) => EwUnary::Ineg,
                (true, UnaryOp::Fneg) => EwUnary::Fneg,
                (true, UnaryOp::Fabs) => EwUnary::Fabs,
                _ => return None,
            };
            let inner = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, arg, depth + 1, nodes_left)?;
            Some(EwNode::Unary {
                kind,
                arg: Box::new(inner),
            })
        }
        InstData::Binary { op, args: [a, b] } => {
            let a = body.resolve(a);
            let b = body.resolve(b);
            if !lanes.is_float() && matches!(op, BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr) {
                let shift_op = match op {
                    BinaryOp::Ishl => VectorShiftOp::Shl,
                    BinaryOp::Ushr => VectorShiftOp::ShrU,
                    BinaryOp::Sshr => VectorShiftOp::ShrS,
                    _ => unreachable!(),
                };
                if !shift_op.legal(lanes) {
                    return None;
                }
                let bits = u128::from(lanes.lane_bits());
                let k = iconst_of(body, b)? & (bits - 1);
                let inner = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, a, depth + 1, nodes_left)?;
                return Some(EwNode::ShiftImm {
                    op: shift_op,
                    arg: Box::new(inner),
                    shift: k as u8,
                });
            }
            if matches!(lanes, Lanes::I32x4 | Lanes::I64x2) && matches!(op, BinaryOp::Rotl | BinaryOp::Rotr) {
                let bits = u128::from(lanes.lane_bits());
                let k = iconst_of(body, b)? & (bits - 1);
                let inner = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, a, depth + 1, nodes_left)?;
                let left = if op == BinaryOp::Rotl { k } else { (bits - k) & (bits - 1) };
                if left == 0 {
                    return Some(inner);
                }
                return Some(EwNode::RotateImm {
                    arg: Box::new(inner),
                    left: left as u8,
                });
            }
            if !lanes.is_float() && op == BinaryOp::Imul {
                let mask = ty.mask();
                if let Some(k) = iconst_of(body, b).map(|x| x & mask)
                    && is_fast_small_mul(lanes, k)
                {
                    let inner = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, a, depth + 1, nodes_left)?;
                    return Some(EwNode::MulSmallConst {
                        arg: Box::new(inner),
                        k: k as u64,
                    });
                }
                if let Some(k) = iconst_of(body, a).map(|x| x & mask)
                    && is_fast_small_mul(lanes, k)
                {
                    let inner = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, b, depth + 1, nodes_left)?;
                    return Some(EwNode::MulSmallConst {
                        arg: Box::new(inner),
                        k: k as u64,
                    });
                }
            }
            let vop = if lanes.is_float() {
                match op {
                    BinaryOp::Fadd => VectorOp::Add,
                    BinaryOp::Fsub => VectorOp::Sub,
                    BinaryOp::Fmul => VectorOp::Mul,
                    BinaryOp::Fdiv => VectorOp::Div,
                    _ => return None,
                }
            } else {
                match op {
                    BinaryOp::Iadd => VectorOp::Add,
                    BinaryOp::Isub => VectorOp::Sub,
                    BinaryOp::Band => VectorOp::And,
                    BinaryOp::Bor => VectorOp::Or,
                    BinaryOp::Bxor => VectorOp::Xor,
                    BinaryOp::Imul => VectorOp::Mul,
                    _ => return None,
                }
            };
            if !vop.legal(lanes) {
                return None;
            }
            let lhs = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, a, depth + 1, nodes_left)?;
            let rhs = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, b, depth + 1, nodes_left)?;
            Some(EwNode::BinOp {
                op: vop,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            })
        }
        InstData::Select { args: [cond, t, f] } => {
            if lanes.is_float() {
                return None;
            }
            let cond = body.resolve(cond);
            let t = body.resolve(t);
            let f = body.resolve(f);
            if let ValueDef::Result(ovf_inst, 1) = body.values[cond].def
                && let InstData::Overflow { op, args: [x, y] } = body.insts[ovf_inst]
            {
                let res = body.inst_results(ovf_inst)[0];
                let mask = ty.mask();
                let vop = match op {
                    nanorust_ir::OverflowOp::Usub if f == res && iconst_of(body, t).map(|k| k & mask) == Some(0) => Some(VectorOp::SubSatU),
                    nanorust_ir::OverflowOp::Uadd if f == res && iconst_of(body, t).map(|k| k & mask) == Some(mask) => {
                        Some(VectorOp::AddSatU)
                    }
                    _ => None,
                };
                if let Some(vop) = vop
                    && vop.legal(lanes)
                {
                    let lhs = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, x, depth + 1, nodes_left)?;
                    let rhs = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, y, depth + 1, nodes_left)?;
                    return Some(EwNode::BinOp {
                        op: vop,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    });
                }
            }
            let Some(InstData::Icmp {
                cond: mut cc,
                args: [x, y],
            }) = def_data(body, cond)
            else {
                return None;
            };
            let x = body.resolve(x);
            let y = body.resolve(y);
            if x == f && y == t {
                cc = invert_vec_cc(cc);
            } else if !(x == t && y == f) {
                return None;
            }
            let vop = match cc {
                nanorust_ir::IntCC::Ult | nanorust_ir::IntCC::Ule => VectorOp::MinU,
                nanorust_ir::IntCC::Ugt | nanorust_ir::IntCC::Uge => VectorOp::MaxU,
                nanorust_ir::IntCC::Slt | nanorust_ir::IntCC::Sle => VectorOp::MinS,
                nanorust_ir::IntCC::Sgt | nanorust_ir::IntCC::Sge => VectorOp::MaxS,
                _ => return None,
            };
            if !vop.legal(lanes) {
                return None;
            }
            let lhs = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, t, depth + 1, nodes_left)?;
            let rhs = match_ew_node(body, cfg, defined_in, header, latch, iv, iv_ty, lanes, f, depth + 1, nodes_left)?;
            Some(EwNode::BinOp {
                op: vop,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            })
        }
        _ => None,
    }
}

fn ew_val_to_ptr_bytes(body: &mut Body, blk: Block, val: Value, iv_ty: Type, shift: u32) -> Value {
    let as_ptr = match iv_ty {
        Type::Ptr => val,
        Type::I64 => {
            let i = body.append_inst(
                blk,
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg: val,
                },
                &[Type::Ptr],
            );
            body.inst_results(i)[0]
        }
        Type::I32 => {
            let z = body.append_inst(
                blk,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I64,
                    arg: val,
                },
                &[Type::I64],
            );
            let z = body.inst_results(z)[0];
            let i = body.append_inst(
                blk,
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg: z,
                },
                &[Type::Ptr],
            );
            body.inst_results(i)[0]
        }
        _ => unreachable!(),
    };
    if shift == 0 {
        return as_ptr;
    }
    let sh_c = body.append_inst(
        blk,
        InstData::Iconst {
            ty: Type::Ptr,
            imm: u128::from(shift),
        },
        &[Type::Ptr],
    );
    let sh_c = body.inst_results(sh_c)[0];
    let scaled = body.append_inst(
        blk,
        InstData::Binary {
            op: BinaryOp::Ishl,
            args: [as_ptr, sh_c],
        },
        &[Type::Ptr],
    );
    body.inst_results(scaled)[0]
}

fn emit_ew_node(
    body: &mut Body,
    blk: Block,
    lanes: Lanes,
    loaded: &[(Value, i32, Value)],
    splats: &[(Value, Value)],
    consts: &[(u128, Value)],
    node: &EwNode,
) -> Value {
    match node {
        EwNode::Load { base, offset, .. } => {
            loaded
                .iter()
                .find(|&&(b, o, _)| b == *base && o == *offset)
                .expect("emitted ew load")
                .2
        }
        EwNode::Splat(v) => splats.iter().find(|&&(sv, _)| sv == *v).expect("emitted ew splat").1,
        EwNode::Const(bits) => consts.iter().find(|&&(cb, _)| cb == *bits).expect("emitted ew const").1,
        EwNode::MulSmallConst { arg, k } => {
            let v = emit_ew_node(body, blk, lanes, loaded, splats, consts, arg);
            emit_vec_mul_small_const_blk(body, blk, lanes, v, *k)
        }
        EwNode::ShiftImm { op, arg, shift } => {
            let v = emit_ew_node(body, blk, lanes, loaded, splats, consts, arg);
            let amt = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I32,
                    imm: u128::from(*shift),
                },
                &[Type::I32],
            );
            let amt = body.inst_results(amt)[0];
            let res = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: *op,
                    lanes,
                    args: [v, amt],
                },
                &[Type::V128],
            );
            body.inst_results(res)[0]
        }
        EwNode::RotateImm { arg, left } => {
            let v = emit_ew_node(body, blk, lanes, loaded, splats, consts, arg);
            let bits = lanes.lane_bits() as u8;
            let amt_l = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I32,
                    imm: u128::from(*left),
                },
                &[Type::I32],
            );
            let amt_l = body.inst_results(amt_l)[0];
            let amt_r = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I32,
                    imm: u128::from(bits - *left),
                },
                &[Type::I32],
            );
            let amt_r = body.inst_results(amt_r)[0];
            let shl = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: VectorShiftOp::Shl,
                    lanes,
                    args: [v, amt_l],
                },
                &[Type::V128],
            );
            let shl = body.inst_results(shl)[0];
            let shr = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: VectorShiftOp::ShrU,
                    lanes,
                    args: [v, amt_r],
                },
                &[Type::V128],
            );
            let shr = body.inst_results(shr)[0];
            let res = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::Or,
                    lanes,
                    args: [shl, shr],
                },
                &[Type::V128],
            );
            body.inst_results(res)[0]
        }
        EwNode::Unary { kind, arg } => {
            let v = emit_ew_node(body, blk, lanes, loaded, splats, consts, arg);
            let (vop, imm) = match kind {
                EwUnary::Bnot => (VectorOp::Xor, u128::MAX),
                EwUnary::Ineg => {
                    let zero = body.append_inst(blk, InstData::Iconst { ty: Type::V128, imm: 0 }, &[Type::V128]);
                    let zero = body.inst_results(zero)[0];
                    let res = body.append_inst(
                        blk,
                        InstData::Vector {
                            op: VectorOp::Sub,
                            lanes,
                            args: [zero, v],
                        },
                        &[Type::V128],
                    );
                    return body.inst_results(res)[0];
                }
                EwUnary::Fneg => {
                    let sign = if lanes == Lanes::F32x4 {
                        0x8000_0000u128
                    } else {
                        0x8000_0000_0000_0000u128
                    };
                    (VectorOp::Xor, slp_lane_pattern(lanes, sign))
                }
                EwUnary::Fabs => {
                    let abs = if lanes == Lanes::F32x4 {
                        0x7fff_ffffu128
                    } else {
                        0x7fff_ffff_ffff_ffffu128
                    };
                    (VectorOp::And, slp_lane_pattern(lanes, abs))
                }
            };
            let mask = body.append_inst(blk, InstData::Iconst { ty: Type::V128, imm }, &[Type::V128]);
            let mask = body.inst_results(mask)[0];
            let res = body.append_inst(
                blk,
                InstData::Vector {
                    op: vop,
                    lanes,
                    args: [v, mask],
                },
                &[Type::V128],
            );
            body.inst_results(res)[0]
        }
        EwNode::BinOp { op, lhs, rhs } => {
            let a = emit_ew_node(body, blk, lanes, loaded, splats, consts, lhs);
            let b = emit_ew_node(body, blk, lanes, loaded, splats, consts, rhs);
            let res = body.append_inst(
                blk,
                InstData::Vector {
                    op: *op,
                    lanes,
                    args: [a, b],
                },
                &[Type::V128],
            );
            body.inst_results(res)[0]
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_ew_node_pair(
    body: &mut Body,
    blk: Block,
    lanes: Lanes,
    loaded0: &[(Value, i32, Value)],
    loaded1: &[(Value, i32, Value)],
    splats: &[(Value, Value)],
    consts: &[(u128, Value)],
    node: &EwNode,
) -> (Value, Value) {
    match node {
        EwNode::Load { base, offset, .. } => {
            let v0 = loaded0
                .iter()
                .find(|&&(b, o, _)| b == *base && o == *offset)
                .expect("emitted ew load")
                .2;
            let v1 = loaded1
                .iter()
                .find(|&&(b, o, _)| b == *base && o == *offset)
                .expect("emitted ew load")
                .2;
            (v0, v1)
        }
        EwNode::Splat(v) => {
            let s = splats.iter().find(|&&(sv, _)| sv == *v).expect("emitted ew splat").1;
            (s, s)
        }
        EwNode::Const(bits) => {
            let c = consts.iter().find(|&&(cb, _)| cb == *bits).expect("emitted ew const").1;
            (c, c)
        }
        EwNode::MulSmallConst { arg, k } => {
            let (v0, v1) = emit_ew_node_pair(body, blk, lanes, loaded0, loaded1, splats, consts, arg);
            (
                emit_vec_mul_small_const_blk(body, blk, lanes, v0, *k),
                emit_vec_mul_small_const_blk(body, blk, lanes, v1, *k),
            )
        }
        EwNode::ShiftImm { op, arg, shift } => {
            let (v0, v1) = emit_ew_node_pair(body, blk, lanes, loaded0, loaded1, splats, consts, arg);
            let amt = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I32,
                    imm: u128::from(*shift),
                },
                &[Type::I32],
            );
            let amt = body.inst_results(amt)[0];
            let r0 = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: *op,
                    lanes,
                    args: [v0, amt],
                },
                &[Type::V128],
            );
            let r1 = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: *op,
                    lanes,
                    args: [v1, amt],
                },
                &[Type::V128],
            );
            (body.inst_results(r0)[0], body.inst_results(r1)[0])
        }
        EwNode::RotateImm { arg, left } => {
            let (v0, v1) = emit_ew_node_pair(body, blk, lanes, loaded0, loaded1, splats, consts, arg);
            let bits = lanes.lane_bits() as u8;
            let amt_l = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I32,
                    imm: u128::from(*left),
                },
                &[Type::I32],
            );
            let amt_l = body.inst_results(amt_l)[0];
            let amt_r = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I32,
                    imm: u128::from(bits - *left),
                },
                &[Type::I32],
            );
            let amt_r = body.inst_results(amt_r)[0];
            let shl0 = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: VectorShiftOp::Shl,
                    lanes,
                    args: [v0, amt_l],
                },
                &[Type::V128],
            );
            let shl0 = body.inst_results(shl0)[0];
            let shl1 = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: VectorShiftOp::Shl,
                    lanes,
                    args: [v1, amt_l],
                },
                &[Type::V128],
            );
            let shl1 = body.inst_results(shl1)[0];
            let shr0 = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: VectorShiftOp::ShrU,
                    lanes,
                    args: [v0, amt_r],
                },
                &[Type::V128],
            );
            let shr0 = body.inst_results(shr0)[0];
            let shr1 = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: VectorShiftOp::ShrU,
                    lanes,
                    args: [v1, amt_r],
                },
                &[Type::V128],
            );
            let shr1 = body.inst_results(shr1)[0];
            let r0 = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::Or,
                    lanes,
                    args: [shl0, shr0],
                },
                &[Type::V128],
            );
            let r1 = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::Or,
                    lanes,
                    args: [shl1, shr1],
                },
                &[Type::V128],
            );
            (body.inst_results(r0)[0], body.inst_results(r1)[0])
        }
        EwNode::Unary { kind, arg } => {
            let (v0, v1) = emit_ew_node_pair(body, blk, lanes, loaded0, loaded1, splats, consts, arg);
            if matches!(kind, EwUnary::Ineg) {
                let zero = body.append_inst(blk, InstData::Iconst { ty: Type::V128, imm: 0 }, &[Type::V128]);
                let zero = body.inst_results(zero)[0];
                let r0 = body.append_inst(
                    blk,
                    InstData::Vector {
                        op: VectorOp::Sub,
                        lanes,
                        args: [zero, v0],
                    },
                    &[Type::V128],
                );
                let r1 = body.append_inst(
                    blk,
                    InstData::Vector {
                        op: VectorOp::Sub,
                        lanes,
                        args: [zero, v1],
                    },
                    &[Type::V128],
                );
                return (body.inst_results(r0)[0], body.inst_results(r1)[0]);
            }
            let (vop, imm) = match kind {
                EwUnary::Bnot => (VectorOp::Xor, u128::MAX),
                EwUnary::Fneg => {
                    let sign = if lanes == Lanes::F32x4 {
                        0x8000_0000u128
                    } else {
                        0x8000_0000_0000_0000u128
                    };
                    (VectorOp::Xor, slp_lane_pattern(lanes, sign))
                }
                EwUnary::Fabs => {
                    let abs = if lanes == Lanes::F32x4 {
                        0x7fff_ffffu128
                    } else {
                        0x7fff_ffff_ffff_ffffu128
                    };
                    (VectorOp::And, slp_lane_pattern(lanes, abs))
                }
                EwUnary::Ineg => unreachable!(),
            };
            let mask = body.append_inst(blk, InstData::Iconst { ty: Type::V128, imm }, &[Type::V128]);
            let mask = body.inst_results(mask)[0];
            let r0 = body.append_inst(
                blk,
                InstData::Vector {
                    op: vop,
                    lanes,
                    args: [v0, mask],
                },
                &[Type::V128],
            );
            let r1 = body.append_inst(
                blk,
                InstData::Vector {
                    op: vop,
                    lanes,
                    args: [v1, mask],
                },
                &[Type::V128],
            );
            (body.inst_results(r0)[0], body.inst_results(r1)[0])
        }
        EwNode::BinOp { op, lhs, rhs } => {
            let (a0, a1) = emit_ew_node_pair(body, blk, lanes, loaded0, loaded1, splats, consts, lhs);
            let (b0, b1) = emit_ew_node_pair(body, blk, lanes, loaded0, loaded1, splats, consts, rhs);
            let r0 = body.append_inst(
                blk,
                InstData::Vector {
                    op: *op,
                    lanes,
                    args: [a0, b0],
                },
                &[Type::V128],
            );
            let r1 = body.append_inst(
                blk,
                InstData::Vector {
                    op: *op,
                    lanes,
                    args: [a1, b1],
                },
                &[Type::V128],
            );
            (body.inst_results(r0)[0], body.inst_results(r1)[0])
        }
    }
}

fn apply_ew_vec_loop(body: &mut Body, plan: &EwLoopPlan) {
    use nanorust_ir::IntCC;
    let exit_block = body.block_call(plan.exit_call).block;
    let exit_args = body.block_call_args(plan.exit_call).to_vec();
    let elem_bytes = plan.lanes.lane().bytes();
    let shift = elem_bytes.trailing_zeros();
    let vf = u128::from(plan.lanes.count());
    let uf = u128::from(plan.unroll_factor);
    let step_elems = vf * uf;
    let step_bytes = 16 * uf;

    let guard = body.make_block();
    let check_v = body.make_block();
    let vpre = body.make_block();
    let vloop = body.make_block();
    let vexit = body.make_block();

    let guard_iv = body.append_block_param(guard, plan.iv_ty);
    let c_any = body.append_inst(
        guard,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [guard_iv, plan.limit],
        },
        &[Type::I8],
    );
    let c_any = body.inst_results(c_any)[0];
    let guard_else = if plan.is_ne || plan.post_test {
        body.make_block_call(plan.header, &[guard_iv])
    } else {
        body.make_block_call(exit_block, &exit_args)
    };
    let to_check = body.make_block_call(check_v, &[]);
    body.append_inst(
        guard,
        InstData::Brif {
            cond: c_any,
            then_dest: to_check,
            else_dest: guard_else,
        },
        &[],
    );

    let rem = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [plan.limit, guard_iv],
        },
        &[plan.iv_ty],
    );
    let rem = body.inst_results(rem)[0];
    let is_ptr_iv = plan.iv_ty == Type::Ptr;
    let step_units = if is_ptr_iv { step_bytes } else { step_elems };
    let step_c = body.append_inst(
        check_v,
        InstData::Iconst {
            ty: plan.iv_ty,
            imm: step_units,
        },
        &[plan.iv_ty],
    );
    let step_c = body.inst_results(step_c)[0];
    let c_vec_inst = body.append_inst(
        check_v,
        InstData::Icmp {
            cond: IntCC::Uge,
            args: [rem, step_c],
        },
        &[Type::I8],
    );
    let mut c_vec = body.inst_results(c_vec_inst)[0];

    if is_ptr_iv {
        let elem_bytes = u128::from(plan.lanes.lane().bytes());
        if plan.is_ne && elem_bytes > 1 {
            let align_m = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::Ptr,
                    imm: elem_bytes - 1,
                },
                &[Type::Ptr],
            );
            let align_m = body.inst_results(align_m)[0];
            let rem_low = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Band,
                    args: [rem, align_m],
                },
                &[Type::Ptr],
            );
            let rem_low = body.inst_results(rem_low)[0];
            let z = body.append_inst(check_v, InstData::Iconst { ty: Type::Ptr, imm: 0 }, &[Type::Ptr]);
            let z = body.inst_results(z)[0];
            let c_al = body.append_inst(
                check_v,
                InstData::Icmp {
                    cond: IntCC::Eq,
                    args: [rem_low, z],
                },
                &[Type::I8],
            );
            let c_al = body.inst_results(c_al)[0];
            let comb = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Band,
                    args: [c_vec, c_al],
                },
                &[Type::I8],
            );
            c_vec = body.inst_results(comb)[0];
        }
    } else if plan.iv_ty != Type::I32 {
        let safe_max = body.append_inst(
            check_v,
            InstData::Iconst {
                ty: plan.iv_ty,
                imm: 1u128 << 55,
            },
            &[plan.iv_ty],
        );
        let safe_max = body.inst_results(safe_max)[0];
        let c_lim = body.append_inst(
            check_v,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [plan.limit, safe_max],
            },
            &[Type::I8],
        );
        let c_lim = body.inst_results(c_lim)[0];
        let comb = body.append_inst(
            check_v,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [c_vec, c_lim],
            },
            &[Type::I8],
        );
        c_vec = body.inst_results(comb)[0];
    }

    let mask_imm = (!(step_units - 1)) & plan.iv_ty.mask();
    let mask_c = body.append_inst(
        check_v,
        InstData::Iconst {
            ty: plan.iv_ty,
            imm: mask_imm,
        },
        &[plan.iv_ty],
    );
    let mask_c = body.inst_results(mask_c)[0];
    let vec_count = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Band,
            args: [rem, mask_c],
        },
        &[plan.iv_ty],
    );
    let vec_count = body.inst_results(vec_count)[0];
    let vec_end = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [guard_iv, vec_count],
        },
        &[plan.iv_ty],
    );
    let vec_end = body.inst_results(vec_end)[0];
    let (start_off, vec_bytes, end_off) = if is_ptr_iv {
        (guard_iv, vec_count, vec_end)
    } else {
        let so = ew_val_to_ptr_bytes(body, check_v, guard_iv, plan.iv_ty, shift);
        let vb = ew_val_to_ptr_bytes(body, check_v, vec_count, plan.iv_ty, shift);
        let eo = body.append_inst(
            check_v,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [so, vb],
            },
            &[Type::Ptr],
        );
        (so, vb, body.inst_results(eo)[0])
    };

    if !plan.alias_checks.is_empty() {
        let add_ptr_off = |body: &mut Body, base: Value, off: i32| -> Value {
            let p = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [base, start_off],
                },
                &[Type::Ptr],
            );
            let p = body.inst_results(p)[0];
            if off == 0 {
                return p;
            }
            let oc = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::Ptr,
                    imm: (off as i64 as u64) as u128,
                },
                &[Type::Ptr],
            );
            let oc = body.inst_results(oc)[0];
            let p2 = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [p, oc],
                },
                &[Type::Ptr],
            );
            body.inst_results(p2)[0]
        };
        let dst_lo = add_ptr_off(body, plan.dst_base, plan.dst_offset);
        let zero_p = body.append_inst(check_v, InstData::Iconst { ty: Type::Ptr, imm: 0 }, &[Type::Ptr]);
        let zero_p = body.inst_results(zero_p)[0];
        for &(src_base, src_off) in &plan.alias_checks {
            let src_lo = add_ptr_off(body, src_base, src_off);
            let ge = body.append_inst(
                check_v,
                InstData::Icmp {
                    cond: IntCC::Uge,
                    args: [dst_lo, src_lo],
                },
                &[Type::I8],
            );
            let ge = body.inst_results(ge)[0];
            let d1 = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [dst_lo, src_lo],
                },
                &[Type::Ptr],
            );
            let d1 = body.inst_results(d1)[0];
            let d2 = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [src_lo, dst_lo],
                },
                &[Type::Ptr],
            );
            let d2 = body.inst_results(d2)[0];
            let diff = body.append_inst(check_v, InstData::Select { args: [ge, d1, d2] }, &[Type::Ptr]);
            let diff = body.inst_results(diff)[0];
            let is_eq = body.append_inst(
                check_v,
                InstData::Icmp {
                    cond: IntCC::Eq,
                    args: [diff, zero_p],
                },
                &[Type::I8],
            );
            let is_eq = body.inst_results(is_eq)[0];
            let is_far = body.append_inst(
                check_v,
                InstData::Icmp {
                    cond: IntCC::Uge,
                    args: [diff, vec_bytes],
                },
                &[Type::I8],
            );
            let is_far = body.inst_results(is_far)[0];
            let ok = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Bor,
                    args: [is_eq, is_far],
                },
                &[Type::I8],
            );
            let ok = body.inst_results(ok)[0];
            let comb = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Band,
                    args: [c_vec, ok],
                },
                &[Type::I8],
            );
            c_vec = body.inst_results(comb)[0];
        }
    }

    let to_vpre = body.make_block_call(vpre, &[]);
    let to_scalar_init = body.make_block_call(plan.header, &[guard_iv]);
    body.append_inst(
        check_v,
        InstData::Brif {
            cond: c_vec,
            then_dest: to_vpre,
            else_dest: to_scalar_init,
        },
        &[],
    );

    let mut hoist_splat_vals: Vec<Value> = Vec::new();
    let mut hoist_const_bits: Vec<u128> = Vec::new();
    collect_ew_hoists(&plan.tree, &mut hoist_splat_vals, &mut hoist_const_bits);
    let mut splats: Vec<(Value, Value)> = Vec::with_capacity(hoist_splat_vals.len());
    for sv in hoist_splat_vals {
        let sp = body.append_inst(
            vpre,
            InstData::Splat {
                lanes: plan.lanes,
                arg: sv,
            },
            &[Type::V128],
        );
        splats.push((sv, body.inst_results(sp)[0]));
    }
    let mut consts: Vec<(u128, Value)> = Vec::with_capacity(hoist_const_bits.len());
    for bits in hoist_const_bits {
        let c = body.append_inst(vpre, InstData::Iconst { ty: Type::V128, imm: bits }, &[Type::V128]);
        consts.push((bits, body.inst_results(c)[0]));
    }
    let step_b = body.append_inst(
        vpre,
        InstData::Iconst {
            ty: Type::Ptr,
            imm: step_bytes,
        },
        &[Type::Ptr],
    );
    let step_b = body.inst_results(step_b)[0];
    let mut loads_needed: Vec<(Value, i32, u32)> = Vec::new();
    collect_ew_loads(&plan.tree, &mut loads_needed);
    let mut unique_bases: Vec<Value> = Vec::with_capacity(4);
    unique_bases.push(plan.dst_base);
    for &(base, _, _) in &loads_needed {
        if !unique_bases.contains(&base) {
            unique_bases.push(base);
        }
    }
    let use_ptr_inc = !is_ptr_iv && plan.lanes.is_float() && unique_bases.len() <= 3;
    let mut vloop_base_ptrs: Vec<(Value, Value)> = Vec::with_capacity(unique_bases.len());
    let mut ptr_inc_nexts: Vec<Value> = Vec::new();
    let mut ptr_inc_end = start_off;
    let mut v_off_param = start_off;
    if use_ptr_inc {
        let mut init_ptrs: Vec<Value> = Vec::with_capacity(unique_bases.len());
        for &base in &unique_bases {
            let p0 = body.append_inst(
                vpre,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [base, start_off],
                },
                &[Type::Ptr],
            );
            init_ptrs.push(body.inst_results(p0)[0]);
        }
        let dst_end_inst = body.append_inst(
            vpre,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [plan.dst_base, end_off],
            },
            &[Type::Ptr],
        );
        ptr_inc_end = body.inst_results(dst_end_inst)[0];
        let to_vloop = body.make_block_call(vloop, &init_ptrs);
        body.append_inst(vpre, InstData::Jump { dest: to_vloop }, &[]);
        for &base in &unique_bases {
            let p = body.append_block_param(vloop, Type::Ptr);
            vloop_base_ptrs.push((base, p));
        }
    } else {
        let to_vloop = body.make_block_call(vloop, &[start_off]);
        body.append_inst(vpre, InstData::Jump { dest: to_vloop }, &[]);
        v_off_param = body.append_block_param(vloop, Type::Ptr);
        if is_ptr_iv {
            vloop_base_ptrs.push((plan.dst_base, v_off_param));
        } else {
            for &base in &unique_bases {
                let p = body.append_inst(
                    vloop,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [base, v_off_param],
                    },
                    &[Type::Ptr],
                );
                vloop_base_ptrs.push((base, body.inst_results(p)[0]));
            }
        }
    }
    let lookup_vloop_ptr = |base: Value| -> Value { vloop_base_ptrs.iter().find(|&&(b, _)| b == base).expect("base ptr registered").1 };

    let dst_ptr = lookup_vloop_ptr(plan.dst_base);
    let pairs = (plan.unroll_factor / 2).max(1);
    type EwLoaded = Vec<(Value, i32, Value)>;
    let mut pair_loads: Vec<(EwLoaded, EwLoaded)> = Vec::with_capacity(pairs as usize);
    for pair in 0..pairs {
        let base_disp = (pair as i32) * 32;
        let mut loaded0: Vec<(Value, i32, Value)> = Vec::with_capacity(loads_needed.len());
        let mut loaded1: Vec<(Value, i32, Value)> = Vec::with_capacity(loads_needed.len());
        for &(base, off, align) in &loads_needed {
            let ptr = lookup_vloop_ptr(base);
            let l0 = body.append_inst(
                vloop,
                InstData::Load {
                    ty: Type::V128,
                    flags: MemFlags::aligned(align),
                    offset: off + base_disp,
                    addr: ptr,
                },
                &[Type::V128],
            );
            loaded0.push((base, off, body.inst_results(l0)[0]));
            let l1 = body.append_inst(
                vloop,
                InstData::Load {
                    ty: Type::V128,
                    flags: MemFlags::aligned(align),
                    offset: off + base_disp + 16,
                    addr: ptr,
                },
                &[Type::V128],
            );
            loaded1.push((base, off, body.inst_results(l1)[0]));
        }
        pair_loads.push((loaded0, loaded1));
    }
    let mut pair_results: Vec<(i32, Value, Value)> = Vec::with_capacity(pairs as usize);
    for (pair, (loaded0, loaded1)) in pair_loads.iter().enumerate() {
        let base_disp = (pair as i32) * 32;
        let (res0, res1) = emit_ew_node_pair(body, vloop, plan.lanes, loaded0, loaded1, &splats, &consts, &plan.tree);
        pair_results.push((base_disp, res0, res1));
    }
    for (base_disp, res0, res1) in pair_results {
        body.append_inst(
            vloop,
            InstData::Store {
                flags: MemFlags::aligned(plan.dst_align),
                offset: plan.dst_offset + base_disp,
                args: [res0, dst_ptr],
            },
            &[],
        );
        body.append_inst(
            vloop,
            InstData::Store {
                flags: MemFlags::aligned(plan.dst_align),
                offset: plan.dst_offset + base_disp + 16,
                args: [res1, dst_ptr],
            },
            &[],
        );
    }

    if use_ptr_inc {
        for &(_, p) in &vloop_base_ptrs {
            let pn = body.append_inst(
                vloop,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [p, step_b],
                },
                &[Type::Ptr],
            );
            ptr_inc_nexts.push(body.inst_results(pn)[0]);
        }
        let c_more = body.append_inst(
            vloop,
            InstData::Icmp {
                cond: IntCC::Ne,
                args: [ptr_inc_nexts[0], ptr_inc_end],
            },
            &[Type::I8],
        );
        let c_more = body.inst_results(c_more)[0];
        let back = body.make_block_call(vloop, &ptr_inc_nexts);
        let to_vexit = body.make_block_call(vexit, &[]);
        body.append_inst(
            vloop,
            InstData::Brif {
                cond: c_more,
                then_dest: back,
                else_dest: to_vexit,
            },
            &[],
        );
    } else {
        let v_off_next = body.append_inst(
            vloop,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [v_off_param, step_b],
            },
            &[Type::Ptr],
        );
        let v_off_next = body.inst_results(v_off_next)[0];
        let c_more = body.append_inst(
            vloop,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [v_off_next, end_off],
            },
            &[Type::I8],
        );
        let c_more = body.inst_results(c_more)[0];
        let back = body.make_block_call(vloop, &[v_off_next]);
        let to_vexit = body.make_block_call(vexit, &[]);
        body.append_inst(
            vloop,
            InstData::Brif {
                cond: c_more,
                then_dest: back,
                else_dest: to_vexit,
            },
            &[],
        );
    }

    let mut extra_blks: Vec<Block> = Vec::new();
    let v_epi_step = if is_ptr_iv { 32u128 } else { u128::from(plan.lanes.count()) * 2 };
    if plan.unroll_factor >= 4
        && plan.dst_offset.checked_add(16).is_some()
        && loads_needed.iter().all(|&(_, off, _)| off.checked_add(16).is_some())
    {
        let vepi_loop = body.make_block();
        let vepi_done = body.make_block();
        let rem_tail = body.append_inst(
            vexit,
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [plan.limit, vec_end],
            },
            &[plan.iv_ty],
        );
        let rem_tail = body.inst_results(rem_tail)[0];
        let epi_step_k = body.append_inst(
            vexit,
            InstData::Iconst {
                ty: plan.iv_ty,
                imm: v_epi_step,
            },
            &[plan.iv_ty],
        );
        let epi_step_k = body.inst_results(epi_step_k)[0];
        let c_has_epi = body.append_inst(
            vexit,
            InstData::Icmp {
                cond: IntCC::Uge,
                args: [rem_tail, epi_step_k],
            },
            &[Type::I8],
        );
        let c_has_epi = body.inst_results(c_has_epi)[0];
        let epi_mask_k = body.append_inst(
            vexit,
            InstData::Iconst {
                ty: plan.iv_ty,
                imm: (!((v_epi_step) - 1)) & plan.iv_ty.mask(),
            },
            &[plan.iv_ty],
        );
        let epi_count = body.append_inst(
            vexit,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [rem_tail, body.inst_results(epi_mask_k)[0]],
            },
            &[plan.iv_ty],
        );
        let epi_count = body.inst_results(epi_count)[0];
        let epi_end_iv = body.append_inst(
            vexit,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [vec_end, epi_count],
            },
            &[plan.iv_ty],
        );
        let epi_end_iv = body.inst_results(epi_end_iv)[0];
        let epi_end_off = if is_ptr_iv {
            epi_end_iv
        } else {
            let epi_bytes = ew_val_to_ptr_bytes(body, vexit, epi_count, plan.iv_ty, shift);
            let eeo = body.append_inst(
                vexit,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [end_off, epi_bytes],
                },
                &[Type::Ptr],
            );
            body.inst_results(eeo)[0]
        };
        let to_epi_loop = body.make_block_call(vepi_loop, &[end_off]);
        let to_epi_done_skip = body.make_block_call(vepi_done, &[vec_end]);
        body.append_inst(
            vexit,
            InstData::Brif {
                cond: c_has_epi,
                then_dest: to_epi_loop,
                else_dest: to_epi_done_skip,
            },
            &[],
        );

        let e_off = body.append_block_param(vepi_loop, Type::Ptr);
        let mut e_ptrs: Vec<(Value, Value)> = Vec::with_capacity(unique_bases.len());
        if is_ptr_iv {
            e_ptrs.push((plan.dst_base, e_off));
        } else {
            for &base in &unique_bases {
                let p = body.append_inst(
                    vepi_loop,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [base, e_off],
                    },
                    &[Type::Ptr],
                );
                e_ptrs.push((base, body.inst_results(p)[0]));
            }
        }
        let e_dst_ptr = e_ptrs.iter().find(|&&(b, _)| b == plan.dst_base).expect("e_dst").1;
        let mut e_loaded0: Vec<(Value, i32, Value)> = Vec::with_capacity(loads_needed.len());
        let mut e_loaded1: Vec<(Value, i32, Value)> = Vec::with_capacity(loads_needed.len());
        for &(base, off, align) in &loads_needed {
            let ptr = e_ptrs.iter().find(|&&(b, _)| b == base).expect("e_src").1;
            let l0 = body.append_inst(
                vepi_loop,
                InstData::Load {
                    ty: Type::V128,
                    flags: MemFlags::aligned(align),
                    offset: off,
                    addr: ptr,
                },
                &[Type::V128],
            );
            e_loaded0.push((base, off, body.inst_results(l0)[0]));
            let l1 = body.append_inst(
                vepi_loop,
                InstData::Load {
                    ty: Type::V128,
                    flags: MemFlags::aligned(align),
                    offset: off + 16,
                    addr: ptr,
                },
                &[Type::V128],
            );
            e_loaded1.push((base, off, body.inst_results(l1)[0]));
        }
        let eres0 = emit_ew_node(body, vepi_loop, plan.lanes, &e_loaded0, &splats, &consts, &plan.tree);
        let eres1 = emit_ew_node(body, vepi_loop, plan.lanes, &e_loaded1, &splats, &consts, &plan.tree);
        body.append_inst(
            vepi_loop,
            InstData::Store {
                flags: MemFlags::aligned(plan.dst_align),
                offset: plan.dst_offset,
                args: [eres0, e_dst_ptr],
            },
            &[],
        );
        body.append_inst(
            vepi_loop,
            InstData::Store {
                flags: MemFlags::aligned(plan.dst_align),
                offset: plan.dst_offset + 16,
                args: [eres1, e_dst_ptr],
            },
            &[],
        );
        let k32 = body.append_inst(vepi_loop, InstData::Iconst { ty: Type::Ptr, imm: 32 }, &[Type::Ptr]);
        let e_off_next = body.append_inst(
            vepi_loop,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [e_off, body.inst_results(k32)[0]],
            },
            &[Type::Ptr],
        );
        let e_off_next = body.inst_results(e_off_next)[0];
        let c_emore = body.append_inst(
            vepi_loop,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [e_off_next, epi_end_off],
            },
            &[Type::I8],
        );
        let e_back = body.make_block_call(vepi_loop, &[e_off_next]);
        let e_to_done = body.make_block_call(vepi_done, &[epi_end_iv]);
        body.append_inst(
            vepi_loop,
            InstData::Brif {
                cond: body.inst_results(c_emore)[0],
                then_dest: e_back,
                else_dest: e_to_done,
            },
            &[],
        );

        let done_iv = body.append_block_param(vepi_done, plan.iv_ty);
        let c_tail = body.append_inst(
            vepi_done,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [done_iv, plan.limit],
            },
            &[Type::I8],
        );
        let c_tail = body.inst_results(c_tail)[0];
        let to_scalar_tail = body.make_block_call(plan.header, &[done_iv]);
        let to_done = body.make_block_call(exit_block, &exit_args);
        body.append_inst(
            vepi_done,
            InstData::Brif {
                cond: c_tail,
                then_dest: to_scalar_tail,
                else_dest: to_done,
            },
            &[],
        );
        extra_blks.push(vepi_loop);
        extra_blks.push(vepi_done);
    } else {
        let c_tail = body.append_inst(
            vexit,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [vec_end, plan.limit],
            },
            &[Type::I8],
        );
        let c_tail = body.inst_results(c_tail)[0];
        let to_scalar_tail = body.make_block_call(plan.header, &[vec_end]);
        let to_done = body.make_block_call(exit_block, &exit_args);
        body.append_inst(
            vexit,
            InstData::Brif {
                cond: c_tail,
                then_dest: to_scalar_tail,
                else_dest: to_done,
            },
            &[],
        );
    }

    let at = body.layout.iter().position(|&b| b == plan.header).expect("header in layout");
    let mut spliced = vec![guard, check_v, vpre, vloop, vexit];
    spliced.extend(extra_blks);
    body.layout.splice(at..at, spliced);
    body.block_calls[plan.entry_call].block = guard;
}

fn vectorize_elementwise_loops(body: &mut Body, noalias: &[Option<u32>], target_features: u64) -> bool {
    use nanorust_ir::IntCC;
    let cfg = crate::cfg::borrow_cfg(body);
    let mut defined_in = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().defined_in));
    let mut touched = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().touched));
    fill_defined_in(body, &mut defined_in);
    touched.clear();
    touched.resize(body.blocks.len(), false);

    let mut plans: Vec<EwLoopPlan> = Vec::new();
    for &header in &cfg.rpo {
        if plans.len() >= VEC_LOOPS_MAX || touched[header.index()] {
            break;
        }
        if body.blocks[header].catch || body.blocks[header].cold {
            continue;
        }
        let hdr_params = &body.blocks[header].params;
        if hdr_params.len() != 1 {
            continue;
        }
        let preds = cfg.preds(header);
        if preds.len() != 2 {
            continue;
        }
        let (pre, latch) = if cfg.dominates(header, preds[0]) && !cfg.dominates(header, preds[1]) {
            (preds[1], preds[0])
        } else if cfg.dominates(header, preds[1]) && !cfg.dominates(header, preds[0]) {
            (preds[0], preds[1])
        } else {
            continue;
        };
        if pre == header || pre == latch {
            continue;
        }
        let post_test = latch == header;
        if !post_test && (cfg.preds(latch).len() != 1 || cfg.preds(latch)[0] != header) {
            continue;
        }
        let Some(pre_term) = body.terminator(pre) else {
            continue;
        };
        if matches!(body.insts[pre_term], InstData::Invoke { .. }) {
            continue;
        }
        let mut entry_call = None;
        let mut entry_count = 0usize;
        crate::cfg::for_each_successor(body, pre_term, |call| {
            if body.block_call(call).block == header {
                entry_call = Some(call);
                entry_count += 1;
            }
        });
        let (Some(entry_call), 1) = (entry_call, entry_count) else {
            continue;
        };
        let Some(hdr_term) = body.terminator(header) else {
            continue;
        };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[hdr_term]
        else {
            continue;
        };
        let (enter_on_true, exit_call, latch_dest) = if post_test {
            if body.block_call(then_dest).block == header && body.block_call(else_dest).block != header {
                (true, else_dest, then_dest)
            } else if body.block_call(else_dest).block == header && body.block_call(then_dest).block != header {
                (false, then_dest, else_dest)
            } else {
                continue;
            }
        } else {
            let Some(latch_term) = body.terminator(latch) else {
                continue;
            };
            let InstData::Jump { dest: back } = body.insts[latch_term] else {
                continue;
            };
            if body.block_call(back).block != header {
                continue;
            }
            if body.block_call(then_dest).block == latch && body.block_call(else_dest).block != latch {
                (true, else_dest, back)
            } else if body.block_call(else_dest).block == latch && body.block_call(then_dest).block != latch {
                (false, then_dest, back)
            } else {
                continue;
            }
        };
        let exit_block = body.block_call(exit_call).block;
        if exit_block == header || exit_block == latch {
            continue;
        }
        let latch_args = body.block_call_args(latch_dest);
        if latch_args.len() != 1 {
            continue;
        }
        if body
            .block_call_args(exit_call)
            .iter()
            .any(|&v| matches!(defined_in.get(body.resolve(v).index()).copied(), Some(b) if b == header.0 || b == latch.0))
        {
            continue;
        }
        if !post_test {
            let hdr_insts = &body.blocks[header].insts;
            if !hdr_insts[..hdr_insts.len() - 1]
                .iter()
                .all(|&i| crate::util::is_pure(&body.insts[i]))
            {
                continue;
            }
        }
        let iv = hdr_params[0];
        let iv_ty = body.value_type(iv);
        if !matches!(iv_ty, Type::I32 | Type::I64 | Type::Ptr) {
            continue;
        }
        let iv_next = body.resolve(latch_args[0]);
        let iv_step = match def_data(body, iv_next) {
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            }) => {
                if body.resolve(a) == iv {
                    iconst_of(body, b)
                } else if body.resolve(b) == iv {
                    iconst_of(body, a)
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(iv_step) = iv_step else {
            continue;
        };
        if iv_ty != Type::Ptr && iv_step != 1 {
            continue;
        }
        let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) else {
            continue;
        };
        let enter_cc = if enter_on_true { cc } else { invert_vec_cc(cc) };
        let cmp_target = if post_test { iv_next } else { iv };
        let (limit, is_ne) = match enter_cc {
            IntCC::Ult if body.resolve(args[0]) == cmp_target => (body.resolve(args[1]), false),
            IntCC::Ugt if body.resolve(args[1]) == cmp_target => (body.resolve(args[0]), false),
            IntCC::Ne if body.resolve(args[0]) == cmp_target => (body.resolve(args[1]), true),
            IntCC::Ne if body.resolve(args[1]) == cmp_target => (body.resolve(args[0]), true),
            _ => continue,
        };
        let limit_blk = defined_in.get(limit.index()).copied().unwrap_or(u32::MAX);
        if limit_blk == header.0 || limit_blk == latch.0 {
            continue;
        }
        if limit_blk != u32::MAX && !cfg.dominates(Block(limit_blk), header) {
            continue;
        }

        let body_blk = if post_test { header } else { latch };
        let body_insts = &body.blocks[body_blk].insts;
        if body_insts.len() < 4 || body_insts.len() > 64 {
            continue;
        }
        let mut store_info: Option<(Value, Value, i32, u32)> = None;
        let mut ok = true;
        for &inst in &body_insts[..body_insts.len() - 1] {
            let data = body.insts[inst];
            match data {
                InstData::Store { flags, offset, args } => {
                    if flags.volatile || store_info.is_some() || offset.checked_add(16).is_none() {
                        ok = false;
                        break;
                    }
                    let sv = body.resolve(args[0]);
                    let ty = body.value_type(sv);
                    store_info = Some((sv, body.resolve(args[1]), offset, flags.align().min(ty.bytes())));
                }
                InstData::Load { flags, .. } => {
                    if flags.volatile {
                        ok = false;
                        break;
                    }
                }
                _ => {
                    if !crate::util::is_pure(&data) {
                        ok = false;
                        break;
                    }
                }
            }
        }
        if !ok {
            continue;
        }
        let Some((store_val, store_addr, dst_offset, dst_align)) = store_info else {
            continue;
        };
        let elem_ty = body.value_type(store_val);
        let Some(lanes) = lanes_for_elem_ty(elem_ty) else {
            continue;
        };
        if iv_ty == Type::Ptr && iv_step != u128::from(elem_ty.bytes()) {
            continue;
        }
        let iv_init = body.block_call_args(entry_call)[0];
        let min_trips = u128::from(lanes.count()).max(4) * 2;
        if let Some(trips) = known_trip_count(body, iv_init, limit, iv_ty, iv_step, is_ne)
            && trips < min_trips
        {
            continue;
        }
        let dst_base = match match_vec_addr(
            body,
            &cfg,
            &defined_in,
            header,
            latch,
            store_addr,
            iv,
            iv_ty,
            iv_step,
            elem_ty.bytes(),
        ) {
            Some(VecAddr::Indexed { base, .. }) => base,
            Some(VecAddr::PtrIv) => iv,
            None => continue,
        };

        let mut escapes = false;
        'esc: for &blk in &body.layout {
            if blk == header || blk == latch {
                continue;
            }
            for &inst in &body.blocks[blk].insts {
                for v in body.inst_args(inst) {
                    let b = defined_in.get(body.resolve(v).index()).copied().unwrap_or(u32::MAX);
                    if b == header.0 || b == latch.0 {
                        escapes = true;
                        break 'esc;
                    }
                }
                crate::cfg::for_each_successor(body, inst, |call| {
                    for &v in body.block_call_args(call) {
                        let b = defined_in.get(body.resolve(v).index()).copied().unwrap_or(u32::MAX);
                        if b == header.0 || b == latch.0 {
                            escapes = true;
                        }
                    }
                });
                if escapes {
                    break 'esc;
                }
            }
        }
        if escapes {
            continue;
        }

        let mut nodes_left = 32usize;
        let Some(tree) = match_ew_node(
            body,
            &cfg,
            &defined_in,
            header,
            latch,
            iv,
            iv_ty,
            lanes,
            store_val,
            0,
            &mut nodes_left,
        ) else {
            continue;
        };
        let (n_loads, n_alu) = ew_node_stats(&tree);
        if n_loads == 0 || n_alu == 0 {
            continue;
        }

        let mut loads: Vec<(Value, i32, u32)> = Vec::new();
        collect_ew_loads(&tree, &mut loads);
        let dst_slp = slp_base_of(body, dst_base, i64::from(dst_offset));
        let mut alias_checks: Vec<(Value, i32)> = Vec::new();
        let mut alias_ok = true;
        for &(src_base, src_off, _) in &loads {
            if src_base == dst_base && src_off == dst_offset {
                continue;
            }
            if iv_ty == Type::Ptr {
                alias_ok = false;
                break;
            }
            let disjoint = match (dst_slp, slp_base_of(body, src_base, i64::from(src_off))) {
                (Some((db, _)), Some((sb, _))) => slp_bases_disjoint(body, noalias, db, sb),
                _ => false,
            };
            if !disjoint {
                if alias_checks.len() >= 4 {
                    alias_ok = false;
                    break;
                }
                alias_checks.push((src_base, src_off));
            }
        }
        if !alias_ok {
            continue;
        }

        touched[header.index()] = true;
        touched[latch.index()] = true;
        let can_uf16 = has_avx512(target_features)
            && n_loads <= 2
            && n_alu <= 4
            && dst_offset.checked_add(240).is_some()
            && loads.iter().all(|&(_, off, _)| off.checked_add(240).is_some());
        let can_uf8 = (n_loads <= 2 && n_alu <= 2 || has_avx512(target_features) && n_loads <= 3 && n_alu <= 4)
            && dst_offset.checked_add(112).is_some()
            && loads.iter().all(|&(_, off, _)| off.checked_add(112).is_some());
        let can_uf4 = n_loads <= 3
            && n_alu <= 4
            && dst_offset.checked_add(48).is_some()
            && loads.iter().all(|&(_, off, _)| off.checked_add(48).is_some());
        let unroll_factor = if can_uf16 {
            16
        } else if can_uf8 {
            8
        } else if can_uf4 {
            4
        } else {
            2
        };
        plans.push(EwLoopPlan {
            header,
            entry_call,
            exit_call,
            iv_ty,
            limit,
            is_ne,
            post_test,
            lanes,
            dst_base,
            dst_offset,
            dst_align,
            unroll_factor,
            tree,
            alias_checks,
        });
    }

    drop(cfg);
    put_vecopt_scratch(defined_in, touched);
    if plans.is_empty() {
        return false;
    }
    for plan in &plans {
        apply_ew_vec_loop(body, plan);
    }
    true
}

#[derive(Clone, Copy)]
enum EwLoadMode<'a> {
    Indexed,
    InnerData {
        module: Option<&'a nanorust_ir::Module>,
        cnt: Value,
    },
}

#[derive(Clone, Copy)]
enum EwDagOp {
    Load {
        base: Value,
        offset: i32,
        align: u32,
    },
    InvDataLoad {
        data: nanorust_ir::DataId,
        base_off: i32,
        elem_shift: u8,
        offset: i32,
        align: u32,
    },
    Const(u128),
    Splat(Value),
    InnerParam(usize),
    BinOp {
        op: VectorOp,
        lhs: usize,
        rhs: usize,
    },
    MulSmallConst {
        arg: usize,
        k: u64,
    },
    ShiftImm {
        op: VectorShiftOp,
        arg: usize,
        shift: u8,
    },
    RotateImm {
        arg: usize,
        left: u8,
    },
    Unary {
        kind: EwUnary,
        arg: usize,
    },
}

#[derive(Default)]
struct EwDag {
    ops: Vec<EwDagOp>,
}

struct EwStoreSpec {
    val: usize,
    base: Value,
    offset: i32,
    align: u32,
}

struct EwInnerSpec {
    cnt_ty: Type,
    cnt_init: Value,
    cnt_limit: Option<Value>,
    cnt_step_add: bool,
    cnt_cc: nanorust_ir::IntCC,
    guaranteed_nonempty: bool,
    init_dag: EwDag,
    init_roots: Vec<usize>,
    body_dag: EwDag,
    next_roots: Vec<usize>,
}

struct EwMultiLoopPlan {
    header: Block,
    entry_call: nanorust_ir::BlockCall,
    exit_call: nanorust_ir::BlockCall,
    iv_ty: Type,
    limit: Value,
    is_ne: bool,
    post_test: bool,
    lanes: Lanes,
    unroll_factor: u32,
    inner: Option<EwInnerSpec>,
    latch_dag: EwDag,
    stores: Vec<EwStoreSpec>,
    alias_checks: Vec<(Value, i32, Value, i32, bool)>,
}

fn match_inv_data_load(
    module: Option<&nanorust_ir::Module>,
    body: &Body,
    addr: Value,
    offset: i32,
    cnt: Value,
    ty: Type,
    align: u32,
) -> Option<EwDagOp> {
    let module = module?;
    let ra = body.resolve(addr);
    let check_ro = |d: nanorust_ir::DataId| -> bool {
        let resolved = module.resolve_data_alias(d);
        let obj = module.data(resolved);
        !obj.mutable && !obj.tls
    };
    if let Some(InstData::DataAddr { data, offset: base_off }) = def_data(body, ra) {
        if check_ro(data) {
            return Some(EwDagOp::InvDataLoad {
                data,
                base_off,
                elem_shift: u8::MAX,
                offset,
                align: align.min(ty.bytes()),
            });
        }
        return None;
    }
    let Some(InstData::Binary {
        op: BinaryOp::Iadd,
        args: [x, y],
    }) = def_data(body, ra)
    else {
        return None;
    };
    let (rx, ry) = (body.resolve(x), body.resolve(y));
    let (data, base_off, idx_ptr) = if let Some(InstData::DataAddr { data, offset: base_off }) = def_data(body, rx) {
        (data, base_off, ry)
    } else if let Some(InstData::DataAddr { data, offset: base_off }) = def_data(body, ry) {
        (data, base_off, rx)
    } else {
        return None;
    };
    if !check_ro(data) {
        return None;
    }
    let mut cur = idx_ptr;
    for _ in 0..4 {
        cur = body.resolve(cur);
        match def_data(body, cur) {
            Some(InstData::Cast {
                op: nanorust_ir::CastOp::Bitcast | nanorust_ir::CastOp::Zext,
                arg,
                ..
            }) => cur = arg,
            _ => break,
        }
    }
    let shift = if cur == cnt {
        0u8
    } else if let Some(InstData::Binary {
        op: BinaryOp::Ishl,
        args: [a, b],
    }) = def_data(body, cur)
    {
        let mut ra2 = body.resolve(a);
        if let Some(InstData::Cast {
            op: nanorust_ir::CastOp::Zext,
            arg,
            ..
        }) = def_data(body, ra2)
        {
            ra2 = body.resolve(arg);
        }
        if ra2 != cnt {
            return None;
        }
        let k = iconst_of(body, b)?;
        if k > 8 {
            return None;
        }
        k as u8
    } else if let Some(InstData::Binary {
        op: BinaryOp::Imul,
        args: [a, b],
    }) = def_data(body, cur)
    {
        let (ra2, rb2) = (body.resolve(a), body.resolve(b));
        let k = if ra2 == cnt {
            iconst_of(body, rb2)?
        } else if rb2 == cnt {
            iconst_of(body, ra2)?
        } else {
            return None;
        };
        if k == 0 || !k.is_power_of_two() || k > 256 {
            return None;
        }
        k.trailing_zeros() as u8
    } else {
        return None;
    };
    Some(EwDagOp::InvDataLoad {
        data,
        base_off,
        elem_shift: shift,
        offset,
        align: align.min(ty.bytes()),
    })
}

#[allow(clippy::too_many_arguments)]
fn match_ew_dag_val(
    body: &Body,
    cfg: &crate::cfg::Cfg,
    defined_in: &[u32],
    header: Block,
    loop_blocks: &[Block],
    iv: Value,
    iv_ty: Type,
    lanes: Lanes,
    param_map: &[(Value, usize)],
    allow_loads: EwLoadMode<'_>,
    v: Value,
    depth: usize,
    max_nodes: usize,
    dag: &mut EwDag,
    memo: &mut Vec<(Value, usize)>,
) -> Option<usize> {
    if depth >= 64 || dag.ops.len() >= max_nodes {
        return None;
    }
    let v = body.resolve(v);
    if let Some(&(_, idx)) = memo.iter().find(|&&(mv, _)| mv == v) {
        return Some(idx);
    }
    let ty = lanes.lane();
    if body.value_type(v) != ty {
        return None;
    }
    if let Some(&(_, pidx)) = param_map.iter().find(|&&(pv, _)| pv == v) {
        let idx = dag.ops.len();
        dag.ops.push(EwDagOp::InnerParam(pidx));
        memo.push((v, idx));
        return Some(idx);
    }
    if let Some(InstData::Fconst { ty: cty, bits }) = def_data(body, v)
        && cty == ty
    {
        let idx = dag.ops.len();
        dag.ops.push(EwDagOp::Const(slp_lane_pattern(lanes, u128::from(bits))));
        memo.push((v, idx));
        return Some(idx);
    }
    if !lanes.is_float()
        && let Some(imm) = iconst_of(body, v)
    {
        let idx = dag.ops.len();
        dag.ops.push(EwDagOp::Const(slp_lane_pattern(lanes, imm & ty.mask())));
        memo.push((v, idx));
        return Some(idx);
    }
    let def_blk = defined_in.get(v.index()).copied().unwrap_or(u32::MAX);
    let in_loop = loop_blocks.iter().any(|b| b.0 == def_blk);
    if !in_loop {
        if def_blk != u32::MAX && !cfg.dominates(Block(def_blk), header) {
            return None;
        }
        let idx = dag.ops.len();
        dag.ops.push(EwDagOp::Splat(v));
        memo.push((v, idx));
        return Some(idx);
    }
    let data = def_data(body, v)?;
    let op = match data {
        InstData::Load {
            ty: lty,
            flags,
            offset,
            addr,
        } => {
            if flags.volatile || lty != ty {
                return None;
            }
            match allow_loads {
                EwLoadMode::Indexed => {
                    offset.checked_add(16)?;
                    let Some(VecAddr::Indexed { base, .. }) =
                        match_vec_addr(body, cfg, defined_in, header, header, addr, iv, iv_ty, 1, ty.bytes())
                    else {
                        return None;
                    };
                    EwDagOp::Load {
                        base,
                        offset,
                        align: flags.align().min(ty.bytes()),
                    }
                }
                EwLoadMode::InnerData { module, cnt } => match_inv_data_load(module, body, addr, offset, cnt, ty, flags.align())?,
            }
        }
        InstData::Unary { op, arg } => {
            let kind = match (lanes.is_float(), op) {
                (false, UnaryOp::Bnot) => EwUnary::Bnot,
                (false, UnaryOp::Ineg) => EwUnary::Ineg,
                (true, UnaryOp::Fneg) => EwUnary::Fneg,
                (true, UnaryOp::Fabs) => EwUnary::Fabs,
                _ => return None,
            };
            let inner = match_ew_dag_val(
                body,
                cfg,
                defined_in,
                header,
                loop_blocks,
                iv,
                iv_ty,
                lanes,
                param_map,
                allow_loads,
                arg,
                depth + 1,
                max_nodes,
                dag,
                memo,
            )?;
            EwDagOp::Unary { kind, arg: inner }
        }
        InstData::Binary { op, args: [a, b] } => {
            let a = body.resolve(a);
            let b = body.resolve(b);
            if !lanes.is_float() && matches!(op, BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr) {
                let shift_op = match op {
                    BinaryOp::Ishl => VectorShiftOp::Shl,
                    BinaryOp::Ushr => VectorShiftOp::ShrU,
                    BinaryOp::Sshr => VectorShiftOp::ShrS,
                    _ => unreachable!(),
                };
                if !shift_op.legal(lanes) {
                    return None;
                }
                let bits = u128::from(lanes.lane_bits());
                let k = iconst_of(body, b)? & (bits - 1);
                let inner = match_ew_dag_val(
                    body,
                    cfg,
                    defined_in,
                    header,
                    loop_blocks,
                    iv,
                    iv_ty,
                    lanes,
                    param_map,
                    allow_loads,
                    a,
                    depth + 1,
                    max_nodes,
                    dag,
                    memo,
                )?;
                EwDagOp::ShiftImm {
                    op: shift_op,
                    arg: inner,
                    shift: k as u8,
                }
            } else if matches!(lanes, Lanes::I32x4 | Lanes::I64x2) && matches!(op, BinaryOp::Rotl | BinaryOp::Rotr) {
                let bits = u128::from(lanes.lane_bits());
                let k = iconst_of(body, b)? & (bits - 1);
                let inner = match_ew_dag_val(
                    body,
                    cfg,
                    defined_in,
                    header,
                    loop_blocks,
                    iv,
                    iv_ty,
                    lanes,
                    param_map,
                    allow_loads,
                    a,
                    depth + 1,
                    max_nodes,
                    dag,
                    memo,
                )?;
                let left = if op == BinaryOp::Rotl { k } else { (bits - k) & (bits - 1) };
                if left == 0 {
                    memo.push((v, inner));
                    return Some(inner);
                }
                EwDagOp::RotateImm {
                    arg: inner,
                    left: left as u8,
                }
            } else if !lanes.is_float()
                && op == BinaryOp::Imul
                && iconst_of(body, b).is_some_and(|x| is_fast_small_mul(lanes, x & ty.mask()))
            {
                let k = (iconst_of(body, b).unwrap() & ty.mask()) as u64;
                let inner = match_ew_dag_val(
                    body,
                    cfg,
                    defined_in,
                    header,
                    loop_blocks,
                    iv,
                    iv_ty,
                    lanes,
                    param_map,
                    allow_loads,
                    a,
                    depth + 1,
                    max_nodes,
                    dag,
                    memo,
                )?;
                EwDagOp::MulSmallConst { arg: inner, k }
            } else if !lanes.is_float()
                && op == BinaryOp::Imul
                && iconst_of(body, a).is_some_and(|x| is_fast_small_mul(lanes, x & ty.mask()))
            {
                let k = (iconst_of(body, a).unwrap() & ty.mask()) as u64;
                let inner = match_ew_dag_val(
                    body,
                    cfg,
                    defined_in,
                    header,
                    loop_blocks,
                    iv,
                    iv_ty,
                    lanes,
                    param_map,
                    allow_loads,
                    b,
                    depth + 1,
                    max_nodes,
                    dag,
                    memo,
                )?;
                EwDagOp::MulSmallConst { arg: inner, k }
            } else {
                let vop = if lanes.is_float() {
                    match op {
                        BinaryOp::Fadd => VectorOp::Add,
                        BinaryOp::Fsub => VectorOp::Sub,
                        BinaryOp::Fmul => VectorOp::Mul,
                        BinaryOp::Fdiv => VectorOp::Div,
                        _ => return None,
                    }
                } else {
                    match op {
                        BinaryOp::Iadd => VectorOp::Add,
                        BinaryOp::Isub => VectorOp::Sub,
                        BinaryOp::Band => VectorOp::And,
                        BinaryOp::Bor => VectorOp::Or,
                        BinaryOp::Bxor => VectorOp::Xor,
                        BinaryOp::Imul => VectorOp::Mul,
                        _ => return None,
                    }
                };
                if !vop.legal(lanes) {
                    return None;
                }
                let lhs = match_ew_dag_val(
                    body,
                    cfg,
                    defined_in,
                    header,
                    loop_blocks,
                    iv,
                    iv_ty,
                    lanes,
                    param_map,
                    allow_loads,
                    a,
                    depth + 1,
                    max_nodes,
                    dag,
                    memo,
                )?;
                let rhs = match_ew_dag_val(
                    body,
                    cfg,
                    defined_in,
                    header,
                    loop_blocks,
                    iv,
                    iv_ty,
                    lanes,
                    param_map,
                    allow_loads,
                    b,
                    depth + 1,
                    max_nodes,
                    dag,
                    memo,
                )?;
                EwDagOp::BinOp { op: vop, lhs, rhs }
            }
        }
        InstData::Select { args: [cond, t, f] } => {
            if lanes.is_float() {
                return None;
            }
            let t = body.resolve(t);
            let f = body.resolve(f);
            let Some(InstData::Icmp {
                cond: mut cc,
                args: [x, y],
            }) = def_data(body, cond)
            else {
                return None;
            };
            let x = body.resolve(x);
            let y = body.resolve(y);
            if x == f && y == t {
                cc = invert_vec_cc(cc);
            } else if !(x == t && y == f) {
                return None;
            }
            let vop = match cc {
                nanorust_ir::IntCC::Ult | nanorust_ir::IntCC::Ule => VectorOp::MinU,
                nanorust_ir::IntCC::Ugt | nanorust_ir::IntCC::Uge => VectorOp::MaxU,
                nanorust_ir::IntCC::Slt | nanorust_ir::IntCC::Sle => VectorOp::MinS,
                nanorust_ir::IntCC::Sgt | nanorust_ir::IntCC::Sge => VectorOp::MaxS,
                _ => return None,
            };
            if !vop.legal(lanes) {
                return None;
            }
            let lhs = match_ew_dag_val(
                body,
                cfg,
                defined_in,
                header,
                loop_blocks,
                iv,
                iv_ty,
                lanes,
                param_map,
                allow_loads,
                t,
                depth + 1,
                max_nodes,
                dag,
                memo,
            )?;
            let rhs = match_ew_dag_val(
                body,
                cfg,
                defined_in,
                header,
                loop_blocks,
                iv,
                iv_ty,
                lanes,
                param_map,
                allow_loads,
                f,
                depth + 1,
                max_nodes,
                dag,
                memo,
            )?;
            EwDagOp::BinOp { op: vop, lhs, rhs }
        }
        _ => return None,
    };
    if dag.ops.len() >= max_nodes {
        return None;
    }
    let idx = dag.ops.len();
    dag.ops.push(op);
    memo.push((v, idx));
    Some(idx)
}

fn collect_dag_loads(dag: &EwDag, out: &mut Vec<(Value, i32, u32)>) {
    for op in &dag.ops {
        if let EwDagOp::Load { base, offset, align } = *op
            && !out.iter().any(|&(b, o, _)| b == base && o == offset)
        {
            out.push((base, offset, align));
        }
    }
}

type EmittedLoadEntry = (Value, i32, Vec<(Value, Value)>);
type MultiAliasCheck = (Value, i32, Value, i32, bool);

fn collect_dag_hoists(dag: &EwDag, splats: &mut Vec<Value>, consts: &mut Vec<u128>) {
    for op in &dag.ops {
        match *op {
            EwDagOp::Splat(v) if !splats.contains(&v) => splats.push(v),
            EwDagOp::Const(bits) if !consts.contains(&bits) => consts.push(bits),
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_ew_dag_pairs(
    body: &mut Body,
    blk: Block,
    lanes: Lanes,
    n_pairs: usize,
    base_disp: i32,
    ptrs: &[(Value, Value)],
    param_vecs: &[Vec<(Value, Value)>],
    splats: &[(Value, Value)],
    consts: &[(u128, Value)],
    inner_cnt: Option<Value>,
    dag: &EwDag,
) -> Vec<Vec<(Value, Value)>> {
    let mut vals: Vec<Vec<(Value, Value)>> = Vec::with_capacity(dag.ops.len());
    let mut emitted_loads: Vec<EmittedLoadEntry> = Vec::new();
    for op in &dag.ops {
        let res_pairs = match *op {
            EwDagOp::Load { base, offset, align } => {
                if let Some((_, _, cached)) = emitted_loads.iter().find(|&&(b, o, _)| b == base && o == offset) {
                    cached.clone()
                } else {
                    let ptr = ptrs.iter().find(|&&(b, _)| b == base).expect("dag load ptr").1;
                    let mut out = Vec::with_capacity(n_pairs);
                    for p in 0..n_pairs {
                        let d = base_disp + (p as i32) * 32;
                        let l0 = body.append_inst(
                            blk,
                            InstData::Load {
                                ty: Type::V128,
                                flags: MemFlags::aligned(align),
                                offset: offset + d,
                                addr: ptr,
                            },
                            &[Type::V128],
                        );
                        let l1 = body.append_inst(
                            blk,
                            InstData::Load {
                                ty: Type::V128,
                                flags: MemFlags::aligned(align),
                                offset: offset + d + 16,
                                addr: ptr,
                            },
                            &[Type::V128],
                        );
                        out.push((body.inst_results(l0)[0], body.inst_results(l1)[0]));
                    }
                    emitted_loads.push((base, offset, out.clone()));
                    out
                }
            }
            EwDagOp::InvDataLoad {
                data,
                base_off,
                elem_shift,
                offset,
                align,
            } => {
                let da = body.append_inst(blk, InstData::DataAddr { data, offset: base_off }, &[Type::Ptr]);
                let da = body.inst_results(da)[0];
                let ptr = if elem_shift == u8::MAX {
                    da
                } else {
                    let cnt = inner_cnt.expect("inner cnt for InvDataLoad");
                    let cnt64 = if body.value_type(cnt) == Type::I32 {
                        let z = body.append_inst(
                            blk,
                            InstData::Cast {
                                op: nanorust_ir::CastOp::Zext,
                                to: Type::I64,
                                arg: cnt,
                            },
                            &[Type::I64],
                        );
                        body.inst_results(z)[0]
                    } else {
                        cnt
                    };
                    let idx64 = if elem_shift == 0 {
                        cnt64
                    } else {
                        let sh = body.append_inst(
                            blk,
                            InstData::Iconst {
                                ty: Type::I64,
                                imm: u128::from(elem_shift),
                            },
                            &[Type::I64],
                        );
                        let sh = body.inst_results(sh)[0];
                        let s = body.append_inst(
                            blk,
                            InstData::Binary {
                                op: BinaryOp::Ishl,
                                args: [cnt64, sh],
                            },
                            &[Type::I64],
                        );
                        body.inst_results(s)[0]
                    };
                    let idxp = body.append_inst(
                        blk,
                        InstData::Cast {
                            op: nanorust_ir::CastOp::Bitcast,
                            to: Type::Ptr,
                            arg: idx64,
                        },
                        &[Type::Ptr],
                    );
                    let idxp = body.inst_results(idxp)[0];
                    let p = body.append_inst(
                        blk,
                        InstData::Binary {
                            op: BinaryOp::Iadd,
                            args: [da, idxp],
                        },
                        &[Type::Ptr],
                    );
                    body.inst_results(p)[0]
                };
                let lane_ty = lanes.lane();
                let ld = body.append_inst(
                    blk,
                    InstData::Load {
                        ty: lane_ty,
                        flags: MemFlags::aligned(align),
                        offset,
                        addr: ptr,
                    },
                    &[lane_ty],
                );
                let ld = body.inst_results(ld)[0];
                let sp = body.append_inst(blk, InstData::Splat { lanes, arg: ld }, &[Type::V128]);
                let sp = body.inst_results(sp)[0];
                vec![(sp, sp); n_pairs]
            }
            EwDagOp::Splat(v) => {
                let s = splats.iter().find(|&&(sv, _)| sv == v).expect("dag splat").1;
                vec![(s, s); n_pairs]
            }
            EwDagOp::Const(bits) => {
                let c = consts.iter().find(|&&(cb, _)| cb == bits).expect("dag const").1;
                vec![(c, c); n_pairs]
            }
            EwDagOp::InnerParam(pi) => param_vecs[pi].clone(),
            EwDagOp::BinOp { op: vop, lhs, rhs } => {
                let mut out = Vec::with_capacity(n_pairs);
                for p in 0..n_pairs {
                    let (a0, a1) = vals[lhs][p];
                    let (b0, b1) = vals[rhs][p];
                    let r0 = body.append_inst(
                        blk,
                        InstData::Vector {
                            op: vop,
                            lanes,
                            args: [a0, b0],
                        },
                        &[Type::V128],
                    );
                    let r1 = body.append_inst(
                        blk,
                        InstData::Vector {
                            op: vop,
                            lanes,
                            args: [a1, b1],
                        },
                        &[Type::V128],
                    );
                    out.push((body.inst_results(r0)[0], body.inst_results(r1)[0]));
                }
                out
            }
            EwDagOp::MulSmallConst { arg, k } => {
                let mut out = Vec::with_capacity(n_pairs);
                for &(v0, v1) in &vals[arg][..n_pairs] {
                    out.push((
                        emit_vec_mul_small_const_blk(body, blk, lanes, v0, k),
                        emit_vec_mul_small_const_blk(body, blk, lanes, v1, k),
                    ));
                }
                out
            }
            EwDagOp::ShiftImm { op: sop, arg, shift } => {
                let amt = body.append_inst(
                    blk,
                    InstData::Iconst {
                        ty: Type::I32,
                        imm: u128::from(shift),
                    },
                    &[Type::I32],
                );
                let amt = body.inst_results(amt)[0];
                let mut out = Vec::with_capacity(n_pairs);
                for &(v0, v1) in &vals[arg][..n_pairs] {
                    let r0 = body.append_inst(
                        blk,
                        InstData::VectorShift {
                            op: sop,
                            lanes,
                            args: [v0, amt],
                        },
                        &[Type::V128],
                    );
                    let r1 = body.append_inst(
                        blk,
                        InstData::VectorShift {
                            op: sop,
                            lanes,
                            args: [v1, amt],
                        },
                        &[Type::V128],
                    );
                    out.push((body.inst_results(r0)[0], body.inst_results(r1)[0]));
                }
                out
            }
            EwDagOp::RotateImm { arg, left } => {
                let bits = lanes.lane_bits() as u8;
                let amt_l = body.append_inst(
                    blk,
                    InstData::Iconst {
                        ty: Type::I32,
                        imm: u128::from(left),
                    },
                    &[Type::I32],
                );
                let amt_l = body.inst_results(amt_l)[0];
                let amt_r = body.append_inst(
                    blk,
                    InstData::Iconst {
                        ty: Type::I32,
                        imm: u128::from(bits - left),
                    },
                    &[Type::I32],
                );
                let amt_r = body.inst_results(amt_r)[0];
                let mut out = Vec::with_capacity(n_pairs);
                for &(v0, v1) in &vals[arg][..n_pairs] {
                    let shl0 = body.append_inst(
                        blk,
                        InstData::VectorShift {
                            op: VectorShiftOp::Shl,
                            lanes,
                            args: [v0, amt_l],
                        },
                        &[Type::V128],
                    );
                    let shl0 = body.inst_results(shl0)[0];
                    let shl1 = body.append_inst(
                        blk,
                        InstData::VectorShift {
                            op: VectorShiftOp::Shl,
                            lanes,
                            args: [v1, amt_l],
                        },
                        &[Type::V128],
                    );
                    let shl1 = body.inst_results(shl1)[0];
                    let shr0 = body.append_inst(
                        blk,
                        InstData::VectorShift {
                            op: VectorShiftOp::ShrU,
                            lanes,
                            args: [v0, amt_r],
                        },
                        &[Type::V128],
                    );
                    let shr0 = body.inst_results(shr0)[0];
                    let shr1 = body.append_inst(
                        blk,
                        InstData::VectorShift {
                            op: VectorShiftOp::ShrU,
                            lanes,
                            args: [v1, amt_r],
                        },
                        &[Type::V128],
                    );
                    let shr1 = body.inst_results(shr1)[0];
                    let r0 = body.append_inst(
                        blk,
                        InstData::Vector {
                            op: VectorOp::Or,
                            lanes,
                            args: [shl0, shr0],
                        },
                        &[Type::V128],
                    );
                    let r1 = body.append_inst(
                        blk,
                        InstData::Vector {
                            op: VectorOp::Or,
                            lanes,
                            args: [shl1, shr1],
                        },
                        &[Type::V128],
                    );
                    out.push((body.inst_results(r0)[0], body.inst_results(r1)[0]));
                }
                out
            }
            EwDagOp::Unary { kind, arg } => {
                let mut out = Vec::with_capacity(n_pairs);
                if matches!(kind, EwUnary::Ineg) {
                    let zero = body.append_inst(blk, InstData::Iconst { ty: Type::V128, imm: 0 }, &[Type::V128]);
                    let zero = body.inst_results(zero)[0];
                    for &(v0, v1) in &vals[arg][..n_pairs] {
                        let r0 = body.append_inst(
                            blk,
                            InstData::Vector {
                                op: VectorOp::Sub,
                                lanes,
                                args: [zero, v0],
                            },
                            &[Type::V128],
                        );
                        let r1 = body.append_inst(
                            blk,
                            InstData::Vector {
                                op: VectorOp::Sub,
                                lanes,
                                args: [zero, v1],
                            },
                            &[Type::V128],
                        );
                        out.push((body.inst_results(r0)[0], body.inst_results(r1)[0]));
                    }
                } else {
                    let (vop, imm) = match kind {
                        EwUnary::Bnot => (VectorOp::Xor, u128::MAX),
                        EwUnary::Fneg => {
                            let sign = if lanes == Lanes::F32x4 {
                                0x8000_0000u128
                            } else {
                                0x8000_0000_0000_0000u128
                            };
                            (VectorOp::Xor, slp_lane_pattern(lanes, sign))
                        }
                        EwUnary::Fabs => {
                            let abs = if lanes == Lanes::F32x4 {
                                0x7fff_ffffu128
                            } else {
                                0x7fff_ffff_ffff_ffffu128
                            };
                            (VectorOp::And, slp_lane_pattern(lanes, abs))
                        }
                        EwUnary::Ineg => unreachable!(),
                    };
                    let mask = body.append_inst(blk, InstData::Iconst { ty: Type::V128, imm }, &[Type::V128]);
                    let mask = body.inst_results(mask)[0];
                    for &(v0, v1) in &vals[arg][..n_pairs] {
                        let r0 = body.append_inst(
                            blk,
                            InstData::Vector {
                                op: vop,
                                lanes,
                                args: [v0, mask],
                            },
                            &[Type::V128],
                        );
                        let r1 = body.append_inst(
                            blk,
                            InstData::Vector {
                                op: vop,
                                lanes,
                                args: [v1, mask],
                            },
                            &[Type::V128],
                        );
                        out.push((body.inst_results(r0)[0], body.inst_results(r1)[0]));
                    }
                }
                out
            }
        };
        vals.push(res_pairs);
    }
    vals
}

fn apply_ew_multi_loop(body: &mut Body, plan: &EwMultiLoopPlan) {
    use nanorust_ir::IntCC;
    let exit_block = body.block_call(plan.exit_call).block;
    let exit_args = body.block_call_args(plan.exit_call).to_vec();
    let elem_bytes = plan.lanes.lane().bytes();
    let shift = elem_bytes.trailing_zeros();
    let vf = u128::from(plan.lanes.count());
    let uf = u128::from(plan.unroll_factor);
    let step_elems = vf * uf;
    let step_bytes = 16 * uf;
    let n_pairs = (plan.unroll_factor / 2).max(1) as usize;

    let guard = body.make_block();
    let check_v = body.make_block();
    let vpre = body.make_block();
    let vloop = body.make_block();
    let vexit = body.make_block();

    let guard_iv = body.append_block_param(guard, plan.iv_ty);
    let c_any = body.append_inst(
        guard,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [guard_iv, plan.limit],
        },
        &[Type::I8],
    );
    let c_any = body.inst_results(c_any)[0];
    let guard_else = if plan.is_ne || plan.post_test {
        body.make_block_call(plan.header, &[guard_iv])
    } else {
        body.make_block_call(exit_block, &exit_args)
    };
    let to_check = body.make_block_call(check_v, &[]);
    body.append_inst(
        guard,
        InstData::Brif {
            cond: c_any,
            then_dest: to_check,
            else_dest: guard_else,
        },
        &[],
    );

    let rem = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [plan.limit, guard_iv],
        },
        &[plan.iv_ty],
    );
    let rem = body.inst_results(rem)[0];
    let step_c = body.append_inst(
        check_v,
        InstData::Iconst {
            ty: plan.iv_ty,
            imm: step_elems,
        },
        &[plan.iv_ty],
    );
    let step_c = body.inst_results(step_c)[0];
    let c_vec_inst = body.append_inst(
        check_v,
        InstData::Icmp {
            cond: IntCC::Uge,
            args: [rem, step_c],
        },
        &[Type::I8],
    );
    let mut c_vec = body.inst_results(c_vec_inst)[0];
    if plan.iv_ty != Type::I32 {
        let safe_max = body.append_inst(
            check_v,
            InstData::Iconst {
                ty: plan.iv_ty,
                imm: 1u128 << 55,
            },
            &[plan.iv_ty],
        );
        let safe_max = body.inst_results(safe_max)[0];
        let c_lim = body.append_inst(
            check_v,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [plan.limit, safe_max],
            },
            &[Type::I8],
        );
        let comb = body.append_inst(
            check_v,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [c_vec, body.inst_results(c_lim)[0]],
            },
            &[Type::I8],
        );
        c_vec = body.inst_results(comb)[0];
    }

    let mask_imm = (!(step_elems - 1)) & plan.iv_ty.mask();
    let mask_c = body.append_inst(
        check_v,
        InstData::Iconst {
            ty: plan.iv_ty,
            imm: mask_imm,
        },
        &[plan.iv_ty],
    );
    let vec_count = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Band,
            args: [rem, body.inst_results(mask_c)[0]],
        },
        &[plan.iv_ty],
    );
    let vec_count = body.inst_results(vec_count)[0];
    let vec_end = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [guard_iv, vec_count],
        },
        &[plan.iv_ty],
    );
    let vec_end = body.inst_results(vec_end)[0];
    let start_off = ew_val_to_ptr_bytes(body, check_v, guard_iv, plan.iv_ty, shift);
    let vec_bytes = ew_val_to_ptr_bytes(body, check_v, vec_count, plan.iv_ty, shift);
    let end_off = body.append_inst(
        check_v,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [start_off, vec_bytes],
        },
        &[Type::Ptr],
    );
    let end_off = body.inst_results(end_off)[0];

    if !plan.alias_checks.is_empty() {
        let add_ptr_off = |body: &mut Body, base: Value, off: i32| -> Value {
            let p = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [base, start_off],
                },
                &[Type::Ptr],
            );
            let p = body.inst_results(p)[0];
            if off == 0 {
                return p;
            }
            let oc = body.append_inst(
                check_v,
                InstData::Iconst {
                    ty: Type::Ptr,
                    imm: (off as i64 as u64) as u128,
                },
                &[Type::Ptr],
            );
            let p2 = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [p, body.inst_results(oc)[0]],
                },
                &[Type::Ptr],
            );
            body.inst_results(p2)[0]
        };
        let zero_p = body.append_inst(check_v, InstData::Iconst { ty: Type::Ptr, imm: 0 }, &[Type::Ptr]);
        let zero_p = body.inst_results(zero_p)[0];
        for &(a_base, a_off, b_base, b_off, allow_eq) in &plan.alias_checks {
            let pa = add_ptr_off(body, a_base, a_off);
            let pb = add_ptr_off(body, b_base, b_off);
            let ge = body.append_inst(
                check_v,
                InstData::Icmp {
                    cond: IntCC::Uge,
                    args: [pa, pb],
                },
                &[Type::I8],
            );
            let d1 = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [pa, pb],
                },
                &[Type::Ptr],
            );
            let d2 = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [pb, pa],
                },
                &[Type::Ptr],
            );
            let diff = body.append_inst(
                check_v,
                InstData::Select {
                    args: [body.inst_results(ge)[0], body.inst_results(d1)[0], body.inst_results(d2)[0]],
                },
                &[Type::Ptr],
            );
            let diff = body.inst_results(diff)[0];
            let is_far = body.append_inst(
                check_v,
                InstData::Icmp {
                    cond: IntCC::Uge,
                    args: [diff, vec_bytes],
                },
                &[Type::I8],
            );
            let ok = if allow_eq {
                let is_eq = body.append_inst(
                    check_v,
                    InstData::Icmp {
                        cond: IntCC::Eq,
                        args: [diff, zero_p],
                    },
                    &[Type::I8],
                );
                let bor = body.append_inst(
                    check_v,
                    InstData::Binary {
                        op: BinaryOp::Bor,
                        args: [body.inst_results(is_eq)[0], body.inst_results(is_far)[0]],
                    },
                    &[Type::I8],
                );
                body.inst_results(bor)[0]
            } else {
                body.inst_results(is_far)[0]
            };
            let comb = body.append_inst(
                check_v,
                InstData::Binary {
                    op: BinaryOp::Band,
                    args: [c_vec, ok],
                },
                &[Type::I8],
            );
            c_vec = body.inst_results(comb)[0];
        }
    }

    let to_vpre = body.make_block_call(vpre, &[]);
    let to_scalar_init = body.make_block_call(plan.header, &[guard_iv]);
    body.append_inst(
        check_v,
        InstData::Brif {
            cond: c_vec,
            then_dest: to_vpre,
            else_dest: to_scalar_init,
        },
        &[],
    );

    let mut hoist_splat_vals: Vec<Value> = Vec::new();
    let mut hoist_const_bits: Vec<u128> = Vec::new();
    if let Some(inner) = &plan.inner {
        collect_dag_hoists(&inner.init_dag, &mut hoist_splat_vals, &mut hoist_const_bits);
        collect_dag_hoists(&inner.body_dag, &mut hoist_splat_vals, &mut hoist_const_bits);
    }
    collect_dag_hoists(&plan.latch_dag, &mut hoist_splat_vals, &mut hoist_const_bits);

    let mut splats: Vec<(Value, Value)> = Vec::with_capacity(hoist_splat_vals.len());
    for sv in hoist_splat_vals {
        let sp = body.append_inst(
            vpre,
            InstData::Splat {
                lanes: plan.lanes,
                arg: sv,
            },
            &[Type::V128],
        );
        splats.push((sv, body.inst_results(sp)[0]));
    }
    let mut consts: Vec<(u128, Value)> = Vec::with_capacity(hoist_const_bits.len());
    for bits in hoist_const_bits {
        let c = body.append_inst(vpre, InstData::Iconst { ty: Type::V128, imm: bits }, &[Type::V128]);
        consts.push((bits, body.inst_results(c)[0]));
    }
    let step_b = body.append_inst(
        vpre,
        InstData::Iconst {
            ty: Type::Ptr,
            imm: step_bytes,
        },
        &[Type::Ptr],
    );
    let step_b = body.inst_results(step_b)[0];

    let inner_cnt_lim_val = plan.inner.as_ref().map(|inner| match inner.cnt_limit {
        Some(v) => v,
        None => {
            let z = body.append_inst(vpre, InstData::Iconst { ty: inner.cnt_ty, imm: 0 }, &[inner.cnt_ty]);
            body.inst_results(z)[0]
        }
    });
    let to_vloop = body.make_block_call(vloop, &[start_off]);
    body.append_inst(vpre, InstData::Jump { dest: to_vloop }, &[]);
    let v_off_param = body.append_block_param(vloop, Type::Ptr);

    let mut extra_blks: Vec<Block> = Vec::new();
    if let Some(inner) = &plan.inner {
        let v_inner = body.make_block();
        let v_latch = body.make_block();
        let mut init_loads: Vec<(Value, i32, u32)> = Vec::new();
        collect_dag_loads(&inner.init_dag, &mut init_loads);
        let mut init_bases: Vec<Value> = Vec::new();
        for &(b, _, _) in &init_loads {
            if !init_bases.contains(&b) {
                init_bases.push(b);
            }
        }
        let mut init_ptrs: Vec<(Value, Value)> = Vec::with_capacity(init_bases.len());
        for &b in &init_bases {
            let p = body.append_inst(
                vloop,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [b, v_off_param],
                },
                &[Type::Ptr],
            );
            init_ptrs.push((b, body.inst_results(p)[0]));
        }
        let init_vals = emit_ew_dag_pairs(
            body,
            vloop,
            plan.lanes,
            n_pairs,
            0,
            &init_ptrs,
            &[],
            &splats,
            &consts,
            None,
            &inner.init_dag,
        );
        let mut enter_inner_args: Vec<Value> = Vec::with_capacity(1 + inner.init_roots.len() * n_pairs * 2);
        let mut skip_latch_args: Vec<Value> = Vec::with_capacity(inner.init_roots.len() * n_pairs * 2);
        enter_inner_args.push(inner.cnt_init);
        for &root in &inner.init_roots {
            for &(v0, v1) in &init_vals[root] {
                enter_inner_args.push(v0);
                enter_inner_args.push(v1);
                skip_latch_args.push(v0);
                skip_latch_args.push(v1);
            }
        }
        let cnt_lim_val = inner_cnt_lim_val.expect("inner cnt limit");
        if inner.guaranteed_nonempty {
            let to_in = body.make_block_call(v_inner, &enter_inner_args);
            body.append_inst(vloop, InstData::Jump { dest: to_in }, &[]);
        } else {
            let c_enter = body.append_inst(
                vloop,
                InstData::Icmp {
                    cond: inner.cnt_cc,
                    args: [inner.cnt_init, cnt_lim_val],
                },
                &[Type::I8],
            );
            let to_in = body.make_block_call(v_inner, &enter_inner_args);
            let to_skip = body.make_block_call(v_latch, &skip_latch_args);
            body.append_inst(
                vloop,
                InstData::Brif {
                    cond: body.inst_results(c_enter)[0],
                    then_dest: to_in,
                    else_dest: to_skip,
                },
                &[],
            );
        }

        let cnt_param = body.append_block_param(v_inner, inner.cnt_ty);
        let k_states = inner.init_roots.len();
        let mut inner_param_vecs: Vec<Vec<(Value, Value)>> = Vec::with_capacity(k_states);
        for _ in 0..k_states {
            let mut pv = Vec::with_capacity(n_pairs);
            for _ in 0..n_pairs {
                let p0 = body.append_block_param(v_inner, Type::V128);
                let p1 = body.append_block_param(v_inner, Type::V128);
                pv.push((p0, p1));
            }
            inner_param_vecs.push(pv);
        }
        let inner_vals = emit_ew_dag_pairs(
            body,
            v_inner,
            plan.lanes,
            n_pairs,
            0,
            &[],
            &inner_param_vecs,
            &splats,
            &consts,
            Some(cnt_param),
            &inner.body_dag,
        );
        let one_c = body.append_inst(v_inner, InstData::Iconst { ty: inner.cnt_ty, imm: 1 }, &[inner.cnt_ty]);
        let cnt_next = body.append_inst(
            v_inner,
            InstData::Binary {
                op: if inner.cnt_step_add { BinaryOp::Iadd } else { BinaryOp::Isub },
                args: [cnt_param, body.inst_results(one_c)[0]],
            },
            &[inner.cnt_ty],
        );
        let cnt_next = body.inst_results(cnt_next)[0];
        let c_in_more = body.append_inst(
            v_inner,
            InstData::Icmp {
                cond: inner.cnt_cc,
                args: [cnt_next, cnt_lim_val],
            },
            &[Type::I8],
        );
        let mut back_args: Vec<Value> = Vec::with_capacity(1 + k_states * n_pairs * 2);
        let mut out_args: Vec<Value> = Vec::with_capacity(k_states * n_pairs * 2);
        back_args.push(cnt_next);
        for &root in &inner.next_roots {
            for &(v0, v1) in &inner_vals[root] {
                back_args.push(v0);
                back_args.push(v1);
                out_args.push(v0);
                out_args.push(v1);
            }
        }
        let in_back = body.make_block_call(v_inner, &back_args);
        let in_exit = body.make_block_call(v_latch, &out_args);
        body.append_inst(
            v_inner,
            InstData::Brif {
                cond: body.inst_results(c_in_more)[0],
                then_dest: in_back,
                else_dest: in_exit,
            },
            &[],
        );

        let mut latch_param_vecs: Vec<Vec<(Value, Value)>> = Vec::with_capacity(k_states);
        for _ in 0..k_states {
            let mut pv = Vec::with_capacity(n_pairs);
            for _ in 0..n_pairs {
                let p0 = body.append_block_param(v_latch, Type::V128);
                let p1 = body.append_block_param(v_latch, Type::V128);
                pv.push((p0, p1));
            }
            latch_param_vecs.push(pv);
        }
        let mut latch_loads: Vec<(Value, i32, u32)> = Vec::new();
        collect_dag_loads(&plan.latch_dag, &mut latch_loads);
        let mut latch_bases: Vec<Value> = Vec::new();
        for st in &plan.stores {
            if !latch_bases.contains(&st.base) {
                latch_bases.push(st.base);
            }
        }
        for &(b, _, _) in &latch_loads {
            if !latch_bases.contains(&b) {
                latch_bases.push(b);
            }
        }
        let mut latch_ptrs: Vec<(Value, Value)> = Vec::with_capacity(latch_bases.len());
        for &b in &latch_bases {
            let p = body.append_inst(
                v_latch,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [b, v_off_param],
                },
                &[Type::Ptr],
            );
            latch_ptrs.push((b, body.inst_results(p)[0]));
        }
        let latch_vals = emit_ew_dag_pairs(
            body,
            v_latch,
            plan.lanes,
            n_pairs,
            0,
            &latch_ptrs,
            &latch_param_vecs,
            &splats,
            &consts,
            None,
            &plan.latch_dag,
        );
        for st in &plan.stores {
            let dst_ptr = latch_ptrs.iter().find(|&&(b, _)| b == st.base).expect("latch dst ptr").1;
            for (p, &(r0, r1)) in latch_vals[st.val].iter().enumerate() {
                let d = (p as i32) * 32;
                body.append_inst(
                    v_latch,
                    InstData::Store {
                        flags: MemFlags::aligned(st.align),
                        offset: st.offset + d,
                        args: [r0, dst_ptr],
                    },
                    &[],
                );
                body.append_inst(
                    v_latch,
                    InstData::Store {
                        flags: MemFlags::aligned(st.align),
                        offset: st.offset + d + 16,
                        args: [r1, dst_ptr],
                    },
                    &[],
                );
            }
        }
        let v_off_next = body.append_inst(
            v_latch,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [v_off_param, step_b],
            },
            &[Type::Ptr],
        );
        let v_off_next = body.inst_results(v_off_next)[0];
        let c_more = body.append_inst(
            v_latch,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [v_off_next, end_off],
            },
            &[Type::I8],
        );
        let back = body.make_block_call(vloop, &[v_off_next]);
        let to_vexit = body.make_block_call(vexit, &[]);
        body.append_inst(
            v_latch,
            InstData::Brif {
                cond: body.inst_results(c_more)[0],
                then_dest: back,
                else_dest: to_vexit,
            },
            &[],
        );
        extra_blks.push(v_inner);
        extra_blks.push(v_latch);
    } else {
        let mut loads_needed: Vec<(Value, i32, u32)> = Vec::new();
        collect_dag_loads(&plan.latch_dag, &mut loads_needed);
        let mut unique_bases: Vec<Value> = Vec::new();
        for st in &plan.stores {
            if !unique_bases.contains(&st.base) {
                unique_bases.push(st.base);
            }
        }
        for &(b, _, _) in &loads_needed {
            if !unique_bases.contains(&b) {
                unique_bases.push(b);
            }
        }
        let mut vloop_ptrs: Vec<(Value, Value)> = Vec::with_capacity(unique_bases.len());
        for &b in &unique_bases {
            let p = body.append_inst(
                vloop,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [b, v_off_param],
                },
                &[Type::Ptr],
            );
            vloop_ptrs.push((b, body.inst_results(p)[0]));
        }
        let vals = emit_ew_dag_pairs(
            body,
            vloop,
            plan.lanes,
            n_pairs,
            0,
            &vloop_ptrs,
            &[],
            &splats,
            &consts,
            None,
            &plan.latch_dag,
        );
        for st in &plan.stores {
            let dst_ptr = vloop_ptrs.iter().find(|&&(b, _)| b == st.base).expect("multi dst ptr").1;
            for (p, &(r0, r1)) in vals[st.val].iter().enumerate() {
                let d = (p as i32) * 32;
                body.append_inst(
                    vloop,
                    InstData::Store {
                        flags: MemFlags::aligned(st.align),
                        offset: st.offset + d,
                        args: [r0, dst_ptr],
                    },
                    &[],
                );
                body.append_inst(
                    vloop,
                    InstData::Store {
                        flags: MemFlags::aligned(st.align),
                        offset: st.offset + d + 16,
                        args: [r1, dst_ptr],
                    },
                    &[],
                );
            }
        }
        let v_off_next = body.append_inst(
            vloop,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [v_off_param, step_b],
            },
            &[Type::Ptr],
        );
        let v_off_next = body.inst_results(v_off_next)[0];
        let c_more = body.append_inst(
            vloop,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [v_off_next, end_off],
            },
            &[Type::I8],
        );
        let back = body.make_block_call(vloop, &[v_off_next]);
        let to_vexit = body.make_block_call(vexit, &[]);
        body.append_inst(
            vloop,
            InstData::Brif {
                cond: body.inst_results(c_more)[0],
                then_dest: back,
                else_dest: to_vexit,
            },
            &[],
        );
    }

    let c_tail = body.append_inst(
        vexit,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [vec_end, plan.limit],
        },
        &[Type::I8],
    );
    let to_scalar_tail = body.make_block_call(plan.header, &[vec_end]);
    let to_done = body.make_block_call(exit_block, &exit_args);
    body.append_inst(
        vexit,
        InstData::Brif {
            cond: body.inst_results(c_tail)[0],
            then_dest: to_scalar_tail,
            else_dest: to_done,
        },
        &[],
    );

    let at = body.layout.iter().position(|&b| b == plan.header).expect("header in layout");
    let mut spliced = vec![guard, check_v, vpre, vloop];
    spliced.extend(extra_blks);
    spliced.push(vexit);
    body.layout.splice(at..at, spliced);
    body.block_calls[plan.entry_call].block = guard;
}

fn check_multi_alias(
    body: &Body,
    noalias: &[Option<u32>],
    stores: &[EwStoreSpec],
    loads: &[(Value, i32, u32)],
    known_byte_span: Option<i64>,
) -> Option<Vec<MultiAliasCheck>> {
    let mut alias_checks: Vec<MultiAliasCheck> = Vec::new();
    let span_disjoint = |o1: i64, o2: i64| -> bool {
        known_byte_span.is_some_and(|span| {
            span > 0 && (o1.checked_add(span).is_some_and(|e| e <= o2) || o2.checked_add(span).is_some_and(|e| e <= o1))
        })
    };
    for (i, d1) in stores.iter().enumerate() {
        let d1_slp = slp_base_of(body, d1.base, i64::from(d1.offset));
        for d2 in &stores[i + 1..] {
            if d1.base == d2.base && d1.offset == d2.offset {
                return None;
            }
            let disjoint = match (d1_slp, slp_base_of(body, d2.base, i64::from(d2.offset))) {
                (Some((b1, o1)), Some((b2, o2))) => (b1 == b2 && span_disjoint(o1, o2)) || slp_bases_disjoint(body, noalias, b1, b2),
                _ => false,
            };
            if !disjoint {
                if alias_checks.len() >= 16 {
                    return None;
                }
                alias_checks.push((d1.base, d1.offset, d2.base, d2.offset, false));
            }
        }
        for &(s_base, s_off, _) in loads {
            if s_base == d1.base && s_off == d1.offset {
                continue;
            }
            let disjoint = match (d1_slp, slp_base_of(body, s_base, i64::from(s_off))) {
                (Some((b1, o1)), Some((b2, o2))) => (b1 == b2 && span_disjoint(o1, o2)) || slp_bases_disjoint(body, noalias, b1, b2),
                _ => false,
            };
            if !disjoint {
                if alias_checks.len() >= 16 {
                    return None;
                }
                alias_checks.push((d1.base, d1.offset, s_base, s_off, true));
            }
        }
    }
    Some(alias_checks)
}

fn loop_blocks_escape(body: &Body, defined_in: &[u32], loop_blocks: &[Block]) -> bool {
    let is_in = |b: u32| loop_blocks.iter().any(|lb| lb.0 == b);
    for &blk in &body.layout {
        if loop_blocks.contains(&blk) {
            continue;
        }
        for &inst in &body.blocks[blk].insts {
            for v in body.inst_args(inst) {
                let b = defined_in.get(body.resolve(v).index()).copied().unwrap_or(u32::MAX);
                if is_in(b) {
                    return true;
                }
            }
            let mut esc = false;
            crate::cfg::for_each_successor(body, inst, |call| {
                for &v in body.block_call_args(call) {
                    let b = defined_in.get(body.resolve(v).index()).copied().unwrap_or(u32::MAX);
                    if is_in(b) {
                        esc = true;
                    }
                }
            });
            if esc {
                return true;
            }
        }
    }
    false
}

fn vectorize_multi_store_loops(
    module: Option<&nanorust_ir::Module>,
    body: &mut Body,
    noalias: &[Option<u32>],
    target_features: u64,
) -> bool {
    use nanorust_ir::IntCC;
    let cfg = crate::cfg::borrow_cfg(body);
    let mut defined_in = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().defined_in));
    let mut touched = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().touched));
    fill_defined_in(body, &mut defined_in);
    touched.clear();
    touched.resize(body.blocks.len(), false);

    let mut plans: Vec<EwMultiLoopPlan> = Vec::new();
    for &header in &cfg.rpo {
        if plans.len() >= VEC_LOOPS_MAX || touched[header.index()] {
            continue;
        }
        if body.blocks[header].catch || body.blocks[header].cold {
            continue;
        }
        let hdr_params = &body.blocks[header].params;
        if hdr_params.len() != 1 {
            continue;
        }
        let preds = cfg.preds(header);
        if preds.len() != 2 {
            continue;
        }
        let (pre, latch) = if cfg.dominates(header, preds[0]) && !cfg.dominates(header, preds[1]) {
            (preds[1], preds[0])
        } else if cfg.dominates(header, preds[1]) && !cfg.dominates(header, preds[0]) {
            (preds[0], preds[1])
        } else {
            continue;
        };
        if pre == header || pre == latch {
            continue;
        }
        let Some(pre_term) = body.terminator(pre) else {
            continue;
        };
        if matches!(body.insts[pre_term], InstData::Invoke { .. }) {
            continue;
        }
        let mut entry_call = None;
        let mut entry_count = 0usize;
        crate::cfg::for_each_successor(body, pre_term, |call| {
            if body.block_call(call).block == header {
                entry_call = Some(call);
                entry_count += 1;
            }
        });
        let (Some(entry_call), 1) = (entry_call, entry_count) else {
            continue;
        };
        let iv = hdr_params[0];
        let iv_ty = body.value_type(iv);
        if !matches!(iv_ty, Type::I32 | Type::I64) {
            continue;
        }

        let post_test_flat = latch == header;
        let pre_test_flat = !post_test_flat && cfg.preds(latch).len() == 1 && cfg.preds(latch)[0] == header;
        if post_test_flat || pre_test_flat {
            let Some(hdr_term) = body.terminator(header) else {
                continue;
            };
            let InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } = body.insts[hdr_term]
            else {
                continue;
            };
            let (enter_on_true, exit_call, latch_dest) = if post_test_flat {
                if body.block_call(then_dest).block == header && body.block_call(else_dest).block != header {
                    (true, else_dest, then_dest)
                } else if body.block_call(else_dest).block == header && body.block_call(then_dest).block != header {
                    (false, then_dest, else_dest)
                } else {
                    continue;
                }
            } else {
                let Some(latch_term) = body.terminator(latch) else {
                    continue;
                };
                let InstData::Jump { dest: back } = body.insts[latch_term] else {
                    continue;
                };
                if body.block_call(back).block != header {
                    continue;
                }
                if body.block_call(then_dest).block == latch && body.block_call(else_dest).block != latch {
                    (true, else_dest, back)
                } else if body.block_call(else_dest).block == latch && body.block_call(then_dest).block != latch {
                    (false, then_dest, back)
                } else {
                    continue;
                }
            };
            let exit_block = body.block_call(exit_call).block;
            if exit_block == header || exit_block == latch {
                continue;
            }
            let latch_args = body.block_call_args(latch_dest);
            if latch_args.len() != 1 {
                continue;
            }
            let loop_blocks = if post_test_flat { vec![header] } else { vec![header, latch] };
            if body.block_call_args(exit_call).iter().any(|&v| {
                loop_blocks
                    .iter()
                    .any(|lb| Some(lb.0) == defined_in.get(body.resolve(v).index()).copied())
            }) {
                continue;
            }
            if !post_test_flat {
                let hdr_insts = &body.blocks[header].insts;
                if !hdr_insts[..hdr_insts.len() - 1]
                    .iter()
                    .all(|&i| crate::util::is_pure(&body.insts[i]))
                {
                    continue;
                }
            }
            let iv_next = body.resolve(latch_args[0]);
            let step_one = match def_data(body, iv_next) {
                Some(InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [a, b],
                }) => (a == iv && iconst_of(body, b) == Some(1)) || (b == iv && iconst_of(body, a) == Some(1)),
                _ => false,
            };
            if !step_one {
                continue;
            }
            let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) else {
                continue;
            };
            let enter_cc = if enter_on_true { cc } else { invert_vec_cc(cc) };
            let cmp_target = if post_test_flat { iv_next } else { iv };
            let (limit, is_ne) = match enter_cc {
                IntCC::Ult if body.resolve(args[0]) == cmp_target => (body.resolve(args[1]), false),
                IntCC::Ugt if body.resolve(args[1]) == cmp_target => (body.resolve(args[0]), false),
                IntCC::Ne if body.resolve(args[0]) == cmp_target => (body.resolve(args[1]), true),
                IntCC::Ne if body.resolve(args[1]) == cmp_target => (body.resolve(args[0]), true),
                _ => continue,
            };
            let limit_blk = defined_in.get(limit.index()).copied().unwrap_or(u32::MAX);
            if loop_blocks.iter().any(|lb| lb.0 == limit_blk) {
                continue;
            }
            if limit_blk != u32::MAX && !cfg.dominates(Block(limit_blk), header) {
                continue;
            }
            let body_blk = if post_test_flat { header } else { latch };
            let body_insts = &body.blocks[body_blk].insts;
            if body_insts.len() < 4 || body_insts.len() > 1024 {
                continue;
            }
            let mut raw_stores: Vec<(Value, Value, i32, u32)> = Vec::new();
            let mut ok = true;
            let mut saw_store = false;
            for &inst in &body_insts[..body_insts.len() - 1] {
                let data = body.insts[inst];
                match data {
                    InstData::Store { flags, offset, args } => {
                        if flags.volatile || raw_stores.len() >= 32 || offset.checked_add(16).is_none() {
                            ok = false;
                            break;
                        }
                        let sv = body.resolve(args[0]);
                        let ty = body.value_type(sv);
                        raw_stores.push((sv, body.resolve(args[1]), offset, flags.align().min(ty.bytes())));
                        saw_store = true;
                    }
                    InstData::Load { flags, addr, offset, .. } => {
                        if flags.volatile {
                            ok = false;
                            break;
                        }
                        if saw_store {
                            let peel_base = |a: Value, off: i32| -> Option<SlpBase> {
                                let ra = body.resolve(a);
                                let root = match def_data(body, ra) {
                                    Some(InstData::Binary {
                                        op: BinaryOp::Iadd,
                                        args: [x, y],
                                    }) => {
                                        let rx = body.resolve(x);
                                        let ry = body.resolve(y);
                                        let x_in = loop_blocks.iter().any(|lb| Some(lb.0) == defined_in.get(rx.index()).copied());
                                        let y_in = loop_blocks.iter().any(|lb| Some(lb.0) == defined_in.get(ry.index()).copied());
                                        if !x_in && y_in {
                                            rx
                                        } else if !y_in && x_in {
                                            ry
                                        } else {
                                            ra
                                        }
                                    }
                                    _ => ra,
                                };
                                decompose_slp_addr(body, root, off).map(|k| k.base)
                            };
                            let l_slp = peel_base(addr, offset);
                            let all_disj = raw_stores.iter().all(|&(_, saddr, soff, _)| match (l_slp, peel_base(saddr, soff)) {
                                (Some(lb), Some(sb)) => slp_bases_disjoint(body, noalias, lb, sb),
                                _ => false,
                            });
                            if !all_disj {
                                ok = false;
                                break;
                            }
                        }
                    }
                    _ => {
                        if !crate::util::is_pure(&data) {
                            ok = false;
                            break;
                        }
                    }
                }
            }
            if !ok || raw_stores.len() < 2 {
                continue;
            }
            let elem_ty = body.value_type(raw_stores[0].0);
            let Some(lanes) = lanes_for_elem_ty(elem_ty) else {
                continue;
            };
            if raw_stores.iter().any(|&(sv, _, _, _)| body.value_type(sv) != elem_ty) {
                continue;
            }
            if loop_blocks_escape(body, &defined_in, &loop_blocks) {
                continue;
            }
            let mut dag = EwDag::default();
            let mut memo: Vec<(Value, usize)> = Vec::new();
            let mut stores: Vec<EwStoreSpec> = Vec::with_capacity(raw_stores.len());
            let mut all_matched = true;
            for &(sv, saddr, soff, salign) in &raw_stores {
                let Some(VecAddr::Indexed { base: dst_base, .. }) =
                    match_vec_addr(body, &cfg, &defined_in, header, header, saddr, iv, iv_ty, 1, elem_ty.bytes())
                else {
                    all_matched = false;
                    break;
                };
                let Some(val_idx) = match_ew_dag_val(
                    body,
                    &cfg,
                    &defined_in,
                    header,
                    &loop_blocks,
                    iv,
                    iv_ty,
                    lanes,
                    &[],
                    EwLoadMode::Indexed,
                    sv,
                    0,
                    1024,
                    &mut dag,
                    &mut memo,
                ) else {
                    all_matched = false;
                    break;
                };
                stores.push(EwStoreSpec {
                    val: val_idx,
                    base: dst_base,
                    offset: soff,
                    align: salign,
                });
            }
            if !all_matched {
                continue;
            }
            let mut loads: Vec<(Value, i32, u32)> = Vec::new();
            collect_dag_loads(&dag, &mut loads);
            if loads.is_empty() || dag.ops.len() <= loads.len() {
                continue;
            }
            let known_byte_span = iconst_of(body, limit)
                .and_then(|k| i64::try_from(k).ok())
                .and_then(|k| k.checked_mul(i64::from(elem_ty.bytes())));
            let Some(alias_checks) = check_multi_alias(body, noalias, &stores, &loads, known_byte_span) else {
                continue;
            };
            let use_zmm = has_avx512(target_features)
                && stores.iter().all(|s| s.offset.checked_add(48).is_some())
                && loads.iter().all(|&(_, off, _)| off.checked_add(48).is_some());
            let unroll_factor = if use_zmm { 4 } else { 2 };
            for &b in &loop_blocks {
                touched[b.index()] = true;
            }
            plans.push(EwMultiLoopPlan {
                header,
                entry_call,
                exit_call,
                iv_ty,
                limit,
                is_ne,
                post_test: post_test_flat,
                lanes,
                unroll_factor,
                inner: None,
                latch_dag: dag,
                stores,
                alias_checks,
            });
            continue;
        }

        let Some(hdr_term) = body.terminator(header) else {
            continue;
        };
        let (outer_post_test, outer_body, exit_call, limit, is_ne, iv_next) = match body.insts[hdr_term] {
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                let Some(latch_term) = body.terminator(latch) else {
                    continue;
                };
                let InstData::Jump { dest: back } = body.insts[latch_term] else {
                    continue;
                };
                if body.block_call(back).block != header {
                    continue;
                }
                let latch_args = body.block_call_args(back);
                if latch_args.len() != 1 {
                    continue;
                }
                let iv_n = body.resolve(latch_args[0]);
                let (enter_on_true, ob, ec) = if cfg.dominates(body.block_call(then_dest).block, latch) {
                    (true, body.block_call(then_dest).block, else_dest)
                } else if cfg.dominates(body.block_call(else_dest).block, latch) {
                    (false, body.block_call(else_dest).block, then_dest)
                } else {
                    continue;
                };
                if ob == header || ob == latch || !body.blocks[ob].params.is_empty() || cfg.preds(ob) != [header] {
                    continue;
                }
                let hdr_insts = &body.blocks[header].insts;
                if !hdr_insts[..hdr_insts.len() - 1]
                    .iter()
                    .all(|&i| crate::util::is_pure(&body.insts[i]))
                {
                    continue;
                }
                let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) else {
                    continue;
                };
                let enter_cc = if enter_on_true { cc } else { invert_vec_cc(cc) };
                let (lim, ne) = match enter_cc {
                    IntCC::Ult if body.resolve(args[0]) == iv => (body.resolve(args[1]), false),
                    IntCC::Ugt if body.resolve(args[1]) == iv => (body.resolve(args[0]), false),
                    IntCC::Ne if body.resolve(args[0]) == iv => (body.resolve(args[1]), true),
                    IntCC::Ne if body.resolve(args[1]) == iv => (body.resolve(args[0]), true),
                    _ => continue,
                };
                (false, ob, ec, lim, ne, iv_n)
            }
            InstData::Jump { .. } => {
                let Some(latch_term) = body.terminator(latch) else {
                    continue;
                };
                let InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } = body.insts[latch_term]
                else {
                    continue;
                };
                let (enter_on_true, ec, back) = if body.block_call(then_dest).block == header && body.block_call(else_dest).block != header
                {
                    (true, else_dest, then_dest)
                } else if body.block_call(else_dest).block == header && body.block_call(then_dest).block != header {
                    (false, then_dest, else_dest)
                } else {
                    continue;
                };
                let latch_args = body.block_call_args(back);
                if latch_args.len() != 1 {
                    continue;
                }
                let iv_n = body.resolve(latch_args[0]);
                let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) else {
                    continue;
                };
                let enter_cc = if enter_on_true { cc } else { invert_vec_cc(cc) };
                let (lim, ne) = match enter_cc {
                    IntCC::Ult if body.resolve(args[0]) == iv_n => (body.resolve(args[1]), false),
                    IntCC::Ugt if body.resolve(args[1]) == iv_n => (body.resolve(args[0]), false),
                    IntCC::Ne if body.resolve(args[0]) == iv_n => (body.resolve(args[1]), true),
                    IntCC::Ne if body.resolve(args[1]) == iv_n => (body.resolve(args[0]), true),
                    _ => continue,
                };
                (true, header, ec, lim, ne, iv_n)
            }
            _ => continue,
        };
        let step_one = match def_data(body, iv_next) {
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            }) => (a == iv && iconst_of(body, b) == Some(1)) || (b == iv && iconst_of(body, a) == Some(1)),
            _ => false,
        };
        if !step_one {
            continue;
        }
        let Some(ob_term) = body.terminator(outer_body) else {
            continue;
        };
        let InstData::Jump { dest: inner_entry } = body.insts[ob_term] else {
            continue;
        };
        let inner_hdr = body.block_call(inner_entry).block;
        if inner_hdr == header || inner_hdr == outer_body || inner_hdr == latch || touched[inner_hdr.index()] {
            continue;
        }
        let inner_preds = cfg.preds(inner_hdr);
        if inner_preds.len() != 2 {
            continue;
        }
        let inner_latch = if inner_preds[0] == outer_body && cfg.dominates(inner_hdr, inner_preds[1]) {
            inner_preds[1]
        } else if inner_preds[1] == outer_body && cfg.dominates(inner_hdr, inner_preds[0]) {
            inner_preds[0]
        } else {
            continue;
        };
        let inner_post_test = inner_latch == inner_hdr;
        if !inner_post_test && (cfg.preds(inner_latch) != [inner_hdr] || !body.blocks[inner_latch].params.is_empty()) {
            continue;
        }
        let Some(ih_term) = body.terminator(inner_hdr) else {
            continue;
        };
        let InstData::Brif {
            cond: in_cond,
            then_dest: in_then,
            else_dest: in_else,
        } = body.insts[ih_term]
        else {
            continue;
        };
        let (in_enter_true, inner_exit_call, inner_back_call) = if inner_post_test {
            if body.block_call(in_then).block == inner_hdr && body.block_call(in_else).block == latch {
                (true, in_else, in_then)
            } else if body.block_call(in_else).block == inner_hdr && body.block_call(in_then).block == latch {
                (false, in_then, in_else)
            } else {
                continue;
            }
        } else {
            let Some(il_term) = body.terminator(inner_latch) else {
                continue;
            };
            let InstData::Jump { dest: iback } = body.insts[il_term] else {
                continue;
            };
            if body.block_call(iback).block != inner_hdr {
                continue;
            }
            if body.block_call(in_then).block == inner_latch && body.block_call(in_else).block == latch {
                (true, in_else, iback)
            } else if body.block_call(in_else).block == inner_latch && body.block_call(in_then).block == latch {
                (false, in_then, iback)
            } else {
                continue;
            }
        };
        if cfg.preds(latch) != [inner_hdr] {
            continue;
        }
        let mut loop_blocks = vec![header];
        if outer_body != header {
            loop_blocks.push(outer_body);
        }
        loop_blocks.push(inner_hdr);
        if !inner_post_test {
            loop_blocks.push(inner_latch);
        }
        loop_blocks.push(latch);
        let exit_block = body.block_call(exit_call).block;
        if loop_blocks.contains(&exit_block) {
            continue;
        }
        let limit_blk = defined_in.get(limit.index()).copied().unwrap_or(u32::MAX);
        if loop_blocks.iter().any(|lb| lb.0 == limit_blk) || (limit_blk != u32::MAX && !cfg.dominates(Block(limit_blk), header)) {
            continue;
        }
        if body.block_call_args(exit_call).iter().any(|&v| {
            loop_blocks
                .iter()
                .any(|lb| Some(lb.0) == defined_in.get(body.resolve(v).index()).copied())
        }) {
            continue;
        }
        if loop_blocks_escape(body, &defined_in, &loop_blocks) {
            continue;
        }

        let ob_insts = &body.blocks[outer_body].insts;
        let ob_ok = ob_insts[..ob_insts.len() - 1].iter().all(|&inst| match body.insts[inst] {
            InstData::Load { flags, .. } => !flags.volatile,
            ref d => crate::util::is_pure(d),
        });
        if !ob_ok {
            continue;
        }
        let inner_ok_insts = |blk: Block| -> bool {
            let insts = &body.blocks[blk].insts;
            insts[..insts.len().saturating_sub(1)].iter().all(|&inst| match body.insts[inst] {
                InstData::Load { flags, .. } => !flags.volatile,
                ref d => crate::util::is_pure(d),
            })
        };
        if !inner_ok_insts(inner_hdr) || (!inner_post_test && !inner_ok_insts(inner_latch)) {
            continue;
        }

        let ih_params = &body.blocks[inner_hdr].params;
        let ie_args = body.block_call_args(inner_entry);
        let ib_args = body.block_call_args(inner_back_call);
        if ih_params.len() < 2 || ih_params.len() > 33 || ie_args.len() != ih_params.len() || ib_args.len() != ih_params.len() {
            continue;
        }
        let in_cond_r = body.resolve(in_cond);
        let in_icmp = match def_data(body, in_cond_r) {
            Some(InstData::Icmp { cond: icc, args: iargs }) => Some((if in_enter_true { icc } else { invert_vec_cc(icc) }, iargs)),
            _ => None,
        };
        let mut cnt_spec: Option<(usize, Type, Value, Option<Value>, bool, IntCC)> = None;
        for (pi, &p) in ih_params.iter().enumerate() {
            let pty = body.value_type(p);
            if !matches!(pty, Type::I32 | Type::I64) {
                continue;
            }
            let pnext = body.resolve(ib_args[pi]);
            let m = pty.mask();
            let step_add = match def_data(body, pnext) {
                Some(InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [a, b],
                }) => {
                    let (ra, rb) = (body.resolve(a), body.resolve(b));
                    if (ra == p && iconst_of(body, rb).map(|k| k & m) == Some(1))
                        || (rb == p && iconst_of(body, ra).map(|k| k & m) == Some(1))
                    {
                        Some(true)
                    } else if (ra == p && iconst_of(body, rb).map(|k| k & m) == Some(m))
                        || (rb == p && iconst_of(body, ra).map(|k| k & m) == Some(m))
                    {
                        Some(false)
                    } else {
                        None
                    }
                }
                Some(InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [a, b],
                }) if body.resolve(a) == p && iconst_of(body, b).map(|k| k & m) == Some(1) => Some(false),
                _ => None,
            };
            let Some(step_add) = step_add else {
                continue;
            };
            let cmp_t = if inner_post_test { pnext } else { p };
            let cmp_match: Option<(Option<Value>, IntCC)> = if let Some((in_cc, iargs)) = in_icmp {
                match in_cc {
                    IntCC::Ult if body.resolve(iargs[0]) == cmp_t => Some((Some(body.resolve(iargs[1])), IntCC::Ult)),
                    IntCC::Ugt if body.resolve(iargs[1]) == cmp_t => Some((Some(body.resolve(iargs[0])), IntCC::Ult)),
                    IntCC::Ugt if body.resolve(iargs[0]) == cmp_t => Some((Some(body.resolve(iargs[1])), IntCC::Ugt)),
                    IntCC::Ult if body.resolve(iargs[1]) == cmp_t => Some((Some(body.resolve(iargs[0])), IntCC::Ugt)),
                    IntCC::Slt if body.resolve(iargs[0]) == cmp_t => Some((Some(body.resolve(iargs[1])), IntCC::Slt)),
                    IntCC::Sgt if body.resolve(iargs[1]) == cmp_t => Some((Some(body.resolve(iargs[0])), IntCC::Slt)),
                    IntCC::Sgt if body.resolve(iargs[0]) == cmp_t => Some((Some(body.resolve(iargs[1])), IntCC::Sgt)),
                    IntCC::Slt if body.resolve(iargs[1]) == cmp_t => Some((Some(body.resolve(iargs[0])), IntCC::Sgt)),
                    IntCC::Ne if body.resolve(iargs[0]) == cmp_t => Some((Some(body.resolve(iargs[1])), IntCC::Ne)),
                    IntCC::Ne if body.resolve(iargs[1]) == cmp_t => Some((Some(body.resolve(iargs[0])), IntCC::Ne)),
                    _ => None,
                }
            } else if in_cond_r == cmp_t && in_enter_true {
                Some((None, IntCC::Ne))
            } else {
                None
            };
            if let Some((ilim_opt, norm_cc)) = cmp_match {
                let lim_ok = match ilim_opt {
                    None => true,
                    Some(ilim) => {
                        let il_blk = defined_in.get(ilim.index()).copied().unwrap_or(u32::MAX);
                        !loop_blocks.iter().any(|lb| lb.0 == il_blk) && (il_blk == u32::MAX || cfg.dominates(Block(il_blk), header))
                    }
                };
                if lim_ok {
                    let iinit = body.resolve(ie_args[pi]);
                    let ii_blk = defined_in.get(iinit.index()).copied().unwrap_or(u32::MAX);
                    if !loop_blocks.iter().any(|lb| lb.0 == ii_blk) && (ii_blk == u32::MAX || cfg.dominates(Block(ii_blk), header)) {
                        cnt_spec = Some((pi, pty, iinit, ilim_opt, step_add, norm_cc));
                        break;
                    }
                }
            }
        }
        let Some((cnt_idx, cnt_ty, cnt_init, cnt_limit, cnt_step_add, cnt_cc)) = cnt_spec else {
            continue;
        };
        let inner_cnt_param = ih_params[cnt_idx];
        let inner_loads_ok = |blk: Block| -> bool {
            let insts = &body.blocks[blk].insts;
            insts[..insts.len().saturating_sub(1)].iter().all(|&inst| match body.insts[inst] {
                InstData::Load { ty, flags, offset, addr } => {
                    !flags.volatile && match_inv_data_load(module, body, addr, offset, inner_cnt_param, ty, flags.align()).is_some()
                }
                _ => true,
            })
        };
        if !inner_loads_ok(inner_hdr) || (!inner_post_test && !inner_loads_ok(inner_latch)) {
            continue;
        }
        let state_indices: Vec<usize> = (0..ih_params.len()).filter(|&pi| pi != cnt_idx).collect();
        if state_indices.is_empty() || state_indices.len() > 32 {
            continue;
        }
        let elem_ty = body.value_type(ih_params[state_indices[0]]);
        let Some(lanes) = lanes_for_elem_ty(elem_ty) else {
            continue;
        };
        if state_indices.iter().any(|&pi| body.value_type(ih_params[pi]) != elem_ty) {
            continue;
        }

        let latch_insts = &body.blocks[latch].insts;
        let mut raw_stores: Vec<(Value, Value, i32, u32)> = Vec::new();
        let mut latch_ok = true;
        let mut saw_store = false;
        for &inst in &latch_insts[..latch_insts.len() - 1] {
            let data = body.insts[inst];
            match data {
                InstData::Store { flags, offset, args } => {
                    if flags.volatile || raw_stores.len() >= 32 || offset.checked_add(16).is_none() {
                        latch_ok = false;
                        break;
                    }
                    let sv = body.resolve(args[0]);
                    let ty = body.value_type(sv);
                    raw_stores.push((sv, body.resolve(args[1]), offset, flags.align().min(ty.bytes())));
                    saw_store = true;
                }
                InstData::Load { flags, addr, offset, .. } => {
                    if flags.volatile {
                        latch_ok = false;
                        break;
                    }
                    if saw_store {
                        let l_slp = slp_base_of(body, body.resolve(addr), i64::from(offset));
                        let all_disj =
                            raw_stores
                                .iter()
                                .all(|&(_, saddr, soff, _)| match (l_slp, slp_base_of(body, saddr, i64::from(soff))) {
                                    (Some((lb, _)), Some((sb, _))) => slp_bases_disjoint(body, noalias, lb, sb),
                                    _ => false,
                                });
                        if !all_disj {
                            latch_ok = false;
                            break;
                        }
                    }
                }
                _ => {
                    if !crate::util::is_pure(&data) {
                        latch_ok = false;
                        break;
                    }
                }
            }
        }
        if !latch_ok || raw_stores.is_empty() || raw_stores.iter().any(|&(sv, _, _, _)| body.value_type(sv) != elem_ty) {
            continue;
        }

        let mut init_dag = EwDag::default();
        let mut init_memo: Vec<(Value, usize)> = Vec::new();
        let mut init_roots: Vec<usize> = Vec::with_capacity(state_indices.len());
        let mut init_ok = true;
        for &pi in &state_indices {
            if let Some(idx) = match_ew_dag_val(
                body,
                &cfg,
                &defined_in,
                header,
                &loop_blocks,
                iv,
                iv_ty,
                lanes,
                &[],
                EwLoadMode::Indexed,
                ie_args[pi],
                0,
                256,
                &mut init_dag,
                &mut init_memo,
            ) {
                init_roots.push(idx);
            } else {
                init_ok = false;
                break;
            }
        }
        if !init_ok {
            continue;
        }

        let inner_param_map: Vec<(Value, usize)> = state_indices.iter().enumerate().map(|(si, &pi)| (ih_params[pi], si)).collect();
        let mut body_dag = EwDag::default();
        let mut body_memo: Vec<(Value, usize)> = Vec::new();
        let mut next_roots: Vec<usize> = Vec::with_capacity(state_indices.len());
        let mut body_ok = true;
        for &pi in &state_indices {
            if let Some(idx) = match_ew_dag_val(
                body,
                &cfg,
                &defined_in,
                header,
                &loop_blocks,
                iv,
                iv_ty,
                lanes,
                &inner_param_map,
                EwLoadMode::InnerData {
                    module,
                    cnt: inner_cnt_param,
                },
                ib_args[pi],
                0,
                1024,
                &mut body_dag,
                &mut body_memo,
            ) {
                next_roots.push(idx);
            } else {
                body_ok = false;
                break;
            }
        }
        if !body_ok || body_dag.ops.len() <= state_indices.len() {
            continue;
        }

        let mut latch_param_map: Vec<(Value, usize)> = Vec::new();
        let ex_args = body.block_call_args(inner_exit_call);
        let latch_params = &body.blocks[latch].params;
        for (si, &pi) in state_indices.iter().enumerate() {
            let final_v = if inner_post_test {
                body.resolve(ib_args[pi])
            } else {
                ih_params[pi]
            };
            latch_param_map.push((final_v, si));
            for (li, &ea) in ex_args.iter().enumerate() {
                if li < latch_params.len() && body.resolve(ea) == final_v {
                    latch_param_map.push((latch_params[li], si));
                }
            }
        }

        let mut latch_dag = EwDag::default();
        let mut latch_memo: Vec<(Value, usize)> = Vec::new();
        let mut stores: Vec<EwStoreSpec> = Vec::with_capacity(raw_stores.len());
        let mut stores_ok = true;
        for &(sv, saddr, soff, salign) in &raw_stores {
            let Some(VecAddr::Indexed { base: dst_base, .. }) =
                match_vec_addr(body, &cfg, &defined_in, header, header, saddr, iv, iv_ty, 1, elem_ty.bytes())
            else {
                stores_ok = false;
                break;
            };
            let Some(val_idx) = match_ew_dag_val(
                body,
                &cfg,
                &defined_in,
                header,
                &loop_blocks,
                iv,
                iv_ty,
                lanes,
                &latch_param_map,
                EwLoadMode::Indexed,
                sv,
                0,
                512,
                &mut latch_dag,
                &mut latch_memo,
            ) else {
                stores_ok = false;
                break;
            };
            stores.push(EwStoreSpec {
                val: val_idx,
                base: dst_base,
                offset: soff,
                align: salign,
            });
        }
        if !stores_ok {
            continue;
        }

        let mut all_loads: Vec<(Value, i32, u32)> = Vec::new();
        collect_dag_loads(&init_dag, &mut all_loads);
        collect_dag_loads(&latch_dag, &mut all_loads);
        if all_loads.is_empty() {
            continue;
        }
        let known_byte_span = iconst_of(body, limit)
            .and_then(|k| i64::try_from(k).ok())
            .and_then(|k| k.checked_mul(i64::from(elem_ty.bytes())));
        let Some(alias_checks) = check_multi_alias(body, noalias, &stores, &all_loads, known_byte_span) else {
            continue;
        };
        let use_zmm = has_avx512(target_features)
            && stores.iter().all(|s| s.offset.checked_add(48).is_some())
            && all_loads.iter().all(|&(_, off, _)| off.checked_add(48).is_some());
        let unroll_factor = if use_zmm { 4 } else { 2 };
        let lim_const = match cnt_limit {
            Some(v) => iconst_of(body, v),
            None => Some(0),
        };
        let guaranteed_nonempty = inner_post_test
            || match (iconst_of(body, cnt_init), lim_const) {
                (Some(a), Some(b)) => {
                    let m = cnt_ty.mask();
                    let (a, b) = (a & m, b & m);
                    let sa = cnt_ty.sign_extend(a);
                    let sb = cnt_ty.sign_extend(b);
                    match cnt_cc {
                        IntCC::Ult => a < b,
                        IntCC::Ugt => a > b,
                        IntCC::Slt => sa < sb,
                        IntCC::Sgt => sa > sb,
                        IntCC::Ne => a != b,
                        _ => false,
                    }
                }
                _ => false,
            };

        for &b in &loop_blocks {
            touched[b.index()] = true;
        }
        plans.push(EwMultiLoopPlan {
            header,
            entry_call,
            exit_call,
            iv_ty,
            limit,
            is_ne,
            post_test: outer_post_test,
            lanes,
            unroll_factor,
            inner: Some(EwInnerSpec {
                cnt_ty,
                cnt_init,
                cnt_limit,
                cnt_step_add,
                cnt_cc,
                guaranteed_nonempty,
                init_dag,
                init_roots,
                body_dag,
                next_roots,
            }),
            latch_dag,
            stores,
            alias_checks,
        });
    }

    drop(cfg);
    put_vecopt_scratch(defined_in, touched);
    if plans.is_empty() {
        return false;
    }
    for plan in &plans {
        apply_ew_multi_loop(body, plan);
    }
    true
}

struct IfmaLoopLoad {
    res: Value,
    base: Value,
    offset: i32,
    align: u32,
}

struct IfmaLoopStore {
    val: Value,
    base: Value,
    offset: i32,
    align: u32,
}

struct IfmaRadix52Plan {
    header: Block,
    body_blk: Block,
    entry_call: nanorust_ir::BlockCall,
    exit_call: nanorust_ir::BlockCall,
    iv: Value,
    iv_ty: Type,
    limit: Value,
    uf: u32,
    loads: Vec<IfmaLoopLoad>,
    stores: Vec<IfmaLoopStore>,
    compute_insts: Vec<Inst>,
    alias_checks: Vec<MultiAliasCheck>,
}

fn is_radix52_body(body: &Body, insts: &[Inst]) -> bool {
    const MASK52: u128 = (1u128 << 52) - 1;
    let mut has_mask52 = false;
    let mut has_mul = false;
    for &inst in insts {
        match body.insts[inst] {
            InstData::Binary {
                op: BinaryOp::Band,
                args: [a, b],
            } if iconst_of(body, a) == Some(MASK52) || iconst_of(body, b) == Some(MASK52) => {
                has_mask52 = true;
            }
            InstData::Binary { op: BinaryOp::Imul, .. } => {
                has_mul = true;
            }
            _ => {}
        }
        if has_mask52 && has_mul {
            return true;
        }
    }
    false
}

fn clone_inst_with_map(body: &mut Body, blk: Block, orig_data: InstData, res_tys: &[Type], map: &BTreeMap<u32, Value>) -> Option<Value> {
    let r = |v: Value| -> Value { map.get(&v.0).copied().unwrap_or(v) };
    let mapped = match orig_data {
        InstData::Iconst { ty, imm } => InstData::Iconst { ty, imm },
        InstData::Fconst { ty, bits } => InstData::Fconst { ty, bits },
        InstData::Binary { op, args: [a, b] } => InstData::Binary { op, args: [r(a), r(b)] },
        InstData::Unary { op, arg } => InstData::Unary { op, arg: r(arg) },
        InstData::Cast { op, to, arg } => InstData::Cast { op, to, arg: r(arg) },
        InstData::Icmp { cond, args: [a, b] } => InstData::Icmp { cond, args: [r(a), r(b)] },
        InstData::Select { args: [c, t, f] } => InstData::Select { args: [r(c), r(t), r(f)] },
        _ => return None,
    };
    let ni = body.append_inst(blk, mapped, res_tys);
    body.inst_results(ni).first().copied()
}

fn vectorize_ifma_radix52_loops(body: &mut Body, noalias: &[Option<u32>], target_features: u64) -> bool {
    use nanorust_ir::IntCC;
    if !has_avx512_ifma(target_features) {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let mut defined_in = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().defined_in));
    let mut touched = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().touched));
    fill_defined_in(body, &mut defined_in);
    touched.clear();
    touched.resize(body.blocks.len(), false);

    let mut plans: Vec<IfmaRadix52Plan> = Vec::new();
    for &header in &cfg.rpo {
        if plans.len() >= VEC_LOOPS_MAX || touched[header.index()] {
            continue;
        }
        if body.blocks[header].catch || body.blocks[header].cold {
            continue;
        }
        let hdr_params = &body.blocks[header].params;
        if hdr_params.len() != 1 {
            continue;
        }
        let preds = cfg.preds(header);
        if preds.len() != 2 {
            continue;
        }
        let (pre, latch) = if cfg.dominates(header, preds[0]) && !cfg.dominates(header, preds[1]) {
            (preds[1], preds[0])
        } else if cfg.dominates(header, preds[1]) && !cfg.dominates(header, preds[0]) {
            (preds[0], preds[1])
        } else {
            continue;
        };
        if pre == header || pre == latch {
            continue;
        }
        let Some(pre_term) = body.terminator(pre) else {
            continue;
        };
        if matches!(body.insts[pre_term], InstData::Invoke { .. }) {
            continue;
        }
        let mut entry_call = None;
        let mut entry_count = 0usize;
        crate::cfg::for_each_successor(body, pre_term, |call| {
            if body.block_call(call).block == header {
                entry_call = Some(call);
                entry_count += 1;
            }
        });
        let (Some(entry_call), 1) = (entry_call, entry_count) else {
            continue;
        };
        let entry_args = body.block_call_args(entry_call);
        if entry_args.len() != 1 {
            continue;
        }
        let iv = body.resolve(hdr_params[0]);
        let iv_ty = body.value_type(iv);
        if !matches!(iv_ty, Type::I64 | Type::I32) {
            continue;
        }
        if iconst_of(body, entry_args[0]) != Some(0) {
            continue;
        }
        let Some(hdr_term) = body.terminator(header) else {
            continue;
        };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[hdr_term]
        else {
            continue;
        };
        let post_test = latch == header;
        let (body_blk, exit_call, iv_next, limit) = if post_test {
            let (enter_on_true, back, ec) = if body.block_call(then_dest).block == header && body.block_call(else_dest).block != header {
                (true, then_dest, else_dest)
            } else if body.block_call(else_dest).block == header && body.block_call(then_dest).block != header {
                (false, else_dest, then_dest)
            } else {
                continue;
            };
            let back_args = body.block_call_args(back);
            if back_args.len() != 1 {
                continue;
            }
            let iv_n = body.resolve(back_args[0]);
            let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) else {
                continue;
            };
            let enter_cc = if enter_on_true { cc } else { invert_vec_cc(cc) };
            let lim = match enter_cc {
                IntCC::Ult if body.resolve(args[0]) == iv_n => body.resolve(args[1]),
                IntCC::Ugt if body.resolve(args[1]) == iv_n => body.resolve(args[0]),
                IntCC::Ne if body.resolve(args[0]) == iv_n => body.resolve(args[1]),
                IntCC::Ne if body.resolve(args[1]) == iv_n => body.resolve(args[0]),
                _ => continue,
            };
            (header, ec, iv_n, lim)
        } else {
            let (enter_on_true, bblk, ec) = if body.block_call(then_dest).block == latch {
                (true, latch, else_dest)
            } else if body.block_call(else_dest).block == latch {
                (false, latch, then_dest)
            } else {
                continue;
            };
            if bblk == header || !body.blocks[bblk].params.is_empty() || cfg.preds(bblk) != [header] {
                continue;
            }
            let Some(latch_term) = body.terminator(bblk) else {
                continue;
            };
            let InstData::Jump { dest: back } = body.insts[latch_term] else {
                continue;
            };
            if body.block_call(back).block != header {
                continue;
            }
            let back_args = body.block_call_args(back);
            if back_args.len() != 1 {
                continue;
            }
            let iv_n = body.resolve(back_args[0]);
            let hdr_insts = &body.blocks[header].insts;
            if !hdr_insts[..hdr_insts.len() - 1]
                .iter()
                .all(|&i| crate::util::is_pure(&body.insts[i]))
            {
                continue;
            }
            let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) else {
                continue;
            };
            let enter_cc = if enter_on_true { cc } else { invert_vec_cc(cc) };
            let lim = match enter_cc {
                IntCC::Ult if body.resolve(args[0]) == iv => body.resolve(args[1]),
                IntCC::Ugt if body.resolve(args[1]) == iv => body.resolve(args[0]),
                IntCC::Ne if body.resolve(args[0]) == iv => body.resolve(args[1]),
                IntCC::Ne if body.resolve(args[1]) == iv => body.resolve(args[0]),
                _ => continue,
            };
            (bblk, ec, iv_n, lim)
        };
        let step_ok = matches!(
            def_data(body, iv_next),
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            }) if (body.resolve(a) == iv && iconst_of(body, b) == Some(1))
                || (body.resolve(b) == iv && iconst_of(body, a) == Some(1))
        );
        if !step_ok {
            continue;
        }
        let lim_blk = defined_in.get(limit.index()).copied().unwrap_or(u32::MAX);
        if lim_blk == header.0 || lim_blk == body_blk.0 || (lim_blk != u32::MAX && !cfg.dominates(Block(lim_blk), header)) {
            continue;
        }
        let uf = if let Some(k) = iconst_of(body, limit) {
            if k >= 8 {
                8u32
            } else if k >= 4 {
                4u32
            } else {
                continue;
            }
        } else {
            8u32
        };
        let body_insts = &body.blocks[body_blk].insts;
        let inner_insts = &body_insts[..body_insts.len() - 1];
        if inner_insts.len() > 256 || !is_radix52_body(body, inner_insts) {
            continue;
        }
        let loop_blocks: Vec<Block> = if post_test { vec![header] } else { vec![header, body_blk] };
        if loop_blocks_escape(body, &defined_in, &loop_blocks) {
            continue;
        }
        let mut loads: Vec<IfmaLoopLoad> = Vec::new();
        let mut stores: Vec<IfmaLoopStore> = Vec::new();
        let mut saw_store = false;
        let mut ok = true;
        let max_off_add = ((uf - 1) * 8) as i32;
        for &inst in inner_insts {
            match body.insts[inst] {
                InstData::Load { ty, flags, offset, addr } => {
                    if saw_store || flags.volatile || ty != Type::I64 || offset.checked_add(max_off_add).is_none() {
                        ok = false;
                        break;
                    }
                    let Some(VecAddr::Indexed { base, .. }) =
                        match_vec_addr(body, &cfg, &defined_in, header, header, body.resolve(addr), iv, iv_ty, 1, 8)
                    else {
                        ok = false;
                        break;
                    };
                    let res = body.resolve(body.inst_results(inst)[0]);
                    loads.push(IfmaLoopLoad {
                        res,
                        base,
                        offset,
                        align: flags.align().min(8),
                    });
                }
                InstData::Store {
                    flags,
                    offset,
                    args: [sv, saddr],
                } => {
                    let rsv = body.resolve(sv);
                    if flags.volatile || body.value_type(rsv) != Type::I64 || offset.checked_add(max_off_add).is_none() {
                        ok = false;
                        break;
                    }
                    let Some(VecAddr::Indexed { base, .. }) =
                        match_vec_addr(body, &cfg, &defined_in, header, header, body.resolve(saddr), iv, iv_ty, 1, 8)
                    else {
                        ok = false;
                        break;
                    };
                    saw_store = true;
                    stores.push(IfmaLoopStore {
                        val: rsv,
                        base,
                        offset,
                        align: flags.align().min(8),
                    });
                }
                data => {
                    if !crate::util::is_pure(&data) {
                        ok = false;
                        break;
                    }
                }
            }
        }
        if !ok || loads.is_empty() || stores.is_empty() || stores.len() > 24 || loads.len() > 32 {
            continue;
        }
        let mut needed: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
        let mut work: Vec<Value> = stores.iter().map(|s| s.val).collect();
        let load_res: std::collections::BTreeSet<u32> = loads.iter().map(|l| l.res.0).collect();
        while let Some(v) = work.pop() {
            let rv = body.resolve(v);
            if load_res.contains(&rv.0) || rv == iv {
                continue;
            }
            let Some(di) = def_inst(body, rv) else {
                continue;
            };
            if defined_in.get(rv.index()).copied() != Some(body_blk.0) {
                continue;
            }
            if needed.insert(di.0) {
                for a in body.inst_args(di) {
                    work.push(body.resolve(a));
                }
            }
        }
        let mut compute_insts: Vec<Inst> = Vec::new();
        let mut clone_ok = true;
        for &inst in inner_insts {
            if !needed.contains(&inst.0) {
                continue;
            }
            let d = body.insts[inst];
            if !matches!(
                d,
                InstData::Iconst { .. }
                    | InstData::Fconst { .. }
                    | InstData::Binary { .. }
                    | InstData::Unary { .. }
                    | InstData::Cast { .. }
                    | InstData::Icmp { .. }
                    | InstData::Select { .. }
            ) {
                clone_ok = false;
                break;
            }
            for a in body.inst_args(inst) {
                if body.resolve(a) == iv {
                    clone_ok = false;
                    break;
                }
            }
            if !clone_ok {
                break;
            }
            compute_insts.push(inst);
        }
        if !clone_ok || compute_insts.is_empty() {
            continue;
        }
        let ew_stores: Vec<EwStoreSpec> = stores
            .iter()
            .enumerate()
            .map(|(i, s)| EwStoreSpec {
                val: i,
                base: s.base,
                offset: s.offset,
                align: s.align,
            })
            .collect();
        let ew_loads: Vec<(Value, i32, u32)> = loads.iter().map(|l| (l.base, l.offset, l.align)).collect();
        let known_byte_span = iconst_of(body, limit)
            .and_then(|k| i64::try_from(k).ok())
            .and_then(|k| k.checked_mul(8));
        let Some(alias_checks) = check_multi_alias(body, noalias, &ew_stores, &ew_loads, known_byte_span) else {
            continue;
        };
        for &b in &loop_blocks {
            touched[b.index()] = true;
        }
        plans.push(IfmaRadix52Plan {
            header,
            body_blk,
            entry_call,
            exit_call,
            iv,
            iv_ty,
            limit,
            uf,
            loads,
            stores,
            compute_insts,
            alias_checks,
        });
    }

    drop(cfg);
    put_vecopt_scratch(defined_in, touched);
    if plans.is_empty() {
        return false;
    }
    for plan in &plans {
        apply_ifma_radix52_plan(body, plan);
    }
    true
}

fn apply_ifma_radix52_plan(body: &mut Body, plan: &IfmaRadix52Plan) {
    use nanorust_ir::IntCC;
    let _ = (plan.body_blk, plan.iv);
    let exit_block = body.block_call(plan.exit_call).block;
    let exit_args: Vec<Value> = body.block_call_args(plan.exit_call).to_vec();
    let compute_snap: Vec<(InstData, Vec<Type>, Option<Value>)> = plan
        .compute_insts
        .iter()
        .map(|&inst| {
            let res = body.inst_results(inst);
            let tys: Vec<Type> = res.iter().map(|&r| body.value_type(r)).collect();
            (body.insts[inst], tys, res.first().copied().map(|r| body.resolve(r)))
        })
        .collect();

    let emit_unrolled_lanes = |body: &mut Body, blk: Block, base_ptrs: &[(Value, Value)], uf: u32| {
        let mut lane_maps: Vec<BTreeMap<u32, Value>> = vec![BTreeMap::new(); uf as usize];
        for ld in &plan.loads {
            let bp = base_ptrs.iter().find(|&&(b, _)| b == ld.base).map(|&(_, p)| p).unwrap_or(ld.base);
            for lane in 0..uf {
                let ni = body.append_inst(
                    blk,
                    InstData::Load {
                        ty: Type::I64,
                        flags: MemFlags::aligned(ld.align),
                        offset: ld.offset + (lane as i32) * 8,
                        addr: bp,
                    },
                    &[Type::I64],
                );
                let lv = body.inst_results(ni)[0];
                lane_maps[lane as usize].insert(ld.res.0, lv);
            }
        }
        for lane in 0..uf {
            let map = &mut lane_maps[lane as usize];
            for (orig_data, res_tys, orig_res) in &compute_snap {
                if let Some(nv) = clone_inst_with_map(body, blk, *orig_data, res_tys, map)
                    && let Some(ores) = orig_res
                {
                    map.insert(ores.0, nv);
                }
            }
        }
        for st in &plan.stores {
            let bp = base_ptrs.iter().find(|&&(b, _)| b == st.base).map(|&(_, p)| p).unwrap_or(st.base);
            for lane in 0..uf {
                let sv = lane_maps[lane as usize].get(&st.val.0).copied().unwrap_or(st.val);
                body.append_inst(
                    blk,
                    InstData::Store {
                        flags: MemFlags::aligned(st.align),
                        offset: st.offset + (lane as i32) * 8,
                        args: [sv, bp],
                    },
                    &[],
                );
            }
        }
    };

    if iconst_of(body, plan.limit) == Some(u128::from(plan.uf)) && plan.alias_checks.is_empty() {
        let vbody = body.make_block();
        let _ = body.append_block_param(vbody, plan.iv_ty);
        emit_unrolled_lanes(body, vbody, &[], plan.uf);
        let to_done = body.make_block_call(exit_block, &exit_args);
        body.append_inst(vbody, InstData::Jump { dest: to_done }, &[]);
        let at = body.layout.iter().position(|&b| b == plan.header).expect("header in layout");
        body.layout.insert(at, vbody);
        body.block_calls[plan.entry_call].block = vbody;
        return;
    }

    let guard = body.make_block();
    let _ = body.append_block_param(guard, plan.iv_ty);
    let vpre = body.make_block();
    let vloop = body.make_block();
    let vexit = body.make_block();
    let v_off_param = body.append_block_param(vloop, Type::Ptr);

    let zero_iv = body.append_inst(guard, InstData::Iconst { ty: plan.iv_ty, imm: 0 }, &[plan.iv_ty]);
    let zero_iv = body.inst_results(zero_iv)[0];
    let c_uf = body.append_inst(
        guard,
        InstData::Iconst {
            ty: plan.iv_ty,
            imm: u128::from(plan.uf),
        },
        &[plan.iv_ty],
    );
    let c_uf = body.inst_results(c_uf)[0];
    let cond_min = body.append_inst(
        guard,
        InstData::Icmp {
            cond: IntCC::Uge,
            args: [plan.limit, c_uf],
        },
        &[Type::I8],
    );
    let mut all_ok = body.inst_results(cond_min)[0];

    let mut extra_blks: Vec<Block> = Vec::new();
    let lim64 = if plan.iv_ty == Type::I32 {
        let z = body.append_inst(
            guard,
            InstData::Cast {
                op: CastOp::Zext,
                to: Type::I64,
                arg: plan.limit,
            },
            &[Type::I64],
        );
        body.inst_results(z)[0]
    } else {
        plan.limit
    };
    if !plan.alias_checks.is_empty() {
        let max_lim = body.append_inst(
            guard,
            InstData::Iconst {
                ty: Type::I64,
                imm: 1u128 << 58,
            },
            &[Type::I64],
        );
        let max_lim = body.inst_results(max_lim)[0];
        let c_max = body.append_inst(
            guard,
            InstData::Icmp {
                cond: IntCC::Ule,
                args: [lim64, max_lim],
            },
            &[Type::I8],
        );
        let c_max = body.inst_results(c_max)[0];
        let both = body.append_inst(
            guard,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [all_ok, c_max],
            },
            &[Type::I8],
        );
        all_ok = body.inst_results(both)[0];
        let sh3 = body.append_inst(guard, InstData::Iconst { ty: Type::I64, imm: 3 }, &[Type::I64]);
        let sh3 = body.inst_results(sh3)[0];
        let span = body.append_inst(
            guard,
            InstData::Binary {
                op: BinaryOp::Ishl,
                args: [lim64, sh3],
            },
            &[Type::I64],
        );
        let span = body.inst_results(span)[0];
        let ptr_i64 = |body: &mut Body, blk: Block, base: Value, off: i32| -> Value {
            let b64 = body.append_inst(
                blk,
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::I64,
                    arg: base,
                },
                &[Type::I64],
            );
            let b64 = body.inst_results(b64)[0];
            if off == 0 {
                return b64;
            }
            let co = body.append_inst(
                blk,
                InstData::Iconst {
                    ty: Type::I64,
                    imm: (off as i64) as u64 as u128,
                },
                &[Type::I64],
            );
            let co = body.inst_results(co)[0];
            let s = body.append_inst(
                blk,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [b64, co],
                },
                &[Type::I64],
            );
            body.inst_results(s)[0]
        };
        for &(b1, o1, b2, o2, _) in &plan.alias_checks {
            let p1 = ptr_i64(body, guard, b1, o1);
            let p2 = ptr_i64(body, guard, b2, o2);
            let d1 = body.append_inst(
                guard,
                InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [p1, p2],
                },
                &[Type::I64],
            );
            let d1 = body.inst_results(d1)[0];
            let d2 = body.append_inst(
                guard,
                InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [p2, p1],
                },
                &[Type::I64],
            );
            let d2 = body.inst_results(d2)[0];
            let c1 = body.append_inst(
                guard,
                InstData::Icmp {
                    cond: IntCC::Uge,
                    args: [d1, span],
                },
                &[Type::I8],
            );
            let c1 = body.inst_results(c1)[0];
            let c2 = body.append_inst(
                guard,
                InstData::Icmp {
                    cond: IntCC::Uge,
                    args: [d2, span],
                },
                &[Type::I8],
            );
            let c2 = body.inst_results(c2)[0];
            let disj = body.append_inst(
                guard,
                InstData::Binary {
                    op: BinaryOp::Band,
                    args: [c1, c2],
                },
                &[Type::I8],
            );
            let disj = body.inst_results(disj)[0];
            let nxt = body.append_inst(
                guard,
                InstData::Binary {
                    op: BinaryOp::Band,
                    args: [all_ok, disj],
                },
                &[Type::I8],
            );
            all_ok = body.inst_results(nxt)[0];
        }
    }

    let to_vpre = body.make_block_call(vpre, &[]);
    let to_scalar0 = body.make_block_call(plan.header, &[zero_iv]);
    body.append_inst(
        guard,
        InstData::Brif {
            cond: all_ok,
            then_dest: to_vpre,
            else_dest: to_scalar0,
        },
        &[],
    );

    let mask_val = body.append_inst(
        vpre,
        InstData::Iconst {
            ty: plan.iv_ty,
            imm: (!(u64::from(plan.uf) - 1)) as u128 & plan.iv_ty.mask(),
        },
        &[plan.iv_ty],
    );
    let mask_val = body.inst_results(mask_val)[0];
    let vec_end = body.append_inst(
        vpre,
        InstData::Binary {
            op: BinaryOp::Band,
            args: [plan.limit, mask_val],
        },
        &[plan.iv_ty],
    );
    let vec_end = body.inst_results(vec_end)[0];
    let vec_end64 = if plan.iv_ty == Type::I32 {
        let z = body.append_inst(
            vpre,
            InstData::Cast {
                op: CastOp::Zext,
                to: Type::I64,
                arg: vec_end,
            },
            &[Type::I64],
        );
        body.inst_results(z)[0]
    } else {
        vec_end
    };
    let sh3 = body.append_inst(vpre, InstData::Iconst { ty: Type::I64, imm: 3 }, &[Type::I64]);
    let sh3 = body.inst_results(sh3)[0];
    let end_bytes = body.append_inst(
        vpre,
        InstData::Binary {
            op: BinaryOp::Ishl,
            args: [vec_end64, sh3],
        },
        &[Type::I64],
    );
    let end_bytes = body.inst_results(end_bytes)[0];
    let end_off = body.append_inst(
        vpre,
        InstData::Cast {
            op: CastOp::Bitcast,
            to: Type::Ptr,
            arg: end_bytes,
        },
        &[Type::Ptr],
    );
    let end_off = body.inst_results(end_off)[0];
    let step_b = body.append_inst(
        vpre,
        InstData::Iconst {
            ty: Type::Ptr,
            imm: u128::from(plan.uf * 8),
        },
        &[Type::Ptr],
    );
    let step_b = body.inst_results(step_b)[0];
    let zero_off = body.append_inst(vpre, InstData::Iconst { ty: Type::Ptr, imm: 0 }, &[Type::Ptr]);
    let zero_off = body.inst_results(zero_off)[0];
    let to_vloop = body.make_block_call(vloop, &[zero_off]);
    body.append_inst(vpre, InstData::Jump { dest: to_vloop }, &[]);

    let mut uniq_bases: Vec<Value> = Vec::new();
    for ld in &plan.loads {
        if !uniq_bases.contains(&ld.base) {
            uniq_bases.push(ld.base);
        }
    }
    for st in &plan.stores {
        if !uniq_bases.contains(&st.base) {
            uniq_bases.push(st.base);
        }
    }
    let mut vloop_ptrs: Vec<(Value, Value)> = Vec::with_capacity(uniq_bases.len());
    for b in uniq_bases {
        let p = body.append_inst(
            vloop,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [b, v_off_param],
            },
            &[Type::Ptr],
        );
        vloop_ptrs.push((b, body.inst_results(p)[0]));
    }
    emit_unrolled_lanes(body, vloop, &vloop_ptrs, plan.uf);

    let v_off_next = body.append_inst(
        vloop,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [v_off_param, step_b],
        },
        &[Type::Ptr],
    );
    let v_off_next = body.inst_results(v_off_next)[0];
    let c_more = body.append_inst(
        vloop,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [v_off_next, end_off],
        },
        &[Type::I8],
    );
    let back_vloop = body.make_block_call(vloop, &[v_off_next]);
    let to_vexit = body.make_block_call(vexit, &[]);
    body.append_inst(
        vloop,
        InstData::Brif {
            cond: body.inst_results(c_more)[0],
            then_dest: back_vloop,
            else_dest: to_vexit,
        },
        &[],
    );

    let c_tail = body.append_inst(
        vexit,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [vec_end, plan.limit],
        },
        &[Type::I8],
    );
    let to_scalar_tail = body.make_block_call(plan.header, &[vec_end]);
    let to_done = body.make_block_call(exit_block, &exit_args);
    body.append_inst(
        vexit,
        InstData::Brif {
            cond: body.inst_results(c_tail)[0],
            then_dest: to_scalar_tail,
            else_dest: to_done,
        },
        &[],
    );

    let at = body.layout.iter().position(|&b| b == plan.header).expect("header in layout");
    let mut spliced = vec![guard, vpre, vloop];
    spliced.append(&mut extra_blks);
    spliced.push(vexit);
    body.layout.splice(at..at, spliced);
    body.block_calls[plan.entry_call].block = guard;
}

type PtrTerm = (u32, u8);
type PtrBaseKey = (PtrTerm, PtrTerm);

fn unwrap_ptr_bitcast(body: &Body, mut v: Value) -> Value {
    for _ in 0..4 {
        v = body.resolve(v);
        if let Some(InstData::Cast {
            op: nanorust_ir::CastOp::Bitcast,
            arg,
            ..
        }) = def_data(body, v)
            && matches!(body.value_type(arg), Type::I64 | Type::Ptr)
        {
            v = arg;
            continue;
        }
        break;
    }
    body.resolve(v)
}

fn peel_ptr_key_and_off(body: &Body, addr: Value, offset: i32) -> (PtrBaseKey, i64) {
    let mut terms: [PtrTerm; 4] = [(u32::MAX, 0); 4];
    let mut n = 0usize;
    let mut total_off = i64::from(offset);
    let mut stack: [(Value, i64); 8] = [(Value(0), 1); 8];
    let mut sp = 1usize;
    stack[0] = (body.resolve(addr), 1);
    let mut steps = 0usize;
    let fallback = (((body.resolve(addr).0, 1), (u32::MAX, 0)), i64::from(offset));
    while sp > 0 && steps < 24 {
        steps += 1;
        sp -= 1;
        let (raw_cur, scale) = stack[sp];
        let cur = unwrap_ptr_bitcast(body, raw_cur);
        if let Some(k) = iconst_of(body, cur) {
            total_off = total_off.wrapping_add((Type::Ptr.sign_extend(k) as i64).wrapping_mul(scale));
            continue;
        }
        if let Some(InstData::Binary { op, args: [a, b] }) = def_data(body, cur) {
            match op {
                nanorust_ir::BinaryOp::Iadd if sp + 2 <= stack.len() => {
                    stack[sp] = (a, scale);
                    stack[sp + 1] = (b, scale);
                    sp += 2;
                    continue;
                }
                nanorust_ir::BinaryOp::Isub if iconst_of(body, b).is_some() && sp < stack.len() => {
                    let k = Type::Ptr.sign_extend(iconst_of(body, b).unwrap()) as i64;
                    total_off = total_off.wrapping_sub(k.wrapping_mul(scale));
                    stack[sp] = (a, scale);
                    sp += 1;
                    continue;
                }
                nanorust_ir::BinaryOp::Ishl if scale == 1 => {
                    if let Some(sh) = iconst_of(body, b)
                        && (1..=4).contains(&sh)
                        && sp < stack.len()
                    {
                        stack[sp] = (a, 1i64 << sh);
                        sp += 1;
                        continue;
                    }
                }
                nanorust_ir::BinaryOp::Imul if scale == 1 => {
                    let sc = iconst_of(body, b).map(|c| (a, c)).or_else(|| iconst_of(body, a).map(|c| (b, c)));
                    if let Some((x, c)) = sc
                        && matches!(c, 2 | 4 | 8 | 16)
                        && sp < stack.len()
                    {
                        stack[sp] = (x, c as i64);
                        sp += 1;
                        continue;
                    }
                }
                _ => {}
            }
        }
        if n < terms.len() && (1..=16).contains(&scale) {
            terms[n] = (cur.0, scale as u8);
            n += 1;
        } else {
            return fallback;
        }
    }
    if n == 0 || n > 2 {
        return fallback;
    }
    if n == 1 {
        ((terms[0], (u32::MAX, 0)), total_off)
    } else if terms[0] <= terms[1] {
        ((terms[0], terms[1]), total_off)
    } else {
        ((terms[1], terms[0]), total_off)
    }
}

struct MultiAccLane {
    param_idx: usize,
    next_val: Value,
    raw_addr_a: Value,
    raw_off_a: i32,
    raw_addr_b: Value,
    raw_off_b: i32,
    key_off_a: i64,
    key_off_b: i64,
    align_a: u32,
    align_b: u32,
    is_fma: bool,
}

struct MultiAccGroup {
    addr_a: Value,
    addr_b: Value,
    off_a: i32,
    off_b: i32,
    align_a: u32,
    align_b: u32,
    is_fma: bool,
    param_idxs: [usize; 4],
    next_vals: [Value; 4],
}

fn is_inline_fmaf_call(module: Option<&nanorust_ir::Module>, data: InstData) -> bool {
    let Some(module) = module else {
        return false;
    };
    let InstData::Call {
        callee: nanorust_ir::Callee::Direct(fid),
        ..
    } = data
    else {
        return false;
    };
    let f = module.func(fid);
    f.body.is_none() && f.name == "fmaf" && f.sig.params.len() == 3 && f.sig.returns.len() == 1
}

#[allow(clippy::type_complexity)]
fn match_f32_fma_like(
    module: Option<&nanorust_ir::Module>,
    allow_vec_fma: bool,
    body: &Body,
    defined_in: &[u32],
    latch: Block,
    acc: Value,
    next: Value,
) -> Option<(PtrBaseKey, Value, i32, i64, u32, PtrBaseKey, Value, i32, i64, u32, bool)> {
    let next = body.resolve(next);
    if defined_in.get(next.index()).copied() != Some(latch.0) {
        return None;
    }
    let (m0, m1, is_fma) = match def_data(body, next)? {
        InstData::Binary {
            op: nanorust_ir::BinaryOp::Fadd,
            args: [a0, a1],
        } => {
            let prod = if body.resolve(a0) == acc {
                body.resolve(a1)
            } else if body.resolve(a1) == acc {
                body.resolve(a0)
            } else {
                return None;
            };
            if defined_in.get(prod.index()).copied() != Some(latch.0) {
                return None;
            }
            let InstData::Binary {
                op: nanorust_ir::BinaryOp::Fmul,
                args: [x, y],
            } = def_data(body, prod)?
            else {
                return None;
            };
            (body.resolve(x), body.resolve(y), false)
        }
        data @ InstData::Call { args, .. } if allow_vec_fma && is_inline_fmaf_call(module, data) => {
            let list = body.list(args);
            if list.len() != 3 || body.resolve(list[2]) != acc {
                return None;
            }
            (body.resolve(list[0]), body.resolve(list[1]), true)
        }
        _ => return None,
    };
    if defined_in.get(m0.index()).copied() != Some(latch.0) || defined_in.get(m1.index()).copied() != Some(latch.0) {
        return None;
    }
    let (
        Some(InstData::Load {
            ty: Type::F32,
            flags: fa,
            offset: oa,
            addr: pa,
        }),
        Some(InstData::Load {
            ty: Type::F32,
            flags: fb,
            offset: ob,
            addr: pb,
        }),
    ) = (def_data(body, m0), def_data(body, m1))
    else {
        return None;
    };
    if fa.volatile || fb.volatile {
        return None;
    }
    let pa = body.resolve(pa);
    let pb = body.resolve(pb);
    let (ka, koa) = peel_ptr_key_and_off(body, pa, oa);
    let (kb, kob) = peel_ptr_key_and_off(body, pb, ob);
    if ka <= kb {
        Some((ka, pa, oa, koa, fa.align().min(4), kb, pb, ob, kob, fb.align().min(4), is_fma))
    } else {
        Some((kb, pb, ob, kob, fb.align().min(4), ka, pa, oa, koa, fa.align().min(4), is_fma))
    }
}

fn vectorize_multi_acc_loops(module: Option<&nanorust_ir::Module>, target_features: u64, body: &mut Body) -> bool {
    if !body.values.iter().any(|v| v.ty == Type::F32) {
        return false;
    }
    let allow_vec_fma = (target_features & (nanorust_ir::features::FMA | nanorust_ir::features::NEON)) != 0;
    let cfg = crate::cfg::borrow_cfg(body);
    let mut defined_in = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().defined_in));
    let mut touched = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().touched));
    fill_defined_in(body, &mut defined_in);
    touched.clear();
    touched.resize(body.blocks.len(), false);

    struct MultiAccPlan {
        header: Block,
        latch: Block,
        pre: Block,
        entry_call: nanorust_ir::BlockCall,
        latch_dest: nanorust_ir::BlockCall,
        groups: Vec<MultiAccGroup>,
    }

    let mut plans: Vec<MultiAccPlan> = Vec::new();

    for &header in &cfg.rpo {
        if plans.len() >= VEC_LOOPS_MAX || touched[header.index()] {
            continue;
        }
        if body.blocks[header].catch || body.blocks[header].cold || cfg.edges_in[header] != 2 {
            continue;
        }
        let hdr_params = &body.blocks[header].params;
        if hdr_params.len() < 4 || hdr_params.len() > 40 {
            continue;
        }
        let preds = cfg.preds(header);
        if preds.len() != 2 {
            continue;
        }
        let (pre, latch) = if cfg.dominates(header, preds[0]) && !cfg.dominates(header, preds[1]) {
            (preds[1], preds[0])
        } else if cfg.dominates(header, preds[1]) && !cfg.dominates(header, preds[0]) {
            (preds[0], preds[1])
        } else {
            continue;
        };
        if pre == header || pre == latch {
            continue;
        }
        let post_test = latch == header;
        if !post_test && (cfg.edges_in[latch] != 1 || cfg.preds(latch) != [header] || !body.blocks[latch].params.is_empty()) {
            continue;
        }
        let Some(pre_term) = body.terminator(pre) else {
            continue;
        };
        if matches!(body.insts[pre_term], InstData::Invoke { .. }) {
            continue;
        }
        let mut entry_call = None;
        let mut entry_count = 0usize;
        crate::cfg::for_each_successor(body, pre_term, |call| {
            if body.block_call(call).block == header {
                entry_call = Some(call);
                entry_count += 1;
            }
        });
        let (Some(entry_call), 1) = (entry_call, entry_count) else {
            continue;
        };
        let Some(latch_term) = body.terminator(latch) else {
            continue;
        };
        if matches!(body.insts[latch_term], InstData::Invoke { .. }) {
            continue;
        }
        let mut latch_dest = None;
        let mut back_count = 0usize;
        crate::cfg::for_each_successor(body, latch_term, |call| {
            if body.block_call(call).block == header {
                latch_dest = Some(call);
                back_count += 1;
            }
        });
        let (Some(latch_dest), 1) = (latch_dest, back_count) else {
            continue;
        };
        let latch_args = body.block_call_args(latch_dest);
        if latch_args.len() != hdr_params.len() {
            continue;
        }

        let block_is_readonly = |blk: Block| -> bool {
            let insts = &body.blocks[blk].insts;
            insts[..insts.len().saturating_sub(1)].iter().all(|&inst| match body.insts[inst] {
                InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::Binary { .. }
                | InstData::Unary { .. }
                | InstData::Cast { .. }
                | InstData::Icmp { .. }
                | InstData::Fcmp { .. }
                | InstData::Select { .. }
                | InstData::Overflow { .. } => true,
                InstData::Load { flags, .. } => !flags.volatile,
                data @ InstData::Call { .. } => allow_vec_fma && is_inline_fmaf_call(module, data),
                _ => false,
            })
        };
        if !block_is_readonly(latch) || (!post_test && !block_is_readonly(header)) {
            continue;
        }

        let mut by_pair: std::collections::BTreeMap<(PtrBaseKey, PtrBaseKey), Vec<MultiAccLane>> = std::collections::BTreeMap::new();
        for (pi, (&p, &nv)) in hdr_params.iter().zip(latch_args.iter()).enumerate() {
            if body.value_type(p) != Type::F32 {
                continue;
            }
            if let Some((ka, pa, oa, koa, aa, kb, pb, ob, kob, ab, is_fma)) =
                match_f32_fma_like(module, allow_vec_fma, body, &defined_in, latch, p, nv)
            {
                by_pair.entry((ka, kb)).or_default().push(MultiAccLane {
                    param_idx: pi,
                    next_val: body.resolve(nv),
                    raw_addr_a: pa,
                    raw_off_a: oa,
                    raw_addr_b: pb,
                    raw_off_b: ob,
                    key_off_a: koa,
                    key_off_b: kob,
                    align_a: aa,
                    align_b: ab,
                    is_fma,
                });
            }
        }
        if by_pair.is_empty() {
            continue;
        }

        let mut use_outside_direct = vec![false; body.values.len()];
        let mut loop_other_uses = vec![0u32; body.values.len()];
        for &blk in &body.layout {
            let in_loop = blk == header || blk == latch;
            let insts = &body.blocks[blk].insts;
            let term = body.terminator(blk);
            for &inst in insts {
                let is_loop_term = in_loop && Some(inst) == term;
                if is_loop_term {
                    match body.insts[inst] {
                        InstData::Brif { cond, .. } => {
                            loop_other_uses[body.resolve(cond).index()] += 1;
                        }
                        InstData::Switch { arg, .. } => {
                            loop_other_uses[body.resolve(arg).index()] += 1;
                        }
                        InstData::Jump { .. } => {}
                        _ => {
                            body.for_each_arg(inst, |v| {
                                loop_other_uses[body.resolve(v).index()] += 1;
                            });
                        }
                    }
                    continue;
                }
                body.for_each_arg(inst, |v| {
                    let v = body.resolve(v);
                    if in_loop {
                        loop_other_uses[v.index()] += 1;
                    } else {
                        use_outside_direct[v.index()] = true;
                    }
                });
            }
        }

        let mut groups: Vec<MultiAccGroup> = Vec::new();
        for (_, mut lanes) in by_pair {
            lanes.sort_by_key(|l| (l.key_off_a, l.param_idx));
            let mut idx = 0usize;
            let mut anchor: Option<(Value, i32, i64, Value, i32, i64)> = None;
            while idx + 4 <= lanes.len() {
                let l0 = &lanes[idx];
                let ok_contig = (1..4).all(|m| {
                    lanes[idx + m].is_fma == l0.is_fma
                        && lanes[idx + m].key_off_a == l0.key_off_a.wrapping_add((m as i64) * 4)
                        && lanes[idx + m].key_off_b == l0.key_off_b.wrapping_add((m as i64) * 4)
                });
                if !ok_contig {
                    idx += 1;
                    continue;
                }
                let ok_uses = (0..4).all(|m| {
                    let p = hdr_params[lanes[idx + m].param_idx];
                    let nv = lanes[idx + m].next_val;
                    !use_outside_direct[p.index()]
                        && !use_outside_direct[nv.index()]
                        && loop_other_uses[p.index()] == 1
                        && loop_other_uses[nv.index()] == 0
                });
                if !ok_uses {
                    idx += 1;
                    continue;
                }
                let (addr_a, off_a, addr_b, off_b) = if let Some((aa, oa, koa, ab, ob, kob)) = anchor
                    && let Ok(da) = i32::try_from(l0.key_off_a.wrapping_sub(koa))
                    && let Ok(db) = i32::try_from(l0.key_off_b.wrapping_sub(kob))
                    && let Some(noa) = oa.checked_add(da)
                    && let Some(nob) = ob.checked_add(db)
                {
                    (aa, noa, ab, nob)
                } else {
                    anchor = Some((l0.raw_addr_a, l0.raw_off_a, l0.key_off_a, l0.raw_addr_b, l0.raw_off_b, l0.key_off_b));
                    (l0.raw_addr_a, l0.raw_off_a, l0.raw_addr_b, l0.raw_off_b)
                };
                groups.push(MultiAccGroup {
                    addr_a,
                    addr_b,
                    off_a,
                    off_b,
                    align_a: lanes[idx..idx + 4].iter().map(|l| l.align_a).min().unwrap_or(1),
                    align_b: lanes[idx..idx + 4].iter().map(|l| l.align_b).min().unwrap_or(1),
                    is_fma: l0.is_fma,
                    param_idxs: [
                        lanes[idx].param_idx,
                        lanes[idx + 1].param_idx,
                        lanes[idx + 2].param_idx,
                        lanes[idx + 3].param_idx,
                    ],
                    next_vals: [
                        lanes[idx].next_val,
                        lanes[idx + 1].next_val,
                        lanes[idx + 2].next_val,
                        lanes[idx + 3].next_val,
                    ],
                });
                idx += 4;
            }
        }
        if groups.is_empty() {
            continue;
        }
        touched[header.index()] = true;
        touched[latch.index()] = true;
        plans.push(MultiAccPlan {
            header,
            latch,
            pre,
            entry_call,
            latch_dest,
            groups,
        });
    }

    drop(cfg);
    if plans.is_empty() {
        put_vecopt_scratch(defined_in, touched);
        return false;
    }

    for plan in &plans {
        let old_params = body.blocks[plan.header].params.clone();
        let old_init = body.block_call_args(plan.entry_call).to_vec();
        let old_latch = body.block_call_args(plan.latch_dest).to_vec();
        let mut removed = vec![false; old_params.len()];
        for g in &plan.groups {
            for &pi in &g.param_idxs {
                removed[pi] = true;
            }
        }

        let mut v_params: Vec<Value> = Vec::with_capacity(plan.groups.len());
        for _ in &plan.groups {
            v_params.push(body.append_block_param(plan.header, Type::V128));
        }

        let pre_term = body.blocks[plan.pre].insts.pop().expect("pre terminator");
        let mut v_inits: Vec<Value> = Vec::with_capacity(plan.groups.len());
        for g in &plan.groups {
            let inits = [
                body.resolve(old_init[g.param_idxs[0]]),
                body.resolve(old_init[g.param_idxs[1]]),
                body.resolve(old_init[g.param_idxs[2]]),
                body.resolve(old_init[g.param_idxs[3]]),
            ];
            let all_zero = inits
                .iter()
                .all(|&v| matches!(def_data(body, v), Some(InstData::Fconst { bits: 0, .. })));
            let v_init = if all_zero {
                let c = body.append_inst(plan.pre, InstData::Iconst { ty: Type::V128, imm: 0 }, &[Type::V128]);
                body.inst_results(c)[0]
            } else {
                let s = body.append_inst(
                    plan.pre,
                    InstData::Splat {
                        lanes: Lanes::F32x4,
                        arg: inits[0],
                    },
                    &[Type::V128],
                );
                let mut cur = body.inst_results(s)[0];
                for lane in 1..4u8 {
                    let ins = body.append_inst(
                        plan.pre,
                        InstData::InsertLane {
                            lanes: Lanes::F32x4,
                            lane,
                            args: [cur, inits[lane as usize]],
                        },
                        &[Type::V128],
                    );
                    cur = body.inst_results(ins)[0];
                }
                cur
            };
            v_inits.push(v_init);
        }
        body.blocks[plan.pre].insts.push(pre_term);

        let latch_term = body.blocks[plan.latch].insts.pop().expect("latch terminator");
        let mut va_list: Vec<Value> = Vec::with_capacity(plan.groups.len());
        let mut vb_list: Vec<Value> = Vec::with_capacity(plan.groups.len());
        for g in &plan.groups {
            let la = body.append_inst(
                plan.latch,
                InstData::Load {
                    ty: Type::V128,
                    flags: MemFlags::aligned(g.align_a),
                    offset: g.off_a,
                    addr: g.addr_a,
                },
                &[Type::V128],
            );
            va_list.push(body.inst_results(la)[0]);
        }
        for g in &plan.groups {
            let lb = body.append_inst(
                plan.latch,
                InstData::Load {
                    ty: Type::V128,
                    flags: MemFlags::aligned(g.align_b),
                    offset: g.off_b,
                    addr: g.addr_b,
                },
                &[Type::V128],
            );
            vb_list.push(body.inst_results(lb)[0]);
        }
        let mut v_nexts: Vec<Value> = Vec::with_capacity(plan.groups.len());
        let any_non_fma = plan.groups.iter().any(|g| !g.is_fma);
        let mut vp_list: Vec<Value> = Vec::with_capacity(plan.groups.len());
        if any_non_fma {
            for (gi, g) in plan.groups.iter().enumerate() {
                if !g.is_fma {
                    let mul = body.append_inst(
                        plan.latch,
                        InstData::Vector {
                            op: VectorOp::Mul,
                            lanes: Lanes::F32x4,
                            args: [va_list[gi], vb_list[gi]],
                        },
                        &[Type::V128],
                    );
                    vp_list.push(body.inst_results(mul)[0]);
                } else {
                    vp_list.push(Value(0));
                }
            }
        }
        for (gi, g) in plan.groups.iter().enumerate() {
            if g.is_fma {
                let args = body.make_list(&[va_list[gi], vb_list[gi], v_params[gi]]);
                let fma = body.append_inst(
                    plan.latch,
                    InstData::Arm {
                        op: nanorust_ir::ArmOp::Fmla32,
                        args,
                    },
                    &[Type::V128],
                );
                v_nexts.push(body.inst_results(fma)[0]);
            } else {
                let add = body.append_inst(
                    plan.latch,
                    InstData::Vector {
                        op: VectorOp::Add,
                        lanes: Lanes::F32x4,
                        args: [v_params[gi], vp_list[gi]],
                    },
                    &[Type::V128],
                );
                v_nexts.push(body.inst_results(add)[0]);
            }
        }
        body.blocks[plan.latch].insts.push(latch_term);

        let mut scalar_to_vec: Vec<(Value, Value, u8)> = Vec::new();
        for (gi, g) in plan.groups.iter().enumerate() {
            for m in 0..4usize {
                scalar_to_vec.push((old_params[g.param_idxs[m]], v_params[gi], m as u8));
                scalar_to_vec.push((g.next_vals[m], v_nexts[gi], m as u8));
            }
        }

        let mut exit_calls: Vec<nanorust_ir::BlockCall> = Vec::new();
        for blk in if plan.header == plan.latch {
            vec![plan.header]
        } else {
            vec![plan.header, plan.latch]
        } {
            if let Some(term) = body.terminator(blk) {
                crate::cfg::for_each_successor(body, term, |call| {
                    let target = body.block_call(call).block;
                    if target != plan.header && target != plan.latch && !exit_calls.contains(&call) {
                        exit_calls.push(call);
                    }
                });
            }
        }
        for call in exit_calls {
            let orig_blk = body.block_call(call).block;
            let orig_args = body.block_call_args(call).to_vec();
            let needs_unpack = orig_args
                .iter()
                .any(|&a| scalar_to_vec.iter().any(|&(sv, _, _)| sv == body.resolve(a)));
            if !needs_unpack {
                continue;
            }
            let unpack = body.make_block();
            body.layout.push(unpack);
            let mut unpack_src_args: Vec<Value> = Vec::new();
            let mut unpack_params: Vec<Value> = Vec::new();
            let mut param_for = |body: &mut Body, v: Value| -> Value {
                if let Some(pos) = unpack_src_args.iter().position(|&x| x == v) {
                    unpack_params[pos]
                } else {
                    let p = body.append_block_param(unpack, body.value_type(v));
                    unpack_src_args.push(v);
                    unpack_params.push(p);
                    p
                }
            };
            let mut extracted: Vec<(Value, u8, Value)> = Vec::new();
            let mut new_exit_args: Vec<Value> = Vec::with_capacity(orig_args.len());
            for a in orig_args {
                let ra = body.resolve(a);
                if let Some(&(_, vreg, lane)) = scalar_to_vec.iter().find(|&&(sv, _, _)| sv == ra) {
                    let up = param_for(body, vreg);
                    if let Some(&(_, _, ev)) = extracted.iter().find(|&&(vr, ln, _)| vr == up && ln == lane) {
                        new_exit_args.push(ev);
                    } else {
                        let ex = body.append_inst(
                            unpack,
                            InstData::ExtractLane {
                                lanes: Lanes::F32x4,
                                lane,
                                arg: up,
                            },
                            &[Type::F32],
                        );
                        let ev = body.inst_results(ex)[0];
                        extracted.push((up, lane, ev));
                        new_exit_args.push(ev);
                    }
                } else {
                    let def_b = defined_in.get(ra.index()).copied().unwrap_or(u32::MAX);
                    if def_b == plan.header.0 || def_b == plan.latch.0 {
                        new_exit_args.push(param_for(body, ra));
                    } else {
                        new_exit_args.push(a);
                    }
                }
            }
            let to_orig = body.make_block_call(orig_blk, &new_exit_args);
            body.append_inst(unpack, InstData::Jump { dest: to_orig }, &[]);
            crate::util::set_call(body, call, unpack, &unpack_src_args);
        }

        let mut new_params: Vec<Value> = Vec::new();
        let mut new_init: Vec<Value> = Vec::new();
        let mut new_latch: Vec<Value> = Vec::new();
        for i in 0..old_params.len() {
            if !removed[i] {
                new_params.push(old_params[i]);
                new_init.push(old_init[i]);
                new_latch.push(old_latch[i]);
            }
        }
        new_params.extend_from_slice(&v_params);
        new_init.extend_from_slice(&v_inits);
        new_latch.extend_from_slice(&v_nexts);
        body.blocks[plan.header].params = new_params;
        for (idx, &p) in body.blocks[plan.header].params.iter().enumerate() {
            body.values[p].def = nanorust_ir::ValueDef::Param(plan.header, idx as u32);
        }
        crate::util::set_call(body, plan.entry_call, plan.header, &new_init);
        crate::util::set_call(body, plan.latch_dest, plan.header, &new_latch);
        let dead_next: Vec<Value> = plan.groups.iter().flat_map(|g| g.next_vals).collect();
        let mut latch_insts = std::mem::take(&mut body.blocks[plan.latch].insts);
        latch_insts.retain(|&inst| !body.inst_results(inst).iter().any(|r| dead_next.contains(r)));
        body.blocks[plan.latch].insts = latch_insts;
        for i in 0..old_params.len() {
            if removed[i] {
                body.values[old_params[i]].def = nanorust_ir::ValueDef::Unused;
            }
        }
    }
    put_vecopt_scratch(defined_in, touched);
    crate::dce::run(body);

    true
}

fn eval_byte_pred_dag(body: &Body, defined_in: &[u32], blk: Block, byte_val: Value, root: Value) -> Option<[bool; 256]> {
    let mut order: Vec<Inst> = Vec::new();
    let mut visited: Vec<Inst> = Vec::new();
    let mut stack: Vec<(Value, bool)> = vec![(body.resolve(root), false)];
    while let Some((v, post)) = stack.pop() {
        let v = body.resolve(v);
        if v == byte_val || defined_in.get(v.index()).copied() != Some(blk.0) {
            if v != byte_val && iconst_of(body, v).is_none() {
                return None;
            }
            continue;
        }
        let nanorust_ir::ValueDef::Result(inst, 0) = body.values[v].def else {
            return None;
        };
        if post {
            if !order.contains(&inst) {
                order.push(inst);
            }
            continue;
        }
        if visited.contains(&inst) {
            continue;
        }
        if visited.len() >= 32 {
            return None;
        }
        visited.push(inst);
        stack.push((v, true));
        match body.insts[inst] {
            InstData::Iconst { .. } => {}
            InstData::Binary { op, args } => {
                if !matches!(
                    op,
                    BinaryOp::Iadd
                        | BinaryOp::Isub
                        | BinaryOp::Band
                        | BinaryOp::Bor
                        | BinaryOp::Bxor
                        | BinaryOp::Ishl
                        | BinaryOp::Ushr
                        | BinaryOp::Sshr
                ) {
                    return None;
                }
                stack.push((args[0], false));
                stack.push((args[1], false));
            }
            InstData::Unary {
                op: nanorust_ir::UnaryOp::Bnot,
                arg,
            } => {
                stack.push((arg, false));
            }
            InstData::Cast {
                op: nanorust_ir::CastOp::Zext | nanorust_ir::CastOp::Sext | nanorust_ir::CastOp::Trunc,
                arg,
                ..
            } => {
                stack.push((arg, false));
            }
            InstData::Icmp { args, .. } => {
                stack.push((args[0], false));
                stack.push((args[1], false));
            }
            InstData::Select { args } => {
                stack.push((args[0], false));
                stack.push((args[1], false));
                stack.push((args[2], false));
            }
            _ => return None,
        }
    }
    if order.is_empty() {
        return None;
    }
    let mut vals: Vec<(Value, u128)> = Vec::with_capacity(order.len() + 1);
    let mut table = [false; 256];
    let root_r = body.resolve(root);
    for b in 0..=255u8 {
        vals.clear();
        vals.push((byte_val, u128::from(b)));
        let lookup = |vals: &[(Value, u128)], v: Value| -> Option<u128> {
            let rv = body.resolve(v);
            if let Some(&(_, x)) = vals.iter().find(|&&(k, _)| k == rv) {
                return Some(x);
            }
            iconst_of(body, rv)
        };
        for &inst in &order {
            let res_v = body.inst_results(inst)[0];
            let res_ty = body.value_type(res_v);
            let mask = res_ty.mask();
            let bits = res_ty.bits();
            let out = match body.insts[inst] {
                InstData::Iconst { imm, .. } => imm & mask,
                InstData::Binary { op, args } => {
                    let a = lookup(&vals, args[0])? & mask;
                    let c = lookup(&vals, args[1])? & mask;
                    let sh = (c as u32) & (bits - 1);
                    match op {
                        BinaryOp::Iadd => a.wrapping_add(c) & mask,
                        BinaryOp::Isub => a.wrapping_sub(c) & mask,
                        BinaryOp::Band => (a & c) & mask,
                        BinaryOp::Bor => (a | c) & mask,
                        BinaryOp::Bxor => (a ^ c) & mask,
                        BinaryOp::Ishl => (a << sh) & mask,
                        BinaryOp::Ushr => (a >> sh) & mask,
                        BinaryOp::Sshr => {
                            let sa = res_ty.sign_extend(a);
                            ((sa >> sh) as u128) & mask
                        }
                        _ => return None,
                    }
                }
                InstData::Unary {
                    op: nanorust_ir::UnaryOp::Bnot,
                    arg,
                } => (!lookup(&vals, arg)?) & mask,
                InstData::Cast { op, to, arg } => {
                    let src_ty = body.value_type(arg);
                    let av = lookup(&vals, arg)? & src_ty.mask();
                    match op {
                        nanorust_ir::CastOp::Zext | nanorust_ir::CastOp::Trunc => av & to.mask(),
                        nanorust_ir::CastOp::Sext => (src_ty.sign_extend(av) as u128) & to.mask(),
                        _ => return None,
                    }
                }
                InstData::Icmp { cond, args } => {
                    let cmp_ty = body.value_type(args[0]);
                    let cm = cmp_ty.mask();
                    let a = lookup(&vals, args[0])? & cm;
                    let c = lookup(&vals, args[1])? & cm;
                    let sa = cmp_ty.sign_extend(a);
                    let sc = cmp_ty.sign_extend(c);
                    let hit = match cond {
                        nanorust_ir::IntCC::Eq => a == c,
                        nanorust_ir::IntCC::Ne => a != c,
                        nanorust_ir::IntCC::Ult => a < c,
                        nanorust_ir::IntCC::Ule => a <= c,
                        nanorust_ir::IntCC::Ugt => a > c,
                        nanorust_ir::IntCC::Uge => a >= c,
                        nanorust_ir::IntCC::Slt => sa < sc,
                        nanorust_ir::IntCC::Sle => sa <= sc,
                        nanorust_ir::IntCC::Sgt => sa > sc,
                        nanorust_ir::IntCC::Sge => sa >= sc,
                    };
                    u128::from(hit)
                }
                InstData::Select { args } => {
                    let cond = lookup(&vals, args[0])? & 1;
                    if cond != 0 {
                        lookup(&vals, args[1])? & mask
                    } else {
                        lookup(&vals, args[2])? & mask
                    }
                }
                _ => return None,
            };
            vals.push((res_v, out));
        }
        let final_v = lookup(&vals, root_r)?;
        if final_v > 1 {
            return None;
        }
        table[usize::from(b)] = final_v == 1;
    }
    Some(table)
}

enum ByteSetStrategy {
    EqBytes(Vec<u8>),
    NibbleLut { lo_lut: [u8; 16], hi_lut: [u8; 16] },
}

fn build_byte_set_strategy(set: &[bool; 256], allow_pshufb: bool) -> Option<ByteSetStrategy> {
    let mut bytes: Vec<u8> = Vec::new();
    for (i, &hit) in set.iter().enumerate() {
        if hit {
            bytes.push(i as u8);
        }
    }
    if bytes.is_empty() || bytes.len() == 256 {
        return None;
    }
    if bytes.len() <= 4 {
        return Some(ByteSetStrategy::EqBytes(bytes));
    }
    if !allow_pshufb {
        return None;
    }
    let mut row_masks = [0u16; 16];
    for &b in &bytes {
        let hi = usize::from(b >> 4);
        let lo = usize::from(b & 0x0f);
        row_masks[hi] |= 1u16 << lo;
    }
    let mut classes: Vec<u16> = Vec::new();
    for &rm in &row_masks {
        if rm != 0 && !classes.contains(&rm) {
            classes.push(rm);
        }
    }
    if classes.is_empty() || classes.len() > 8 {
        return None;
    }
    let mut lo_lut = [0u8; 16];
    let mut hi_lut = [0u8; 16];
    for (hi, &rm) in row_masks.iter().enumerate() {
        if rm != 0 {
            let c = classes.iter().position(|&x| x == rm).expect("class exists");
            hi_lut[hi] = 1u8 << (c as u8);
        }
    }
    for (c, &rm) in classes.iter().enumerate() {
        for (lo, slot) in lo_lut.iter_mut().enumerate() {
            if (rm >> lo) & 1 != 0 {
                *slot |= 1u8 << (c as u8);
            }
        }
    }
    Some(ByteSetStrategy::NibbleLut { lo_lut, hi_lut })
}

#[derive(Clone, PartialEq, Eq)]
enum ByteClassPostExit {
    Jump {
        block: Block,
        acc_idx: usize,
        template_args: Vec<Value>,
    },
    Return,
}

struct ByteClassCountPlan {
    header: Block,
    entry_call: nanorust_ir::BlockCall,
    iv_pos: usize,
    acc_pos: usize,
    iv_ty: Type,
    acc_ty: Type,
    limit: Value,
    base_ptr: Option<Value>,
    load_offset: i32,
    strategy: ByteSetStrategy,
    post_exit: Option<ByteClassPostExit>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ByteCfgSym {
    Const(u128),
    Iv,
    IvPlus1,
    Acc,
    AccPlus1,
}

type ByteCfgMatch = ([bool; 256], Vec<Block>, Value, Option<ByteClassPostExit>);

#[allow(clippy::too_many_arguments)]
fn eval_byte_pred_cfg(
    body: &Body,
    cfg: &crate::cfg::Cfg,
    defined_in: &[u32],
    header: Block,
    body_blk: Block,
    iv: Value,
    acc: Value,
    iv_pos: usize,
    acc_pos: usize,
    loaded_byte: Value,
    pre_limit: Option<Value>,
) -> Option<ByteCfgMatch> {
    use nanorust_ir::{CastOp, IntCC, UnaryOp};
    let mut visited_blocks: Vec<Block> = Vec::new();
    let mut byte_set = [false; 256];
    let mut inferred_limit: Option<Value> = pre_limit;
    let mut inferred_post_exit: Option<ByteClassPostExit> = None;
    let is_post_test = pre_limit.is_none();

    let lookup_sym = |v: Value, env: &[(Value, ByteCfgSym)]| -> Option<ByteCfgSym> {
        let rv = body.resolve(v);
        if rv == iv {
            return Some(ByteCfgSym::Iv);
        }
        if rv == acc {
            return Some(ByteCfgSym::Acc);
        }
        if let Some(&(_, sym)) = env.iter().rev().find(|&&(k, _)| k == rv) {
            return Some(sym);
        }
        iconst_of(body, rv).map(ByteCfgSym::Const)
    };

    let eval_inst_sym =
        |inst: Inst, env: &[(Value, ByteCfgSym)]| -> Option<ByteCfgSym> {
            let data = body.insts[inst];
            let res_ty = body.value_type(body.inst_results(inst)[0]);
            let mask = res_ty.mask();
            match data {
                InstData::Iconst { imm, .. } => Some(ByteCfgSym::Const(imm & mask)),
                InstData::Binary { op, args: [a, b] } => {
                    let sa = lookup_sym(a, env)?;
                    let sb = lookup_sym(b, env)?;
                    match (op, sa, sb) {
                        (BinaryOp::Iadd, ByteCfgSym::Iv, ByteCfgSym::Const(1)) | (BinaryOp::Iadd, ByteCfgSym::Const(1), ByteCfgSym::Iv) => {
                            Some(ByteCfgSym::IvPlus1)
                        }
                        (BinaryOp::Iadd, ByteCfgSym::Acc, ByteCfgSym::Const(1))
                        | (BinaryOp::Iadd, ByteCfgSym::Const(1), ByteCfgSym::Acc) => Some(ByteCfgSym::AccPlus1),
                        (BinaryOp::Iadd, ByteCfgSym::Acc, ByteCfgSym::Const(0))
                        | (BinaryOp::Iadd, ByteCfgSym::Const(0), ByteCfgSym::Acc) => Some(ByteCfgSym::Acc),
                        (_, ByteCfgSym::Const(va), ByteCfgSym::Const(vb)) => {
                            let bits = res_ty.bits();
                            let out = match op {
                                BinaryOp::Iadd => va.wrapping_add(vb) & mask,
                                BinaryOp::Isub => va.wrapping_sub(vb) & mask,
                                BinaryOp::Imul => va.wrapping_mul(vb) & mask,
                                BinaryOp::Band => (va & vb) & mask,
                                BinaryOp::Bor => (va | vb) & mask,
                                BinaryOp::Bxor => (va ^ vb) & mask,
                                BinaryOp::Ishl => (va.wrapping_shl((vb as u32) & (bits - 1))) & mask,
                                BinaryOp::Ushr => ((va & mask).wrapping_shr((vb as u32) & (bits - 1))) & mask,
                                BinaryOp::Sshr => {
                                    let shift = (vb as u32) & (bits - 1);
                                    let sa_i = res_ty.sign_extend(va);
                                    (sa_i.wrapping_shr(shift) as u128) & mask
                                }
                                _ => return None,
                            };
                            Some(ByteCfgSym::Const(out))
                        }
                        _ => None,
                    }
                }
                InstData::Unary { op: UnaryOp::Bnot, arg } => match lookup_sym(arg, env)? {
                    ByteCfgSym::Const(v) => Some(ByteCfgSym::Const((!v) & mask)),
                    _ => None,
                },
                InstData::Cast { op, to, arg } => {
                    let s = lookup_sym(arg, env)?;
                    let from_ty = body.value_type(arg);
                    match (op, s) {
                        (CastOp::Bitcast, other) if from_ty.bytes() == to.bytes() => Some(other),
                        (CastOp::Zext | CastOp::Trunc | CastOp::Bitcast, ByteCfgSym::Const(v)) => {
                            Some(ByteCfgSym::Const(v & from_ty.mask() & to.mask()))
                        }
                        (CastOp::Sext, ByteCfgSym::Const(v)) => Some(ByteCfgSym::Const((from_ty.sign_extend(v) as u128) & to.mask())),
                        _ => None,
                    }
                }
                InstData::Icmp { cond, args: [a, b] } => {
                    if let (ByteCfgSym::Const(va), ByteCfgSym::Const(vb)) = (lookup_sym(a, env)?, lookup_sym(b, env)?) {
                        let cmp_ty = body.value_type(a);
                        let r = crate::fold::eval_icmp(cmp_ty, cond, va, vb);
                        Some(ByteCfgSym::Const(u128::from(r)))
                    } else {
                        None
                    }
                }
                InstData::Select { args: [c, t, f] } => match lookup_sym(c, env)? {
                    ByteCfgSym::Const(cv) => {
                        if cv != 0 {
                            lookup_sym(t, env)
                        } else {
                            lookup_sym(f, env)
                        }
                    }
                    _ => None,
                },
                _ => None,
            }
        };

    let mut env: Vec<(Value, ByteCfgSym)> = Vec::with_capacity(64);
    for b in 0..=255u8 {
        env.clear();
        env.push((loaded_byte, ByteCfgSym::Const(u128::from(b))));
        let mut cur = body_blk;
        let mut steps = 0usize;
        let hit = loop {
            steps += 1;
            if steps > 32 {
                return None;
            }
            if !visited_blocks.contains(&cur) {
                if visited_blocks.len() >= 24 {
                    return None;
                }
                if cur != body_blk && (body.blocks[cur].catch || body.blocks[cur].cold) {
                    return None;
                }
                visited_blocks.push(cur);
            }
            let insts = &body.blocks[cur].insts;
            if insts.is_empty() || insts.len() > 48 {
                return None;
            }
            for &inst in &insts[..insts.len() - 1] {
                let data = body.insts[inst];
                if cur == body_blk && body.inst_results(inst).first().copied() == Some(loaded_byte) {
                    continue;
                }
                if matches!(data, InstData::Load { .. }) {
                    return None;
                }
                if !crate::util::is_pure(&data) {
                    return None;
                }
                if body.inst_results(inst).len() != 1 {
                    return None;
                }
                let res = body.inst_results(inst)[0];
                if let Some(sym) = eval_inst_sym(inst, &env) {
                    env.push((res, sym));
                }
            }
            let term = insts[insts.len() - 1];
            let next_call: nanorust_ir::BlockCall = match body.insts[term] {
                InstData::Jump { dest } => dest,
                InstData::Switch { arg, table } => {
                    let ByteCfgSym::Const(v) = lookup_sym(arg, &env)? else {
                        return None;
                    };
                    let jt = &body.jump_tables[table];
                    jt.cases
                        .iter()
                        .find_map(|&(c, call)| (c == v).then_some(call))
                        .unwrap_or(jt.default)
                }
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    if let Some(ByteCfgSym::Const(cv)) = lookup_sym(cond, &env) {
                        if cv != 0 { then_dest } else { else_dest }
                    } else if is_post_test {
                        let Some(InstData::Icmp { cond: cc, args: [ca, cb] }) = def_data(body, cond) else {
                            return None;
                        };
                        let (enter_on_true, cont_call, exit_call) =
                            if body.block_call(then_dest).block == header && body.block_call(else_dest).block != header {
                                (true, then_dest, else_dest)
                            } else if body.block_call(else_dest).block == header && body.block_call(then_dest).block != header {
                                (false, else_dest, then_dest)
                            } else {
                                return None;
                            };
                        let enter_cc = if enter_on_true { cc } else { invert_vec_cc(cc) };
                        let sa = lookup_sym(ca, &env);
                        let sb = lookup_sym(cb, &env);
                        let lim = match enter_cc {
                            IntCC::Ult if sa == Some(ByteCfgSym::IvPlus1) => body.resolve(cb),
                            IntCC::Ugt if sb == Some(ByteCfgSym::IvPlus1) => body.resolve(ca),
                            IntCC::Ne if sa == Some(ByteCfgSym::IvPlus1) => body.resolve(cb),
                            IntCC::Ne if sb == Some(ByteCfgSym::IvPlus1) => body.resolve(ca),
                            _ => return None,
                        };
                        let lim_blk = defined_in.get(lim.index()).copied().unwrap_or(u32::MAX);
                        if lim_blk != u32::MAX && (!cfg.dominates(Block(lim_blk), header) || lim_blk == header.0) {
                            return None;
                        }
                        if let Some(prev) = inferred_limit {
                            if prev != lim {
                                return None;
                            }
                        } else {
                            inferred_limit = Some(lim);
                        }
                        let cargs = body.block_call_args(cont_call);
                        if cargs.len() != 2 || lookup_sym(cargs[iv_pos], &env) != Some(ByteCfgSym::IvPlus1) {
                            return None;
                        }
                        let acc_sym = lookup_sym(cargs[acc_pos], &env)?;
                        let hit_val = match acc_sym {
                            ByteCfgSym::Acc => false,
                            ByteCfgSym::AccPlus1 => true,
                            _ => return None,
                        };
                        let exit_bc = body.block_call(exit_call);
                        let eargs = body.list(exit_bc.args);
                        let post_exit = if !eargs.is_empty() {
                            let mut acc_idx = None;
                            for (ei, &ea) in eargs.iter().enumerate() {
                                if lookup_sym(ea, &env) == Some(acc_sym) {
                                    if acc_idx.is_some() {
                                        return None;
                                    }
                                    acc_idx = Some(ei);
                                } else {
                                    let r = body.resolve(ea);
                                    let db = defined_in.get(r.index()).copied().unwrap_or(u32::MAX);
                                    if db != u32::MAX && (!cfg.dominates(Block(db), header) || db == header.0) {
                                        return None;
                                    }
                                }
                            }
                            ByteClassPostExit::Jump {
                                block: exit_bc.block,
                                acc_idx: acc_idx?,
                                template_args: eargs.to_vec(),
                            }
                        } else {
                            let eb_insts = &body.blocks[exit_bc.block].insts;
                            if eb_insts.len() == 1
                                && let InstData::Return { args } = body.insts[eb_insts[0]]
                                && body.list(args).len() == 1
                                && lookup_sym(body.list(args)[0], &env) == Some(acc_sym)
                            {
                                ByteClassPostExit::Return
                            } else {
                                return None;
                            }
                        };
                        if let Some(ref prev) = inferred_post_exit {
                            if prev != &post_exit {
                                return None;
                            }
                        } else {
                            inferred_post_exit = Some(post_exit);
                        }
                        break hit_val;
                    } else {
                        return None;
                    }
                }
                _ => return None,
            };
            let bc = body.block_call(next_call);
            if bc.block == header {
                if is_post_test {
                    return None;
                }
                let cargs = body.list(bc.args);
                if cargs.len() != 2 || lookup_sym(cargs[iv_pos], &env) != Some(ByteCfgSym::IvPlus1) {
                    return None;
                }
                match lookup_sym(cargs[acc_pos], &env)? {
                    ByteCfgSym::Acc => break false,
                    ByteCfgSym::AccPlus1 => break true,
                    _ => return None,
                }
            }
            if !cfg.dominates(header, bc.block) {
                return None;
            }
            let next_params = &body.blocks[bc.block].params;
            let next_args = body.list(bc.args);
            if next_params.len() != next_args.len() {
                return None;
            }
            let mut bound: Vec<(Value, ByteCfgSym)> = Vec::with_capacity(next_params.len());
            for (&p, &a) in next_params.iter().zip(next_args.iter()) {
                bound.push((p, lookup_sym(a, &env)?));
            }
            env.extend(bound);
            cur = bc.block;
        };
        byte_set[b as usize] = hit;
    }
    let lim = inferred_limit?;
    Some((byte_set, visited_blocks, lim, inferred_post_exit))
}

#[allow(clippy::too_many_arguments)]
fn emit_byte_class_chunk32(
    body: &mut Body,
    blk: Block,
    ptr: Value,
    off: i32,
    strategy: &ByteSetStrategy,
    consts: &[Value],
    acc: Value,
    acc_ty: Type,
) -> Value {
    let l0 = body.append_inst(
        blk,
        InstData::Load {
            ty: Type::V128,
            flags: MemFlags::aligned(1),
            offset: off,
            addr: ptr,
        },
        &[Type::V128],
    );
    let v0 = body.inst_results(l0)[0];
    let l1 = body.append_inst(
        blk,
        InstData::Load {
            ty: Type::V128,
            flags: MemFlags::aligned(1),
            offset: off + 16,
            addr: ptr,
        },
        &[Type::V128],
    );
    let v1 = body.inst_results(l1)[0];
    let (m0, m1, invert_mask) = match strategy {
        ByteSetStrategy::EqBytes(_) => {
            let mut c0 = Value(0);
            let mut c1 = Value(0);
            for (ci, &kv) in consts.iter().enumerate() {
                let e0 = body.append_inst(
                    blk,
                    InstData::Vector {
                        op: VectorOp::CmpEq,
                        lanes: Lanes::I8x16,
                        args: [v0, kv],
                    },
                    &[Type::V128],
                );
                let e1 = body.append_inst(
                    blk,
                    InstData::Vector {
                        op: VectorOp::CmpEq,
                        lanes: Lanes::I8x16,
                        args: [v1, kv],
                    },
                    &[Type::V128],
                );
                let ev0 = body.inst_results(e0)[0];
                let ev1 = body.inst_results(e1)[0];
                if ci == 0 {
                    c0 = ev0;
                    c1 = ev1;
                } else {
                    let o0 = body.append_inst(
                        blk,
                        InstData::Vector {
                            op: VectorOp::Or,
                            lanes: Lanes::I8x16,
                            args: [c0, ev0],
                        },
                        &[Type::V128],
                    );
                    let o1 = body.append_inst(
                        blk,
                        InstData::Vector {
                            op: VectorOp::Or,
                            lanes: Lanes::I8x16,
                            args: [c1, ev1],
                        },
                        &[Type::V128],
                    );
                    c0 = body.inst_results(o0)[0];
                    c1 = body.inst_results(o1)[0];
                }
            }
            let mm0 = body.append_inst(
                blk,
                InstData::Movemask {
                    lanes: Lanes::I8x16,
                    arg: c0,
                },
                &[Type::I32],
            );
            let mm1 = body.append_inst(
                blk,
                InstData::Movemask {
                    lanes: Lanes::I8x16,
                    arg: c1,
                },
                &[Type::I32],
            );
            (body.inst_results(mm0)[0], body.inst_results(mm1)[0], false)
        }
        ByteSetStrategy::NibbleLut { .. } => {
            let v_lo_lut = consts[0];
            let v_hi_lut = consts[1];
            let v_mask0f = consts[2];
            let v_zero = consts[3];
            let k4 = consts[4];
            let lo0 = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::And,
                    lanes: Lanes::I8x16,
                    args: [v0, v_mask0f],
                },
                &[Type::V128],
            );
            let lo1 = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::And,
                    lanes: Lanes::I8x16,
                    args: [v1, v_mask0f],
                },
                &[Type::V128],
            );
            let sh0 = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: nanorust_ir::VectorShiftOp::ShrU,
                    lanes: Lanes::I16x8,
                    args: [v0, k4],
                },
                &[Type::V128],
            );
            let sh1 = body.append_inst(
                blk,
                InstData::VectorShift {
                    op: nanorust_ir::VectorShiftOp::ShrU,
                    lanes: Lanes::I16x8,
                    args: [v1, k4],
                },
                &[Type::V128],
            );
            let hi0 = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::And,
                    lanes: Lanes::I8x16,
                    args: [body.inst_results(sh0)[0], v_mask0f],
                },
                &[Type::V128],
            );
            let hi1 = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::And,
                    lanes: Lanes::I8x16,
                    args: [body.inst_results(sh1)[0], v_mask0f],
                },
                &[Type::V128],
            );
            let lo0_v = body.inst_results(lo0)[0];
            let lo1_v = body.inst_results(lo1)[0];
            let hi0_v = body.inst_results(hi0)[0];
            let hi1_v = body.inst_results(hi1)[0];
            let ml0_args = body.make_list(&[v_lo_lut, lo0_v]);
            let ml0 = body.append_inst(
                blk,
                InstData::X86 {
                    op: nanorust_ir::X86Op::Pshufb,
                    imm: 0,
                    args: ml0_args,
                },
                &[Type::V128],
            );
            let ml1_args = body.make_list(&[v_lo_lut, lo1_v]);
            let ml1 = body.append_inst(
                blk,
                InstData::X86 {
                    op: nanorust_ir::X86Op::Pshufb,
                    imm: 0,
                    args: ml1_args,
                },
                &[Type::V128],
            );
            let mh0_args = body.make_list(&[v_hi_lut, hi0_v]);
            let mh0 = body.append_inst(
                blk,
                InstData::X86 {
                    op: nanorust_ir::X86Op::Pshufb,
                    imm: 0,
                    args: mh0_args,
                },
                &[Type::V128],
            );
            let mh1_args = body.make_list(&[v_hi_lut, hi1_v]);
            let mh1 = body.append_inst(
                blk,
                InstData::X86 {
                    op: nanorust_ir::X86Op::Pshufb,
                    imm: 0,
                    args: mh1_args,
                },
                &[Type::V128],
            );
            let and0 = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::And,
                    lanes: Lanes::I8x16,
                    args: [body.inst_results(ml0)[0], body.inst_results(mh0)[0]],
                },
                &[Type::V128],
            );
            let and1 = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::And,
                    lanes: Lanes::I8x16,
                    args: [body.inst_results(ml1)[0], body.inst_results(mh1)[0]],
                },
                &[Type::V128],
            );
            let eq0 = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [body.inst_results(and0)[0], v_zero],
                },
                &[Type::V128],
            );
            let eq1 = body.append_inst(
                blk,
                InstData::Vector {
                    op: VectorOp::CmpEq,
                    lanes: Lanes::I8x16,
                    args: [body.inst_results(and1)[0], v_zero],
                },
                &[Type::V128],
            );
            let mm0 = body.append_inst(
                blk,
                InstData::Movemask {
                    lanes: Lanes::I8x16,
                    arg: body.inst_results(eq0)[0],
                },
                &[Type::I32],
            );
            let mm1 = body.append_inst(
                blk,
                InstData::Movemask {
                    lanes: Lanes::I8x16,
                    arg: body.inst_results(eq1)[0],
                },
                &[Type::I32],
            );
            (body.inst_results(mm0)[0], body.inst_results(mm1)[0], true)
        }
    };
    let k16 = body.append_inst(blk, InstData::Iconst { ty: Type::I32, imm: 16 }, &[Type::I32]);
    let hi_sh = body.append_inst(
        blk,
        InstData::Binary {
            op: BinaryOp::Ishl,
            args: [m1, body.inst_results(k16)[0]],
        },
        &[Type::I32],
    );
    let mask32 = body.append_inst(
        blk,
        InstData::Binary {
            op: BinaryOp::Bor,
            args: [m0, body.inst_results(hi_sh)[0]],
        },
        &[Type::I32],
    );
    let mask32 = body.inst_results(mask32)[0];
    let active_mask = if invert_mask {
        let not_m = body.append_inst(
            blk,
            InstData::Unary {
                op: nanorust_ir::UnaryOp::Bnot,
                arg: mask32,
            },
            &[Type::I32],
        );
        body.inst_results(not_m)[0]
    } else {
        mask32
    };
    let pop = body.append_inst(
        blk,
        InstData::Unary {
            op: nanorust_ir::UnaryOp::Popcnt,
            arg: active_mask,
        },
        &[Type::I32],
    );
    let pop = body.inst_results(pop)[0];
    let pop_ext = if acc_ty == Type::I32 {
        pop
    } else {
        let z = body.append_inst(
            blk,
            InstData::Cast {
                op: nanorust_ir::CastOp::Zext,
                to: acc_ty,
                arg: pop,
            },
            &[acc_ty],
        );
        body.inst_results(z)[0]
    };
    let next_acc = body.append_inst(
        blk,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [acc, pop_ext],
        },
        &[acc_ty],
    );
    body.inst_results(next_acc)[0]
}

fn vectorize_byte_class_count_loops(body: &mut Body, target_features: u64) -> bool {
    use nanorust_ir::IntCC;
    if !body.values.iter().any(|v| v.ty == Type::I8) {
        return false;
    }
    let allow_pshufb = (target_features & (nanorust_ir::features::SSSE3 | nanorust_ir::features::NEON)) != 0;
    let cfg = crate::cfg::borrow_cfg(body);
    let mut defined_in = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().defined_in));
    let mut touched = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().touched));
    fill_defined_in(body, &mut defined_in);
    touched.clear();
    touched.resize(body.blocks.len(), false);

    let mut plans: Vec<ByteClassCountPlan> = Vec::new();

    for &header in &cfg.rpo {
        if plans.len() >= VEC_LOOPS_MAX || touched[header.index()] {
            continue;
        }
        if body.blocks[header].catch || body.blocks[header].cold {
            continue;
        }
        let hdr_params = &body.blocks[header].params;
        if hdr_params.len() != 2 {
            continue;
        }
        let preds = cfg.preds(header);
        if preds.len() < 2 || preds.len() > 16 {
            continue;
        }
        let mut pre_list: Vec<Block> = Vec::new();
        let mut latch_list: Vec<Block> = Vec::new();
        for &p in preds {
            if cfg.dominates(header, p) {
                latch_list.push(p);
            } else {
                pre_list.push(p);
            }
        }
        if pre_list.len() != 1 || latch_list.is_empty() {
            continue;
        }
        let pre = pre_list[0];
        let Some(pre_term) = body.terminator(pre) else {
            continue;
        };
        if matches!(body.insts[pre_term], InstData::Invoke { .. }) {
            continue;
        }
        let mut entry_call = None;
        let mut entry_count = 0usize;
        crate::cfg::for_each_successor(body, pre_term, |call| {
            if body.block_call(call).block == header {
                entry_call = Some(call);
                entry_count += 1;
            }
        });
        let (Some(entry_call), 1) = (entry_call, entry_count) else {
            continue;
        };
        let Some(hdr_term) = body.terminator(header) else {
            continue;
        };
        let mut pre_limit: Option<Value> = None;
        let mut iv_pos_opt: Option<usize> = None;
        let mut body_blk = header;
        if let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[hdr_term]
            && let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond)
        {
            let tb = body.block_call(then_dest).block;
            let eb = body.block_call(else_dest).block;
            let pre_body = if !(latch_list.len() == 1 && latch_list[0] == header)
                && cfg.dominates(header, tb)
                && latch_list.iter().all(|&l| cfg.dominates(tb, l))
                && eb != header
            {
                Some((true, tb))
            } else if !(latch_list.len() == 1 && latch_list[0] == header)
                && cfg.dominates(header, eb)
                && latch_list.iter().all(|&l| cfg.dominates(eb, l))
                && tb != header
            {
                Some((false, eb))
            } else {
                None
            };
            if let Some((enter_on_true, candidate_body)) = pre_body
                && candidate_body != header
                && body.blocks[candidate_body].params.is_empty()
                && cfg.preds(candidate_body) == [header]
            {
                let enter_cc = if enter_on_true { cc } else { invert_vec_cc(cc) };
                let parsed = match enter_cc {
                    IntCC::Ult => hdr_params
                        .iter()
                        .position(|&p| p == body.resolve(args[0]))
                        .map(|pos| (pos, body.resolve(args[1]))),
                    IntCC::Ugt => hdr_params
                        .iter()
                        .position(|&p| p == body.resolve(args[1]))
                        .map(|pos| (pos, body.resolve(args[0]))),
                    IntCC::Ne => hdr_params
                        .iter()
                        .position(|&p| p == body.resolve(args[0]))
                        .map(|pos| (pos, body.resolve(args[1])))
                        .or_else(|| {
                            hdr_params
                                .iter()
                                .position(|&p| p == body.resolve(args[1]))
                                .map(|pos| (pos, body.resolve(args[0])))
                        }),
                    _ => None,
                };
                if let Some((pos, lim)) = parsed {
                    let lim_blk = defined_in.get(lim.index()).copied().unwrap_or(u32::MAX);
                    if lim_blk != header.0
                        && lim_blk != candidate_body.0
                        && !latch_list.iter().any(|&l| lim_blk == l.0)
                        && (lim_blk == u32::MAX || cfg.dominates(Block(lim_blk), header))
                    {
                        iv_pos_opt = Some(pos);
                        pre_limit = Some(lim);
                        body_blk = candidate_body;
                    }
                }
            }
        }

        let body_insts = &body.blocks[body_blk].insts;
        if body_insts.is_empty() || body_insts.len() > 48 {
            continue;
        }
        let mut load_found: Option<(Value, Value, i32)> = None;
        let mut side_effect = false;
        for &inst in &body_insts[..body_insts.len() - 1] {
            match body.insts[inst] {
                InstData::Load {
                    ty: Type::I8,
                    flags,
                    offset,
                    addr,
                } if !flags.volatile => {
                    if load_found.is_some() {
                        side_effect = true;
                        break;
                    }
                    load_found = Some((body.inst_results(inst)[0], body.resolve(addr), offset));
                }
                data if crate::util::is_pure(&data) => {}
                _ => {
                    side_effect = true;
                    break;
                }
            }
        }
        if side_effect {
            continue;
        }
        let Some((loaded_byte, load_addr, load_offset)) = load_found else {
            continue;
        };
        if load_offset.checked_add(48).is_none() {
            continue;
        }
        let (iv_pos, base_ptr) = if let Some(pos) = iv_pos_opt {
            let iv = hdr_params[pos];
            let iv_ty = body.value_type(iv);
            if !matches!(iv_ty, Type::Ptr | Type::I64 | Type::I32) {
                continue;
            }
            let bp = if iv_ty == Type::Ptr {
                if load_addr != iv {
                    continue;
                }
                None
            } else {
                match match_vec_addr(body, &cfg, &defined_in, header, body_blk, load_addr, iv, iv_ty, 1, 1) {
                    Some(VecAddr::Indexed { base, .. }) => Some(base),
                    _ => continue,
                }
            };
            (pos, bp)
        } else {
            let mut matched_post = None;
            for (pos, &cand_iv) in hdr_params.iter().enumerate().take(2) {
                let cand_ty = body.value_type(cand_iv);
                if cand_ty == Type::Ptr && load_addr == cand_iv {
                    matched_post = Some((pos, None));
                    break;
                }
                if matches!(cand_ty, Type::I64 | Type::I32)
                    && let Some(VecAddr::Indexed { base, .. }) =
                        match_vec_addr(body, &cfg, &defined_in, header, body_blk, load_addr, cand_iv, cand_ty, 1, 1)
                {
                    matched_post = Some((pos, Some(base)));
                    break;
                }
            }
            let Some(found) = matched_post else {
                continue;
            };
            found
        };
        let acc_pos = 1 - iv_pos;
        let iv = hdr_params[iv_pos];
        let acc = hdr_params[acc_pos];
        let iv_ty = body.value_type(iv);
        let acc_ty = body.value_type(acc);
        if !matches!(iv_ty, Type::Ptr | Type::I64 | Type::I32) || !matches!(acc_ty, Type::I32 | Type::I64) {
            continue;
        }

        let is_iv_step1 = |v: Value| -> bool {
            let v = body.resolve(v);
            match def_data(body, v) {
                Some(InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [a, b],
                }) => {
                    let a = body.resolve(a);
                    let b = body.resolve(b);
                    (a == iv && iconst_of(body, b) == Some(1)) || (b == iv && iconst_of(body, a) == Some(1))
                }
                _ => false,
            }
        };
        let is_acc_step1 = |v: Value| -> bool {
            let v = body.resolve(v);
            match def_data(body, v) {
                Some(InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [a, b],
                }) => {
                    let a = body.resolve(a);
                    let b = body.resolve(b);
                    (a == acc && iconst_of(body, b) == Some(1)) || (b == acc && iconst_of(body, a) == Some(1))
                }
                _ => false,
            }
        };

        let body_term = body_insts[body_insts.len() - 1];
        let simple_byte_set: Option<[bool; 256]> = if pre_limit.is_some() && preds.len() <= 3 {
            match body.insts[body_term] {
                InstData::Switch { arg, table } => {
                    let sw_arg = body.resolve(arg);
                    let sw_ok = sw_arg == loaded_byte
                        || matches!(
                            def_data(body, sw_arg),
                            Some(InstData::Cast {
                                op: nanorust_ir::CastOp::Zext,
                                arg: inner,
                                ..
                            }) if body.resolve(inner) == loaded_byte
                        );
                    if !sw_ok {
                        None
                    } else {
                        let jt = &body.jump_tables[table];
                        let resolve_arm = |call: nanorust_ir::BlockCall| -> Option<bool> {
                            let bc = body.block_call(call);
                            if bc.block == header {
                                let cargs = body.list(bc.args);
                                if cargs.len() == 2 && is_iv_step1(cargs[iv_pos]) {
                                    let av = body.resolve(cargs[acc_pos]);
                                    if av == acc {
                                        return Some(false);
                                    }
                                    if is_acc_step1(av) {
                                        return Some(true);
                                    }
                                }
                                return None;
                            }
                            if !body.list(bc.args).is_empty()
                                || !body.blocks[bc.block].params.is_empty()
                                || cfg.preds(bc.block) != [body_blk]
                            {
                                return None;
                            }
                            let ainsts = &body.blocks[bc.block].insts;
                            if ainsts.is_empty() || ainsts.len() > 4 {
                                return None;
                            }
                            if !ainsts[..ainsts.len() - 1].iter().all(|&i| crate::util::is_pure(&body.insts[i])) {
                                return None;
                            }
                            let InstData::Jump { dest } = body.insts[ainsts[ainsts.len() - 1]] else {
                                return None;
                            };
                            let mc = body.block_call(dest);
                            if mc.block != header {
                                return None;
                            }
                            let margs = body.list(mc.args);
                            if margs.len() != 2 || !is_iv_step1(margs[iv_pos]) {
                                return None;
                            }
                            let av = body.resolve(margs[acc_pos]);
                            if av == acc {
                                Some(false)
                            } else if is_acc_step1(av) {
                                Some(true)
                            } else {
                                None
                            }
                        };
                        if let Some(def_inc) = resolve_arm(jt.default) {
                            let mut set = [def_inc; 256];
                            let mut all_ok = true;
                            for &(c, call) in &jt.cases {
                                if c >= 256 {
                                    continue;
                                }
                                if let Some(arm_inc) = resolve_arm(call) {
                                    set[c as usize] = arm_inc;
                                } else {
                                    all_ok = false;
                                    break;
                                }
                            }
                            if all_ok { Some(set) } else { None }
                        } else {
                            None
                        }
                    }
                }
                InstData::Jump { dest } if body.block_call(dest).block == header => {
                    let cargs = body.block_call_args(dest);
                    if cargs.len() == 2 && is_iv_step1(cargs[iv_pos]) {
                        let av = body.resolve(cargs[acc_pos]);
                        let hit_root = match def_data(body, av) {
                            Some(InstData::Binary {
                                op: BinaryOp::Iadd,
                                args: [a, b],
                            }) => {
                                let a = body.resolve(a);
                                let b = body.resolve(b);
                                if a == acc {
                                    Some(b)
                                } else if b == acc {
                                    Some(a)
                                } else {
                                    None
                                }
                            }
                            Some(InstData::Select { args: [c, t, f] }) => {
                                if is_acc_step1(t) && body.resolve(f) == acc {
                                    Some(c)
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        hit_root.and_then(|r| eval_byte_pred_dag(body, &defined_in, body_blk, loaded_byte, r))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        } else {
            None
        };
        let (byte_set, extra_touched, limit, post_exit) = if let (Some(set), Some(lim)) = (simple_byte_set, pre_limit) {
            (set, Vec::new(), lim, None)
        } else if let Some((set, vis, lim, pe)) = eval_byte_pred_cfg(
            body,
            &cfg,
            &defined_in,
            header,
            body_blk,
            iv,
            acc,
            iv_pos,
            acc_pos,
            loaded_byte,
            pre_limit,
        ) {
            (set, vis, lim, pe)
        } else {
            continue;
        };
        let Some(strategy) = build_byte_set_strategy(&byte_set, allow_pshufb) else {
            continue;
        };

        touched[header.index()] = true;
        touched[body_blk.index()] = true;
        for &l in &latch_list {
            touched[l.index()] = true;
        }
        for &vb in &extra_touched {
            touched[vb.index()] = true;
        }
        plans.push(ByteClassCountPlan {
            header,
            entry_call,
            iv_pos,
            acc_pos,
            iv_ty,
            acc_ty,
            limit,
            base_ptr,
            load_offset,
            strategy,
            post_exit,
        });
    }

    drop(cfg);
    put_vecopt_scratch(defined_in, touched);
    if plans.is_empty() {
        return false;
    }

    for plan in &plans {
        let init_args = body.block_call_args(plan.entry_call).to_vec();
        let guard = body.make_block();
        let vpre = body.make_block();
        let vloop = body.make_block();
        let vepi_chk = body.make_block();
        let vepi = body.make_block();

        let g0 = body.append_block_param(guard, body.value_type(init_args[0]));
        let g1 = body.append_block_param(guard, body.value_type(init_args[1]));
        let g_params = [g0, g1];
        let g_iv = g_params[plan.iv_pos];
        let g_acc = g_params[plan.acc_pos];

        let c_lt = body.append_inst(
            guard,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [g_iv, plan.limit],
            },
            &[Type::I8],
        );
        let rem = body.append_inst(
            guard,
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [plan.limit, g_iv],
            },
            &[plan.iv_ty],
        );
        let rem = body.inst_results(rem)[0];
        let k64 = body.append_inst(guard, InstData::Iconst { ty: plan.iv_ty, imm: 64 }, &[plan.iv_ty]);
        let c_ge64 = body.append_inst(
            guard,
            InstData::Icmp {
                cond: IntCC::Uge,
                args: [rem, body.inst_results(k64)[0]],
            },
            &[Type::I8],
        );
        let c_enter = body.append_inst(
            guard,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [body.inst_results(c_lt)[0], body.inst_results(c_ge64)[0]],
            },
            &[Type::I8],
        );
        let to_vpre = body.make_block_call(vpre, &[]);
        let to_scalar_init = body.make_block_call(plan.header, &g_params);
        body.append_inst(
            guard,
            InstData::Brif {
                cond: body.inst_results(c_enter)[0],
                then_dest: to_vpre,
                else_dest: to_scalar_init,
            },
            &[],
        );

        let use_128 = has_avx512(target_features) && plan.load_offset.checked_add(112).is_some();
        let main_step: u128 = if use_128 { 128 } else { 64 };
        let mask_main = body.append_inst(
            vpre,
            InstData::Iconst {
                ty: plan.iv_ty,
                imm: (!(main_step - 1)) & plan.iv_ty.mask(),
            },
            &[plan.iv_ty],
        );
        let rem_main = body.append_inst(
            vpre,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [rem, body.inst_results(mask_main)[0]],
            },
            &[plan.iv_ty],
        );
        let vec_end = body.append_inst(
            vpre,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [g_iv, body.inst_results(rem_main)[0]],
            },
            &[plan.iv_ty],
        );
        let vec_end = body.inst_results(vec_end)[0];
        let mut consts: Vec<Value> = Vec::new();
        match &plan.strategy {
            ByteSetStrategy::EqBytes(bytes) => {
                for &b in bytes {
                    let c = body.append_inst(
                        vpre,
                        InstData::Iconst {
                            ty: Type::V128,
                            imm: splat_u8_imm(b),
                        },
                        &[Type::V128],
                    );
                    consts.push(body.inst_results(c)[0]);
                }
            }
            ByteSetStrategy::NibbleLut { lo_lut, hi_lut } => {
                let c_lo = body.append_inst(
                    vpre,
                    InstData::Iconst {
                        ty: Type::V128,
                        imm: u128::from_le_bytes(*lo_lut),
                    },
                    &[Type::V128],
                );
                let c_hi = body.append_inst(
                    vpre,
                    InstData::Iconst {
                        ty: Type::V128,
                        imm: u128::from_le_bytes(*hi_lut),
                    },
                    &[Type::V128],
                );
                let c_m0f = body.append_inst(
                    vpre,
                    InstData::Iconst {
                        ty: Type::V128,
                        imm: splat_u8_imm(0x0f),
                    },
                    &[Type::V128],
                );
                let c_zero = body.append_inst(vpre, InstData::Iconst { ty: Type::V128, imm: 0 }, &[Type::V128]);
                let c_k4 = body.append_inst(vpre, InstData::Iconst { ty: Type::I32, imm: 4 }, &[Type::I32]);
                consts.push(body.inst_results(c_lo)[0]);
                consts.push(body.inst_results(c_hi)[0]);
                consts.push(body.inst_results(c_m0f)[0]);
                consts.push(body.inst_results(c_zero)[0]);
                consts.push(body.inst_results(c_k4)[0]);
            }
        }
        let step_main = body.append_inst(
            vpre,
            InstData::Iconst {
                ty: plan.iv_ty,
                imm: main_step,
            },
            &[plan.iv_ty],
        );
        let step_main = body.inst_results(step_main)[0];
        let vepi64_blocks = if use_128 {
            let chk64 = body.make_block();
            let blk64 = body.make_block();
            let c_ge128 = body.append_inst(
                vpre,
                InstData::Icmp {
                    cond: IntCC::Uge,
                    args: [rem, step_main],
                },
                &[Type::I8],
            );
            let to_vloop = body.make_block_call(vloop, &[g_iv, g_acc]);
            let to_chk64 = body.make_block_call(chk64, &[g_iv, g_acc]);
            body.append_inst(
                vpre,
                InstData::Brif {
                    cond: body.inst_results(c_ge128)[0],
                    then_dest: to_vloop,
                    else_dest: to_chk64,
                },
                &[],
            );
            Some((chk64, blk64))
        } else {
            let to_vloop = body.make_block_call(vloop, &[g_iv, g_acc]);
            body.append_inst(vpre, InstData::Jump { dest: to_vloop }, &[]);
            None
        };

        let vl_iv = body.append_block_param(vloop, plan.iv_ty);
        let vl_acc = body.append_block_param(vloop, plan.acc_ty);
        let vl_ptr = if let Some(base) = plan.base_ptr {
            let off_p = ew_val_to_ptr_bytes(body, vloop, vl_iv, plan.iv_ty, 0);
            let p = body.append_inst(
                vloop,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [base, off_p],
                },
                &[Type::Ptr],
            );
            body.inst_results(p)[0]
        } else {
            vl_iv
        };
        let acc1 = emit_byte_class_chunk32(body, vloop, vl_ptr, plan.load_offset, &plan.strategy, &consts, vl_acc, plan.acc_ty);
        let acc2 = emit_byte_class_chunk32(
            body,
            vloop,
            vl_ptr,
            plan.load_offset + 32,
            &plan.strategy,
            &consts,
            acc1,
            plan.acc_ty,
        );
        let acc_done = if use_128 {
            let acc3 = emit_byte_class_chunk32(
                body,
                vloop,
                vl_ptr,
                plan.load_offset + 64,
                &plan.strategy,
                &consts,
                acc2,
                plan.acc_ty,
            );
            emit_byte_class_chunk32(
                body,
                vloop,
                vl_ptr,
                plan.load_offset + 96,
                &plan.strategy,
                &consts,
                acc3,
                plan.acc_ty,
            )
        } else {
            acc2
        };
        let vl_iv_next = body.append_inst(
            vloop,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [vl_iv, step_main],
            },
            &[plan.iv_ty],
        );
        let vl_iv_next = body.inst_results(vl_iv_next)[0];
        let c_more = body.append_inst(
            vloop,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [vl_iv_next, vec_end],
            },
            &[Type::I8],
        );
        let back = body.make_block_call(vloop, &[vl_iv_next, acc_done]);
        let post_loop_target = if let Some((chk64, _)) = vepi64_blocks { chk64 } else { vepi_chk };
        let to_epi_chk = body.make_block_call(post_loop_target, &[vl_iv_next, acc_done]);
        body.append_inst(
            vloop,
            InstData::Brif {
                cond: body.inst_results(c_more)[0],
                then_dest: back,
                else_dest: to_epi_chk,
            },
            &[],
        );

        if let Some((chk64, blk64)) = vepi64_blocks {
            let c64_iv = body.append_block_param(chk64, plan.iv_ty);
            let c64_acc = body.append_block_param(chk64, plan.acc_ty);
            let rem64_e = body.append_inst(
                chk64,
                InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [plan.limit, c64_iv],
                },
                &[plan.iv_ty],
            );
            let k64_e = body.append_inst(chk64, InstData::Iconst { ty: plan.iv_ty, imm: 64 }, &[plan.iv_ty]);
            let c_ge64_e = body.append_inst(
                chk64,
                InstData::Icmp {
                    cond: IntCC::Uge,
                    args: [body.inst_results(rem64_e)[0], body.inst_results(k64_e)[0]],
                },
                &[Type::I8],
            );
            let to_blk64 = body.make_block_call(blk64, &[c64_iv, c64_acc]);
            let skip_blk64 = body.make_block_call(vepi_chk, &[c64_iv, c64_acc]);
            body.append_inst(
                chk64,
                InstData::Brif {
                    cond: body.inst_results(c_ge64_e)[0],
                    then_dest: to_blk64,
                    else_dest: skip_blk64,
                },
                &[],
            );

            let b64_iv = body.append_block_param(blk64, plan.iv_ty);
            let b64_acc = body.append_block_param(blk64, plan.acc_ty);
            let b64_ptr = if let Some(base) = plan.base_ptr {
                let off_p = ew_val_to_ptr_bytes(body, blk64, b64_iv, plan.iv_ty, 0);
                let p = body.append_inst(
                    blk64,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [base, off_p],
                    },
                    &[Type::Ptr],
                );
                body.inst_results(p)[0]
            } else {
                b64_iv
            };
            let b64_a1 = emit_byte_class_chunk32(
                body,
                blk64,
                b64_ptr,
                plan.load_offset,
                &plan.strategy,
                &consts,
                b64_acc,
                plan.acc_ty,
            );
            let b64_a2 = emit_byte_class_chunk32(
                body,
                blk64,
                b64_ptr,
                plan.load_offset + 32,
                &plan.strategy,
                &consts,
                b64_a1,
                plan.acc_ty,
            );
            let k64_2 = body.append_inst(blk64, InstData::Iconst { ty: plan.iv_ty, imm: 64 }, &[plan.iv_ty]);
            let b64_iv_next = body.append_inst(
                blk64,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [b64_iv, body.inst_results(k64_2)[0]],
                },
                &[plan.iv_ty],
            );
            let to_epi32 = body.make_block_call(vepi_chk, &[body.inst_results(b64_iv_next)[0], b64_a2]);
            body.append_inst(blk64, InstData::Jump { dest: to_epi32 }, &[]);
        }

        let ec_iv = body.append_block_param(vepi_chk, plan.iv_ty);
        let ec_acc = body.append_block_param(vepi_chk, plan.acc_ty);
        let rem_e = body.append_inst(
            vepi_chk,
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [plan.limit, ec_iv],
            },
            &[plan.iv_ty],
        );
        let k32 = body.append_inst(vepi_chk, InstData::Iconst { ty: plan.iv_ty, imm: 32 }, &[plan.iv_ty]);
        let c_ge32 = body.append_inst(
            vepi_chk,
            InstData::Icmp {
                cond: IntCC::Uge,
                args: [body.inst_results(rem_e)[0], body.inst_results(k32)[0]],
            },
            &[Type::I8],
        );
        let mut extra_tail_blocks: Vec<Block> = Vec::new();
        let tail_target = if let Some(ref pe) = plan.post_exit {
            let tail_chk = body.make_block();
            let tc_iv = body.append_block_param(tail_chk, plan.iv_ty);
            let tc_acc = body.append_block_param(tail_chk, plan.acc_ty);
            let c_rem = body.append_inst(
                tail_chk,
                InstData::Icmp {
                    cond: IntCC::Ult,
                    args: [tc_iv, plan.limit],
                },
                &[Type::I8],
            );
            let mut to_hdr_args = [Value(0); 2];
            to_hdr_args[plan.iv_pos] = tc_iv;
            to_hdr_args[plan.acc_pos] = tc_acc;
            let to_hdr = body.make_block_call(plan.header, &to_hdr_args);
            let to_done = match pe {
                ByteClassPostExit::Jump {
                    block,
                    acc_idx,
                    template_args,
                } => {
                    let mut exit_args = template_args.clone();
                    exit_args[*acc_idx] = tc_acc;
                    body.make_block_call(*block, &exit_args)
                }
                ByteClassPostExit::Return => {
                    let ret_blk = body.make_block();
                    let ret_list = body.make_list(&[tc_acc]);
                    body.append_inst(ret_blk, InstData::Return { args: ret_list }, &[]);
                    extra_tail_blocks.push(ret_blk);
                    body.make_block_call(ret_blk, &[])
                }
            };
            body.append_inst(
                tail_chk,
                InstData::Brif {
                    cond: body.inst_results(c_rem)[0],
                    then_dest: to_hdr,
                    else_dest: to_done,
                },
                &[],
            );
            extra_tail_blocks.insert(0, tail_chk);
            tail_chk
        } else {
            plan.header
        };
        let to_vepi = body.make_block_call(vepi, &[ec_iv, ec_acc]);
        let mut hdr_args_skip = [Value(0); 2];
        if plan.post_exit.is_some() {
            hdr_args_skip[0] = ec_iv;
            hdr_args_skip[1] = ec_acc;
        } else {
            hdr_args_skip[plan.iv_pos] = ec_iv;
            hdr_args_skip[plan.acc_pos] = ec_acc;
        }
        let to_hdr_skip = body.make_block_call(tail_target, &hdr_args_skip);
        body.append_inst(
            vepi_chk,
            InstData::Brif {
                cond: body.inst_results(c_ge32)[0],
                then_dest: to_vepi,
                else_dest: to_hdr_skip,
            },
            &[],
        );

        let ep_iv = body.append_block_param(vepi, plan.iv_ty);
        let ep_acc = body.append_block_param(vepi, plan.acc_ty);
        let ep_ptr = if let Some(base) = plan.base_ptr {
            let off_p = ew_val_to_ptr_bytes(body, vepi, ep_iv, plan.iv_ty, 0);
            let p = body.append_inst(
                vepi,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [base, off_p],
                },
                &[Type::Ptr],
            );
            body.inst_results(p)[0]
        } else {
            ep_iv
        };
        let ep_acc_next = emit_byte_class_chunk32(body, vepi, ep_ptr, plan.load_offset, &plan.strategy, &consts, ep_acc, plan.acc_ty);
        let k32_2 = body.append_inst(vepi, InstData::Iconst { ty: plan.iv_ty, imm: 32 }, &[plan.iv_ty]);
        let ep_iv_next = body.append_inst(
            vepi,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [ep_iv, body.inst_results(k32_2)[0]],
            },
            &[plan.iv_ty],
        );
        let mut hdr_args_ep = [Value(0); 2];
        if plan.post_exit.is_some() {
            hdr_args_ep[0] = body.inst_results(ep_iv_next)[0];
            hdr_args_ep[1] = ep_acc_next;
        } else {
            hdr_args_ep[plan.iv_pos] = body.inst_results(ep_iv_next)[0];
            hdr_args_ep[plan.acc_pos] = ep_acc_next;
        }
        let to_hdr_ep = body.make_block_call(tail_target, &hdr_args_ep);
        body.append_inst(vepi, InstData::Jump { dest: to_hdr_ep }, &[]);

        crate::util::set_call(body, plan.entry_call, guard, &init_args);
        let at = body.layout.iter().position(|&b| b == plan.header).expect("header in layout");
        let mut inserted = vec![guard, vpre, vloop];
        if let Some((chk64, blk64)) = vepi64_blocks {
            inserted.push(chk64);
            inserted.push(blk64);
        }
        inserted.push(vepi_chk);
        inserted.push(vepi);
        inserted.extend(extra_tail_blocks);
        body.layout.splice(at..at, inserted);
    }

    true
}

fn match_iv_plus_small(body: &Body, v: Value, iv: Value) -> Option<u64> {
    let v = body.resolve(v);
    if v == iv {
        return Some(0);
    }
    if let Some(InstData::Binary {
        op: BinaryOp::Iadd,
        args: [a, b],
    }) = def_data(body, v)
    {
        let a = body.resolve(a);
        let b = body.resolve(b);
        if a == iv
            && let Some(k) = iconst_of(body, b)
            && k < 16
        {
            return Some(k as u64);
        }
        if b == iv
            && let Some(k) = iconst_of(body, a)
            && k < 16
        {
            return Some(k as u64);
        }
    }
    None
}

fn match_ptr_base_plus_scaled_iv(body: &Body, v: Value, iv: Value) -> Option<(Value, u32)> {
    let v = unwrap_ptr_bitcast(body, v);
    let Some(InstData::Binary {
        op: BinaryOp::Iadd,
        args: [a, b],
    }) = def_data(body, v)
    else {
        return None;
    };
    for (base, off) in [(a, b), (b, a)] {
        let base = body.resolve(base);
        let off_u = unwrap_ptr_bitcast(body, off);
        if off_u == iv {
            return Some((base, 0));
        }
        if let Some(InstData::Binary { op, args: [x, y] }) = def_data(body, off_u) {
            match op {
                BinaryOp::Ishl => {
                    if unwrap_ptr_bitcast(body, x) == iv
                        && let Some(sh) = iconst_of(body, y)
                        && (1..=5).contains(&sh)
                    {
                        return Some((base, sh as u32));
                    }
                }
                BinaryOp::Imul => {
                    let pair = iconst_of(body, y).map(|c| (x, c)).or_else(|| iconst_of(body, x).map(|c| (y, c)));
                    if let Some((idx, c)) = pair
                        && unwrap_ptr_bitcast(body, idx) == iv
                        && matches!(c, 2 | 4 | 8 | 16 | 32)
                    {
                        return Some((base, c.trailing_zeros()));
                    }
                }
                _ => {}
            }
        }
    }
    None
}

pub fn hoist_loop_guards(body: &mut Body) -> bool {
    use nanorust_ir::IntCC;
    let cfg = crate::cfg::borrow_cfg(body);
    let mut defined_in = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().defined_in));
    fill_defined_in(body, &mut defined_in);

    enum GuardKind {
        Bounds {
            step: u64,
            bounds: Vec<Value>,
            need_step_align: bool,
        },
        NonWrapNull {
            base: Value,
            shift: u32,
        },
    }

    struct GuardHoistPlan {
        header: Block,
        entry_call: nanorust_ir::BlockCall,
        chain: Vec<Block>,
        latch_dest: nanorust_ir::BlockCall,
        exit_call: nanorust_ir::BlockCall,
        latch_cond: Value,
        enter_on_true: bool,
        iv_ty: Type,
        limit: Value,
        kind: GuardKind,
    }

    let mut plans: Vec<GuardHoistPlan> = Vec::new();
    let mut touched = VECOPT_SCRATCH.with(|c| std::mem::take(&mut c.borrow_mut().touched));
    touched.clear();
    touched.resize(body.blocks.len(), false);

    for &header in &cfg.rpo {
        if plans.len() >= 4 || touched[header.index()] {
            continue;
        }
        if body.blocks[header].catch || body.blocks[header].cold || cfg.edges_in[header] != 2 {
            continue;
        }
        let hdr_params = &body.blocks[header].params;
        if hdr_params.is_empty() || hdr_params.len() > 16 {
            continue;
        }
        let preds = cfg.preds(header);
        if preds.len() != 2 {
            continue;
        }
        let (pre, latch) = if cfg.dominates(header, preds[0]) && !cfg.dominates(header, preds[1]) {
            (preds[1], preds[0])
        } else if cfg.dominates(header, preds[1]) && !cfg.dominates(header, preds[0]) {
            (preds[0], preds[1])
        } else {
            continue;
        };
        if pre == header || latch == header {
            continue;
        }
        let Some(pre_term) = body.terminator(pre) else {
            continue;
        };
        if matches!(body.insts[pre_term], InstData::Invoke { .. }) {
            continue;
        }
        let mut entry_call = None;
        let mut entry_count = 0usize;
        crate::cfg::for_each_successor(body, pre_term, |call| {
            if body.block_call(call).block == header {
                entry_call = Some(call);
                entry_count += 1;
            }
        });
        let (Some(entry_call), 1) = (entry_call, entry_count) else {
            continue;
        };

        let mut chain: Vec<Block> = vec![header];
        let mut cur = header;
        let mut ok_chain = true;
        let mut bounds_checks: Vec<(Value, Value)> = Vec::new();
        let mut null_checks: Vec<(Value, Block)> = Vec::new();
        let mut cold_guards: Vec<Block> = Vec::new();
        while cur != latch {
            if chain.len() >= 24 {
                ok_chain = false;
                break;
            }
            let Some(term) = body.terminator(cur) else {
                ok_chain = false;
                break;
            };
            let InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } = body.insts[term]
            else {
                ok_chain = false;
                break;
            };
            let tb = body.block_call(then_dest).block;
            let eb = body.block_call(else_dest).block;
            let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) else {
                ok_chain = false;
                break;
            };
            if body.blocks[eb].cold
                && body.block_call_args(then_dest).is_empty()
                && !body.blocks[tb].cold
                && cfg.preds(tb) == [cur]
                && body.blocks[tb].params.is_empty()
            {
                match cc {
                    IntCC::Ult => bounds_checks.push((body.resolve(args[0]), body.resolve(args[1]))),
                    IntCC::Ugt => bounds_checks.push((body.resolve(args[1]), body.resolve(args[0]))),
                    _ => {
                        ok_chain = false;
                        break;
                    }
                }
                if cfg.preds(eb) == [cur] {
                    cold_guards.push(eb);
                }
                chain.push(tb);
                cur = tb;
            } else if body.blocks[tb].cold
                && body.block_call_args(else_dest).is_empty()
                && !body.blocks[eb].cold
                && cfg.preds(eb) == [cur]
                && body.blocks[eb].params.is_empty()
            {
                match cc {
                    IntCC::Uge => bounds_checks.push((body.resolve(args[0]), body.resolve(args[1]))),
                    IntCC::Ule => bounds_checks.push((body.resolve(args[1]), body.resolve(args[0]))),
                    _ => {
                        ok_chain = false;
                        break;
                    }
                }
                if cfg.preds(tb) == [cur] {
                    cold_guards.push(tb);
                }
                chain.push(eb);
                cur = eb;
            } else if matches!(cc, IntCC::Eq | IntCC::Ne) && (iconst_of(body, args[0]) == Some(0) || iconst_of(body, args[1]) == Some(0)) {
                let ptr_v = if iconst_of(body, args[0]) == Some(0) {
                    body.resolve(args[1])
                } else {
                    body.resolve(args[0])
                };
                let (next_b, zero_b, next_call) = if cc == IntCC::Ne {
                    (tb, eb, then_dest)
                } else {
                    (eb, tb, else_dest)
                };
                if !body.block_call_args(next_call).is_empty()
                    || cfg.preds(next_b) != [cur]
                    || !body.blocks[next_b].params.is_empty()
                    || cfg.dominates(header, zero_b) && chain.contains(&zero_b)
                {
                    ok_chain = false;
                    break;
                }
                null_checks.push((ptr_v, zero_b));
                chain.push(next_b);
                cur = next_b;
            } else {
                ok_chain = false;
                break;
            }
        }
        if !ok_chain || chain.len() < 2 || (!bounds_checks.is_empty() && !null_checks.is_empty()) {
            continue;
        }
        if bounds_checks.is_empty() && null_checks.len() != 1 {
            continue;
        }

        let Some(latch_term) = body.terminator(latch) else {
            continue;
        };
        let InstData::Brif {
            cond: latch_cond,
            then_dest,
            else_dest,
        } = body.insts[latch_term]
        else {
            continue;
        };
        let (enter_on_true, latch_dest, exit_call) =
            if body.block_call(then_dest).block == header && body.block_call(else_dest).block != header {
                (true, then_dest, else_dest)
            } else if body.block_call(else_dest).block == header && body.block_call(then_dest).block != header {
                (false, else_dest, then_dest)
            } else {
                continue;
            };
        let exit_blk = body.block_call(exit_call).block;
        if chain.contains(&exit_blk) {
            continue;
        }
        if let Some(&(_, zero_b)) = null_checks.first()
            && zero_b != exit_blk
        {
            continue;
        }

        let total_insts: usize = chain.iter().map(|&b| body.blocks[b].insts.len()).sum();
        if total_insts > 160 {
            continue;
        }
        let mut all_safe = true;
        for &b in &chain {
            let insts = &body.blocks[b].insts;
            for &inst in &insts[..insts.len() - 1] {
                match body.insts[inst] {
                    InstData::Load { flags, .. } | InstData::Store { flags, .. } => {
                        if flags.volatile {
                            all_safe = false;
                            break;
                        }
                    }
                    InstData::Call { .. } => {}
                    data if crate::util::is_pure(&data) => {}
                    _ => {
                        all_safe = false;
                        break;
                    }
                }
            }
            if !all_safe {
                break;
            }
        }
        if !all_safe {
            continue;
        }
        let mut escapes = false;
        'esc_chk: for &blk in &body.layout {
            if chain.contains(&blk) || cold_guards.contains(&blk) {
                continue;
            }
            for &inst in &body.blocks[blk].insts {
                for v in body.inst_args(inst) {
                    let db = defined_in.get(body.resolve(v).index()).copied().unwrap_or(u32::MAX);
                    if chain.iter().any(|&cb| cb.0 == db) {
                        escapes = true;
                        break 'esc_chk;
                    }
                }
                crate::cfg::for_each_successor(body, inst, |call| {
                    for &v in body.block_call_args(call) {
                        let db = defined_in.get(body.resolve(v).index()).copied().unwrap_or(u32::MAX);
                        if chain.iter().any(|&cb| cb.0 == db) {
                            escapes = true;
                        }
                    }
                });
                if escapes {
                    break 'esc_chk;
                }
            }
        }
        if escapes {
            continue;
        }

        let Some(InstData::Icmp { cond: lcc, args: largs }) = def_data(body, latch_cond) else {
            continue;
        };
        let enter_cc = if enter_on_true { lcc } else { invert_vec_cc(lcc) };
        let entry_args = body.block_call_args(entry_call);
        let latch_args = body.block_call_args(latch_dest);
        if entry_args.len() != hdr_params.len() || latch_args.len() != hdr_params.len() {
            continue;
        }

        let mut iv_info: Option<(Value, Type, Value, u64, bool)> = None;
        for pi in 0..hdr_params.len() {
            let p = hdr_params[pi];
            let p_ty = body.value_type(p);
            if p_ty != Type::I64 {
                continue;
            }
            if iconst_of(body, entry_args[pi]) != Some(0) {
                continue;
            }
            let next_p = body.resolve(latch_args[pi]);
            if let Some(step) = match_iv_plus_small(body, next_p, p)
                && matches!(step, 1 | 4 | 8)
            {
                let lim = match enter_cc {
                    IntCC::Ult if body.resolve(largs[0]) == next_p => Some(body.resolve(largs[1])),
                    IntCC::Ugt if body.resolve(largs[1]) == next_p => Some(body.resolve(largs[0])),
                    _ => None,
                };
                if let Some(lim) = lim {
                    iv_info = Some((p, p_ty, lim, step, step > 1));
                    break;
                }
            }
            if let Some(pj) = hdr_params.iter().position(|&q| q == next_p)
                && let Some(k) = iconst_of(body, entry_args[pj])
                && matches!(k, 4 | 8)
            {
                let next_q = body.resolve(latch_args[pj]);
                if match_iv_plus_small(body, next_q, next_p) == Some(k as u64) {
                    let lim = match enter_cc {
                        IntCC::Ule if body.resolve(largs[0]) == next_q => Some(body.resolve(largs[1])),
                        IntCC::Uge if body.resolve(largs[1]) == next_q => Some(body.resolve(largs[0])),
                        _ => None,
                    };
                    if let Some(lim) = lim {
                        iv_info = Some((p, p_ty, lim, k as u64, false));
                        break;
                    }
                }
            }
        }
        let Some((iv, iv_ty, limit, step, need_step_align)) = iv_info else {
            continue;
        };
        let lim_blk = defined_in.get(limit.index()).copied().unwrap_or(u32::MAX);
        if chain.iter().any(|&cb| cb.0 == lim_blk) || (lim_blk != u32::MAX && !cfg.dominates(Block(lim_blk), header)) {
            continue;
        }

        let kind = if !bounds_checks.is_empty() {
            let mut uniq_bounds: Vec<Value> = Vec::new();
            let mut b_ok = true;
            for &(idx_v, bnd) in &bounds_checks {
                let Some(off) = match_iv_plus_small(body, idx_v, iv) else {
                    b_ok = false;
                    break;
                };
                if off >= step {
                    b_ok = false;
                    break;
                }
                let b_blk = defined_in.get(bnd.index()).copied().unwrap_or(u32::MAX);
                if chain.iter().any(|&cb| cb.0 == b_blk) || (b_blk != u32::MAX && !cfg.dominates(Block(b_blk), header)) {
                    b_ok = false;
                    break;
                }
                if body.value_type(bnd) != iv_ty {
                    b_ok = false;
                    break;
                }
                if bnd != limit && !uniq_bounds.contains(&bnd) {
                    uniq_bounds.push(bnd);
                }
            }
            if !b_ok || (step == 1 && uniq_bounds.is_empty()) {
                continue;
            }
            GuardKind::Bounds {
                step,
                bounds: uniq_bounds,
                need_step_align,
            }
        } else {
            if step != 1 {
                continue;
            }
            let (ptr_v, _) = null_checks[0];
            let Some((base, shift)) = match_ptr_base_plus_scaled_iv(body, ptr_v, iv) else {
                continue;
            };
            let base_blk = defined_in.get(base.index()).copied().unwrap_or(u32::MAX);
            if chain.iter().any(|&cb| cb.0 == base_blk) || (base_blk != u32::MAX && !cfg.dominates(Block(base_blk), header)) {
                continue;
            }
            GuardKind::NonWrapNull { base, shift }
        };

        for &cb in &chain {
            touched[cb.index()] = true;
        }
        plans.push(GuardHoistPlan {
            header,
            entry_call,
            chain,
            latch_dest,
            exit_call,
            latch_cond,
            enter_on_true,
            iv_ty,
            limit,
            kind,
        });
    }

    drop(cfg);
    put_vecopt_scratch(defined_in, touched);
    if plans.is_empty() {
        return false;
    }

    for plan in &plans {
        let init_args = body.block_call_args(plan.entry_call).to_vec();
        let hdr_params = body.blocks[plan.header].params.clone();
        let latch_args = body.block_call_args(plan.latch_dest).to_vec();
        let exit_block = body.block_call(plan.exit_call).block;
        let exit_args = body.block_call_args(plan.exit_call).to_vec();

        let guard = body.make_block();
        let fast = body.make_block();
        let mut g_params: Vec<Value> = Vec::with_capacity(hdr_params.len());
        let mut f_params: Vec<Value> = Vec::with_capacity(hdr_params.len());
        for &p in &hdr_params {
            let ty = body.value_type(p);
            g_params.push(body.append_block_param(guard, ty));
            f_params.push(body.append_block_param(fast, ty));
        }

        let mut cond_val: Option<Value> = None;
        let mut and_cond = |body: &mut Body, c: Value| {
            cond_val = match cond_val {
                None => Some(c),
                Some(prev) => {
                    let a = body.append_inst(
                        guard,
                        InstData::Binary {
                            op: BinaryOp::Band,
                            args: [prev, c],
                        },
                        &[Type::I8],
                    );
                    Some(body.inst_results(a)[0])
                }
            };
        };
        match &plan.kind {
            GuardKind::Bounds {
                step,
                bounds,
                need_step_align,
            } => {
                if *need_step_align {
                    let mask_c = body.append_inst(
                        guard,
                        InstData::Iconst {
                            ty: plan.iv_ty,
                            imm: u128::from(*step - 1),
                        },
                        &[plan.iv_ty],
                    );
                    let rem = body.append_inst(
                        guard,
                        InstData::Binary {
                            op: BinaryOp::Band,
                            args: [plan.limit, body.inst_results(mask_c)[0]],
                        },
                        &[plan.iv_ty],
                    );
                    let zero_c = body.append_inst(guard, InstData::Iconst { ty: plan.iv_ty, imm: 0 }, &[plan.iv_ty]);
                    let c_al = body.append_inst(
                        guard,
                        InstData::Icmp {
                            cond: IntCC::Eq,
                            args: [body.inst_results(rem)[0], body.inst_results(zero_c)[0]],
                        },
                        &[Type::I8],
                    );
                    and_cond(body, body.inst_results(c_al)[0]);
                    let step_c = body.append_inst(
                        guard,
                        InstData::Iconst {
                            ty: plan.iv_ty,
                            imm: u128::from(*step),
                        },
                        &[plan.iv_ty],
                    );
                    let c_ge = body.append_inst(
                        guard,
                        InstData::Icmp {
                            cond: IntCC::Uge,
                            args: [plan.limit, body.inst_results(step_c)[0]],
                        },
                        &[Type::I8],
                    );
                    and_cond(body, body.inst_results(c_ge)[0]);
                } else if *step > 1 {
                    let max_lim = body.append_inst(
                        guard,
                        InstData::Iconst {
                            ty: plan.iv_ty,
                            imm: u128::from(u64::MAX - *step),
                        },
                        &[plan.iv_ty],
                    );
                    let c = body.append_inst(
                        guard,
                        InstData::Icmp {
                            cond: IntCC::Ule,
                            args: [plan.limit, body.inst_results(max_lim)[0]],
                        },
                        &[Type::I8],
                    );
                    and_cond(body, body.inst_results(c)[0]);
                }
                for &bnd in bounds {
                    let c = body.append_inst(
                        guard,
                        InstData::Icmp {
                            cond: IntCC::Ule,
                            args: [plan.limit, bnd],
                        },
                        &[Type::I8],
                    );
                    and_cond(body, body.inst_results(c)[0]);
                }
            }
            GuardKind::NonWrapNull { base, shift } => {
                let z = body.append_inst(guard, InstData::Iconst { ty: Type::Ptr, imm: 0 }, &[Type::Ptr]);
                let z = body.inst_results(z)[0];
                let c_nz = body.append_inst(
                    guard,
                    InstData::Icmp {
                        cond: IntCC::Ne,
                        args: [*base, z],
                    },
                    &[Type::I8],
                );
                let dist_p = body.append_inst(
                    guard,
                    InstData::Binary {
                        op: BinaryOp::Isub,
                        args: [z, *base],
                    },
                    &[Type::Ptr],
                );
                let dist64 = body.append_inst(
                    guard,
                    InstData::Cast {
                        op: nanorust_ir::CastOp::Bitcast,
                        to: Type::I64,
                        arg: body.inst_results(dist_p)[0],
                    },
                    &[Type::I64],
                );
                let max_elems = if *shift == 0 {
                    body.inst_results(dist64)[0]
                } else {
                    let sh_k = body.append_inst(
                        guard,
                        InstData::Iconst {
                            ty: Type::I64,
                            imm: u128::from(*shift),
                        },
                        &[Type::I64],
                    );
                    let sh = body.append_inst(
                        guard,
                        InstData::Binary {
                            op: BinaryOp::Ushr,
                            args: [body.inst_results(dist64)[0], body.inst_results(sh_k)[0]],
                        },
                        &[Type::I64],
                    );
                    body.inst_results(sh)[0]
                };
                let c_nw = body.append_inst(
                    guard,
                    InstData::Icmp {
                        cond: IntCC::Ule,
                        args: [plan.limit, max_elems],
                    },
                    &[Type::I8],
                );
                and_cond(body, body.inst_results(c_nz)[0]);
                and_cond(body, body.inst_results(c_nw)[0]);
            }
        }
        let guard_cond = cond_val.expect("at least one guard condition");
        let to_fast = body.make_block_call(fast, &g_params);
        let to_slow = body.make_block_call(plan.header, &g_params);
        body.append_inst(
            guard,
            InstData::Brif {
                cond: guard_cond,
                then_dest: to_fast,
                else_dest: to_slow,
            },
            &[],
        );

        let mut vmap: Vec<(Value, Value)> = hdr_params.iter().copied().zip(f_params.iter().copied()).collect();
        let remap = |body: &Body, vmap: &[(Value, Value)], v: Value| -> Value {
            let rv = body.resolve(v);
            vmap.iter().rev().find(|&&(from, _)| from == rv).map_or(rv, |&(_, to)| to)
        };
        for &blk in &plan.chain {
            let insts = body.blocks[blk].insts.clone();
            for &inst in &insts[..insts.len() - 1] {
                let mut data = body.insts[inst];
                if let InstData::Call { callee, args } = data {
                    let mapped: Vec<Value> = body.list(args).iter().map(|&v| remap(body, &vmap, v)).collect();
                    let new_list = body.make_list(&mapped);
                    data = InstData::Call { callee, args: new_list };
                } else {
                    Body::map_direct_args(&mut data, |v| remap(body, &vmap, v));
                }
                let res_types: Vec<Type> = body.inst_results(inst).iter().map(|&v| body.value_type(v)).collect();
                let fresh = body.append_inst(fast, data, &res_types);
                let olds = body.inst_results(inst).to_vec();
                let news = body.inst_results(fresh).to_vec();
                for (o, n) in olds.into_iter().zip(news) {
                    vmap.push((o, n));
                }
            }
        }
        let f_cond = remap(body, &vmap, plan.latch_cond);
        let f_latch_args: Vec<Value> = latch_args.iter().map(|&v| remap(body, &vmap, v)).collect();
        let f_exit_args: Vec<Value> = exit_args.iter().map(|&v| remap(body, &vmap, v)).collect();
        let f_back = body.make_block_call(fast, &f_latch_args);
        let f_exit = body.make_block_call(exit_block, &f_exit_args);
        let (then_dest, else_dest) = if plan.enter_on_true { (f_back, f_exit) } else { (f_exit, f_back) };
        body.append_inst(
            fast,
            InstData::Brif {
                cond: f_cond,
                then_dest,
                else_dest,
            },
            &[],
        );

        crate::util::set_call(body, plan.entry_call, guard, &init_args);
        let at = body.layout.iter().position(|&b| b == plan.header).expect("header in layout");
        body.layout.splice(at..at, [guard, fast]);
    }
    crate::dce::run(body);

    true
}
