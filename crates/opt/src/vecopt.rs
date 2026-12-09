use crate::util::{def_data, iconst_of, new_value};
use nanorust_ir::{BinaryOp, Block, Body, Inst, InstData, Lanes, Type, Value, VectorOp, VectorShiftOp};

const SLOT_TRACK_BYTES_MAX: usize = 256;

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
        for &inst in &body.blocks[block.index()].insts {
            match body.insts[inst.index()] {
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
    for lanes in [Lanes::I32x4, Lanes::I16x8, Lanes::I64x2] {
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

pub fn run(body: &mut Body) -> bool {
    if body.slots.is_empty() || !has_v128_mem(body) {
        return false;
    }
    let mut changed = false;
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
        let insts = std::mem::take(&mut body.blocks[block.index()].insts);
        let mut out: Vec<Inst> = Vec::with_capacity(insts.len());
        for inst in insts {
            let data = body.insts[inst.index()];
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
                                body.insts[inst.index()] = InstData::Iconst { ty: Type::V128, imm: bits };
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
                                body.insts[inst.index()] = InstData::VectorShift {
                                    op,
                                    lanes,
                                    args: [vec, amt_val],
                                };
                                changed = true;
                                rewritten = true;
                            } else if let Some((op, lanes, va, vb)) = match_vector_binop(body, &states[slot], off, &sources) {
                                body.insts[inst.index()] = InstData::Vector { op, lanes, args: [va, vb] };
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
        body.blocks[block.index()].insts = out;
    }
    changed
}

const VEC_LOOPS_MAX: usize = 4;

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
    let hdr_params = body.blocks[plan.header.index()].params.clone();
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

pub fn vectorize_loops(body: &mut Body) -> bool {
    use nanorust_ir::{BinaryOp, IntCC};
    if body.layout.len() < 2 || body.layout.len() > 256 {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let mut defined_in: Vec<u32> = vec![u32::MAX; body.values.len()];
    for &block in &body.layout {
        for &param in &body.blocks[block.index()].params {
            defined_in[param.index()] = block.0;
        }
        for &inst in &body.blocks[block.index()].insts {
            for &v in body.inst_results(inst) {
                defined_in[v.index()] = block.0;
            }
        }
    }
    let mut plans: Vec<VecLoopPlan> = Vec::new();
    let mut touched = vec![false; body.blocks.len()];
    for &header in &cfg.rpo {
        if plans.len() >= VEC_LOOPS_MAX || touched[header.index()] {
            break;
        }
        if body.blocks[header.index()].catch || body.blocks[header.index()].cold {
            continue;
        }
        let hdr_params = &body.blocks[header.index()].params;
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
        if matches!(body.insts[pre_term.index()], InstData::Invoke { .. }) {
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
        } = body.insts[hdr_term.index()]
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
            let InstData::Jump { dest: back } = body.insts[latch_term.index()] else {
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
            let hdr_insts = &body.blocks[header.index()].insts;
            if !hdr_insts[..hdr_insts.len() - 1]
                .iter()
                .all(|&i| crate::util::is_pure(&body.insts[i.index()]))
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
        let latch_insts = &body.blocks[latch.index()].insts;
        if latch_insts.len() < 2 || latch_insts.len() > 16 {
            continue;
        }
        let mut load_info: Option<(Inst, Type, i32, Value)> = None;
        let mut body_ok = true;
        for &inst in &latch_insts[..latch_insts.len() - 1] {
            let data = body.insts[inst.index()];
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
            for &inst in &body.blocks[other.index()].insts {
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
    if plans.is_empty() {
        return false;
    }
    for plan in &plans {
        apply_vec_loop(body, plan);
    }
    true
}
