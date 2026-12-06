use crate::util::{def_data, iconst_of, new_value};
use nanorust_ir::{BinaryOp, Body, Inst, InstData, Lanes, Type, Value, VectorOp, VectorShiftOp};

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
