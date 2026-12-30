use nanorust_ir::{
    AtomicOrdering, BinaryOp, BlockCall, Body, CallConv, Callee, CastOp, FloatCC, FuncId, InstData, IntCC, Linkage, Module, OverflowOp,
    ParamKind, RmwOp, Signature, SymbolRef, Type, UnaryOp, ValueDef,
};

const RAX: u8 = 0;
const RCX: u8 = 1;
const RDX: u8 = 2;
const RSI: u8 = 6;
const RDI: u8 = 7;
const R8: u8 = 8;
const R9: u8 = 9;
const R10: u8 = 10;
const R11: u8 = 11;

const ARG_REGS: [u8; 6] = [RDI, RSI, RDX, RCX, R8, R9];
const ALLOC_REGS: [u8; 8] = [RAX, R10, R11, R8, R9, RDX, RSI, RDI];
const SPILL_ORDER: [u8; 8] = [R10, R11, R8, R9, RDX, RSI, RDI, RAX];

#[derive(Clone, Copy)]
struct ConstEntry {
    serial: u32,
    shift_mask: u32,
    imm: i64,
}

#[derive(Clone, Copy)]
enum FastOp {
    BinImm {
        op: BinaryOp,
        is64: bool,
        r: u32,
        a: u32,
        imm: i64,
    },
    SubFromImm {
        is64: bool,
        r: u32,
        b: u32,
        imm: i64,
    },
    ShiftImm {
        op: BinaryOp,
        is64: bool,
        r: u32,
        a: u32,
        amount: u8,
    },
    BinReg {
        op: BinaryOp,
        is64: bool,
        r: u32,
        a: u32,
        b: u32,
    },
    Unary {
        op: UnaryOp,
        is64: bool,
        r: u32,
        a: u32,
    },
    Cast {
        op: CastOp,
        from64: bool,
        to64: bool,
        r: u32,
        a: u32,
    },
    RetVoid,
    RetImm {
        is64: bool,
        imm: i64,
    },
    RetVal {
        is64: bool,
        v: u32,
    },
}

pub(crate) struct FastLeafState {
    uses: Vec<u32>,
    const_table: Vec<ConstEntry>,
    val_loc: Vec<i16>,
    ops: Vec<FastOp>,
    serial: u32,
}

impl FastLeafState {
    pub(crate) fn new() -> FastLeafState {
        FastLeafState {
            uses: Vec::new(),
            const_table: Vec::new(),
            val_loc: Vec::new(),
            ops: Vec::new(),
            serial: 0,
        }
    }
}

struct CodeWriter<'a> {
    buf: &'a mut Vec<u8>,
    ptr: *mut u8,
    len: usize,
}

impl<'a> CodeWriter<'a> {
    #[inline(always)]
    fn new(buf: &'a mut Vec<u8>, reserve: usize) -> CodeWriter<'a> {
        buf.clear();
        buf.reserve(reserve);
        let ptr = buf.as_mut_ptr();
        CodeWriter { buf, ptr, len: 0 }
    }

    #[inline(always)]
    fn push1(&mut self, a: u8) {
        unsafe {
            self.ptr.add(self.len).write(a);
        }
        self.len += 1;
    }

    #[inline(always)]
    fn push2(&mut self, a: u8, b: u8) {
        let word = u16::from_le_bytes([a, b]);
        unsafe {
            (self.ptr.add(self.len) as *mut u16).write_unaligned(word);
        }
        self.len += 2;
    }

    #[inline(always)]
    fn push3(&mut self, a: u8, b: u8, c: u8) {
        unsafe {
            let p = self.ptr.add(self.len);
            (p as *mut u16).write_unaligned(u16::from_le_bytes([a, b]));
            p.add(2).write(c);
        }
        self.len += 3;
    }

    #[inline(always)]
    fn push4(&mut self, a: u8, b: u8, c: u8, d: u8) {
        let word = u32::from_le_bytes([a, b, c, d]);
        unsafe {
            (self.ptr.add(self.len) as *mut u32).write_unaligned(word);
        }
        self.len += 4;
    }

    #[inline(always)]
    fn push_u32(&mut self, v: u32) {
        unsafe {
            (self.ptr.add(self.len) as *mut u32).write_unaligned(v.to_le());
        }
        self.len += 4;
    }

    #[inline(always)]
    fn push_u64(&mut self, v: u64) {
        unsafe {
            (self.ptr.add(self.len) as *mut u64).write_unaligned(v.to_le());
        }
        self.len += 8;
    }

    #[inline(always)]
    fn rex(&mut self, is64: bool, reg: u8, rm: u8) {
        let bits = (u8::from(is64) << 3) | (((reg >> 3) & 1) << 2) | ((rm >> 3) & 1);
        if bits != 0 {
            self.push1(0x40 | bits);
        }
    }

    #[inline(always)]
    fn mov_rr(&mut self, is64: bool, dst: u8, src: u8) {
        if dst == src && is64 {
            return;
        }
        self.rex(is64, src, dst);
        self.push2(0x89, 0xc0 | ((src & 7) << 3) | (dst & 7));
    }

    #[inline(always)]
    fn load_spill(&mut self, is64: bool, dst: u8, disp8: i8) {
        self.rex(is64, dst, 0);
        self.push4(0x8b, 0x44 | ((dst & 7) << 3), 0x24, disp8 as u8);
    }

    #[inline(always)]
    fn store_spill(&mut self, src: u8, disp8: i8) {
        self.rex(true, src, 0);
        self.push4(0x89, 0x44 | ((src & 7) << 3), 0x24, disp8 as u8);
    }

    #[inline(always)]
    fn mov_imm(&mut self, is64: bool, dst: u8, imm: i64) {
        let val = if is64 { imm } else { imm as u32 as i64 };
        if val == 0 {
            if dst >= 8 {
                self.push1(0x45);
            }
            let d = dst & 7;
            self.push2(0x31, 0xc0 | (d << 3) | d);
            return;
        }
        if !is64 || (val > 0 && val <= u32::MAX as i64) {
            if dst >= 8 {
                self.push1(0x41);
            }
            self.push1(0xb8 | (dst & 7));
            self.push_u32(val as u32);
            return;
        }
        if val >= i32::MIN as i64 && val <= i32::MAX as i64 {
            self.rex(true, 0, dst);
            self.push2(0xc7, 0xc0 | (dst & 7));
            self.push_u32(val as i32 as u32);
            return;
        }
        self.rex(true, 0, dst);
        self.push1(0xb8 | (dst & 7));
        self.push_u64(val as u64);
    }

    #[inline(always)]
    fn alu_ri(&mut self, is64: bool, dst: u8, ext: u8, rax_op: u8, imm: i32) {
        if (-128..=127).contains(&imm) {
            if is64 && dst < 8 {
                self.push4(0x48, 0x83, 0xc0 | (ext << 3) | dst, imm as i8 as u8);
            } else {
                self.rex(is64, 0, dst);
                self.push3(0x83, 0xc0 | (ext << 3) | (dst & 7), imm as i8 as u8);
            }
        } else if dst == RAX {
            if is64 {
                self.push2(0x48, rax_op);
            } else {
                self.push1(rax_op);
            }
            self.push_u32(imm as u32);
        } else {
            self.rex(is64, 0, dst);
            self.push2(0x81, 0xc0 | (ext << 3) | (dst & 7));
            self.push_u32(imm as u32);
        }
    }

    #[inline(always)]
    fn alu_rr(&mut self, is64: bool, opcode: u8, dst: u8, src: u8) {
        if is64 && dst < 8 && src < 8 {
            self.push3(0x48, opcode, 0xc0 | (src << 3) | dst);
        } else {
            self.rex(is64, src, dst);
            self.push2(opcode, 0xc0 | ((src & 7) << 3) | (dst & 7));
        }
    }

    #[inline(always)]
    fn imul_rr(&mut self, is64: bool, dst: u8, src: u8) {
        self.rex(is64, dst, src);
        self.push3(0x0f, 0xaf, 0xc0 | ((dst & 7) << 3) | (src & 7));
    }

    #[inline(always)]
    fn imul_rri(&mut self, is64: bool, dst: u8, src: u8, imm: i32) {
        self.rex(is64, dst, src);
        let modrm = 0xc0 | ((dst & 7) << 3) | (src & 7);
        if (-128..=127).contains(&imm) {
            self.push3(0x6b, modrm, imm as i8 as u8);
        } else {
            self.push2(0x69, modrm);
            self.push_u32(imm as u32);
        }
    }

    #[inline(always)]
    fn shift_ri(&mut self, is64: bool, ext: u8, dst: u8, amount: u8) {
        if is64 && dst < 8 {
            let modrm = 0xc0 | (ext << 3) | dst;
            if amount == 1 {
                self.push3(0x48, 0xd1, modrm);
            } else {
                self.push4(0x48, 0xc1, modrm, amount);
            }
            return;
        }
        self.rex(is64, 0, dst);
        let modrm = 0xc0 | (ext << 3) | (dst & 7);
        if amount == 1 {
            self.push2(0xd1, modrm);
        } else {
            self.push3(0xc1, modrm, amount);
        }
    }

    #[inline(always)]
    fn unary_r(&mut self, is64: bool, ext: u8, dst: u8) {
        self.rex(is64, 0, dst);
        self.push2(0xf7, 0xc0 | (ext << 3) | (dst & 7));
    }

    #[inline(always)]
    fn movsxd(&mut self, dst: u8, src: u8) {
        self.rex(true, dst, src);
        self.push2(0x63, 0xc0 | ((dst & 7) << 3) | (src & 7));
    }

    #[inline(always)]
    fn finish(self) {
        unsafe {
            self.buf.set_len(self.len);
        }
    }
}

#[inline(always)]
fn is_fast_int(ty: Type) -> bool {
    matches!(ty, Type::I32 | Type::I64 | Type::Ptr)
}

#[inline(always)]
fn is_const_int(ty: Type) -> bool {
    matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr)
}

#[inline(always)]
fn signed_bits_fast(ty: Type, raw: u64) -> i64 {
    match ty {
        Type::I8 => raw as i8 as i64,
        Type::I16 => raw as i16 as i64,
        Type::I32 => raw as i32 as i64,
        _ => raw as i64,
    }
}

#[inline(always)]
fn shift_mask_for_ty(ty: Type) -> u32 {
    match ty {
        Type::I8 => 0xff,
        Type::I16 => 0xffff,
        _ => u32::MAX,
    }
}

#[inline(always)]
fn type_mask_u64(ty: Type) -> u64 {
    match ty {
        Type::I8 => 0xff,
        Type::I16 => 0xffff,
        Type::I32 => 0xffff_ffff,
        _ => u64::MAX,
    }
}

#[inline(always)]
fn fold_binary(op: BinaryOp, is64: bool, a: i64, b: i64) -> i64 {
    if is64 {
        let (ua, ub) = (a as u64, b as u64);
        match op {
            BinaryOp::Iadd => ua.wrapping_add(ub) as i64,
            BinaryOp::Isub => ua.wrapping_sub(ub) as i64,
            BinaryOp::Imul => ua.wrapping_mul(ub) as i64,
            BinaryOp::Band => (ua & ub) as i64,
            BinaryOp::Bor => (ua | ub) as i64,
            BinaryOp::Bxor => (ua ^ ub) as i64,
            BinaryOp::Ishl => ua.wrapping_shl((ub & 63) as u32) as i64,
            BinaryOp::Ushr => ua.wrapping_shr((ub & 63) as u32) as i64,
            BinaryOp::Sshr => a.wrapping_shr((ub & 63) as u32),
            BinaryOp::Rotl => ua.rotate_left((ub & 63) as u32) as i64,
            BinaryOp::Rotr => ua.rotate_right((ub & 63) as u32) as i64,
            _ => unreachable!(),
        }
    } else {
        let (ua, ub) = (a as u32, b as u32);
        let r: u32 = match op {
            BinaryOp::Iadd => ua.wrapping_add(ub),
            BinaryOp::Isub => ua.wrapping_sub(ub),
            BinaryOp::Imul => ua.wrapping_mul(ub),
            BinaryOp::Band => ua & ub,
            BinaryOp::Bor => ua | ub,
            BinaryOp::Bxor => ua ^ ub,
            BinaryOp::Ishl => ua.wrapping_shl(ub & 31),
            BinaryOp::Ushr => ua.wrapping_shr(ub & 31),
            BinaryOp::Sshr => (a as i32).wrapping_shr(ub & 31) as u32,
            BinaryOp::Rotl => ua.rotate_left(ub & 31),
            BinaryOp::Rotr => ua.rotate_right(ub & 31),
            _ => unreachable!(),
        };
        r as i32 as i64
    }
}

#[inline(always)]
fn alu_imm_spec(op: BinaryOp) -> (u8, u8, u8) {
    match op {
        BinaryOp::Iadd => (0, 0x05, 0x01),
        BinaryOp::Bor => (1, 0x0d, 0x09),
        BinaryOp::Band => (4, 0x25, 0x21),
        BinaryOp::Isub => (5, 0x2d, 0x29),
        BinaryOp::Bxor => (6, 0x35, 0x31),
        _ => unreachable!(),
    }
}

#[inline(always)]
fn shift_ext(op: BinaryOp) -> u8 {
    match op {
        BinaryOp::Rotl => 0,
        BinaryOp::Rotr => 1,
        BinaryOp::Ishl => 4,
        BinaryOp::Ushr => 5,
        BinaryOp::Sshr => 7,
        _ => unreachable!(),
    }
}

#[inline(always)]
fn try_compile_chain_single_pass(state: &mut FastLeafState, code: &mut Vec<u8>, body: &Body, sig: &Signature) -> bool {
    let entry_block = &body.blocks[body.layout[0]];
    let params = entry_block.params.as_slice();
    let param_count = params.len();
    if param_count > 3 || param_count != sig.params.len() {
        return false;
    }
    let insts = entry_block.insts.as_slice();
    let inst_data = body.insts.raw.as_slice();
    let results_table = body.results.raw.as_slice();
    let pool = body.pool.as_slice();
    let values = body.values.raw.as_slice();
    let val_count = values.len();

    let mut param_vals = [u32::MAX; 3];
    let mut param_is64 = [false; 3];
    for i in 0..param_count {
        let p = params[i].0;
        let pi = p as usize;
        let vd = values[pi];
        if !is_fast_int(vd.ty) || matches!(vd.def, ValueDef::Alias(_)) {
            return false;
        }
        param_vals[i] = p;
        param_is64[i] = !matches!(vd.ty, Type::I32);
    }

    if state.const_table.len() < val_count {
        state.const_table.resize(
            val_count,
            ConstEntry {
                serial: 0,
                shift_mask: 0,
                imm: 0,
            },
        );
    }
    if state.serial == u32::MAX {
        for entry in &mut state.const_table {
            entry.serial = 0;
        }
        state.serial = 0;
    }
    state.serial += 1;
    let serial = state.serial;
    let const_ptr = state.const_table.as_mut_ptr();
    let inst_ptr = inst_data.as_ptr();
    let res_ptr = results_table.as_ptr();
    let pool_ptr = pool.as_ptr();

    let mut w = CodeWriter::new(code, insts.len() * 20 + 64);
    let mut live_val = u32::MAX;
    let mut live_is64 = true;
    let mut rcx_valid = false;
    let mut rcx_val = 0u64;
    let mut last_c_id = u32::MAX;
    let mut last_c_imm = 0i64;
    let mut last_c_mask = 0u32;
    let mut seen_vals = param_count;

    #[inline(always)]
    fn find_param(param_vals: &[u32; 3], count: usize, v: u32) -> Option<usize> {
        if count > 0 && param_vals[0] == v {
            return Some(0);
        }
        if count > 1 && param_vals[1] == v {
            return Some(1);
        }
        if count > 2 && param_vals[2] == v {
            return Some(2);
        }
        None
    }

    for &inst in insts {
        let idx = inst.0 as usize;
        let data = unsafe { &*inst_ptr.add(idx) };
        match *data {
            InstData::Iconst { ty, imm } => {
                if !is_const_int(ty) {
                    return false;
                }
                let rl = unsafe { *res_ptr.add(idx) };
                if rl.len != 1 {
                    return false;
                }
                let r = unsafe { (*pool_ptr.add(rl.start as usize)).0 as usize };
                if r != seen_vals {
                    return false;
                }
                seen_vals += 1;
                let simm = signed_bits_fast(ty, imm as u64);
                let smask = shift_mask_for_ty(ty);
                last_c_id = r as u32;
                last_c_imm = simm;
                last_c_mask = smask;
                unsafe {
                    const_ptr.add(r).write(ConstEntry {
                        serial,
                        shift_mask: smask,
                        imm: simm,
                    });
                }
            }
            InstData::Binary { op, args: [a, b] } => {
                let rl = unsafe { *res_ptr.add(idx) };
                if rl.len != 1 {
                    return false;
                }
                let r_u32 = unsafe { (*pool_ptr.add(rl.start as usize)).0 };
                let r = r_u32 as usize;
                if r != seen_vals {
                    return false;
                }
                seen_vals += 1;
                let au = a.0;
                let bu = b.0;
                let (b_is_const, b_imm, b_mask) = if bu == last_c_id {
                    (true, last_c_imm, last_c_mask)
                } else {
                    let cb = unsafe { *const_ptr.add(bu as usize) };
                    (cb.serial == serial, cb.imm, cb.shift_mask)
                };
                if au == live_val && b_is_const {
                    let is64 = live_is64;
                    match op {
                        BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor => {
                            let imm = b_imm;
                            let eff = if is64 { imm } else { imm as i32 as i64 };
                            let (ext, rax_op, rr_op) = alu_imm_spec(op);
                            if eff == 0 {
                                if op == BinaryOp::Band {
                                    w.push2(0x31, 0xc0);
                                } else if !is64 {
                                    w.push2(0x89, 0xc0);
                                }
                            } else if let Ok(s) = i32::try_from(eff) {
                                if (-128..=127).contains(&s) {
                                    if is64 {
                                        w.push4(0x48, 0x83, 0xc0 | (ext << 3), s as i8 as u8);
                                    } else {
                                        w.push3(0x83, 0xc0 | (ext << 3), s as i8 as u8);
                                    }
                                } else {
                                    if is64 {
                                        w.push2(0x48, rax_op);
                                    } else {
                                        w.push1(rax_op);
                                    }
                                    w.push_u32(s as u32);
                                }
                            } else {
                                let uimm = eff as u64;
                                if !rcx_valid || rcx_val != uimm {
                                    w.push2(0x48, 0xb9);
                                    w.push_u64(uimm);
                                    rcx_valid = true;
                                    rcx_val = uimm;
                                }
                                w.push3(0x48, rr_op, 0xc8);
                            }
                            live_val = r_u32;
                            continue;
                        }
                        BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr => {
                            let bits = if is64 { 64u64 } else { 32u64 };
                            let amount = ((b_imm as u64 & u64::from(b_mask)) % bits) as u8;
                            if amount > 0 {
                                let ext = shift_ext(op);
                                let modrm = 0xc0 | (ext << 3);
                                if is64 {
                                    if amount == 1 {
                                        w.push3(0x48, 0xd1, modrm);
                                    } else {
                                        w.push4(0x48, 0xc1, modrm, amount);
                                    }
                                } else if amount == 1 {
                                    w.push2(0xd1, modrm);
                                } else {
                                    w.push3(0xc1, modrm, amount);
                                }
                            } else if !is64 {
                                w.push2(0x89, 0xc0);
                            }
                            live_val = r_u32;
                            continue;
                        }
                        BinaryOp::Imul => {
                            let eff = if is64 { b_imm } else { b_imm as i32 as i64 };
                            if eff == 0 {
                                w.push2(0x31, 0xc0);
                            } else if eff == 1 {
                                if !is64 {
                                    w.push2(0x89, 0xc0);
                                }
                            } else if eff > 1
                                && (eff as u64).is_power_of_two()
                                && (eff as u64).trailing_zeros() < if is64 { 64 } else { 32 }
                            {
                                w.shift_ri(is64, 4, RAX, (eff as u64).trailing_zeros() as u8);
                            } else if let Ok(s) = i32::try_from(eff) {
                                w.imul_rri(is64, RAX, RAX, s);
                            } else {
                                let uimm = eff as u64;
                                if !rcx_valid || rcx_val != uimm {
                                    w.push2(0x48, 0xb9);
                                    w.push_u64(uimm);
                                    rcx_valid = true;
                                    rcx_val = uimm;
                                }
                                w.imul_rr(true, RAX, RCX);
                            }
                            live_val = r_u32;
                            continue;
                        }
                        _ => return false,
                    }
                }
                if live_val == u32::MAX {
                    if let Some(pidx) = find_param(&param_vals, param_count, au)
                        && b_is_const
                    {
                        let is64 = param_is64[pidx];
                        let preg = ARG_REGS[pidx];
                        w.mov_rr(is64, RAX, preg);
                        live_is64 = is64;
                        match op {
                            BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor => {
                                let eff = if is64 { b_imm } else { b_imm as i32 as i64 };
                                let (ext, rax_op, rr_op) = alu_imm_spec(op);
                                if eff == 0 {
                                    if op == BinaryOp::Band {
                                        w.push2(0x31, 0xc0);
                                    }
                                } else if let Ok(s) = i32::try_from(eff) {
                                    w.alu_ri(is64, RAX, ext, rax_op, s);
                                } else {
                                    let uimm = eff as u64;
                                    if !rcx_valid || rcx_val != uimm {
                                        w.push2(0x48, 0xb9);
                                        w.push_u64(uimm);
                                        rcx_valid = true;
                                        rcx_val = uimm;
                                    }
                                    w.push3(0x48, rr_op, 0xc8);
                                }
                                live_val = r_u32;
                                continue;
                            }
                            BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr => {
                                let bits = if is64 { 64u64 } else { 32u64 };
                                let amount = ((b_imm as u64 & u64::from(b_mask)) % bits) as u8;
                                if amount > 0 {
                                    w.shift_ri(is64, shift_ext(op), RAX, amount);
                                }
                                live_val = r_u32;
                                continue;
                            }
                            BinaryOp::Imul => {
                                let eff = if is64 { b_imm } else { b_imm as i32 as i64 };
                                if eff == 0 {
                                    w.push2(0x31, 0xc0);
                                } else if eff == 1 {
                                } else if eff > 1
                                    && (eff as u64).is_power_of_two()
                                    && (eff as u64).trailing_zeros() < if is64 { 64 } else { 32 }
                                {
                                    w.shift_ri(is64, 4, RAX, (eff as u64).trailing_zeros() as u8);
                                } else if let Ok(s) = i32::try_from(eff) {
                                    w.imul_rri(is64, RAX, RAX, s);
                                } else {
                                    let uimm = eff as u64;
                                    if !rcx_valid || rcx_val != uimm {
                                        w.push2(0x48, 0xb9);
                                        w.push_u64(uimm);
                                        rcx_valid = true;
                                        rcx_val = uimm;
                                    }
                                    w.imul_rr(true, RAX, RCX);
                                }
                                live_val = r_u32;
                                continue;
                            }
                            _ => return false,
                        }
                    }
                    if let (Some(pa), Some(pb)) = (find_param(&param_vals, param_count, au), find_param(&param_vals, param_count, bu)) {
                        let is64 = param_is64[pa];
                        live_is64 = is64;
                        w.mov_rr(is64, RAX, ARG_REGS[pa]);
                        let reg_b = ARG_REGS[pb];
                        match op {
                            BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor => {
                                let (_, _, rr_op) = alu_imm_spec(op);
                                w.alu_rr(is64, rr_op, RAX, reg_b);
                                live_val = r_u32;
                                continue;
                            }
                            BinaryOp::Imul => {
                                w.imul_rr(is64, RAX, reg_b);
                                live_val = r_u32;
                                continue;
                            }
                            _ => return false,
                        }
                    }
                }
                if au == live_val {
                    if let Some(pb) = find_param(&param_vals, param_count, bu) {
                        let is64 = live_is64;
                        let reg_b = ARG_REGS[pb];
                        match op {
                            BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor => {
                                let (_, _, rr_op) = alu_imm_spec(op);
                                w.alu_rr(is64, rr_op, RAX, reg_b);
                                live_val = r_u32;
                                continue;
                            }
                            BinaryOp::Imul => {
                                w.imul_rr(is64, RAX, reg_b);
                                live_val = r_u32;
                                continue;
                            }
                            _ => return false,
                        }
                    }
                    if bu == live_val {
                        let is64 = live_is64;
                        match op {
                            BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor => {
                                let (_, _, rr_op) = alu_imm_spec(op);
                                w.alu_rr(is64, rr_op, RAX, RAX);
                                live_val = r_u32;
                                continue;
                            }
                            BinaryOp::Imul => {
                                w.imul_rr(is64, RAX, RAX);
                                live_val = r_u32;
                                continue;
                            }
                            _ => return false,
                        }
                    }
                }
                return false;
            }
            InstData::Unary { op, arg } => {
                if !matches!(op, UnaryOp::Ineg | UnaryOp::Bnot) {
                    return false;
                }
                let rl = unsafe { *res_ptr.add(idx) };
                if rl.len != 1 {
                    return false;
                }
                let r_u32 = unsafe { (*pool_ptr.add(rl.start as usize)).0 };
                if r_u32 as usize != seen_vals {
                    return false;
                }
                seen_vals += 1;
                let au = arg.0;
                if au == live_val {
                    w.unary_r(live_is64, if op == UnaryOp::Ineg { 3 } else { 2 }, RAX);
                    live_val = r_u32;
                    continue;
                }
                if live_val == u32::MAX
                    && let Some(pa) = find_param(&param_vals, param_count, au)
                {
                    let is64 = param_is64[pa];
                    w.mov_rr(is64, RAX, ARG_REGS[pa]);
                    w.unary_r(is64, if op == UnaryOp::Ineg { 3 } else { 2 }, RAX);
                    live_is64 = is64;
                    live_val = r_u32;
                    continue;
                }
                return false;
            }
            InstData::Cast { op, to, arg } => {
                if !matches!(op, CastOp::Trunc | CastOp::Zext | CastOp::Sext) || !is_fast_int(to) {
                    return false;
                }
                let rl = unsafe { *res_ptr.add(idx) };
                if rl.len != 1 {
                    return false;
                }
                let r_u32 = unsafe { (*pool_ptr.add(rl.start as usize)).0 };
                if r_u32 as usize != seen_vals {
                    return false;
                }
                seen_vals += 1;
                let to64 = !matches!(to, Type::I32);
                let au = arg.0;
                let from64 = if au == live_val {
                    live_is64
                } else if live_val == u32::MAX
                    && let Some(pa) = find_param(&param_vals, param_count, au)
                {
                    let f64 = param_is64[pa];
                    w.mov_rr(f64, RAX, ARG_REGS[pa]);
                    f64
                } else {
                    return false;
                };
                match op {
                    CastOp::Trunc | CastOp::Zext => {
                        if !from64 || !to64 {
                            w.push2(0x89, 0xc0);
                        }
                    }
                    CastOp::Sext => {
                        if !from64 && to64 {
                            w.movsxd(RAX, RAX);
                        }
                    }
                    _ => unreachable!(),
                }
                live_is64 = to64;
                live_val = r_u32;
            }
            InstData::Return { args } => {
                if seen_vals != val_count || args.len as usize != sig.returns.len() {
                    return false;
                }
                if args.len == 1 {
                    let vu = unsafe { (*pool_ptr.add(args.start as usize)).0 };
                    if vu == live_val {
                    } else if let Some(pa) = find_param(&param_vals, param_count, vu) {
                        w.mov_rr(param_is64[pa], RAX, ARG_REGS[pa]);
                    } else {
                        let cv = unsafe { *const_ptr.add(vu as usize) };
                        if cv.serial == serial {
                            let is64 = !matches!(sig.returns[0].ty, Type::I32);
                            w.mov_imm(is64, RAX, cv.imm);
                        } else {
                            return false;
                        }
                    }
                }
                w.push1(0xc3);
                w.finish();
                return true;
            }
            _ => return false,
        }
    }
    false
}

struct RegFile<'a> {
    reg_val: [u32; 16],
    val_loc: &'a mut [i16],
    spill_next: i8,
    rcx_imm: Option<u64>,
    cur_val: u32,
    cur_reg: u8,
}

impl<'a> RegFile<'a> {
    #[inline(always)]
    fn flush_cur(&mut self) {
        if self.cur_val != u32::MAX {
            let v = self.cur_val as usize;
            let r = self.cur_reg;
            self.reg_val[r as usize] = self.cur_val;
            self.val_loc[v] = i16::from(r);
            self.cur_val = u32::MAX;
        }
    }

    #[inline(always)]
    fn alloc_reg(&mut self, w: &mut CodeWriter<'_>, avoid1: u8, avoid2: u8) -> Option<u8> {
        for &r in &ALLOC_REGS {
            if r != avoid1 && r != avoid2 && self.reg_val[r as usize] == u32::MAX {
                return Some(r);
            }
        }
        for &r in &SPILL_ORDER {
            if r != avoid1 && r != avoid2 {
                let evicted = self.reg_val[r as usize];
                if evicted != u32::MAX {
                    if self.spill_next < -120 {
                        return None;
                    }
                    let disp = self.spill_next;
                    self.spill_next = self.spill_next.wrapping_sub(8);
                    w.store_spill(r, disp);
                    self.val_loc[evicted as usize] = i16::from(disp);
                    self.reg_val[r as usize] = u32::MAX;
                    return Some(r);
                }
            }
        }
        None
    }

    #[inline(always)]
    fn load_val(&mut self, w: &mut CodeWriter<'_>, v: usize, is64: bool, avoid1: u8, avoid2: u8) -> Option<u8> {
        let loc = self.val_loc[v];
        if loc >= 0 {
            return Some(loc as u8);
        }
        let r = self.alloc_reg(w, avoid1, avoid2)?;
        w.load_spill(is64, r, loc as i8);
        self.reg_val[r as usize] = v as u32;
        self.val_loc[v] = i16::from(r);
        Some(r)
    }

    #[inline(always)]
    fn release(&mut self, v: usize) {
        let loc = self.val_loc[v];
        if loc >= 0 {
            let r = loc as usize;
            if self.reg_val[r] == v as u32 {
                self.reg_val[r] = u32::MAX;
            }
        }
    }

    #[inline(always)]
    fn bind(&mut self, r: u8, v: usize) {
        self.reg_val[r as usize] = v as u32;
        self.val_loc[v] = i16::from(r);
    }

    #[inline(always)]
    fn load_imm64(&mut self, w: &mut CodeWriter<'_>, imm: u64, avoid1: u8, avoid2: u8) -> Option<u8> {
        if avoid1 != RCX && avoid2 != RCX && self.reg_val[RCX as usize] == u32::MAX {
            if self.rcx_imm != Some(imm) {
                w.push2(0x48, 0xb9);
                w.push_u64(imm);
                self.rcx_imm = Some(imm);
            }
            return Some(RCX);
        }
        let r = self.alloc_reg(w, avoid1, avoid2)?;
        w.mov_imm(true, r, imm as i64);
        Some(r)
    }
}

#[inline(always)]
fn emit_bin_imm_in_place(w: &mut CodeWriter<'_>, rf: &mut RegFile<'_>, op: BinaryOp, is64: bool, dst: u8, imm: i64) -> bool {
    if op == BinaryOp::Imul {
        let eff = if is64 { imm } else { imm as i32 as i64 };
        if eff == 0 {
            w.mov_imm(is64, dst, 0);
        } else if eff == 1 {
            if !is64 {
                w.mov_rr(false, dst, dst);
            }
        } else if eff > 1 && (eff as u64).is_power_of_two() && (eff as u64).trailing_zeros() < if is64 { 64 } else { 32 } {
            w.shift_ri(is64, 4, dst, (eff as u64).trailing_zeros() as u8);
        } else if let Ok(small) = i32::try_from(eff) {
            w.imul_rri(is64, dst, dst, small);
        } else {
            let Some(ir) = rf.load_imm64(w, eff as u64, dst, 255) else {
                return false;
            };
            w.imul_rr(is64, dst, ir);
        }
        return true;
    }
    let eff = if is64 { imm } else { imm as i32 as i64 };
    if eff == 0 {
        if op == BinaryOp::Band {
            w.mov_imm(is64, dst, 0);
        } else if !is64 {
            w.mov_rr(false, dst, dst);
        }
        return true;
    }
    let (ext, rax_op, rr_op) = alu_imm_spec(op);
    let small = if is64 { i32::try_from(eff).ok() } else { Some(eff as i32) };
    if let Some(s) = small {
        w.alu_ri(is64, dst, ext, rax_op, s);
    } else {
        let Some(ir) = rf.load_imm64(w, eff as u64, dst, 255) else {
            return false;
        };
        w.alu_rr(is64, rr_op, dst, ir);
    }
    true
}

pub(crate) fn try_compile_fast_leaf(state: &mut FastLeafState, code: &mut Vec<u8>, body: &Body, sig: &Signature) -> bool {
    if body.layout.len() != 1
        || !body.slots.is_empty()
        || sig.call_conv != CallConv::C
        || sig.variadic.is_some()
        || sig.params.len() > 6
        || sig.returns.len() > 1
    {
        return false;
    }
    for param in &sig.params {
        if param.kind != ParamKind::Plain || !is_fast_int(param.ty) {
            return false;
        }
    }
    if let Some(ret) = sig.returns.first()
        && (ret.kind != ParamKind::Plain || !is_fast_int(ret.ty))
    {
        return false;
    }
    if try_compile_chain_single_pass(state, code, body, sig) {
        return true;
    }
    let entry_block = &body.blocks[body.layout[0]];
    let params = entry_block.params.as_slice();
    if params.len() != sig.params.len() {
        return false;
    }
    let insts = entry_block.insts.as_slice();
    let Some(&last_inst) = insts.last() else {
        return false;
    };
    let inst_data = body.insts.raw.as_slice();
    if !matches!(inst_data[last_inst.0 as usize], InstData::Return { .. }) {
        return false;
    }
    let results_table = body.results.raw.as_slice();
    let pool = body.pool.as_slice();
    let values = body.values.raw.as_slice();
    let val_count = values.len();

    if state.uses.len() < val_count {
        state.uses.resize(val_count, 0);
        state.val_loc.resize(val_count, 0);
    }
    if state.const_table.len() < val_count {
        state.const_table.resize(
            val_count,
            ConstEntry {
                serial: 0,
                shift_mask: 0,
                imm: 0,
            },
        );
    }
    if state.serial == u32::MAX {
        for entry in &mut state.const_table {
            entry.serial = 0;
        }
        state.serial = 0;
    }
    state.serial += 1;
    let serial = state.serial;
    state.ops.clear();
    state.ops.reserve(insts.len());

    let uses = &mut state.uses[..val_count];
    let consts = &mut state.const_table[..val_count];
    let ops = &mut state.ops;

    let mut seen_vals = params.len();
    for &p in params {
        let idx = p.0 as usize;
        if !is_fast_int(values[idx].ty) || matches!(values[idx].def, ValueDef::Alias(_)) {
            return false;
        }
        uses[idx] = 0;
        consts[idx].serial = 0;
    }

    for &inst in insts {
        let i = inst.0 as usize;
        match inst_data[i] {
            InstData::Iconst { ty, imm } => {
                if !is_const_int(ty) {
                    return false;
                }
                let rl = results_table[i];
                if rl.len != 1 {
                    return false;
                }
                let r = pool[rl.start as usize].0 as usize;
                seen_vals += 1;
                consts[r] = ConstEntry {
                    serial,
                    shift_mask: shift_mask_for_ty(ty),
                    imm: signed_bits_fast(ty, imm as u64),
                };
                uses[r] = 0;
            }
            InstData::Binary { op, args: [a, b] } => {
                let ai = a.0 as usize;
                let bi = b.0 as usize;
                let ty = values[ai].ty;
                if !is_fast_int(ty) {
                    return false;
                }
                let is64 = !matches!(ty, Type::I32);
                let rl = results_table[i];
                if rl.len != 1 {
                    return false;
                }
                let r = pool[rl.start as usize].0 as usize;
                seen_vals += 1;
                uses[r] = 0;
                let ca = consts[ai];
                let cb = consts[bi];
                let a_const = ca.serial == serial;
                let b_const = cb.serial == serial;
                match op {
                    BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul => {
                        if a_const && b_const {
                            consts[r] = ConstEntry {
                                serial,
                                shift_mask: shift_mask_for_ty(ty),
                                imm: fold_binary(op, is64, ca.imm, cb.imm),
                            };
                            continue;
                        }
                        consts[r].serial = 0;
                        let comm = op != BinaryOp::Isub;
                        if b_const {
                            let imm = cb.imm;
                            let eff = if is64 { imm } else { imm as i32 as i64 };
                            if eff == 0 && matches!(op, BinaryOp::Imul | BinaryOp::Band) {
                                consts[r] = ConstEntry {
                                    serial,
                                    shift_mask: shift_mask_for_ty(ty),
                                    imm: 0,
                                };
                                continue;
                            }
                            uses[ai] += 1;
                            ops.push(FastOp::BinImm {
                                op,
                                is64,
                                r: r as u32,
                                a: ai as u32,
                                imm,
                            });
                        } else if a_const {
                            let imm = ca.imm;
                            if comm {
                                let eff = if is64 { imm } else { imm as i32 as i64 };
                                if eff == 0 && matches!(op, BinaryOp::Imul | BinaryOp::Band) {
                                    consts[r] = ConstEntry {
                                        serial,
                                        shift_mask: shift_mask_for_ty(ty),
                                        imm: 0,
                                    };
                                    continue;
                                }
                                uses[bi] += 1;
                                ops.push(FastOp::BinImm {
                                    op,
                                    is64,
                                    r: r as u32,
                                    a: bi as u32,
                                    imm,
                                });
                            } else {
                                uses[bi] += 1;
                                ops.push(FastOp::SubFromImm {
                                    is64,
                                    r: r as u32,
                                    b: bi as u32,
                                    imm,
                                });
                            }
                        } else {
                            uses[ai] += 1;
                            uses[bi] += 1;
                            ops.push(FastOp::BinReg {
                                op,
                                is64,
                                r: r as u32,
                                a: ai as u32,
                                b: bi as u32,
                            });
                        }
                    }
                    BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr => {
                        if !b_const {
                            return false;
                        }
                        let bits = if is64 { 64u64 } else { 32u64 };
                        let amount = ((cb.imm as u64 & u64::from(cb.shift_mask)) % bits) as u8;
                        if a_const {
                            consts[r] = ConstEntry {
                                serial,
                                shift_mask: shift_mask_for_ty(ty),
                                imm: fold_binary(op, is64, ca.imm, i64::from(amount)),
                            };
                            continue;
                        }
                        consts[r].serial = 0;
                        uses[ai] += 1;
                        ops.push(FastOp::ShiftImm {
                            op,
                            is64,
                            r: r as u32,
                            a: ai as u32,
                            amount,
                        });
                    }
                    _ => return false,
                }
            }
            InstData::Unary { op, arg } => {
                let ai = arg.0 as usize;
                let ty = values[ai].ty;
                if !matches!(op, UnaryOp::Ineg | UnaryOp::Bnot) || !is_fast_int(ty) {
                    return false;
                }
                let is64 = !matches!(ty, Type::I32);
                let rl = results_table[i];
                if rl.len != 1 {
                    return false;
                }
                let r = pool[rl.start as usize].0 as usize;
                seen_vals += 1;
                uses[r] = 0;
                if consts[ai].serial == serial {
                    let v = consts[ai].imm;
                    consts[r] = ConstEntry {
                        serial,
                        shift_mask: shift_mask_for_ty(ty),
                        imm: match (op, is64) {
                            (UnaryOp::Ineg, true) => v.wrapping_neg(),
                            (UnaryOp::Ineg, false) => (v as i32).wrapping_neg() as i64,
                            (UnaryOp::Bnot, true) => !v,
                            (UnaryOp::Bnot, false) => !(v as i32) as i64,
                            _ => unreachable!(),
                        },
                    };
                    continue;
                }
                consts[r].serial = 0;
                uses[ai] += 1;
                ops.push(FastOp::Unary {
                    op,
                    is64,
                    r: r as u32,
                    a: ai as u32,
                });
            }
            InstData::Cast { op, to, arg } => {
                let ai = arg.0 as usize;
                let from = values[ai].ty;
                if !matches!(op, CastOp::Trunc | CastOp::Zext | CastOp::Sext) || !is_fast_int(to) || !is_fast_int(from) {
                    return false;
                }
                let rl = results_table[i];
                if rl.len != 1 {
                    return false;
                }
                let r = pool[rl.start as usize].0 as usize;
                seen_vals += 1;
                uses[r] = 0;
                if consts[ai].serial == serial {
                    let v = consts[ai].imm;
                    consts[r] = ConstEntry {
                        serial,
                        shift_mask: shift_mask_for_ty(to),
                        imm: match op {
                            CastOp::Trunc => signed_bits_fast(to, v as u64),
                            CastOp::Zext => (v as u64 & type_mask_u64(from)) as i64,
                            CastOp::Sext => signed_bits_fast(from, v as u64),
                            _ => unreachable!(),
                        },
                    };
                    continue;
                }
                consts[r].serial = 0;
                uses[ai] += 1;
                ops.push(FastOp::Cast {
                    op,
                    from64: !matches!(from, Type::I32),
                    to64: !matches!(to, Type::I32),
                    r: r as u32,
                    a: ai as u32,
                });
            }
            InstData::Return { args } => {
                if args.len as usize != sig.returns.len() {
                    return false;
                }
                if args.len == 0 {
                    ops.push(FastOp::RetVoid);
                } else {
                    let v = pool[args.start as usize].0 as usize;
                    let is64 = !matches!(values[v].ty, Type::I32);
                    if consts[v].serial == serial {
                        ops.push(FastOp::RetImm { is64, imm: consts[v].imm });
                    } else {
                        uses[v] += 1;
                        ops.push(FastOp::RetVal { is64, v: v as u32 });
                    }
                }
            }
            _ => return false,
        }
    }

    if seen_vals != val_count {
        return false;
    }

    let mut w = CodeWriter::new(code, ops.len() * 40 + 64);
    let mut rf = RegFile {
        reg_val: [u32::MAX; 16],
        val_loc: &mut state.val_loc[..val_count],
        spill_next: -8,
        rcx_imm: None,
        cur_val: u32::MAX,
        cur_reg: RAX,
    };
    for (idx, &p) in params.iter().enumerate() {
        let pi = p.0 as usize;
        if uses[pi] > 0 {
            rf.bind(ARG_REGS[idx], pi);
        }
    }

    for &op in ops.iter() {
        match op {
            FastOp::BinImm { op, is64, r, a, imm } => {
                let ri = r as usize;
                let ai = a as usize;
                if a == rf.cur_val && uses[ai] == 1 && uses[ri] > 0 {
                    let dst = rf.cur_reg;
                    if !emit_bin_imm_in_place(&mut w, &mut rf, op, is64, dst, imm) {
                        return false;
                    }
                    rf.cur_val = r;
                    continue;
                }
                rf.flush_cur();
                let a_dead = uses[ai] == 1;
                uses[ai] -= 1;
                if uses[ri] == 0 {
                    if a_dead {
                        rf.release(ai);
                    }
                    continue;
                }
                let Some(src_r) = rf.load_val(&mut w, ai, is64, 255, 255) else {
                    return false;
                };
                if op == BinaryOp::Imul {
                    let dst_r = if a_dead {
                        rf.release(ai);
                        src_r
                    } else {
                        let Some(nr) = rf.alloc_reg(&mut w, src_r, 255) else {
                            return false;
                        };
                        nr
                    };
                    let eff = if is64 { imm } else { imm as i32 as i64 };
                    if dst_r != src_r {
                        if let Ok(small) = i32::try_from(eff)
                            && eff != 0
                            && eff != 1
                            && !(eff > 1 && (eff as u64).is_power_of_two() && (eff as u64).trailing_zeros() < if is64 { 64 } else { 32 })
                        {
                            w.imul_rri(is64, dst_r, src_r, small);
                            rf.cur_val = r;
                            rf.cur_reg = dst_r;
                            continue;
                        }
                        w.mov_rr(is64, dst_r, src_r);
                    }
                    if !emit_bin_imm_in_place(&mut w, &mut rf, op, is64, dst_r, imm) {
                        return false;
                    }
                    rf.cur_val = r;
                    rf.cur_reg = dst_r;
                    continue;
                }
                let eff = if is64 { imm } else { imm as i32 as i64 };
                let small = if is64 { i32::try_from(eff).ok() } else { Some(eff as i32) };
                let dst_r = if a_dead {
                    rf.release(ai);
                    if src_r != RAX && rf.reg_val[RAX as usize] == u32::MAX && small.is_some_and(|s| !(-128..=127).contains(&s)) {
                        w.mov_rr(is64, RAX, src_r);
                        RAX
                    } else {
                        src_r
                    }
                } else {
                    let Some(nr) = rf.alloc_reg(&mut w, src_r, 255) else {
                        return false;
                    };
                    w.mov_rr(is64, nr, src_r);
                    nr
                };
                if !emit_bin_imm_in_place(&mut w, &mut rf, op, is64, dst_r, imm) {
                    return false;
                }
                rf.cur_val = r;
                rf.cur_reg = dst_r;
            }
            FastOp::ShiftImm { op, is64, r, a, amount } => {
                let ri = r as usize;
                let ai = a as usize;
                if a == rf.cur_val && uses[ai] == 1 && uses[ri] > 0 {
                    let dst = rf.cur_reg;
                    if amount > 0 {
                        w.shift_ri(is64, shift_ext(op), dst, amount);
                    } else if !is64 {
                        w.mov_rr(false, dst, dst);
                    }
                    rf.cur_val = r;
                    continue;
                }
                rf.flush_cur();
                let a_dead = uses[ai] == 1;
                uses[ai] -= 1;
                if uses[ri] == 0 {
                    if a_dead {
                        rf.release(ai);
                    }
                    continue;
                }
                let Some(src_r) = rf.load_val(&mut w, ai, is64, 255, 255) else {
                    return false;
                };
                let dst_r = if a_dead {
                    rf.release(ai);
                    src_r
                } else {
                    let Some(nr) = rf.alloc_reg(&mut w, src_r, 255) else {
                        return false;
                    };
                    w.mov_rr(is64, nr, src_r);
                    nr
                };
                if amount > 0 {
                    w.shift_ri(is64, shift_ext(op), dst_r, amount);
                } else if !is64 && dst_r == src_r {
                    w.mov_rr(false, dst_r, src_r);
                }
                rf.cur_val = r;
                rf.cur_reg = dst_r;
            }
            FastOp::SubFromImm { is64, r, b, imm } => {
                rf.flush_cur();
                let ri = r as usize;
                let bi = b as usize;
                let b_dead = uses[bi] == 1;
                uses[bi] -= 1;
                if uses[ri] == 0 {
                    if b_dead {
                        rf.release(bi);
                    }
                    continue;
                }
                let Some(rhs_r) = rf.load_val(&mut w, bi, is64, 255, 255) else {
                    return false;
                };
                let Some(dst_r) = rf.alloc_reg(&mut w, rhs_r, 255) else {
                    return false;
                };
                w.mov_imm(is64, dst_r, imm);
                w.alu_rr(is64, 0x29, dst_r, rhs_r);
                if b_dead {
                    rf.release(bi);
                }
                rf.cur_val = r;
                rf.cur_reg = dst_r;
            }
            FastOp::BinReg { op, is64, r, a, b } => {
                rf.flush_cur();
                let ri = r as usize;
                let ai = a as usize;
                let bi = b as usize;
                let same = ai == bi;
                let a_dead = uses[ai] == if same { 2 } else { 1 };
                let b_dead = uses[bi] == if same { 2 } else { 1 };
                uses[ai] -= 1;
                uses[bi] -= 1;
                if uses[ri] == 0 {
                    if a_dead {
                        rf.release(ai);
                    }
                    if b_dead && !same {
                        rf.release(bi);
                    }
                    continue;
                }
                let Some(lr) = rf.load_val(&mut w, ai, is64, 255, 255) else {
                    return false;
                };
                let rr = if same {
                    lr
                } else {
                    let Some(reg) = rf.load_val(&mut w, bi, is64, lr, 255) else {
                        return false;
                    };
                    reg
                };
                let comm = op != BinaryOp::Isub;
                let (dst_r, other_r) = if a_dead {
                    rf.release(ai);
                    if b_dead && !same {
                        rf.release(bi);
                    }
                    (lr, rr)
                } else if b_dead && comm {
                    rf.release(bi);
                    (rr, lr)
                } else {
                    let Some(nr) = rf.alloc_reg(&mut w, lr, rr) else {
                        return false;
                    };
                    w.mov_rr(is64, nr, lr);
                    if b_dead {
                        rf.release(bi);
                    }
                    (nr, rr)
                };
                if op == BinaryOp::Imul {
                    w.imul_rr(is64, dst_r, other_r);
                } else {
                    let (_, _, rr_op) = alu_imm_spec(op);
                    w.alu_rr(is64, rr_op, dst_r, other_r);
                }
                rf.cur_val = r;
                rf.cur_reg = dst_r;
            }
            FastOp::Unary { op, is64, r, a } => {
                let ri = r as usize;
                let ai = a as usize;
                let ext = if op == UnaryOp::Ineg { 3 } else { 2 };
                if a == rf.cur_val && uses[ai] == 1 && uses[ri] > 0 {
                    w.unary_r(is64, ext, rf.cur_reg);
                    rf.cur_val = r;
                    continue;
                }
                rf.flush_cur();
                let a_dead = uses[ai] == 1;
                uses[ai] -= 1;
                if uses[ri] == 0 {
                    if a_dead {
                        rf.release(ai);
                    }
                    continue;
                }
                let Some(src_r) = rf.load_val(&mut w, ai, is64, 255, 255) else {
                    return false;
                };
                let dst_r = if a_dead {
                    rf.release(ai);
                    src_r
                } else {
                    let Some(nr) = rf.alloc_reg(&mut w, src_r, 255) else {
                        return false;
                    };
                    w.mov_rr(is64, nr, src_r);
                    nr
                };
                w.unary_r(is64, ext, dst_r);
                rf.cur_val = r;
                rf.cur_reg = dst_r;
            }
            FastOp::Cast { op, from64, to64, r, a } => {
                rf.flush_cur();
                let ri = r as usize;
                let ai = a as usize;
                let a_dead = uses[ai] == 1;
                uses[ai] -= 1;
                if uses[ri] == 0 {
                    if a_dead {
                        rf.release(ai);
                    }
                    continue;
                }
                let Some(src_r) = rf.load_val(&mut w, ai, from64, 255, 255) else {
                    return false;
                };
                let dst_r = if a_dead {
                    rf.release(ai);
                    src_r
                } else {
                    let Some(nr) = rf.alloc_reg(&mut w, src_r, 255) else {
                        return false;
                    };
                    nr
                };
                match op {
                    CastOp::Trunc | CastOp::Zext => {
                        if !from64 || !to64 {
                            w.mov_rr(false, dst_r, src_r);
                        } else {
                            w.mov_rr(true, dst_r, src_r);
                        }
                    }
                    CastOp::Sext => {
                        if !from64 && to64 {
                            w.movsxd(dst_r, src_r);
                        } else {
                            w.mov_rr(from64, dst_r, src_r);
                        }
                    }
                    _ => unreachable!(),
                }
                rf.cur_val = r;
                rf.cur_reg = dst_r;
            }
            FastOp::RetVoid => {
                w.push1(0xc3);
                w.finish();
                return true;
            }
            FastOp::RetImm { is64, imm } => {
                w.mov_imm(is64, RAX, imm);
                w.push1(0xc3);
                w.finish();
                return true;
            }
            FastOp::RetVal { is64, v } => {
                if v == rf.cur_val {
                    if rf.cur_reg != RAX || !is64 {
                        w.mov_rr(is64, RAX, rf.cur_reg);
                    }
                } else {
                    rf.flush_cur();
                    let loc = rf.val_loc[v as usize];
                    if loc >= 0 {
                        let r = loc as u8;
                        if r != RAX || !is64 {
                            w.mov_rr(is64, RAX, r);
                        }
                    } else {
                        w.load_spill(is64, RAX, loc as i8);
                    }
                }
                w.push1(0xc3);
                w.finish();
                return true;
            }
        }
    }
    false
}

const ALL_HW_REGS: [u8; 11] = [R8, R9, R11, RDX, RDI, RSI, 12, 13, 14, 15, 3];

#[repr(C)]
pub(crate) struct DebugBuf {
    ptr: *mut u8,
    end: *mut u8,
    base: *const u8,
}

impl DebugBuf {
    #[inline(always)]
    pub(crate) fn open(out: &mut Vec<u8>, hint: usize) -> Self {
        if out.capacity() - out.len() < hint {
            out.reserve(hint);
        }
        let base = out.as_ptr();
        let ptr = unsafe { out.as_mut_ptr().add(out.len()) };
        let end = unsafe { out.as_mut_ptr().add(out.capacity()) };
        Self { ptr, end, base }
    }

    #[inline(always)]
    pub(crate) fn open_at(out: &mut Vec<u8>, base_len: usize, hint: usize) -> Self {
        if out.capacity() - out.len() < hint {
            out.reserve(hint);
        }
        let base = unsafe { out.as_ptr().add(base_len) };
        let ptr = unsafe { out.as_mut_ptr().add(out.len()) };
        let end = unsafe { out.as_mut_ptr().add(out.capacity()) };
        Self { ptr, end, base }
    }

    #[inline(always)]
    pub(crate) fn ensure(&mut self, out: &mut Vec<u8>, need: usize) {
        if (self.end as usize).wrapping_sub(self.ptr as usize) < need {
            self.grow_cold(out, need);
        }
    }

    #[inline(always)]
    pub(crate) fn ensure_at(&mut self, out: &mut Vec<u8>, base_len: usize, need: usize) {
        if (self.end as usize).wrapping_sub(self.ptr as usize) < need {
            self.grow_cold_at(out, base_len, need);
        }
    }

    #[cold]
    #[inline(never)]
    fn grow_cold(&mut self, out: &mut Vec<u8>, need: usize) {
        self.sync(out);
        out.reserve(need.max(1024));
        self.base = out.as_ptr();
        self.ptr = unsafe { out.as_mut_ptr().add(out.len()) };
        self.end = unsafe { out.as_mut_ptr().add(out.capacity()) };
    }

    #[cold]
    #[inline(never)]
    fn grow_cold_at(&mut self, out: &mut Vec<u8>, base_len: usize, need: usize) {
        self.sync_at(out, base_len);
        out.reserve(need.max(1024));
        self.base = unsafe { out.as_ptr().add(base_len) };
        self.ptr = unsafe { out.as_mut_ptr().add(out.len()) };
        self.end = unsafe { out.as_mut_ptr().add(out.capacity()) };
    }

    #[inline(always)]
    pub(crate) fn sync(&self, out: &mut Vec<u8>) {
        unsafe {
            out.set_len(self.ptr.offset_from(self.base) as usize);
        }
    }

    #[inline(always)]
    pub(crate) fn sync_at(&self, out: &mut Vec<u8>, base_len: usize) {
        unsafe {
            out.set_len(base_len + self.ptr.offset_from(self.base) as usize);
        }
    }

    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        unsafe { self.ptr.offset_from(self.base) as usize }
    }

    #[inline(always)]
    pub(crate) fn push(&mut self, b: u8) {
        unsafe {
            self.ptr.write(b);
            self.ptr = self.ptr.add(1);
        }
    }

    #[inline(always)]
    pub(crate) fn extend_from_slice(&mut self, s: &[u8]) {
        let n = s.len();
        unsafe {
            std::ptr::copy_nonoverlapping(s.as_ptr(), self.ptr, n);
            self.ptr = self.ptr.add(n);
        }
    }

    #[inline(always)]
    fn as_fast_mut(&mut self) -> &mut FastBuf {
        unsafe { &mut *(self as *mut DebugBuf as *mut FastBuf) }
    }
}

#[repr(C)]
struct FastBuf {
    ptr: *mut u8,
    end: *mut u8,
    base: *const u8,
}

impl FastBuf {
    #[inline(always)]
    fn with<R>(out: &mut Vec<u8>, max_bytes: usize, f: impl FnOnce(&mut FastBuf) -> R) -> R {
        if out.capacity() - out.len() < max_bytes {
            out.reserve(max_bytes);
        }
        let base = out.as_ptr();
        let mut buf = FastBuf {
            ptr: unsafe { out.as_mut_ptr().add(out.len()) },
            end: std::ptr::null_mut(),
            base,
        };
        let r = f(&mut buf);
        unsafe {
            out.set_len(buf.len());
        }
        r
    }

    #[inline(always)]
    fn len(&self) -> usize {
        unsafe { self.ptr.offset_from(self.base) as usize }
    }

    #[inline(always)]
    fn push(&mut self, b: u8) {
        unsafe {
            self.ptr.write(b);
            self.ptr = self.ptr.add(1);
        }
    }

    #[inline(always)]
    fn put2(&mut self, a: u8, b: u8) {
        unsafe {
            (self.ptr as *mut u16).write_unaligned(u16::from_le_bytes([a, b]));
            self.ptr = self.ptr.add(2);
        }
    }

    #[inline(always)]
    fn put3(&mut self, a: u8, b: u8, c: u8) {
        unsafe {
            (self.ptr as *mut u16).write_unaligned(u16::from_le_bytes([a, b]));
            self.ptr.add(2).write(c);
            self.ptr = self.ptr.add(3);
        }
    }

    #[inline(always)]
    fn put4(&mut self, a: u8, b: u8, c: u8, d: u8) {
        unsafe {
            (self.ptr as *mut u32).write_unaligned(u32::from_le_bytes([a, b, c, d]));
            self.ptr = self.ptr.add(4);
        }
    }

    #[inline(always)]
    fn put_u32(&mut self, v: u32) {
        unsafe {
            (self.ptr as *mut u32).write_unaligned(v.to_le());
            self.ptr = self.ptr.add(4);
        }
    }

    #[inline(always)]
    fn put_u64(&mut self, v: u64) {
        unsafe {
            (self.ptr as *mut u64).write_unaligned(v.to_le());
            self.ptr = self.ptr.add(8);
        }
    }

    #[inline(always)]
    fn extend_from_slice(&mut self, s: &[u8]) {
        unsafe {
            std::ptr::copy_nonoverlapping(s.as_ptr(), self.ptr, s.len());
            self.ptr = self.ptr.add(s.len());
        }
    }
}

#[inline(always)]
fn push_rex(code: &mut FastBuf, is64: bool, reg: u8, rm: u8) {
    let bits = (u8::from(is64) << 3) | (((reg >> 3) & 1) << 2) | ((rm >> 3) & 1);
    if bits != 0 {
        code.push(0x40 | bits);
    }
}

#[inline(always)]
fn push_base_disp(code: &mut FastBuf, use_rsp: bool, rsp_bias: i32, reg: u8, disp: i32) {
    let r = (reg & 7) << 3;
    if use_rsp {
        if disp == 0 {
            code.put2(0x04 | r, 0x24);
        } else if (-128..=127).contains(&disp) {
            code.put3(0x44 | r, 0x24, disp as i8 as u8);
        } else {
            code.put2(0x84 | r, 0x24);
            code.put_u32(disp as u32);
        }
    } else if (-128..=127).contains(&disp) {
        code.put2(0x45 | r, disp as i8 as u8);
    } else if rsp_bias > 0 && (0..=127).contains(&(disp + rsp_bias)) {
        let rd = disp + rsp_bias;
        if rd == 0 {
            code.put2(0x04 | r, 0x24);
        } else {
            code.put3(0x44 | r, 0x24, rd as u8);
        }
    } else {
        code.push(0x85 | r);
        code.put_u32(disp as u32);
    }
}

#[inline(always)]
fn emit_load_plain_mem(code: &mut FastBuf, use_rsp: bool, rsp_bias: i32, dst: u8, width: usize, disp: i32) {
    if !use_rsp {
        let r = (dst & 7) << 3;
        if (-128..=127).contains(&disp) {
            let modrm = 0x45 | r;
            let d8 = disp as i8 as u8;
            match width {
                0 => {
                    if dst >= 8 {
                        code.push(0x44);
                    }
                    code.put4(0x0f, 0xb6, modrm, d8);
                }
                1 => {
                    if dst >= 8 {
                        code.push(0x44);
                    }
                    code.put4(0x0f, 0xb7, modrm, d8);
                }
                2 => {
                    if dst >= 8 {
                        code.put4(0x44, 0x8b, modrm, d8);
                    } else {
                        code.put3(0x8b, modrm, d8);
                    }
                }
                _ => {
                    code.put4(0x48 | ((dst >> 3) << 2), 0x8b, modrm, d8);
                }
            }
            return;
        }
        if rsp_bias == 0 {
            let modrm = 0x85 | r;
            match width {
                0 => {
                    if dst >= 8 {
                        code.put4(0x44, 0x0f, 0xb6, modrm);
                    } else {
                        code.put3(0x0f, 0xb6, modrm);
                    }
                }
                1 => {
                    if dst >= 8 {
                        code.put4(0x44, 0x0f, 0xb7, modrm);
                    } else {
                        code.put3(0x0f, 0xb7, modrm);
                    }
                }
                2 => {
                    if dst >= 8 {
                        code.put3(0x44, 0x8b, modrm);
                    } else {
                        code.put2(0x8b, modrm);
                    }
                }
                _ => {
                    code.put3(0x48 | ((dst >> 3) << 2), 0x8b, modrm);
                }
            }
            code.put_u32(disp as u32);
            return;
        }
    }
    match width {
        0 => {
            push_rex(code, false, dst, 0);
            code.put2(0x0f, 0xb6);
            push_base_disp(code, use_rsp, rsp_bias, dst, disp);
        }
        1 => {
            push_rex(code, false, dst, 0);
            code.put2(0x0f, 0xb7);
            push_base_disp(code, use_rsp, rsp_bias, dst, disp);
        }
        2 => {
            push_rex(code, false, dst, 0);
            code.push(0x8b);
            push_base_disp(code, use_rsp, rsp_bias, dst, disp);
        }
        _ => {
            push_rex(code, true, dst, 0);
            code.push(0x8b);
            push_base_disp(code, use_rsp, rsp_bias, dst, disp);
        }
    }
}

const COND_CODES: [u8; 10] = [0x04, 0x05, 0x0c, 0x0e, 0x0f, 0x0d, 0x02, 0x06, 0x07, 0x03];
const ALU_RM_OPS: [u8; 5] = [0x03, 0x2b, 0x23, 0x0b, 0x33];
const ALU_RAX_IMM32_OPS: [u8; 5] = [0x05, 0x2d, 0x25, 0x0d, 0x35];
const SHIFT_EXTS: [u8; 3] = [4, 5, 7];

#[inline(always)]
fn push_reg_disp(code: &mut FastBuf, base: u8, reg: u8, disp: i32) {
    let b = base & 7;
    let r = (reg & 7) << 3;
    if disp == 0 && b != 5 {
        if b == 4 {
            code.put2(r | b, 0x24);
        } else {
            code.push(r | b);
        }
    } else if (-128..=127).contains(&disp) {
        if b == 4 {
            code.put3(0x40 | r | b, 0x24, disp as i8 as u8);
        } else {
            code.put2(0x40 | r | b, disp as i8 as u8);
        }
    } else {
        if b == 4 {
            code.put2(0x80 | r | b, 0x24);
        } else {
            code.push(0x80 | r | b);
        }
        code.put_u32(disp as u32);
    }
}

#[inline(always)]
fn emit_load_plain_base(code: &mut FastBuf, base: u8, dst: u8, width: usize, disp: i32) {
    match width {
        0 => {
            push_rex(code, false, dst, base);
            code.put2(0x0f, 0xb6);
        }
        1 => {
            push_rex(code, false, dst, base);
            code.put2(0x0f, 0xb7);
        }
        2 => {
            push_rex(code, false, dst, base);
            code.push(0x8b);
        }
        _ => {
            push_rex(code, true, dst, base);
            code.push(0x8b);
        }
    }
    push_reg_disp(code, base, dst, disp);
}

#[inline(always)]
fn emit_load_signed_mem(code: &mut FastBuf, use_rsp: bool, rsp_bias: i32, dst: u8, width: usize, disp: i32) {
    let rex = 0x48 | ((dst >> 3) << 2);
    if !use_rsp {
        let r = (dst & 7) << 3;
        if (-128..=127).contains(&disp) {
            let modrm = 0x45 | r;
            let d8 = disp as i8 as u8;
            match width {
                0 => {
                    code.put4(rex, 0x0f, 0xbe, modrm);
                    code.push(d8);
                }
                1 => {
                    code.put4(rex, 0x0f, 0xbf, modrm);
                    code.push(d8);
                }
                2 => code.put4(rex, 0x63, modrm, d8),
                _ => code.put4(rex, 0x8b, modrm, d8),
            }
            return;
        }
        if rsp_bias == 0 {
            let modrm = 0x85 | r;
            match width {
                0 => code.put4(rex, 0x0f, 0xbe, modrm),
                1 => code.put4(rex, 0x0f, 0xbf, modrm),
                2 => code.put3(rex, 0x63, modrm),
                _ => code.put3(rex, 0x8b, modrm),
            }
            code.put_u32(disp as u32);
            return;
        }
    }
    match width {
        0 => code.put3(rex, 0x0f, 0xbe),
        1 => code.put3(rex, 0x0f, 0xbf),
        2 => code.put2(rex, 0x63),
        _ => code.put2(rex, 0x8b),
    }
    push_base_disp(code, use_rsp, rsp_bias, dst, disp);
}

#[inline(always)]
fn emit_store_base(code: &mut FastBuf, base: u8, width: usize, src: u8, disp: i32) {
    match width {
        0 => {
            if src >= 4 || base >= 8 {
                code.push(0x40 | ((src >> 3) << 2) | (base >> 3));
            }
            code.push(0x88);
        }
        1 => {
            code.push(0x66);
            push_rex(code, false, src, base);
            code.push(0x89);
        }
        2 => {
            push_rex(code, false, src, base);
            code.push(0x89);
        }
        _ => {
            push_rex(code, true, src, base);
            code.push(0x89);
        }
    }
    push_reg_disp(code, base, src, disp);
}

#[inline(always)]
fn emit_store_mem(code: &mut FastBuf, use_rsp: bool, rsp_bias: i32, width: usize, src: u8, disp: i32) {
    if !use_rsp {
        let r = (src & 7) << 3;
        if (-128..=127).contains(&disp) {
            let modrm = 0x45 | r;
            let d8 = disp as i8 as u8;
            match width {
                0 => {
                    if src >= 4 {
                        code.put4(0x40 | ((src >> 3) << 2), 0x88, modrm, d8);
                    } else {
                        code.put3(0x88, modrm, d8);
                    }
                }
                1 => {
                    if src >= 8 {
                        code.push(0x66);
                        code.put4(0x44, 0x89, modrm, d8);
                    } else {
                        code.put4(0x66, 0x89, modrm, d8);
                    }
                }
                2 => {
                    if src >= 8 {
                        code.put4(0x44, 0x89, modrm, d8);
                    } else {
                        code.put3(0x89, modrm, d8);
                    }
                }
                _ => {
                    code.put4(0x48 | ((src >> 3) << 2), 0x89, modrm, d8);
                }
            }
            return;
        }
        if rsp_bias == 0 {
            let modrm = 0x85 | r;
            match width {
                0 => {
                    if src >= 4 {
                        code.put3(0x40 | ((src >> 3) << 2), 0x88, modrm);
                    } else {
                        code.put2(0x88, modrm);
                    }
                }
                1 => {
                    if src >= 8 {
                        code.put4(0x66, 0x44, 0x89, modrm);
                    } else {
                        code.put3(0x66, 0x89, modrm);
                    }
                }
                2 => {
                    if src >= 8 {
                        code.put3(0x44, 0x89, modrm);
                    } else {
                        code.put2(0x89, modrm);
                    }
                }
                _ => {
                    code.put3(0x48 | ((src >> 3) << 2), 0x89, modrm);
                }
            }
            code.put_u32(disp as u32);
            return;
        }
    }
    match width {
        0 => {
            if src >= 4 {
                code.push(0x40 | ((src >> 3) << 2));
            }
            code.push(0x88);
        }
        1 => {
            code.push(0x66);
            push_rex(code, false, src, 0);
            code.push(0x89);
        }
        2 => {
            push_rex(code, false, src, 0);
            code.push(0x89);
        }
        _ => {
            push_rex(code, true, src, 0);
            code.push(0x89);
        }
    }
    push_base_disp(code, use_rsp, rsp_bias, src, disp);
}

#[inline(always)]
fn emit_store_imm_mem(code: &mut FastBuf, use_rsp: bool, rsp_bias: i32, width: usize, disp: i32, imm: i64) {
    if !use_rsp {
        if (-128..=127).contains(&disp) {
            let d8 = disp as i8 as u8;
            match width {
                0 => code.put4(0xc6, 0x45, d8, imm as u8),
                1 => {
                    code.put4(0x66, 0xc7, 0x45, d8);
                    let b = (imm as u16).to_le_bytes();
                    code.put2(b[0], b[1]);
                }
                2 => {
                    code.put3(0xc7, 0x45, d8);
                    code.put_u32(imm as i32 as u32);
                }
                _ => {
                    code.put4(0x48, 0xc7, 0x45, d8);
                    code.put_u32(imm as i32 as u32);
                }
            }
            return;
        }
        if rsp_bias == 0 {
            match width {
                0 => {
                    code.put2(0xc6, 0x85);
                    code.put_u32(disp as u32);
                    code.push(imm as u8);
                }
                1 => {
                    code.put3(0x66, 0xc7, 0x85);
                    code.put_u32(disp as u32);
                    let b = (imm as u16).to_le_bytes();
                    code.put2(b[0], b[1]);
                }
                2 => {
                    code.put2(0xc7, 0x85);
                    code.put_u32(disp as u32);
                    code.put_u32(imm as i32 as u32);
                }
                _ => {
                    code.put3(0x48, 0xc7, 0x85);
                    code.put_u32(disp as u32);
                    code.put_u32(imm as i32 as u32);
                }
            }
            return;
        }
    }
    match width {
        0 => {
            code.push(0xc6);
            push_base_disp(code, use_rsp, rsp_bias, 0, disp);
            code.push(imm as u8);
        }
        1 => {
            code.put2(0x66, 0xc7);
            push_base_disp(code, use_rsp, rsp_bias, 0, disp);
            let b = (imm as u16).to_le_bytes();
            code.put2(b[0], b[1]);
        }
        2 => {
            code.push(0xc7);
            push_base_disp(code, use_rsp, rsp_bias, 0, disp);
            code.put_u32(imm as i32 as u32);
        }
        _ => {
            code.put2(0x48, 0xc7);
            push_base_disp(code, use_rsp, rsp_bias, 0, disp);
            code.put_u32(imm as i32 as u32);
        }
    }
}

#[inline(always)]
fn emit_store_imm_base(code: &mut FastBuf, base: u8, width: usize, disp: i32, imm: i64) {
    match width {
        0 => {
            push_rex(code, false, 0, base);
            code.push(0xc6);
            push_reg_disp(code, base, 0, disp);
            code.push(imm as u8);
        }
        1 => {
            code.push(0x66);
            push_rex(code, false, 0, base);
            code.push(0xc7);
            push_reg_disp(code, base, 0, disp);
            let b = (imm as u16).to_le_bytes();
            code.put2(b[0], b[1]);
        }
        2 => {
            push_rex(code, false, 0, base);
            code.push(0xc7);
            push_reg_disp(code, base, 0, disp);
            code.put_u32(imm as i32 as u32);
        }
        _ => {
            push_rex(code, true, 0, base);
            code.push(0xc7);
            push_reg_disp(code, base, 0, disp);
            code.put_u32(imm as i32 as u32);
        }
    }
}

#[inline(always)]
fn emit_store64_mem(code: &mut FastBuf, use_rsp: bool, rsp_bias: i32, src: u8, disp: i32) {
    if !use_rsp {
        let rex = 0x48 | ((src >> 3) << 2);
        let r = (src & 7) << 3;
        if (-128..=127).contains(&disp) {
            code.put4(rex, 0x89, 0x45 | r, disp as i8 as u8);
            return;
        }
        if rsp_bias == 0 {
            code.put3(rex, 0x89, 0x85 | r);
            code.put_u32(disp as u32);
            return;
        }
    }
    push_rex(code, true, src, 0);
    code.push(0x89);
    push_base_disp(code, use_rsp, rsp_bias, src, disp);
}

#[inline(always)]
fn emit_store32_mem(code: &mut FastBuf, use_rsp: bool, rsp_bias: i32, src: u8, disp: i32) {
    if !use_rsp {
        let r = (src & 7) << 3;
        if (-128..=127).contains(&disp) {
            let modrm = 0x45 | r;
            let d8 = disp as i8 as u8;
            if src >= 8 {
                code.put4(0x44, 0x89, modrm, d8);
            } else {
                code.put3(0x89, modrm, d8);
            }
            return;
        }
        if rsp_bias == 0 {
            let modrm = 0x85 | r;
            if src >= 8 {
                code.put3(0x44, 0x89, modrm);
            } else {
                code.put2(0x89, modrm);
            }
            code.put_u32(disp as u32);
            return;
        }
    }
    push_rex(code, false, src, 0);
    code.push(0x89);
    push_base_disp(code, use_rsp, rsp_bias, src, disp);
}

#[inline(always)]
fn emit_mov64_rr(code: &mut FastBuf, dst: u8, src: u8) {
    let rex = 0x48 | (((src >> 3) & 1) << 2) | ((dst >> 3) & 1);
    code.put3(rex, 0x89, 0xc0 | ((src & 7) << 3) | (dst & 7));
}

#[inline(always)]
fn emit_mov_imm_kind(code: &mut FastBuf, dst: u8, kind: usize, imm: i64) {
    let d = dst & 7;
    match kind {
        0 => {
            if dst >= 8 {
                code.put3(0x45, 0x31, 0xc0 | (d << 3) | d);
            } else {
                code.put2(0x31, 0xc0 | (d << 3) | d);
            }
        }
        1 => {
            if dst >= 8 {
                code.put2(0x41, 0xb8 | d);
            } else {
                code.push(0xb8 | d);
            }
            code.put_u32(imm as u32);
        }
        2 => {
            code.put3(0x48 | ((dst >> 3) & 1), 0xc7, 0xc0 | d);
            code.put_u32(imm as i32 as u32);
        }
        _ => {
            code.put2(0x48 | ((dst >> 3) & 1), 0xb8 | d);
            code.put_u64(imm as u64);
        }
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_emit_hot_shape(
    out: &mut Vec<u8>,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    use_rsp: bool,
    rsp_bias: i32,
    shape: crate::stencil::Shape,
    a: usize,
    b: usize,
    variant: usize,
    disps: [i32; 4],
    imm: i64,
    target: Option<nanorust_x86_64::RelocTarget>,
    extra: i64,
) -> bool {
    use crate::stencil::{IN_RAX, KEEP, Shape};
    FastBuf::with(out, 64, |code| match shape {
        Shape::Prologue => {
            code.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0, 0, 0, 0]);
            true
        }
        Shape::Epilogue => {
            code.extend_from_slice(&[0xc9, 0xc3]);
            true
        }
        Shape::Call => {
            let offset = (code.len() + 1) as u32;
            code.extend_from_slice(&[0xe8, 0, 0, 0, 0]);
            relocs.push(nanorust_x86_64::CodeReloc {
                offset,
                kind: nanorust_x86_64::RelocKind::Plt32,
                target: target.expect("call target"),
                addend: extra - 4,
            });
            true
        }
        Shape::CallStore => {
            let offset = (code.len() + 1) as u32;
            code.extend_from_slice(&[0xe8, 0, 0, 0, 0]);
            relocs.push(nanorust_x86_64::CodeReloc {
                offset,
                kind: nanorust_x86_64::RelocKind::Plt32,
                target: target.expect("call target"),
                addend: extra - 4,
            });
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::ArgImm => {
            let dst = if a < ARG_REGS.len() { ARG_REGS[a] } else { RAX };
            emit_mov_imm_kind(code, dst, b, imm);
            true
        }
        Shape::ArgFromRax if a < ARG_REGS.len() && b <= ALL_HW_REGS.len() => {
            let src = if b == 0 { RAX } else { ALL_HW_REGS[b - 1] };
            emit_mov64_rr(code, ARG_REGS[a], src);
            true
        }
        Shape::ArgLoad if b <= 5 => {
            let dst = if a < ARG_REGS.len() { ARG_REGS[a] } else { RAX };
            if b <= 3 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, dst, b, disps[0]);
            } else {
                emit_load_signed_mem(code, use_rsp, rsp_bias, dst, b - 4, disps[0]);
            }
            true
        }
        Shape::RegStore => {
            if a == 6 && variant & KEEP != 0 {
                return true;
            }
            let src = match a {
                0..6 => ARG_REGS[a],
                6 => RAX,
                _ => RDX,
            };
            emit_store64_mem(code, use_rsp, rsp_bias, src, disps[2]);
            true
        }
        Shape::RegCacheStore if a < ALL_HW_REGS.len() => {
            emit_mov64_rr(code, ALL_HW_REGS[a], RAX);
            true
        }
        Shape::LoadCacheReg if a < ALL_HW_REGS.len() => {
            emit_load_plain_mem(code, use_rsp, rsp_bias, ALL_HW_REGS[a], 3, disps[0]);
            true
        }
        Shape::RegSave if a < ALL_HW_REGS.len() => {
            emit_store64_mem(code, use_rsp, rsp_bias, ALL_HW_REGS[a], disps[2]);
            true
        }
        Shape::BinReg if a <= 5 && b < ALL_HW_REGS.len() => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
            }
            let src = ALL_HW_REGS[b];
            if a == 5 {
                push_rex(code, true, RAX, src);
                code.extend_from_slice(&[0x0f, 0xaf, 0xc0 | (src & 7)]);
            } else {
                let op: u8 = match a {
                    0 => 0x01,
                    1 => 0x29,
                    2 => 0x21,
                    3 => 0x09,
                    _ => 0x31,
                };
                push_rex(code, true, src, RAX);
                code.extend_from_slice(&[op, 0xc0 | ((src & 7) << 3)]);
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::IcmpRegFlags if b < ALL_HW_REGS.len() => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
            }
            let src = ALL_HW_REGS[b];
            push_rex(code, true, src, RAX);
            code.extend_from_slice(&[0x39, 0xc0 | ((src & 7) << 3)]);
            true
        }
        Shape::LoadRax if b <= 3 => {
            emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, b, disps[0]);
            true
        }
        Shape::LoadRaxFromReg if a < ALL_HW_REGS.len() => {
            emit_mov64_rr(code, RAX, ALL_HW_REGS[a]);
            true
        }
        Shape::RetSlot if a <= 5 => {
            if a <= 3 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, a, disps[0]);
            } else {
                emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, a - 4, disps[0]);
            }
            if b != 0 {
                code.push(0xc3);
            } else {
                code.extend_from_slice(&[0xc9, 0xc3]);
            }
            true
        }
        Shape::RetImm => {
            emit_mov_imm_kind(code, RAX, a, imm);
            if b != 0 {
                code.push(0xc3);
            } else {
                code.extend_from_slice(&[0xc9, 0xc3]);
            }
            true
        }
        Shape::RetReg if a < ALL_HW_REGS.len() => {
            emit_mov64_rr(code, RAX, ALL_HW_REGS[a]);
            if b != 0 {
                code.push(0xc3);
            } else {
                code.extend_from_slice(&[0xc9, 0xc3]);
            }
            true
        }
        Shape::Copy => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::BinImm8 if a <= 5 && b <= 1 => {
            let is64 = b != 0;
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, if is64 { 3 } else { 2 }, disps[0]);
            }
            if a == 5 {
                if is64 {
                    code.extend_from_slice(&[0x48, 0x6b, 0xc0, imm as i8 as u8]);
                } else {
                    code.extend_from_slice(&[0x6b, 0xc0, imm as i8 as u8]);
                }
            } else {
                let ext: u8 = match a {
                    0 => 0,
                    1 => 5,
                    2 => 4,
                    3 => 1,
                    _ => 6,
                };
                let modrm = 0xc0 | (ext << 3);
                if is64 {
                    code.extend_from_slice(&[0x48, 0x83, modrm, imm as i8 as u8]);
                } else {
                    code.extend_from_slice(&[0x83, modrm, imm as i8 as u8]);
                }
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::Bin if a <= 5 && b <= 1 => {
            let is64 = b != 0;
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, if is64 { 3 } else { 2 }, disps[0]);
            }
            if a == 5 {
                if is64 {
                    code.push(0x48);
                }
                code.extend_from_slice(&[0x0f, 0xaf]);
                push_base_disp(code, use_rsp, rsp_bias, RAX, disps[1]);
            } else {
                if is64 {
                    code.push(0x48);
                }
                code.push(ALU_RM_OPS[a]);
                push_base_disp(code, use_rsp, rsp_bias, RAX, disps[1]);
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::BinImm if a <= 5 && b <= 1 => {
            let is64 = b != 0;
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, if is64 { 3 } else { 2 }, disps[0]);
            }
            if a == 5 {
                if is64 {
                    code.push(0x48);
                }
                code.extend_from_slice(&[0x69, 0xc0]);
                code.extend_from_slice(&(imm as i32).to_le_bytes());
            } else {
                if is64 {
                    code.push(0x48);
                }
                code.push(ALU_RAX_IMM32_OPS[a]);
                code.extend_from_slice(&(imm as i32).to_le_bytes());
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::BinImm64 if a <= 5 => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
            }
            code.extend_from_slice(&[0x48, 0xb9]);
            code.extend_from_slice(&imm.to_le_bytes());
            match a {
                0 => code.extend_from_slice(&[0x48, 0x01, 0xc8]),
                1 => code.extend_from_slice(&[0x48, 0x29, 0xc8]),
                2 => code.extend_from_slice(&[0x48, 0x21, 0xc8]),
                3 => code.extend_from_slice(&[0x48, 0x09, 0xc8]),
                4 => code.extend_from_slice(&[0x48, 0x31, 0xc8]),
                _ => code.extend_from_slice(&[0x48, 0x0f, 0xaf, 0xc1]),
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::ShiftImm if a < 5 && b <= 3 => {
            if !(a == 0 || a >= 3 || b >= 2) || variant & IN_RAX == 0 {
                if a == 2 && b < 2 {
                    emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, b, disps[0]);
                } else {
                    emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, b, disps[0]);
                }
            }
            let ext = if a < 3 { SHIFT_EXTS[a] } else { (a - 3) as u8 };
            let modrm = 0xc0 | (ext << 3);
            let amt = imm as u8;
            if a >= 3 && b == 0 {
                if amt == 1 {
                    code.extend_from_slice(&[0xd0, modrm]);
                } else {
                    code.extend_from_slice(&[0xc0, modrm, amt]);
                }
            } else {
                if a >= 3 && b == 1 {
                    code.push(0x66);
                } else if b == 3 {
                    code.push(0x48);
                }
                if amt == 1 {
                    code.extend_from_slice(&[0xd1, modrm]);
                } else {
                    code.extend_from_slice(&[0xc1, modrm, amt]);
                }
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::Const32 => {
            code.extend_from_slice(&[0x48, 0xc7]);
            push_base_disp(code, use_rsp, rsp_bias, 0, disps[2]);
            code.extend_from_slice(&(imm as i32).to_le_bytes());
            true
        }
        Shape::Const64 if a <= 1 => {
            let reg = if a == 0 { RAX } else { RCX };
            code.extend_from_slice(&[0x48, 0xb8 | reg]);
            code.extend_from_slice(&imm.to_le_bytes());
            if a != 0 || variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, reg, disps[2]);
            }
            true
        }
        Shape::StackAddr => {
            code.extend_from_slice(&[0x48, 0x8d]);
            push_base_disp(code, use_rsp, rsp_bias, RAX, disps[0]);
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::ArgStackAddr => {
            let dst = if a < ARG_REGS.len() { ARG_REGS[a] } else { RAX };
            push_rex(code, true, dst, 0);
            code.push(0x8d);
            push_base_disp(code, use_rsp, rsp_bias, dst, disps[0]);
            true
        }
        Shape::SymbolLocal => {
            let at = code.len() + 3;
            code.extend_from_slice(&[0x48, 0x8d, 0x05, 0, 0, 0, 0]);
            relocs.push(nanorust_x86_64::CodeReloc {
                offset: at as u32,
                kind: nanorust_x86_64::RelocKind::Pc32,
                target: target.expect("symbol target"),
                addend: extra - 4,
            });
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::SymbolGot => {
            let at = code.len() + 3;
            code.extend_from_slice(&[0x48, 0x8b, 0x05, 0, 0, 0, 0]);
            relocs.push(nanorust_x86_64::CodeReloc {
                offset: at as u32,
                kind: nanorust_x86_64::RelocKind::GotPcRel,
                target: target.expect("symbol target"),
                addend: extra - 4,
            });
            if a != 0 {
                code.extend_from_slice(&[0x48, 0x05]);
                code.extend_from_slice(&(imm as i32).to_le_bytes());
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::LoadSlot | Shape::Zext if b <= 3 => {
            emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, b, disps[0]);
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::Sext if b <= 3 => {
            emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, b, disps[0]);
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::ZextRax if b <= 2 => {
            match b {
                0 => code.extend_from_slice(&[0x0f, 0xb6, 0xc0]),
                1 => code.extend_from_slice(&[0x0f, 0xb7, 0xc0]),
                _ => code.extend_from_slice(&[0x89, 0xc0]),
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::Load if b <= 3 => {
            if a < 2 {
                if variant & IN_RAX == 0 {
                    emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
                }
                emit_load_plain_base(code, RAX, RAX, b, if a == 1 { 0 } else { disps[3] });
            } else {
                let (reg_idx, zero) = if a >= 13 { (a - 13, true) } else { (a - 2, false) };
                if reg_idx >= ALL_HW_REGS.len() {
                    return false;
                }
                emit_load_plain_base(code, ALL_HW_REGS[reg_idx], RAX, b, if zero { 0 } else { disps[3] });
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::StoreSlot if b <= 3 => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[1]);
            }
            emit_store_mem(code, use_rsp, rsp_bias, b, RAX, disps[0]);
            true
        }
        Shape::Store if b <= 3 => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[1]);
            }
            if a < 2 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, disps[0]);
                emit_store_base(code, RCX, b, RAX, if a == 1 { 0 } else { disps[3] });
            } else {
                let (reg_idx, zero) = if a >= 13 { (a - 13, true) } else { (a - 2, false) };
                if reg_idx >= ALL_HW_REGS.len() {
                    return false;
                }
                emit_store_base(code, ALL_HW_REGS[reg_idx], b, RAX, if zero { 0 } else { disps[3] });
            }
            true
        }
        Shape::StoreSlotImm if b <= 3 => {
            emit_store_imm_mem(code, use_rsp, rsp_bias, b, disps[0], imm);
            true
        }
        Shape::StoreImm if b <= 3 => {
            if a < 2 {
                if variant & IN_RAX == 0 {
                    emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
                }
                emit_store_imm_base(code, RAX, b, if a == 1 { 0 } else { disps[3] }, imm);
            } else {
                let (reg_idx, zero) = if a >= 13 { (a - 13, true) } else { (a - 2, false) };
                if reg_idx >= ALL_HW_REGS.len() {
                    return false;
                }
                emit_store_imm_base(code, ALL_HW_REGS[reg_idx], b, if zero { 0 } else { disps[3] }, imm);
            }
            true
        }
        Shape::CmpImm8 => {
            code.extend_from_slice(&[0x48, 0x83, 0xf8, imm as i8 as u8]);
            true
        }
        Shape::CmpImm => {
            code.extend_from_slice(&[0x48, 0x3d]);
            code.extend_from_slice(&(imm as i32).to_le_bytes());
            true
        }
        Shape::Test if b <= 3 => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
            }
            match b {
                0 => code.extend_from_slice(&[0x84, 0xc0]),
                1 => code.extend_from_slice(&[0x66, 0x85, 0xc0]),
                2 => code.extend_from_slice(&[0x85, 0xc0]),
                _ => code.extend_from_slice(&[0x48, 0x85, 0xc0]),
            }
            true
        }
        Shape::TestMem if b <= 3 => {
            match b {
                0 => {
                    code.push(0x80);
                    push_base_disp(code, use_rsp, rsp_bias, 7, disps[0]);
                    code.push(0);
                }
                1 => {
                    code.extend_from_slice(&[0x66, 0x83]);
                    push_base_disp(code, use_rsp, rsp_bias, 7, disps[0]);
                    code.push(0);
                }
                2 => {
                    code.push(0x83);
                    push_base_disp(code, use_rsp, rsp_bias, 7, disps[0]);
                    code.push(0);
                }
                _ => {
                    code.extend_from_slice(&[0x48, 0x83]);
                    push_base_disp(code, use_rsp, rsp_bias, 7, disps[0]);
                    code.push(0);
                }
            }
            true
        }
        Shape::Icmp | Shape::IcmpFlags if a < 10 && b <= 3 => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
            }
            match b {
                0 => code.push(0x3a),
                1 => code.extend_from_slice(&[0x66, 0x3b]),
                2 => code.push(0x3b),
                _ => code.extend_from_slice(&[0x48, 0x3b]),
            }
            push_base_disp(code, use_rsp, rsp_bias, RAX, disps[1]);
            if shape == Shape::Icmp {
                code.extend_from_slice(&[0x0f, 0x90 | COND_CODES[a], 0xc0]);
                if variant & KEEP == 0 {
                    emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
                }
            }
            true
        }
        Shape::IcmpImm8 | Shape::IcmpImmFlags8 if a < 10 && b <= 3 => {
            let signed = (2..6).contains(&a);
            if variant & IN_RAX != 0 && b < 2 {
                if b == 0 {
                    if imm == 0 {
                        code.extend_from_slice(&[0x84, 0xc0]);
                    } else {
                        code.extend_from_slice(&[0x3c, imm as u8]);
                    }
                } else if imm == 0 {
                    code.extend_from_slice(&[0x66, 0x85, 0xc0]);
                } else if let Ok(v8) = i8::try_from(imm as i16) {
                    code.extend_from_slice(&[0x66, 0x83, 0xf8, v8 as u8]);
                } else {
                    let bytes = (imm as u16).to_le_bytes();
                    code.extend_from_slice(&[0x66, 0x3d, bytes[0], bytes[1]]);
                }
            } else {
                if variant & IN_RAX == 0 {
                    if b < 2 && signed {
                        emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, b, disps[0]);
                    } else {
                        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, b, disps[0]);
                    }
                }
                if imm == 0 {
                    if b == 3 {
                        code.extend_from_slice(&[0x48, 0x85, 0xc0]);
                    } else {
                        code.extend_from_slice(&[0x85, 0xc0]);
                    }
                } else if b == 3 {
                    code.extend_from_slice(&[0x48, 0x83, 0xf8, imm as i8 as u8]);
                } else {
                    code.extend_from_slice(&[0x83, 0xf8, imm as i8 as u8]);
                }
            }
            if shape == Shape::IcmpImm8 {
                code.extend_from_slice(&[0x0f, 0x90 | COND_CODES[a], 0xc0]);
                if variant & KEEP == 0 {
                    emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
                }
            }
            true
        }
        Shape::IcmpImm | Shape::IcmpImmFlags if a < 10 && b <= 3 => {
            let signed = (2..6).contains(&a);
            if variant & IN_RAX != 0 && b < 2 {
                if b == 0 {
                    code.extend_from_slice(&[0x3c, imm as u8]);
                } else {
                    let bytes = (imm as u16).to_le_bytes();
                    code.extend_from_slice(&[0x66, 0x3d, bytes[0], bytes[1]]);
                }
            } else {
                if variant & IN_RAX == 0 {
                    if b < 2 && signed {
                        emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, b, disps[0]);
                    } else {
                        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, b, disps[0]);
                    }
                }
                if b == 3 {
                    code.extend_from_slice(&[0x48, 0x3d]);
                } else {
                    code.push(0x3d);
                }
                code.extend_from_slice(&(imm as i32).to_le_bytes());
            }
            if shape == Shape::IcmpImm {
                code.extend_from_slice(&[0x0f, 0x90 | COND_CODES[a], 0xc0]);
                if variant & KEEP == 0 {
                    emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
                }
            }
            true
        }
        Shape::RspStore => {
            emit_store64_mem(code, true, 0, RAX, disps[2]);
            true
        }
        Shape::RspStoreImm => {
            code.extend_from_slice(&[0x48, 0xc7]);
            push_base_disp(code, true, 0, 0, disps[2]);
            code.extend_from_slice(&(imm as i32).to_le_bytes());
            true
        }
        Shape::Trap => {
            code.extend_from_slice(&[0x0f, 0x0b]);
            true
        }
        Shape::SextRax if b <= 2 => {
            match b {
                0 => code.extend_from_slice(&[0x48, 0x0f, 0xbe, 0xc0]),
                1 => code.extend_from_slice(&[0x48, 0x0f, 0xbf, 0xc0]),
                _ => code.extend_from_slice(&[0x48, 0x63, 0xc0]),
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::Unary if a <= 2 => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
            }
            match a {
                0 => code.extend_from_slice(&[0x48, 0xf7, 0xd8]),
                1 => code.extend_from_slice(&[0x48, 0xf7, 0xd0]),
                _ if b == 1 => code.extend_from_slice(&[0x66, 0xc1, 0xc0, 0x08]),
                _ if b == 2 => code.extend_from_slice(&[0x0f, 0xc8]),
                _ => code.extend_from_slice(&[0x48, 0x0f, 0xc8]),
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::Select if b <= 3 => {
            emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, disps[3]);
            match b {
                0 => code.extend_from_slice(&[0x84, 0xc9]),
                1 => code.extend_from_slice(&[0x66, 0x85, 0xc9]),
                2 => code.extend_from_slice(&[0x85, 0xc9]),
                _ => code.extend_from_slice(&[0x48, 0x85, 0xc9]),
            }
            emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
            code.extend_from_slice(&[0x48, 0x0f, 0x44]);
            push_base_disp(code, use_rsp, rsp_bias, RAX, disps[1]);
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            }
            true
        }
        Shape::Overflow | Shape::OverflowFlags if a < 6 && b <= 3 => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, disps[0]);
            }
            match a {
                0 | 1 => {
                    match b {
                        0 => code.push(0x02),
                        1 => code.extend_from_slice(&[0x66, 0x03]),
                        2 => code.push(0x03),
                        _ => code.extend_from_slice(&[0x48, 0x03]),
                    }
                    push_base_disp(code, use_rsp, rsp_bias, RAX, disps[1]);
                }
                2 | 3 => {
                    match b {
                        0 => code.push(0x2a),
                        1 => code.extend_from_slice(&[0x66, 0x2b]),
                        2 => code.push(0x2b),
                        _ => code.extend_from_slice(&[0x48, 0x2b]),
                    }
                    push_base_disp(code, use_rsp, rsp_bias, RAX, disps[1]);
                }
                _ => {
                    emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, disps[1]);
                    let modrm = if a == 4 { 0xe1 } else { 0xe9 };
                    match b {
                        0 => code.extend_from_slice(&[0xf6, modrm]),
                        1 => code.extend_from_slice(&[0x66, 0xf7, modrm]),
                        2 => code.extend_from_slice(&[0xf7, modrm]),
                        _ => code.extend_from_slice(&[0x48, 0xf7, modrm]),
                    }
                }
            }
            if shape == Shape::Overflow {
                let cond = if a == 0 || a == 2 { 0x02u8 } else { 0x00u8 };
                code.extend_from_slice(&[0x0f, 0x90 | cond, 0xc1]);
            }
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, disps[2]);
            if shape == Shape::Overflow {
                emit_store64_mem(code, use_rsp, rsp_bias, RCX, disps[3]);
            }
            true
        }
        Shape::Copy128 => {
            code.extend_from_slice(&[0x0f, 0x10]);
            push_base_disp(code, use_rsp, rsp_bias, 0, disps[0]);
            code.extend_from_slice(&[0x0f, 0x11]);
            push_base_disp(code, use_rsp, rsp_bias, 0, disps[2]);
            true
        }
        Shape::Zero128 => {
            code.extend_from_slice(&[0x0f, 0x57, 0xc0, 0x0f, 0x11]);
            push_base_disp(code, use_rsp, rsp_bias, 0, disps[2]);
            true
        }
        Shape::Load128 => {
            emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, disps[0]);
            code.extend_from_slice(&[0x0f, 0x10]);
            push_reg_disp(code, RCX, 0, if a != 0 { 0 } else { disps[3] });
            code.extend_from_slice(&[0x0f, 0x11]);
            push_base_disp(code, use_rsp, rsp_bias, 0, disps[2]);
            true
        }
        Shape::Store128 => {
            emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, disps[0]);
            code.extend_from_slice(&[0x0f, 0x10]);
            push_base_disp(code, use_rsp, rsp_bias, 0, disps[1]);
            code.extend_from_slice(&[0x0f, 0x11]);
            push_reg_disp(code, RCX, 0, if a != 0 { 0 } else { disps[3] });
            true
        }
        Shape::RspStore128 => {
            code.extend_from_slice(&[0x0f, 0x10]);
            push_base_disp(code, use_rsp, rsp_bias, 0, disps[0]);
            code.extend_from_slice(&[0x0f, 0x11]);
            push_base_disp(code, true, 0, 0, disps[2]);
            true
        }
        Shape::CallIndirect => {
            emit_load_plain_mem(code, use_rsp, rsp_bias, R11, 3, disps[0]);
            code.extend_from_slice(&[0x41, 0xff, 0xd3]);
            true
        }
        Shape::FloatLoad if a < 8 => {
            code.extend_from_slice(&[0xf2, 0x0f, 0x10]);
            push_base_disp(code, use_rsp, rsp_bias, a as u8, disps[0]);
            true
        }
        Shape::FloatStore if a < 8 => {
            code.extend_from_slice(&[0xf2, 0x0f, 0x11]);
            push_base_disp(code, use_rsp, rsp_bias, a as u8, disps[2]);
            true
        }
        Shape::VecLoad if a < 8 => {
            code.extend_from_slice(&[0x0f, 0x10]);
            push_base_disp(code, use_rsp, rsp_bias, a as u8, disps[0]);
            true
        }
        Shape::VecStore if a < 8 => {
            code.extend_from_slice(&[0x0f, 0x11]);
            push_base_disp(code, use_rsp, rsp_bias, a as u8, disps[2]);
            true
        }

        _ => false,
    })
}

#[inline(always)]
pub(crate) fn emit_arg_from_rax_kind(out: &mut Vec<u8>, reg_idx: usize, kind: usize) {
    FastBuf::with(out, 16, |code| {
        let dst = if reg_idx < ARG_REGS.len() { ARG_REGS[reg_idx] } else { RAX };
        match kind {
            0 => {
                push_rex(code, false, dst, RAX);
                code.extend_from_slice(&[0x0f, 0xb6, 0xc0 | ((dst & 7) << 3)]);
            }
            1 => {
                push_rex(code, false, dst, RAX);
                code.extend_from_slice(&[0x0f, 0xb7, 0xc0 | ((dst & 7) << 3)]);
            }
            2 => {
                push_rex(code, false, RAX, dst);
                code.extend_from_slice(&[0x89, 0xc0 | (dst & 7)]);
            }
            3 => {
                if dst != RAX {
                    emit_mov64_rr(code, dst, RAX);
                }
            }
            4 => {
                push_rex(code, true, dst, RAX);
                code.extend_from_slice(&[0x0f, 0xbe, 0xc0 | ((dst & 7) << 3)]);
            }
            _ => {
                push_rex(code, true, dst, RAX);
                code.extend_from_slice(&[0x0f, 0xbf, 0xc0 | ((dst & 7) << 3)]);
            }
        }
    })
}

#[inline(always)]
fn emit_zero_store_buf(code: &mut FastBuf, use_rsp: bool, rsp_bias: i32, width: usize, disp: i32, rcx_is_zero: bool) {
    if !rcx_is_zero {
        code.put2(0x31, 0xc9);
    }
    emit_store_mem(code, use_rsp, rsp_bias, width, RCX, disp);
}

#[inline(always)]
pub(crate) fn emit_zero_store(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, width: usize, disp: i32, rcx_is_zero: bool) {
    FastBuf::with(out, 16, |code| {
        emit_zero_store_buf(code, use_rsp, rsp_bias, width, disp, rcx_is_zero)
    });
}

#[derive(Clone, Copy)]
pub(crate) enum CopyAddr {
    Stack(i32),
    Rax,
    Reg(usize),
    Slot(i32),
}

#[inline(always)]
fn emit_load_copy_addr(code: &mut FastBuf, use_rsp: bool, rsp_bias: i32, dst_reg: u8, addr: CopyAddr) {
    match addr {
        CopyAddr::Stack(d) => {
            push_rex(code, true, dst_reg, 0);
            code.push(0x8d);
            push_base_disp(code, use_rsp, rsp_bias, dst_reg, d);
        }
        CopyAddr::Rax => emit_mov64_rr(code, dst_reg, RAX),
        CopyAddr::Reg(idx) => emit_mov64_rr(code, dst_reg, ALL_HW_REGS[idx]),
        CopyAddr::Slot(s) => emit_load_plain_mem(code, use_rsp, rsp_bias, dst_reg, 3, s),
    }
}

#[inline(always)]
pub(crate) fn emit_reg_save(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, reg_idx: usize, disp: i32) {
    FastBuf::with(out, 16, |code| {
        emit_store64_mem(code, use_rsp, rsp_bias, ALL_HW_REGS[reg_idx], disp);
    })
}

#[inline(always)]
pub(crate) fn emit_store_arg_mem(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, arg_idx: usize, width: usize, disp: i32) {
    FastBuf::with(out, 16, |code| {
        emit_store_mem(code, use_rsp, rsp_bias, width, ARG_REGS[arg_idx], disp);
    })
}

#[inline(always)]
pub(crate) fn emit_store_base_rax(
    out: &mut Vec<u8>,
    use_rsp: bool,
    rsp_bias: i32,
    width: usize,
    val_reg: Option<usize>,
    val_slot: i32,
    offset: i32,
) {
    FastBuf::with(out, 32, |code| {
        let src = match val_reg {
            Some(idx) => ALL_HW_REGS[idx],
            None => {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, val_slot);
                RCX
            }
        };
        emit_store_base(code, RAX, width, src, offset);
    })
}

#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(crate) fn emit_select_cond_rax(
    out: &mut Vec<u8>,
    use_rsp: bool,
    rsp_bias: i32,
    cond_width: usize,
    true_disp: i32,
    false_disp: i32,
    dst_disp: i32,
    keep: bool,
) {
    FastBuf::with(out, 48, |code| {
        match cond_width {
            0 => code.extend_from_slice(&[0x84, 0xc0]),
            1 => code.extend_from_slice(&[0x66, 0x85, 0xc0]),
            2 => code.extend_from_slice(&[0x85, 0xc0]),
            _ => code.extend_from_slice(&[0x48, 0x85, 0xc0]),
        }
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, true_disp);
        code.extend_from_slice(&[0x48, 0x0f, 0x44]);
        push_base_disp(code, use_rsp, rsp_bias, RAX, false_disp);
        if !keep {
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        }
    })
}

fn emit_memcpy_direct_fast(code: &mut FastBuf, use_rsp: bool, rsp_bias: i32, dst: CopyAddr, src: CopyAddr, len: usize) {
    if len == 0 {
        return;
    }
    if let (CopyAddr::Stack(dd), CopyAddr::Stack(sd)) = (dst, src) {
        match len {
            1 => {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 0, sd);
                emit_store_mem(code, use_rsp, rsp_bias, 0, RAX, dd);
                return;
            }
            2 => {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 1, sd);
                emit_store_mem(code, use_rsp, rsp_bias, 1, RAX, dd);
                return;
            }
            4 => {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 2, sd);
                emit_store_mem(code, use_rsp, rsp_bias, 2, RAX, dd);
                return;
            }
            8 => {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, sd);
                emit_store_mem(code, use_rsp, rsp_bias, 3, RAX, dd);
                return;
            }
            16 => {
                code.extend_from_slice(&[0x0f, 0x10]);
                push_base_disp(code, use_rsp, rsp_bias, 0, sd);
                code.extend_from_slice(&[0x0f, 0x11]);
                push_base_disp(code, use_rsp, rsp_bias, 0, dd);
                return;
            }
            _ => {}
        }
    }
    emit_load_copy_addr(code, use_rsp, rsp_bias, RDI, dst);
    emit_load_copy_addr(code, use_rsp, rsp_bias, RSI, src);
    match len {
        1 => code.extend_from_slice(&[0x0f, 0xb6, 0x06, 0x88, 0x07]),
        2 => code.extend_from_slice(&[0x0f, 0xb7, 0x06, 0x66, 0x89, 0x07]),
        4 => code.extend_from_slice(&[0x8b, 0x06, 0x89, 0x07]),
        8 => code.extend_from_slice(&[0x48, 0x8b, 0x06, 0x48, 0x89, 0x07]),
        16 => code.extend_from_slice(&[0x0f, 0x10, 0x06, 0x0f, 0x11, 0x07]),
        _ => {
            code.push(0xb9);
            code.extend_from_slice(&(len as u32).to_le_bytes());
            code.extend_from_slice(&[0xf3, 0xa4]);
        }
    }
}

pub(crate) fn emit_memcpy_direct(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, dst: CopyAddr, src: CopyAddr, len: usize) {
    FastBuf::with(out, 64, |code| {
        emit_memcpy_direct_fast(code, use_rsp, rsp_bias, dst, src, len);
    })
}

#[cold]
#[inline(never)]
pub(crate) fn buf_memcpy_direct(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, dst: CopyAddr, src: CopyAddr, len: usize) {
    emit_memcpy_direct_fast(buf.as_fast_mut(), use_rsp, rsp_bias, dst, src, len);
}
fn emit_memset_direct_fast(
    code: &mut FastBuf,
    use_rsp: bool,
    rsp_bias: i32,
    dst: CopyAddr,
    val_imm: Option<u8>,
    val_slot: i32,
    len: usize,
) {
    if len == 0 {
        return;
    }
    if let (CopyAddr::Stack(dd), Some(0)) = (dst, val_imm) {
        match len {
            1 => {
                emit_store_imm_mem(code, use_rsp, rsp_bias, 0, dd, 0);
                return;
            }
            2 => {
                emit_store_imm_mem(code, use_rsp, rsp_bias, 1, dd, 0);
                return;
            }
            4 => {
                emit_zero_store_buf(code, use_rsp, rsp_bias, 2, dd, false);
                return;
            }
            8 => {
                emit_zero_store_buf(code, use_rsp, rsp_bias, 3, dd, false);
                return;
            }
            16 => {
                code.extend_from_slice(&[0x0f, 0x57, 0xc0, 0x0f, 0x11]);
                push_base_disp(code, use_rsp, rsp_bias, 0, dd);
                return;
            }
            _ => {}
        }
    }
    emit_load_copy_addr(code, use_rsp, rsp_bias, RDI, dst);
    match val_imm {
        Some(0) => code.extend_from_slice(&[0x31, 0xc0]),
        Some(b) => code.extend_from_slice(&[0xb0, b]),
        None => emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 0, val_slot),
    }
    code.push(0xb9);
    code.extend_from_slice(&(len as u32).to_le_bytes());
    code.extend_from_slice(&[0xf3, 0xaa]);
}

pub(crate) fn emit_memset_direct(
    out: &mut Vec<u8>,
    use_rsp: bool,
    rsp_bias: i32,
    dst: CopyAddr,
    val_imm: Option<u8>,
    val_slot: i32,
    len: usize,
) {
    FastBuf::with(out, 64, |code| {
        emit_memset_direct_fast(code, use_rsp, rsp_bias, dst, val_imm, val_slot, len);
    })
}

#[cold]
#[inline(never)]
pub(crate) fn buf_memset_direct(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    dst: CopyAddr,
    val_imm: Option<u8>,
    val_slot: i32,
    len: usize,
) {
    emit_memset_direct_fast(buf.as_fast_mut(), use_rsp, rsp_bias, dst, val_imm, val_slot, len);
}

#[allow(clippy::too_many_arguments)]
fn emit_overflow_imm_fast(
    code: &mut FastBuf,
    use_rsp: bool,
    rsp_bias: i32,
    op: usize,
    width: usize,
    in_rax: bool,
    only_flags: bool,
    src_disp: i32,
    dst_disp: i32,
    flag_disp: i32,
    imm: i64,
) {
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, src_disp);
    }
    let is_sub = op >= 2;
    match width {
        0 => {
            code.extend_from_slice(&[if is_sub { 0x2c } else { 0x04 }, imm as u8]);
        }
        1 => {
            let v = imm as i16;
            if let Ok(b) = i8::try_from(v) {
                code.extend_from_slice(&[0x66, 0x83, if is_sub { 0xe8 } else { 0xc0 }, b as u8]);
            } else {
                let bytes = v.to_le_bytes();
                code.extend_from_slice(&[0x66, if is_sub { 0x2d } else { 0x05 }, bytes[0], bytes[1]]);
            }
        }
        2 => {
            let v = imm as i32;
            if let Ok(b) = i8::try_from(v) {
                code.extend_from_slice(&[0x83, if is_sub { 0xe8 } else { 0xc0 }, b as u8]);
            } else {
                code.push(if is_sub { 0x2d } else { 0x05 });
                code.extend_from_slice(&v.to_le_bytes());
            }
        }
        _ => {
            let v = imm as i32;
            if let Ok(b) = i8::try_from(v) {
                code.extend_from_slice(&[0x48, 0x83, if is_sub { 0xe8 } else { 0xc0 }, b as u8]);
            } else {
                code.extend_from_slice(&[0x48, if is_sub { 0x2d } else { 0x05 }]);
                code.extend_from_slice(&v.to_le_bytes());
            }
        }
    }
    if !only_flags {
        let cond = if op == 0 || op == 2 { 0x02u8 } else { 0x00u8 };
        code.extend_from_slice(&[0x0f, 0x90 | cond, 0xc1]);
    }
    emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    if !only_flags {
        emit_store32_mem(code, use_rsp, rsp_bias, RCX, flag_disp);
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_overflow_imm(
    out: &mut Vec<u8>,
    use_rsp: bool,
    rsp_bias: i32,
    op: usize,
    width: usize,
    in_rax: bool,
    only_flags: bool,
    src_disp: i32,
    dst_disp: i32,
    flag_disp: i32,
    imm: i64,
) {
    FastBuf::with(out, 48, |code| {
        emit_overflow_imm_fast(
            code, use_rsp, rsp_bias, op, width, in_rax, only_flags, src_disp, dst_disp, flag_disp, imm,
        );
    })
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_overflow_imm(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    op: usize,
    width: usize,
    in_rax: bool,
    only_flags: bool,
    src_disp: i32,
    dst_disp: i32,
    flag_disp: i32,
    imm: i64,
) {
    emit_overflow_imm_fast(
        buf.as_fast_mut(),
        use_rsp,
        rsp_bias,
        op,
        width,
        in_rax,
        only_flags,
        src_disp,
        dst_disp,
        flag_disp,
        imm,
    );
}

#[inline(always)]
pub(crate) fn emit_debug_spill_rax(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, disp: i32) {
    FastBuf::with(out, 16, |code| {
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, disp);
    })
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_debug_copy(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, from_disp: i32, to_disp: i32, in_rax: bool, keep: bool) {
    FastBuf::with(out, 24, |code| {
        if !in_rax {
            emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, from_disp);
        }
        if !keep {
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, to_disp);
        }
    })
}

#[inline]
pub(crate) fn emit_debug_arg_imm(out: &mut Vec<u8>, reg: usize, imm: i64) {
    let dst = if reg < ARG_REGS.len() { ARG_REGS[reg] } else { RAX };
    let kind = if imm == 0 {
        0
    } else if (0..=i64::from(u32::MAX)).contains(&imm) {
        1
    } else if i32::try_from(imm).is_ok() {
        2
    } else {
        3
    };
    FastBuf::with(out, 16, |code| {
        emit_mov_imm_kind(code, dst, kind, imm);
    })
}

#[inline]
pub(crate) fn emit_debug_arg_stack_addr(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, reg: usize, disp: i32) {
    let dst = if reg < ARG_REGS.len() { ARG_REGS[reg] } else { RAX };
    FastBuf::with(out, 16, |code| {
        push_rex(code, true, dst, 0);
        code.push(0x8d);
        push_base_disp(code, use_rsp, rsp_bias, dst, disp);
    })
}

#[inline]
pub(crate) fn emit_debug_arg_load(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, reg: usize, kind: usize, disp: i32) {
    let dst = if reg < ARG_REGS.len() { ARG_REGS[reg] } else { RAX };
    FastBuf::with(out, 16, |code| {
        if kind <= 3 {
            emit_load_plain_mem(code, use_rsp, rsp_bias, dst, kind, disp);
        } else {
            emit_load_signed_mem(code, use_rsp, rsp_bias, dst, kind - 4, disp);
        }
    })
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_unary_int(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    is_not: bool,
    src_disp: i32,
    dst_disp: i32,
    in_rax: bool,
    keep: bool,
) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, src_disp);
    }
    code.extend_from_slice(&[0x48, 0xf7, if is_not { 0xd0 } else { 0xd8 }]);
    if !keep {
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_ret_pair(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, frameless: bool, k0: usize, d0: i32, k1: usize, d1: i32) {
    let code = buf.as_fast_mut();
    if k1 <= 3 {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RDX, k1, d1);
    } else {
        emit_load_signed_mem(code, use_rsp, rsp_bias, RDX, k1 - 4, d1);
    }
    if k0 <= 3 {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, k0, d0);
    } else {
        emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, k0 - 4, d0);
    }
    if frameless {
        code.push(0xc3);
    } else {
        code.extend_from_slice(&[0xc9, 0xc3]);
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_debug_call_direct_pair(
    out: &mut Vec<u8>,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    use_rsp: bool,
    rsp_bias: i32,
    target: nanorust_x86_64::RelocTarget,
    store0: Option<i32>,
    store1: Option<i32>,
) -> u32 {
    let start = out.len() as u32;
    FastBuf::with(out, 32, |code| {
        let offset = (code.len() + 1) as u32;
        code.extend_from_slice(&[0xe8, 0, 0, 0, 0]);
        relocs.push(nanorust_x86_64::CodeReloc {
            offset,
            kind: nanorust_x86_64::RelocKind::Plt32,
            target,
            addend: -4,
        });
        if let Some(d0) = store0 {
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, d0);
        }
        if let Some(d1) = store1 {
            emit_store64_mem(code, use_rsp, rsp_bias, RDX, d1);
        }
    });
    start
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_debug_call_indirect_pair(
    out: &mut Vec<u8>,
    use_rsp: bool,
    rsp_bias: i32,
    fn_disp: i32,
    fn_in_rax: bool,
    store0: Option<i32>,
    store1: Option<i32>,
) -> (u32, u32) {
    let mut call_start = 0u32;
    let mut call_end = 0u32;
    FastBuf::with(out, 40, |code| {
        if fn_in_rax {
            emit_mov64_rr(code, R11, RAX);
        } else {
            emit_load_plain_mem(code, use_rsp, rsp_bias, R11, 3, fn_disp);
        }
        call_start = code.len() as u32;
        code.extend_from_slice(&[0x41, 0xff, 0xd3]);
        call_end = code.len() as u32;
        if let Some(d0) = store0 {
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, d0);
        }
        if let Some(d1) = store1 {
            emit_store64_mem(code, use_rsp, rsp_bias, RDX, d1);
        }
    });
    (call_start, call_end)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_overflow_mem(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    op: usize,
    width: usize,
    in_rax: bool,
    only_flags: bool,
    store_val: bool,
    a_disp: i32,
    b_disp: i32,
    dst_disp: i32,
    flag_disp: i32,
) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, a_disp);
    }
    match op {
        0 | 1 => {
            match width {
                0 => code.push(0x02),
                1 => code.extend_from_slice(&[0x66, 0x03]),
                2 => code.push(0x03),
                _ => code.extend_from_slice(&[0x48, 0x03]),
            }
            push_base_disp(code, use_rsp, rsp_bias, RAX, b_disp);
        }
        2 | 3 => {
            match width {
                0 => code.push(0x2a),
                1 => code.extend_from_slice(&[0x66, 0x2b]),
                2 => code.push(0x2b),
                _ => code.extend_from_slice(&[0x48, 0x2b]),
            }
            push_base_disp(code, use_rsp, rsp_bias, RAX, b_disp);
        }
        _ => {
            emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, b_disp);
            let modrm = if op == 4 { 0xe1 } else { 0xe9 };
            match width {
                0 => code.extend_from_slice(&[0xf6, modrm]),
                1 => code.extend_from_slice(&[0x66, 0xf7, modrm]),
                2 => code.extend_from_slice(&[0xf7, modrm]),
                _ => code.extend_from_slice(&[0x48, 0xf7, modrm]),
            }
        }
    }
    if !only_flags {
        let cond = if op == 0 || op == 2 { 0x02u8 } else { 0x00u8 };
        code.extend_from_slice(&[0x0f, 0x90 | cond, 0xc1]);
    }
    if store_val {
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    }
    if !only_flags {
        emit_store32_mem(code, use_rsp, rsp_bias, RCX, flag_disp);
    }
}

#[inline]
pub(crate) fn emit_debug_copy128(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, src_disp: i32, dst_disp: i32) {
    FastBuf::with(out, 24, |code| {
        code.extend_from_slice(&[0x0f, 0x10]);
        push_base_disp(code, use_rsp, rsp_bias, 0, src_disp);
        code.extend_from_slice(&[0x0f, 0x11]);
        push_base_disp(code, use_rsp, rsp_bias, 0, dst_disp);
    })
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn emit_debug_select_fast(
    code: &mut FastBuf,
    use_rsp: bool,
    rsp_bias: i32,
    cond_width: usize,
    cond_disp: i32,
    true_disp: i32,
    false_disp: i32,
    dst_disp: i32,
    cond_in_rax: bool,
    keep: bool,
) {
    if cond_in_rax {
        match cond_width {
            0 => code.extend_from_slice(&[0x84, 0xc0]),
            1 => code.extend_from_slice(&[0x66, 0x85, 0xc0]),
            2 => code.extend_from_slice(&[0x85, 0xc0]),
            _ => code.extend_from_slice(&[0x48, 0x85, 0xc0]),
        }
    } else {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, cond_disp);
        match cond_width {
            0 => code.extend_from_slice(&[0x84, 0xc9]),
            1 => code.extend_from_slice(&[0x66, 0x85, 0xc9]),
            2 => code.extend_from_slice(&[0x85, 0xc9]),
            _ => code.extend_from_slice(&[0x48, 0x85, 0xc9]),
        }
    }
    emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, true_disp);
    code.extend_from_slice(&[0x48, 0x0f, 0x44]);
    push_base_disp(code, use_rsp, rsp_bias, RAX, false_disp);
    if !keep {
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_debug_select(
    out: &mut Vec<u8>,
    use_rsp: bool,
    rsp_bias: i32,
    cond_width: usize,
    cond_disp: i32,
    true_disp: i32,
    false_disp: i32,
    dst_disp: i32,
    cond_in_rax: bool,
    keep: bool,
) {
    FastBuf::with(out, 48, |code| {
        emit_debug_select_fast(
            code,
            use_rsp,
            rsp_bias,
            cond_width,
            cond_disp,
            true_disp,
            false_disp,
            dst_disp,
            cond_in_rax,
            keep,
        );
    })
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_select(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    cond_width: usize,
    cond_disp: i32,
    true_disp: i32,
    false_disp: i32,
    dst_disp: i32,
    cond_in_rax: bool,
    keep: bool,
) {
    emit_debug_select_fast(
        buf.as_fast_mut(),
        use_rsp,
        rsp_bias,
        cond_width,
        cond_disp,
        true_disp,
        false_disp,
        dst_disp,
        cond_in_rax,
        keep,
    );
}

#[inline(always)]
pub(crate) fn buf_load_rax(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, width: usize, disp: i32) {
    emit_load_plain_mem(buf.as_fast_mut(), use_rsp, rsp_bias, RAX, width, disp);
}

#[inline(always)]
pub(crate) fn buf_switch_cmp(buf: &mut DebugBuf, key: i64) -> u32 {
    let code = buf.as_fast_mut();
    if let Ok(v8) = i8::try_from(key) {
        code.put4(0x48, 0x83, 0xf8, v8 as u8);
    } else if let Ok(v32) = i32::try_from(key) {
        code.put2(0x48, 0x3d);
        code.put_u32(v32 as u32);
    } else {
        code.put2(0x48, 0xb9);
        code.put_u64(key as u64);
        code.put3(0x48, 0x39, 0xc8);
    }
    code.put2(0x0f, 0x84);
    code.put_u32(0);
    code.len() as u32 - 4
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_zext_to_i128(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    w: usize,
    src_disp: i32,
    dst_disp: i32,
    in_rax: bool,
    rcx_zero: bool,
) {
    let code = buf.as_fast_mut();
    if !in_rax || w < 3 {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, w, src_disp);
    }
    emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    emit_zero_store_buf(code, use_rsp, rsp_bias, 3, dst_disp + 8, rcx_zero);
}

#[cold]
#[inline(never)]
pub(crate) fn buf_sext_to_i128(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, w: usize, src_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, w, src_disp);
    emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    code.extend_from_slice(&[0x48, 0x99]);
    emit_store64_mem(code, use_rsp, rsp_bias, RDX, dst_disp + 8);
}

#[cold]
#[inline(never)]
pub(crate) fn buf_trunc_from_i128(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, src_disp: i32, dst_disp: i32, keep: bool) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, src_disp);
    if !keep {
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    }
}

#[inline]
pub(crate) fn emit_debug_stack_addr_store(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, stack_disp: i32, dst_disp: i32) {
    FastBuf::with(out, 24, |code| {
        code.extend_from_slice(&[0x48, 0x8d]);
        push_base_disp(code, use_rsp, rsp_bias, RAX, stack_disp);
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    })
}

#[inline]
pub(crate) fn emit_debug_const_store64(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, imm: i64, dst_disp: i32) {
    FastBuf::with(out, 24, |code| {
        if let Ok(v32) = i32::try_from(imm) {
            emit_store_imm_mem(code, use_rsp, rsp_bias, 3, dst_disp, i64::from(v32));
        } else {
            emit_mov_imm_kind(code, RAX, 3, imm);
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        }
    })
}

#[inline]
pub(crate) fn emit_debug_load_rax(out: &mut Vec<u8>, use_rsp: bool, rsp_bias: i32, width: usize, disp: i32) {
    FastBuf::with(out, 16, |code| {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, width, disp);
    })
}

#[inline]
pub(crate) fn emit_debug_switch_cmp(out: &mut Vec<u8>, key: i64) -> u32 {
    let mut rel_at = 0u32;
    FastBuf::with(out, 24, |code| {
        if let Ok(v8) = i8::try_from(key) {
            code.extend_from_slice(&[0x48, 0x83, 0xf8, v8 as u8]);
        } else if let Ok(v32) = i32::try_from(key) {
            code.extend_from_slice(&[0x48, 0x3d]);
            code.extend_from_slice(&v32.to_le_bytes());
        } else {
            code.extend_from_slice(&[0x48, 0xb9]);
            code.extend_from_slice(&key.to_le_bytes());
            code.extend_from_slice(&[0x48, 0x39, 0xc8]);
        }
        code.extend_from_slice(&[0x0f, 0x84, 0, 0, 0, 0]);
        rel_at = code.len() as u32 - 4;
    });
    rel_at
}

#[inline(always)]
pub(crate) fn buf_spill_rax(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, disp: i32) {
    emit_store64_mem(buf.as_fast_mut(), use_rsp, rsp_bias, RAX, disp);
}

#[inline(always)]
pub(crate) fn buf_load_slot(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, width: usize, src_disp: i32, dst_disp: i32, keep: bool) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, width, src_disp);
    if !keep {
        if width <= 2 {
            emit_store32_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        } else {
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        }
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_load_base(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    width: usize,
    base_slot: i32,
    offset: i32,
    dst_disp: i32,
    in_rax: bool,
    keep: bool,
) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, base_slot);
    }
    emit_load_plain_base(code, RAX, RAX, width, offset);
    if !keep {
        if width <= 2 {
            emit_store32_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        } else {
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        }
    }
}

#[inline(never)]
pub(crate) fn buf_copy128(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, src_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    code.extend_from_slice(&[0x0f, 0x10]);
    push_base_disp(code, use_rsp, rsp_bias, 0, src_disp);
    code.extend_from_slice(&[0x0f, 0x11]);
    push_base_disp(code, use_rsp, rsp_bias, 0, dst_disp);
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_load128_base(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, base_slot: i32, offset: i32, dst_disp: i32, in_rax: bool) {
    let code = buf.as_fast_mut();
    let base_reg = if in_rax {
        RAX
    } else {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, base_slot);
        RCX
    };
    code.extend_from_slice(&[0x0f, 0x10]);
    push_reg_disp(code, base_reg, 0, offset);
    code.extend_from_slice(&[0x0f, 0x11]);
    push_base_disp(code, use_rsp, rsp_bias, 0, dst_disp);
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_store128_base(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    base_slot: i32,
    offset: i32,
    val_slot: i32,
    in_rax: bool,
) {
    let code = buf.as_fast_mut();
    let base_reg = if in_rax {
        RAX
    } else {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, base_slot);
        RCX
    };
    code.extend_from_slice(&[0x0f, 0x10]);
    push_base_disp(code, use_rsp, rsp_bias, 0, val_slot);
    code.extend_from_slice(&[0x0f, 0x11]);
    push_reg_disp(code, base_reg, 0, offset);
}

#[inline(always)]
pub(crate) fn buf_zero_store(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, width: usize, disp: i32, rcx_is_zero: bool) {
    emit_zero_store_buf(buf.as_fast_mut(), use_rsp, rsp_bias, width, disp, rcx_is_zero);
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_zero_store_base(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    width: usize,
    base_slot: i32,
    offset: i32,
    in_rax: bool,
    rcx_is_zero: bool,
) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, base_slot);
    }
    if !rcx_is_zero {
        code.put2(0x31, 0xc9);
    }
    emit_store_base(code, RAX, width, RCX, offset);
}

#[inline(always)]
pub(crate) fn buf_store_slot_imm(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, width: usize, disp: i32, imm: i64) {
    emit_store_imm_mem(buf.as_fast_mut(), use_rsp, rsp_bias, width, disp, imm);
}

#[inline(always)]
pub(crate) fn buf_store_slot(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, width: usize, disp: i32, val_slot: i32, in_rax: bool) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, if width <= 2 { 2 } else { 3 }, val_slot);
    }
    emit_store_mem(code, use_rsp, rsp_bias, width, RAX, disp);
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_store_base_imm(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    width: usize,
    base_slot: i32,
    offset: i32,
    imm: i64,
    in_rax: bool,
) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, base_slot);
    }
    emit_store_imm_base(code, RAX, width, offset, imm);
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_store_base_rax(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, width: usize, val_slot: i32, offset: i32) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, if width <= 2 { 2 } else { 3 }, val_slot);
    emit_store_base(code, RAX, width, RCX, offset);
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_store_base(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    width: usize,
    base_slot: i32,
    offset: i32,
    val_slot: i32,
    in_rax: bool,
) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, if width <= 2 { 2 } else { 3 }, val_slot);
    }
    emit_load_plain_mem(code, use_rsp, rsp_bias, RCX, 3, base_slot);
    emit_store_base(code, RCX, width, RAX, offset);
}

#[inline(always)]
pub(crate) fn buf_copy(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, from_disp: i32, to_disp: i32, in_rax: bool, keep: bool) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, 3, from_disp);
    }
    if !keep {
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, to_disp);
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_bin_imm(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    op_idx: usize,
    is64: bool,
    src_disp: i32,
    dst_disp: i32,
    imm: i64,
    in_rax: bool,
    keep: bool,
) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, if is64 { 3 } else { 2 }, src_disp);
    }
    if let Ok(imm8) = i8::try_from(imm) {
        if (op_idx == 0 && imm8 == 1) || (op_idx == 1 && imm8 == -1) {
            if is64 {
                code.put3(0x48, 0xff, 0xc0);
            } else {
                code.put2(0xff, 0xc0);
            }
        } else if (op_idx == 1 && imm8 == 1) || (op_idx == 0 && imm8 == -1) {
            if is64 {
                code.put3(0x48, 0xff, 0xc8);
            } else {
                code.put2(0xff, 0xc8);
            }
        } else if op_idx == 5 {
            if is64 {
                code.put4(0x48, 0x6b, 0xc0, imm8 as u8);
            } else {
                code.put3(0x6b, 0xc0, imm8 as u8);
            }
        } else {
            let ext: u8 = match op_idx {
                0 => 0,
                1 => 5,
                2 => 4,
                3 => 1,
                _ => 6,
            };
            let modrm = 0xc0 | (ext << 3);
            if is64 {
                code.put4(0x48, 0x83, modrm, imm8 as u8);
            } else {
                code.put3(0x83, modrm, imm8 as u8);
            }
        }
    } else if op_idx == 5 {
        if is64 {
            code.put3(0x48, 0x69, 0xc0);
        } else {
            code.put2(0x69, 0xc0);
        }
        code.put_u32(imm as i32 as u32);
    } else {
        if is64 {
            code.put2(0x48, ALU_RAX_IMM32_OPS[op_idx]);
        } else {
            code.push(ALU_RAX_IMM32_OPS[op_idx]);
        }
        code.put_u32(imm as i32 as u32);
    }
    if !keep {
        if is64 {
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        } else {
            emit_store32_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        }
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_bin_mem(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    op_idx: usize,
    is64: bool,
    a_disp: i32,
    b_disp: i32,
    dst_disp: i32,
    in_rax: bool,
    keep: bool,
) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, if is64 { 3 } else { 2 }, a_disp);
    }
    if op_idx == 5 {
        if is64 {
            code.put3(0x48, 0x0f, 0xaf);
        } else {
            code.put2(0x0f, 0xaf);
        }
        push_base_disp(code, use_rsp, rsp_bias, RAX, b_disp);
    } else {
        if is64 {
            code.put2(0x48, ALU_RM_OPS[op_idx]);
        } else {
            code.push(ALU_RM_OPS[op_idx]);
        }
        push_base_disp(code, use_rsp, rsp_bias, RAX, b_disp);
    }
    if !keep {
        if is64 {
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        } else {
            emit_store32_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        }
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_shift_imm(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    op_idx: usize,
    width: usize,
    src_disp: i32,
    dst_disp: i32,
    amt: u8,
    in_rax: bool,
    keep: bool,
) {
    let code = buf.as_fast_mut();
    if !(op_idx == 0 || op_idx >= 3 || width >= 2) || !in_rax {
        if op_idx == 2 && width < 2 {
            emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, width, src_disp);
        } else {
            emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, width, src_disp);
        }
    }
    let ext = if op_idx < 3 { SHIFT_EXTS[op_idx] } else { (op_idx - 3) as u8 };
    let modrm = 0xc0 | (ext << 3);
    if op_idx >= 3 && width == 0 {
        if amt == 1 {
            code.put2(0xd0, modrm);
        } else {
            code.put3(0xc0, modrm, amt);
        }
    } else {
        if op_idx >= 3 && width == 1 {
            code.push(0x66);
        } else if width == 3 {
            code.push(0x48);
        }
        if amt == 1 {
            code.put2(0xd1, modrm);
        } else {
            code.put3(0xc1, modrm, amt);
        }
    }
    if !keep {
        if width <= 2 {
            emit_store32_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        } else {
            emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        }
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_icmp_mem(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    cond_idx: usize,
    width: usize,
    a_disp: i32,
    b_disp: i32,
    dst_disp: i32,
    in_rax: bool,
    keep: bool,
    flags_only: bool,
) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, if width <= 2 { 2 } else { 3 }, a_disp);
    }
    match width {
        0 => code.push(0x3a),
        1 => code.put2(0x66, 0x3b),
        2 => code.push(0x3b),
        _ => code.put2(0x48, 0x3b),
    }
    push_base_disp(code, use_rsp, rsp_bias, RAX, b_disp);
    if !flags_only {
        code.put3(0x0f, 0x90 | COND_CODES[cond_idx], 0xc0);
        if !keep {
            emit_store32_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        }
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_icmp_imm(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    cond_idx: usize,
    width: usize,
    a_disp: i32,
    dst_disp: i32,
    imm: i64,
    in_rax: bool,
    keep: bool,
    flags_only: bool,
) {
    let code = buf.as_fast_mut();
    let signed = (2..6).contains(&cond_idx);
    if let Ok(imm8) = i8::try_from(imm) {
        if in_rax && width < 2 {
            if width == 0 {
                if imm8 == 0 {
                    code.put2(0x84, 0xc0);
                } else {
                    code.put2(0x3c, imm8 as u8);
                }
            } else if imm8 == 0 {
                code.put3(0x66, 0x85, 0xc0);
            } else {
                code.put4(0x66, 0x83, 0xf8, imm8 as u8);
            }
        } else {
            if !in_rax {
                if width < 2 && signed {
                    emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, width, a_disp);
                } else {
                    emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, width, a_disp);
                }
            }
            if imm8 == 0 {
                if width == 3 {
                    code.put3(0x48, 0x85, 0xc0);
                } else {
                    code.put2(0x85, 0xc0);
                }
            } else if width == 3 {
                code.put4(0x48, 0x83, 0xf8, imm8 as u8);
            } else {
                code.put3(0x83, 0xf8, imm8 as u8);
            }
        }
    } else if in_rax && width < 2 {
        if width == 0 {
            code.put2(0x3c, imm as u8);
        } else {
            let bytes = (imm as u16).to_le_bytes();
            code.put4(0x66, 0x3d, bytes[0], bytes[1]);
        }
    } else {
        if !in_rax {
            if width < 2 && signed {
                emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, width, a_disp);
            } else {
                emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, width, a_disp);
            }
        }
        if width == 3 {
            code.put2(0x48, 0x3d);
        } else {
            code.push(0x3d);
        }
        code.put_u32(imm as i32 as u32);
    }
    if !flags_only {
        code.put3(0x0f, 0x90 | COND_CODES[cond_idx], 0xc0);
        if !keep {
            emit_store32_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
        }
    }
}

#[inline]
pub(crate) fn buf_test_cond(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, width: usize, cond_disp: i32, in_rax: bool) {
    let code = buf.as_fast_mut();
    if in_rax {
        match width {
            0 => code.put2(0x84, 0xc0),
            1 => code.put3(0x66, 0x85, 0xc0),
            2 => code.put2(0x85, 0xc0),
            _ => code.put3(0x48, 0x85, 0xc0),
        }
    } else {
        match width {
            0 => {
                code.push(0x80);
                push_base_disp(code, use_rsp, rsp_bias, 7, cond_disp);
                code.push(0);
            }
            1 => {
                code.put2(0x66, 0x83);
                push_base_disp(code, use_rsp, rsp_bias, 7, cond_disp);
                code.push(0);
            }
            2 => {
                code.push(0x83);
                push_base_disp(code, use_rsp, rsp_bias, 7, cond_disp);
                code.push(0);
            }
            _ => {
                code.put2(0x48, 0x83);
                push_base_disp(code, use_rsp, rsp_bias, 7, cond_disp);
                code.push(0);
            }
        }
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_cast_int(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    is_sext: bool,
    width: usize,
    src_disp: i32,
    dst_disp: i32,
    in_rax: bool,
    keep: bool,
) {
    let code = buf.as_fast_mut();
    if in_rax && width < 3 {
        if is_sext {
            match width {
                0 => code.put4(0x48, 0x0f, 0xbe, 0xc0),
                1 => code.put4(0x48, 0x0f, 0xbf, 0xc0),
                _ => code.put3(0x48, 0x63, 0xc0),
            }
        } else {
            match width {
                0 => code.put3(0x0f, 0xb6, 0xc0),
                1 => code.put3(0x0f, 0xb7, 0xc0),
                _ => code.put2(0x89, 0xc0),
            }
        }
    } else if is_sext {
        emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, width, src_disp);
    } else {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, width, src_disp);
    }
    if !keep {
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    }
}

#[inline(always)]
pub(crate) fn buf_stack_addr_store(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, stack_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    code.put2(0x48, 0x8d);
    push_base_disp(code, use_rsp, rsp_bias, RAX, stack_disp);
    emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
}

#[inline(always)]
pub(crate) fn buf_const_store64(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, imm: i64, dst_disp: i32) {
    let code = buf.as_fast_mut();
    if let Ok(v32) = i32::try_from(imm) {
        emit_store_imm_mem(code, use_rsp, rsp_bias, 3, dst_disp, i64::from(v32));
    } else {
        emit_mov_imm_kind(code, RAX, 3, imm);
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_symbol_addr(
    buf: &mut DebugBuf,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    use_rsp: bool,
    rsp_bias: i32,
    local: bool,
    target: nanorust_x86_64::RelocTarget,
    offset: i64,
    dst_disp: i32,
    keep: bool,
) {
    let at = buf.len() + 3;
    let code = buf.as_fast_mut();
    if local {
        code.put3(0x48, 0x8d, 0x05);
        code.put_u32(0);
        relocs.push(nanorust_x86_64::CodeReloc {
            offset: at as u32,
            kind: nanorust_x86_64::RelocKind::Pc32,
            target,
            addend: offset - 4,
        });
    } else {
        code.put3(0x48, 0x8b, 0x05);
        code.put_u32(0);
        relocs.push(nanorust_x86_64::CodeReloc {
            offset: at as u32,
            kind: nanorust_x86_64::RelocKind::GotPcRel,
            target,
            addend: -4,
        });
        if offset != 0 {
            if let Ok(imm32) = i32::try_from(offset) {
                code.put2(0x48, 0x05);
                code.put_u32(imm32 as u32);
            } else {
                code.put2(0x48, 0xb9);
                code.put_u64(offset as u64);
                code.put3(0x48, 0x01, 0xc8);
            }
        }
    }
    if !keep {
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, dst_disp);
    }
}

#[inline]
pub(crate) fn buf_ret_imm(buf: &mut DebugBuf, frameless: bool, imm: i64) {
    let kind = if imm == 0 {
        0
    } else if (0..=i64::from(u32::MAX)).contains(&imm) {
        1
    } else if i32::try_from(imm).is_ok() {
        2
    } else {
        3
    };
    let code = buf.as_fast_mut();
    emit_mov_imm_kind(code, RAX, kind, imm);
    if frameless {
        code.push(0xc3);
    } else {
        code.put2(0xc9, 0xc3);
    }
}

#[inline]
pub(crate) fn buf_ret_slot(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, frameless: bool, kind: usize, disp: i32) {
    let code = buf.as_fast_mut();
    if kind <= 3 {
        emit_load_plain_mem(code, use_rsp, rsp_bias, RAX, kind, disp);
    } else {
        emit_load_signed_mem(code, use_rsp, rsp_bias, RAX, kind - 4, disp);
    }
    if frameless {
        code.push(0xc3);
    } else {
        code.put2(0xc9, 0xc3);
    }
}

#[inline]
pub(crate) fn buf_ret_stack_addr(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, frameless: bool, disp: i32) {
    let code = buf.as_fast_mut();
    code.put2(0x48, 0x8d);
    push_base_disp(code, use_rsp, rsp_bias, RAX, disp);
    if frameless {
        code.push(0xc3);
    } else {
        code.put2(0xc9, 0xc3);
    }
}

#[inline(always)]
pub(crate) fn buf_arg_imm(buf: &mut DebugBuf, reg: usize, imm: i64) {
    let dst = ARG_REGS[reg];
    let code = buf.as_fast_mut();
    if imm == 0 {
        let d = dst & 7;
        if dst >= 8 {
            code.put3(0x45, 0x31, 0xc0 | (d << 3) | d);
        } else {
            code.put2(0x31, 0xc0 | (d << 3) | d);
        }
    } else if imm >= 0 && imm <= i64::from(u32::MAX) {
        emit_mov_imm_kind(code, dst, 1, imm);
    } else if let Ok(v32) = i32::try_from(imm) {
        code.put3(0x48 | ((dst >> 3) & 1), 0xc7, 0xc0 | (dst & 7));
        code.put_u32(v32 as u32);
    } else {
        emit_mov_imm_kind(code, dst, 3, imm);
    }
}

#[inline(always)]
pub(crate) fn buf_arg_stack_addr(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, reg: usize, disp: i32) {
    let dst = ARG_REGS[reg];
    let code = buf.as_fast_mut();
    code.put2(0x48 | ((dst >> 3) << 2), 0x8d);
    push_base_disp(code, use_rsp, rsp_bias, dst, disp);
}

#[inline(always)]
pub(crate) fn buf_arg_load(buf: &mut DebugBuf, use_rsp: bool, rsp_bias: i32, reg: usize, kind: usize, disp: i32) {
    let dst = ARG_REGS[reg];
    let code = buf.as_fast_mut();
    if kind < 4 {
        emit_load_plain_mem(code, use_rsp, rsp_bias, dst, kind, disp);
    } else {
        emit_load_signed_mem(code, use_rsp, rsp_bias, dst, kind - 4, disp);
    }
}

#[inline(always)]
pub(crate) fn buf_arg_from_rax_kind(buf: &mut DebugBuf, reg: usize, kind: usize) {
    let dst = if reg < 6 { ARG_REGS[reg] } else { RAX };
    let code = buf.as_fast_mut();
    let d = dst & 7;
    match kind {
        0 => {
            if dst >= 8 {
                code.put4(0x44, 0x0f, 0xb6, 0xc0 | (d << 3));
            } else {
                code.put3(0x0f, 0xb6, 0xc0 | (d << 3));
            }
        }
        1 => {
            if dst >= 8 {
                code.put4(0x44, 0x0f, 0xb7, 0xc0 | (d << 3));
            } else {
                code.put3(0x0f, 0xb7, 0xc0 | (d << 3));
            }
        }
        2 => {
            if dst >= 8 {
                code.put3(0x41, 0x89, 0xc0 | d);
            } else {
                code.put2(0x89, 0xc0 | d);
            }
        }
        3 => code.put3(0x48 | ((dst >> 3) & 1), 0x89, 0xc0 | d),
        4 => code.put4(0x48 | ((dst >> 3) << 2), 0x0f, 0xbe, 0xc0 | (d << 3)),
        5 => code.put4(0x48 | ((dst >> 3) << 2), 0x0f, 0xbf, 0xc0 | (d << 3)),
        _ => code.put3(0x48 | ((dst >> 3) << 2), 0x63, 0xc0 | (d << 3)),
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_call_direct_pair(
    buf: &mut DebugBuf,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    use_rsp: bool,
    rsp_bias: i32,
    target: nanorust_x86_64::RelocTarget,
    store0: Option<i32>,
    store1: Option<i32>,
) -> u32 {
    let start = buf.len() as u32;
    let code = buf.as_fast_mut();
    code.push(0xe8);
    code.put_u32(0);
    relocs.push(nanorust_x86_64::CodeReloc {
        offset: start + 1,
        kind: nanorust_x86_64::RelocKind::Plt32,
        target,
        addend: -4,
    });
    if let Some(d0) = store0 {
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, d0);
    }
    if let Some(d1) = store1 {
        emit_store64_mem(code, use_rsp, rsp_bias, RDX, d1);
    }
    start
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn buf_call_indirect_pair(
    buf: &mut DebugBuf,
    use_rsp: bool,
    rsp_bias: i32,
    fn_disp: i32,
    in_rax: bool,
    store0: Option<i32>,
    store1: Option<i32>,
) -> (u32, u32) {
    let base_len = buf.len();
    if in_rax {
        buf.as_fast_mut().extend_from_slice(&[0x49, 0x89, 0xc3]);
    } else {
        emit_load_plain_mem(buf.as_fast_mut(), use_rsp, rsp_bias, 11, 3, fn_disp);
    }
    let start = buf.len() as u32;
    let code = buf.as_fast_mut();
    code.extend_from_slice(&[0x41, 0xff, 0xd3]);
    let end = start + 3;
    let _ = base_len;
    if let Some(d0) = store0 {
        emit_store64_mem(code, use_rsp, rsp_bias, RAX, d0);
    }
    if let Some(d1) = store1 {
        emit_store64_mem(code, use_rsp, rsp_bias, RDX, d1);
    }
    (start, end)
}
const VK_SLOT: u32 = 0;
const VK_CONST: u32 = 1;
const VK_STACK: u32 = 2;
const VK_WIDE: u32 = 3;
const VK_KIND_MASK: u32 = 0x07;
const KF_PINNED: u32 = 0x08;
const KF_FREEABLE: u32 = 0x10;
const TAG_SERIAL_MASK: u32 = !0x1f;

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct DirectVal {
    tag: u32,
    slot: i32,
}

impl DirectVal {
    #[inline(always)]
    fn kind_only(self) -> u32 {
        self.tag & VK_KIND_MASK
    }

    #[inline(always)]
    fn matches(self, serial_tag: u32) -> bool {
        (self.tag & TAG_SERIAL_MASK) == serial_tag
    }

    #[inline(always)]
    fn is_pinned(self, serial_tag: u32) -> bool {
        (self.tag & (TAG_SERIAL_MASK | KF_PINNED)) == (serial_tag | KF_PINNED)
    }

    #[inline(always)]
    fn set(&mut self, serial_tag: u32, kind: u32, slot: i32) {
        self.tag = serial_tag | kind;
        self.slot = slot;
    }
}

pub(crate) struct DirectState {
    serial: u32,
    vals: Vec<DirectVal>,
    val_imm: Vec<i64>,
    use_cnt: Vec<u8>,
    def_blk: Vec<u32>,
    block_seen: Vec<u32>,
    block_fwd: Vec<u32>,
    block_off: Vec<u32>,
    stack_slots: Vec<i32>,
    branches: Vec<(u32, u32, u8)>,
    branch_prefix: Vec<u32>,
    switch_tables: Vec<(u32, u32, u32)>,
    switch_targets: Vec<u32>,
}

impl DirectState {
    pub(crate) fn new() -> DirectState {
        DirectState {
            serial: 0,
            vals: Vec::new(),
            val_imm: Vec::new(),
            use_cnt: Vec::new(),
            def_blk: Vec::new(),
            block_seen: Vec::new(),
            block_fwd: Vec::new(),
            block_off: Vec::new(),
            stack_slots: Vec::new(),
            branches: Vec::new(),
            branch_prefix: Vec::new(),
            switch_tables: Vec::new(),
            switch_targets: Vec::new(),
        }
    }
}

#[cold]
#[inline(never)]
fn buf_itof(buf: &mut DebugBuf, signed: bool, src_w: usize, to_f64: bool, src_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    if signed {
        emit_load_signed_mem(code, false, 0, RAX, src_w, src_disp);
    } else {
        emit_load_plain_mem(code, false, 0, RAX, src_w, src_disp);
    }
    let pfx = if to_f64 { 0xf2 } else { 0xf3 };
    code.put4(pfx, 0x48, 0x0f, 0x2a);
    code.push(0xc0);
    code.put3(pfx, 0x0f, 0x11);
    push_base_disp(code, false, 0, 0, dst_disp);
}

#[cold]
#[inline(never)]
fn buf_utof64(buf: &mut DebugBuf, to_f64: bool, src_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, 3, src_disp);
    let pfx = if to_f64 { 0xf2 } else { 0xf3 };
    code.put3(0x48, 0x85, 0xc0);
    code.put2(0x78, 0x07);
    code.put4(pfx, 0x48, 0x0f, 0x2a);
    code.push(0xc0);
    code.put2(0xeb, 0x15);
    code.put3(0x48, 0x89, 0xc1);
    code.put3(0x48, 0xd1, 0xe8);
    code.put3(0x83, 0xe1, 0x01);
    code.put3(0x48, 0x09, 0xc8);
    code.put4(pfx, 0x48, 0x0f, 0x2a);
    code.push(0xc0);
    code.put4(pfx, 0x0f, 0x58, 0xc0);
    code.put3(pfx, 0x0f, 0x11);
    push_base_disp(code, false, 0, 0, dst_disp);
}

#[cold]
#[inline(never)]
fn buf_store_xmm(buf: &mut DebugBuf, xmm: u8, is_f64: bool, disp: i32) {
    let code = buf.as_fast_mut();
    code.put3(if is_f64 { 0xf2 } else { 0xf3 }, 0x0f, 0x11);
    push_base_disp(code, false, 0, xmm, disp);
}

#[cold]
#[inline(never)]
fn buf_load_xmm(buf: &mut DebugBuf, xmm: u8, is_f64: bool, disp: i32) {
    let code = buf.as_fast_mut();
    code.put3(if is_f64 { 0xf2 } else { 0xf3 }, 0x0f, 0x10);
    push_base_disp(code, false, 0, xmm, disp);
}

#[cold]
#[inline(never)]
fn buf_fcmp(buf: &mut DebugBuf, cond: FloatCC, is_f64: bool, a_disp: i32, b_disp: i32, dst_disp: i32, keep: bool) {
    let (swap, cc, extra) = match cond {
        FloatCC::Oeq => (false, 0x04u8, Some((0x0bu8, 0x21u8))),
        FloatCC::One => (false, 0x05, None),
        FloatCC::Olt => (true, 0x07, None),
        FloatCC::Ole => (true, 0x03, None),
        FloatCC::Ogt => (false, 0x07, None),
        FloatCC::Oge => (false, 0x03, None),
        FloatCC::Ueq => (false, 0x04, None),
        FloatCC::Une => (false, 0x05, Some((0x0a, 0x09))),
        FloatCC::Ult => (false, 0x02, None),
        FloatCC::Ule => (false, 0x06, None),
        FloatCC::Ugt => (true, 0x02, None),
        FloatCC::Uge => (true, 0x06, None),
        FloatCC::Ord => (false, 0x0b, None),
        FloatCC::Uno => (false, 0x0a, None),
    };
    let (left, right) = if swap { (b_disp, a_disp) } else { (a_disp, b_disp) };
    let code = buf.as_fast_mut();
    code.put3(if is_f64 { 0xf2 } else { 0xf3 }, 0x0f, 0x10);
    push_base_disp(code, false, 0, 0, left);
    if is_f64 {
        code.put3(0x66, 0x0f, 0x2e);
    } else {
        code.put2(0x0f, 0x2e);
    }
    push_base_disp(code, false, 0, 0, right);
    code.put3(0x0f, 0x90 | cc, 0xc0);
    if let Some((pcc, alu_op)) = extra {
        code.put3(0x0f, 0x90 | pcc, 0xc1);
        code.put2(alu_op, 0xc8);
    }
    if !keep {
        emit_store32_mem(code, false, 0, RAX, dst_disp);
    }
}

#[cold]
#[inline(never)]
fn buf_fcvt(buf: &mut DebugBuf, promote: bool, src_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    if promote {
        code.put3(0xf3, 0x0f, 0x5a);
        push_base_disp(code, false, 0, 0, src_disp);
        code.put3(0xf2, 0x0f, 0x11);
        push_base_disp(code, false, 0, 0, dst_disp);
    } else {
        code.put3(0xf2, 0x0f, 0x5a);
        push_base_disp(code, false, 0, 0, src_disp);
        code.put3(0xf3, 0x0f, 0x11);
        push_base_disp(code, false, 0, 0, dst_disp);
    }
}

#[cold]
#[inline(never)]
fn buf_fsign(buf: &mut DebugBuf, negate: bool, is_f64: bool, src_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    if !is_f64 {
        emit_load_plain_mem(code, false, 0, RAX, 2, src_disp);
        code.push(if negate { 0x35 } else { 0x25 });
        code.put_u32(if negate { 0x8000_0000 } else { 0x7fff_ffff });
        emit_store32_mem(code, false, 0, RAX, dst_disp);
    } else {
        emit_load_plain_mem(code, false, 0, RAX, 3, src_disp);
        code.put2(0x48, 0xb9);
        let mask: u64 = if negate { 0x8000_0000_0000_0000 } else { 0x7fff_ffff_ffff_ffff };
        code.extend_from_slice(&mask.to_le_bytes());
        code.put3(0x48, if negate { 0x31 } else { 0x21 }, 0xc8);
        emit_store64_mem(code, false, 0, RAX, dst_disp);
    }
}

#[cold]
#[inline(never)]
fn buf_fsqrt(buf: &mut DebugBuf, is_f64: bool, src_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    let pfx = if is_f64 { 0xf2 } else { 0xf3 };
    code.put3(pfx, 0x0f, 0x51);
    push_base_disp(code, false, 0, 0, src_disp);
    code.put3(pfx, 0x0f, 0x11);
    push_base_disp(code, false, 0, 0, dst_disp);
}

#[cold]
#[inline(never)]
fn buf_bswap(buf: &mut DebugBuf, w: usize, a_disp: i32, dst_disp: i32, in_rax: bool, keep: bool) {
    let code = buf.as_fast_mut();
    if !in_rax {
        emit_load_plain_mem(code, false, 0, RAX, w, a_disp);
    }
    match w {
        0 => {}
        1 => code.extend_from_slice(&[0x66, 0xc1, 0xc0, 0x08]),
        2 => code.extend_from_slice(&[0x0f, 0xc8]),
        _ => code.extend_from_slice(&[0x48, 0x0f, 0xc8]),
    }
    if !keep {
        if w <= 2 {
            emit_store32_mem(code, false, 0, RAX, dst_disp);
        } else {
            emit_store64_mem(code, false, 0, RAX, dst_disp);
        }
    }
}

#[cold]
#[inline(never)]
fn buf_clz(buf: &mut DebugBuf, w: usize, a_disp: i32, dst_disp: i32, keep: bool) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, w, a_disp);
    match w {
        0 => code.extend_from_slice(&[0x0f, 0xbd, 0xc0, 0xb9, 0x0f, 0x00, 0x00, 0x00, 0x0f, 0x44, 0xc1, 0x83, 0xf0, 0x07]),
        1 => code.extend_from_slice(&[0x0f, 0xbd, 0xc0, 0xb9, 0x1f, 0x00, 0x00, 0x00, 0x0f, 0x44, 0xc1, 0x83, 0xf0, 0x0f]),
        2 => code.extend_from_slice(&[0x0f, 0xbd, 0xc0, 0xb9, 0x3f, 0x00, 0x00, 0x00, 0x0f, 0x44, 0xc1, 0x83, 0xf0, 0x1f]),
        _ => code.extend_from_slice(&[
            0x48, 0x0f, 0xbd, 0xc0, 0xb9, 0x7f, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x44, 0xc1, 0x83, 0xf0, 0x3f,
        ]),
    }
    if !keep {
        if w == 3 {
            emit_store64_mem(code, false, 0, RAX, dst_disp);
        } else {
            emit_store32_mem(code, false, 0, RAX, dst_disp);
        }
    }
}

#[cold]
#[inline(never)]
fn buf_ctz(buf: &mut DebugBuf, w: usize, a_disp: i32, dst_disp: i32, keep: bool) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, w, a_disp);
    match w {
        0 => code.extend_from_slice(&[0x0f, 0xbc, 0xc0, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x0f, 0x44, 0xc1]),
        1 => code.extend_from_slice(&[0x0f, 0xbc, 0xc0, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x0f, 0x44, 0xc1]),
        2 => code.extend_from_slice(&[0x0f, 0xbc, 0xc0, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x0f, 0x44, 0xc1]),
        _ => code.extend_from_slice(&[0x48, 0x0f, 0xbc, 0xc0, 0xb9, 0x40, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x44, 0xc1]),
    }
    if !keep {
        if w == 3 {
            emit_store64_mem(code, false, 0, RAX, dst_disp);
        } else {
            emit_store32_mem(code, false, 0, RAX, dst_disp);
        }
    }
}

#[cold]
#[inline(never)]
fn buf_fbin(buf: &mut DebugBuf, is_f64: bool, op_byte: u8, a_disp: i32, b_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    let pfx = if is_f64 { 0xf2u8 } else { 0xf3u8 };
    code.extend_from_slice(&[pfx, 0x0f, 0x10]);
    push_base_disp(code, false, 0, 0, a_disp);
    code.extend_from_slice(&[pfx, 0x0f, op_byte]);
    push_base_disp(code, false, 0, 0, b_disp);
    code.extend_from_slice(&[pfx, 0x0f, 0x11]);
    push_base_disp(code, false, 0, 0, dst_disp);
}

#[cold]
#[inline(never)]
fn buf_atomic_rmw(buf: &mut DebugBuf, op: RmwOp, w: usize, addr_disp: i32, val_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RCX, 3, addr_disp);
    emit_load_plain_mem(code, false, 0, RAX, w, val_disp);
    match op {
        RmwOp::Xchg => match w {
            0 => code.extend_from_slice(&[0x86, 0x01]),
            1 => code.extend_from_slice(&[0x66, 0x87, 0x01]),
            2 => code.extend_from_slice(&[0x87, 0x01]),
            _ => code.extend_from_slice(&[0x48, 0x87, 0x01]),
        },
        RmwOp::Add | RmwOp::Sub => {
            if op == RmwOp::Sub {
                code.extend_from_slice(&[0x48, 0xf7, 0xd8]);
            }
            match w {
                0 => code.extend_from_slice(&[0xf0, 0x0f, 0xc0, 0x01]),
                1 => code.extend_from_slice(&[0xf0, 0x66, 0x0f, 0xc1, 0x01]),
                2 => code.extend_from_slice(&[0xf0, 0x0f, 0xc1, 0x01]),
                _ => code.extend_from_slice(&[0xf0, 0x48, 0x0f, 0xc1, 0x01]),
            }
        }
        _ => unreachable!(),
    }
    if dst_disp != 0 {
        match w {
            0 => {
                code.extend_from_slice(&[0x0f, 0xb6, 0xc0]);
                emit_store32_mem(code, false, 0, RAX, dst_disp);
            }
            1 => {
                code.extend_from_slice(&[0x0f, 0xb7, 0xc0]);
                emit_store32_mem(code, false, 0, RAX, dst_disp);
            }
            2 => emit_store32_mem(code, false, 0, RAX, dst_disp),
            _ => emit_store64_mem(code, false, 0, RAX, dst_disp),
        }
    }
}

#[cold]
#[inline(never)]
fn buf_atomic_cas(buf: &mut DebugBuf, w: usize, addr_disp: i32, exp_disp: i32, des_disp: i32, dst0_disp: i32, dst1_disp: i32) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RCX, 3, addr_disp);
    emit_load_plain_mem(code, false, 0, RAX, w, exp_disp);
    emit_load_plain_mem(code, false, 0, RDX, w, des_disp);
    match w {
        0 => code.extend_from_slice(&[0xf0, 0x0f, 0xb0, 0x11]),
        1 => code.extend_from_slice(&[0xf0, 0x66, 0x0f, 0xb1, 0x11]),
        2 => code.extend_from_slice(&[0xf0, 0x0f, 0xb1, 0x11]),
        _ => code.extend_from_slice(&[0xf0, 0x48, 0x0f, 0xb1, 0x11]),
    }
    if dst0_disp != 0 {
        match w {
            0 => {
                code.extend_from_slice(&[0x0f, 0xb6, 0xc0]);
                emit_store32_mem(code, false, 0, RAX, dst0_disp);
            }
            1 => {
                code.extend_from_slice(&[0x0f, 0xb7, 0xc0]);
                emit_store32_mem(code, false, 0, RAX, dst0_disp);
            }
            2 => emit_store32_mem(code, false, 0, RAX, dst0_disp),
            _ => emit_store64_mem(code, false, 0, RAX, dst0_disp),
        }
    }
    if dst1_disp != 0 {
        code.extend_from_slice(&[0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0]);
        emit_store32_mem(code, false, 0, RAX, dst1_disp);
    }
}

#[inline(always)]
fn direct_width(ty: Type) -> Option<usize> {
    match ty {
        Type::I8 => Some(0),
        Type::I16 => Some(1),
        Type::I32 | Type::F32 => Some(2),
        Type::I64 | Type::Ptr | Type::F64 => Some(3),
        _ => None,
    }
}

#[inline(always)]
fn direct_is_int(ty: Type) -> bool {
    matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr)
}

#[inline(always)]
fn direct_extend_kind(kind: ParamKind, ty: Type) -> Option<usize> {
    let w = direct_width(ty)?;
    match kind {
        ParamKind::Sext => Some(4 + w),
        ParamKind::Zext | ParamKind::Plain | ParamKind::Sret | ParamKind::NoAlias { .. } => Some(w),
        _ => None,
    }
}

#[inline(always)]
fn direct_extend_const(kind: ParamKind, ty: Type, imm: i64) -> i64 {
    match (kind, ty) {
        (ParamKind::Sext, Type::I8) => i64::from(imm as i8),
        (ParamKind::Sext, Type::I16) => i64::from(imm as i16),
        (ParamKind::Sext, Type::I32) => i64::from(imm as i32),
        (ParamKind::Zext | ParamKind::Plain | ParamKind::NoAlias { .. }, Type::I8) => imm & 0xff,
        (ParamKind::Zext | ParamKind::Plain | ParamKind::NoAlias { .. }, Type::I16) => imm & 0xffff,
        (ParamKind::Zext | ParamKind::Plain | ParamKind::NoAlias { .. }, Type::I32) => imm & 0xffff_ffff,
        _ => imm,
    }
}

#[inline(always)]
fn direct_cond_index(cond: IntCC) -> usize {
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

#[inline(always)]
fn direct_swap_cond(cond: IntCC) -> IntCC {
    match cond {
        IntCC::Eq => IntCC::Eq,
        IntCC::Ne => IntCC::Ne,
        IntCC::Slt => IntCC::Sgt,
        IntCC::Sle => IntCC::Sge,
        IntCC::Sgt => IntCC::Slt,
        IntCC::Sge => IntCC::Sle,
        IntCC::Ult => IntCC::Ugt,
        IntCC::Ule => IntCC::Uge,
        IntCC::Ugt => IntCC::Ult,
        IntCC::Uge => IntCC::Ule,
    }
}

#[inline(always)]
fn direct_fold_binary(op: BinaryOp, ty: Type, a: i64, b: i64) -> Option<i64> {
    if !direct_is_int(ty) {
        return None;
    }
    let ua = a as u64;
    let ub = b as u64;
    let bits = ty.bytes() * 8;
    let mask = ty.mask() as u64;
    match op {
        BinaryOp::Iadd => Some(signed_bits_fast(ty, ua.wrapping_add(ub))),
        BinaryOp::Isub => Some(signed_bits_fast(ty, ua.wrapping_sub(ub))),
        BinaryOp::Imul => Some(signed_bits_fast(ty, ua.wrapping_mul(ub))),
        BinaryOp::Band => Some(signed_bits_fast(ty, ua & ub)),
        BinaryOp::Bor => Some(signed_bits_fast(ty, ua | ub)),
        BinaryOp::Bxor => Some(signed_bits_fast(ty, ua ^ ub)),
        BinaryOp::Ishl => Some(signed_bits_fast(ty, ua.wrapping_shl((ub as u32) & (bits - 1)))),
        BinaryOp::Ushr => Some(signed_bits_fast(ty, (ua & mask).wrapping_shr((ub as u32) & (bits - 1)))),
        BinaryOp::Sshr => Some(signed_bits_fast(
            ty,
            (signed_bits_fast(ty, ua).wrapping_shr((ub as u32) & (bits - 1))) as u64,
        )),
        _ => None,
    }
}

#[inline(always)]
fn direct_fold_cast(op: CastOp, from: Type, to: Type, c: i64) -> Option<i64> {
    if !direct_is_int(from) || !direct_is_int(to) {
        return None;
    }
    match op {
        CastOp::Trunc => Some(signed_bits_fast(to, c as u64)),
        CastOp::Zext => Some(signed_bits_fast(to, (c as u64) & (from.mask() as u64))),
        CastOp::Sext => Some(signed_bits_fast(to, signed_bits_fast(from, c as u64) as u64)),
        CastOp::Bitcast if from.bytes() == to.bytes() => Some(signed_bits_fast(to, c as u64)),
        _ => None,
    }
}

#[inline(always)]
fn buf_store_arg_reg(buf: &mut DebugBuf, reg_idx: usize, width: usize, disp: i32) {
    let code = buf.as_fast_mut();
    emit_store_mem(code, false, 0, width, ARG_REGS[reg_idx], disp);
}

#[inline(always)]
fn buf_store_rsp_off(buf: &mut DebugBuf, reg: u8, stack_off: i32) {
    let code = buf.as_fast_mut();
    push_rex(code, true, reg, 0);
    code.push(0x89);
    let r = (reg & 7) << 3;
    if stack_off == 0 {
        code.extend_from_slice(&[0x04 | r, 0x24]);
    } else if let Ok(d8) = i8::try_from(stack_off) {
        code.extend_from_slice(&[0x44 | r, 0x24, d8 as u8]);
    } else {
        code.extend_from_slice(&[0x84 | r, 0x24]);
        code.extend_from_slice(&stack_off.to_le_bytes());
    }
}

#[cold]
#[inline(never)]
fn buf_shift_var(buf: &mut DebugBuf, op_idx: usize, width: usize, a_disp: i32, b_disp: i32, dst_disp: i32, in_rax: bool) {
    let code = buf.as_fast_mut();
    if !(op_idx == 0 || op_idx >= 3 || width >= 2) || !in_rax {
        if op_idx == 2 && width < 2 {
            emit_load_signed_mem(code, false, 0, RAX, width, a_disp);
        } else {
            emit_load_plain_mem(code, false, 0, RAX, width, a_disp);
        }
    }
    emit_load_plain_mem(code, false, 0, RCX, 0, b_disp);
    if width < 2 && op_idx < 3 {
        let mask = if width == 0 { 7u8 } else { 15u8 };
        code.extend_from_slice(&[0x80, 0xe1, mask]);
    }
    let ext = if op_idx < 3 { SHIFT_EXTS[op_idx] } else { (op_idx - 3) as u8 };
    let modrm = 0xc0 | (ext << 3);
    if op_idx >= 3 && width == 0 {
        code.extend_from_slice(&[0xd2, modrm]);
    } else {
        if op_idx >= 3 && width == 1 {
            code.push(0x66);
        } else if width == 3 {
            code.push(0x48);
        }
        code.extend_from_slice(&[0xd3, modrm]);
    }
    if width <= 2 {
        emit_store32_mem(code, false, 0, RAX, dst_disp);
    } else {
        emit_store64_mem(code, false, 0, RAX, dst_disp);
    }
}

#[cold]
#[inline(never)]
fn buf_div_rem(buf: &mut DebugBuf, signed: bool, is_rem: bool, width: usize, a_disp: i32, b_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    if signed {
        emit_load_signed_mem(code, false, 0, RAX, width, a_disp);
        emit_load_signed_mem(code, false, 0, RCX, width, b_disp);
        if width == 3 {
            code.extend_from_slice(&[0x48, 0x99, 0x48, 0xf7, 0xf9]);
        } else {
            code.extend_from_slice(&[0x99, 0xf7, 0xf9]);
        }
    } else {
        emit_load_plain_mem(code, false, 0, RAX, width, a_disp);
        emit_load_plain_mem(code, false, 0, RCX, width, b_disp);
        code.extend_from_slice(&[0x31, 0xd2]);
        if width == 3 {
            code.extend_from_slice(&[0x48, 0xf7, 0xf1]);
        } else {
            code.extend_from_slice(&[0xf7, 0xf1]);
        }
    }
    let res_reg = if is_rem { RDX } else { RAX };
    if width <= 2 {
        emit_store32_mem(code, false, 0, res_reg, dst_disp);
    } else {
        emit_store64_mem(code, false, 0, res_reg, dst_disp);
    }
}

#[cold]
#[inline(never)]
fn buf_bin128(buf: &mut DebugBuf, op: BinaryOp, a_disp: i32, b_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
    emit_load_plain_mem(code, false, 0, RDX, 3, a_disp + 8);
    let (op_lo, op_hi) = match op {
        BinaryOp::Iadd => (0x03u8, 0x13u8),
        BinaryOp::Isub => (0x2bu8, 0x1bu8),
        BinaryOp::Band => (0x23u8, 0x23u8),
        BinaryOp::Bor => (0x0bu8, 0x0bu8),
        _ => (0x33u8, 0x33u8),
    };
    code.extend_from_slice(&[0x48, op_lo]);
    push_base_disp(code, false, 0, RAX, b_disp);
    code.extend_from_slice(&[0x48, op_hi]);
    push_base_disp(code, false, 0, RDX, b_disp + 8);
    emit_store64_mem(code, false, 0, RAX, dst_disp);
    emit_store64_mem(code, false, 0, RDX, dst_disp + 8);
}

#[cold]
#[inline(never)]
fn buf_icmp128_eq_ne(buf: &mut DebugBuf, is_ne: bool, a_disp: i32, b_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
    code.extend_from_slice(&[0x48, 0x33]);
    push_base_disp(code, false, 0, RAX, b_disp);
    emit_load_plain_mem(code, false, 0, RCX, 3, a_disp + 8);
    code.extend_from_slice(&[0x48, 0x33]);
    push_base_disp(code, false, 0, RCX, b_disp + 8);
    code.extend_from_slice(&[0x48, 0x09, 0xc8]);
    let cc = if is_ne { 0x95u8 } else { 0x94u8 };
    code.extend_from_slice(&[0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]);
    emit_store32_mem(code, false, 0, RAX, dst_disp);
}

#[cold]
#[inline(never)]
fn buf_icmp128_ord(buf: &mut DebugBuf, cond: IntCC, a_disp: i32, b_disp: i32, dst_disp: i32) {
    let (hi_cc, lo_cc): (u8, u8) = match cond {
        IntCC::Slt => (0x0c, 0x02),
        IntCC::Sle => (0x0c, 0x06),
        IntCC::Sgt => (0x0f, 0x07),
        IntCC::Sge => (0x0f, 0x03),
        IntCC::Ult => (0x02, 0x02),
        IntCC::Ule => (0x02, 0x06),
        IntCC::Ugt => (0x07, 0x07),
        IntCC::Uge => (0x07, 0x03),
        _ => unreachable!(),
    };
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, 3, a_disp + 8);
    code.extend_from_slice(&[0x48, 0x3b]);
    push_base_disp(code, false, 0, RAX, b_disp + 8);
    code.extend_from_slice(&[0x75, 0x00]);
    let jne_after = code.len();
    emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
    code.extend_from_slice(&[0x48, 0x3b]);
    push_base_disp(code, false, 0, RAX, b_disp);
    code.extend_from_slice(&[0x0f, 0x90 | lo_cc, 0xc0, 0xeb, 0x03]);
    let rel8 = (code.len() - jne_after) as u8;
    unsafe {
        *code.base.add(jne_after - 1).cast_mut() = rel8;
    }
    code.extend_from_slice(&[0x0f, 0x90 | hi_cc, 0xc0, 0x0f, 0xb6, 0xc0]);
    emit_store32_mem(code, false, 0, RAX, dst_disp);
}

#[cold]
#[inline(never)]
fn buf_shift128_imm(buf: &mut DebugBuf, op: BinaryOp, a_disp: i32, shift: u32, dst_disp: i32) {
    let s = (shift & 127) as u8;
    if s == 0 {
        buf_copy128(buf, false, 0, a_disp, dst_disp);
        return;
    }
    let code = buf.as_fast_mut();
    match op {
        BinaryOp::Ishl => {
            if s < 64 {
                emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
                emit_load_plain_mem(code, false, 0, RDX, 3, a_disp + 8);
                code.extend_from_slice(&[0x48, 0x0f, 0xa4, 0xc2, s, 0x48, 0xc1, 0xe0, s]);
            } else if s == 64 {
                emit_load_plain_mem(code, false, 0, RDX, 3, a_disp);
                code.extend_from_slice(&[0x31, 0xc0]);
            } else {
                let k = s - 64;
                emit_load_plain_mem(code, false, 0, RDX, 3, a_disp);
                code.extend_from_slice(&[0x48, 0xc1, 0xe2, k, 0x31, 0xc0]);
            }
        }
        BinaryOp::Ushr => {
            if s < 64 {
                emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
                emit_load_plain_mem(code, false, 0, RDX, 3, a_disp + 8);
                code.extend_from_slice(&[0x48, 0x0f, 0xac, 0xd0, s, 0x48, 0xc1, 0xea, s]);
            } else if s == 64 {
                emit_load_plain_mem(code, false, 0, RAX, 3, a_disp + 8);
                code.extend_from_slice(&[0x31, 0xd2]);
            } else {
                let k = s - 64;
                emit_load_plain_mem(code, false, 0, RAX, 3, a_disp + 8);
                code.extend_from_slice(&[0x48, 0xc1, 0xe8, k, 0x31, 0xd2]);
            }
        }
        BinaryOp::Sshr => {
            if s < 64 {
                emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
                emit_load_plain_mem(code, false, 0, RDX, 3, a_disp + 8);
                code.extend_from_slice(&[0x48, 0x0f, 0xac, 0xd0, s, 0x48, 0xc1, 0xfa, s]);
            } else if s == 64 {
                emit_load_plain_mem(code, false, 0, RAX, 3, a_disp + 8);
                code.extend_from_slice(&[0x48, 0x89, 0xc2, 0x48, 0xc1, 0xfa, 0x3f]);
            } else {
                let k = s - 64;
                emit_load_plain_mem(code, false, 0, RAX, 3, a_disp + 8);
                code.extend_from_slice(&[0x48, 0x89, 0xc2, 0x48, 0xc1, 0xf8, k, 0x48, 0xc1, 0xfa, 0x3f]);
            }
        }
        _ => unreachable!(),
    }
    emit_store64_mem(code, false, 0, RAX, dst_disp);
    emit_store64_mem(code, false, 0, RDX, dst_disp + 8);
}

#[cold]
#[inline(never)]
fn buf_imul128(buf: &mut DebugBuf, a_disp: i32, b_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
    code.extend_from_slice(&[0x48, 0xf7]);
    push_base_disp(code, false, 0, 4, b_disp);
    emit_load_plain_mem(code, false, 0, RCX, 3, a_disp);
    code.extend_from_slice(&[0x48, 0x0f, 0xaf]);
    push_base_disp(code, false, 0, RCX, b_disp + 8);
    code.extend_from_slice(&[0x48, 0x01, 0xca]);
    emit_load_plain_mem(code, false, 0, RCX, 3, a_disp + 8);
    code.extend_from_slice(&[0x48, 0x0f, 0xaf]);
    push_base_disp(code, false, 0, RCX, b_disp);
    code.extend_from_slice(&[0x48, 0x01, 0xca]);
    emit_store64_mem(code, false, 0, RAX, dst_disp);
    emit_store64_mem(code, false, 0, RDX, dst_disp + 8);
}

#[cold]
#[inline(never)]
fn buf_unary128(buf: &mut DebugBuf, is_not: bool, a_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    if is_not {
        emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
        code.extend_from_slice(&[0x48, 0xf7, 0xd0]);
        emit_store64_mem(code, false, 0, RAX, dst_disp);
        emit_load_plain_mem(code, false, 0, RAX, 3, a_disp + 8);
        code.extend_from_slice(&[0x48, 0xf7, 0xd0]);
        emit_store64_mem(code, false, 0, RAX, dst_disp + 8);
    } else {
        code.extend_from_slice(&[0x31, 0xc0, 0x31, 0xd2, 0x48, 0x2b]);
        push_base_disp(code, false, 0, RAX, a_disp);
        code.extend_from_slice(&[0x48, 0x1b]);
        push_base_disp(code, false, 0, RDX, a_disp + 8);
        emit_store64_mem(code, false, 0, RAX, dst_disp);
        emit_store64_mem(code, false, 0, RDX, dst_disp + 8);
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn buf_overflow128(buf: &mut DebugBuf, op_idx: usize, only_flags: bool, a_disp: i32, b_disp: i32, dst_disp: i32, flag_disp: i32) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
    emit_load_plain_mem(code, false, 0, RDX, 3, a_disp + 8);
    let (op_lo, op_hi, set_cc) = match op_idx {
        0 => (0x03u8, 0x13u8, 0x92u8),
        1 => (0x03u8, 0x13u8, 0x90u8),
        2 => (0x2bu8, 0x1bu8, 0x92u8),
        _ => (0x2bu8, 0x1bu8, 0x90u8),
    };
    code.extend_from_slice(&[0x48, op_lo]);
    push_base_disp(code, false, 0, RAX, b_disp);
    code.extend_from_slice(&[0x48, op_hi]);
    push_base_disp(code, false, 0, RDX, b_disp + 8);
    emit_store64_mem(code, false, 0, RAX, dst_disp);
    emit_store64_mem(code, false, 0, RDX, dst_disp + 8);
    if !only_flags {
        code.extend_from_slice(&[0x0f, set_cc, 0xc0, 0x0f, 0xb6, 0xc0]);
        emit_store32_mem(code, false, 0, RAX, flag_disp);
    }
}

#[cold]
#[inline(never)]
fn buf_select128(buf: &mut DebugBuf, cw: usize, c_disp: i32, t_disp: i32, f_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, cw, c_disp);
    if cw == 3 {
        code.extend_from_slice(&[0x48, 0x85, 0xc0]);
    } else {
        code.extend_from_slice(&[0x85, 0xc0]);
    }
    code.extend_from_slice(&[0x74, 0x00]);
    let je_after = code.len();
    code.extend_from_slice(&[0x0f, 0x10]);
    push_base_disp(code, false, 0, 0, t_disp);
    code.extend_from_slice(&[0xeb, 0x00]);
    let jmp_after = code.len();
    let je_rel = (jmp_after - je_after) as u8;
    unsafe {
        *code.base.add(je_after - 1).cast_mut() = je_rel;
    }
    code.extend_from_slice(&[0x0f, 0x10]);
    push_base_disp(code, false, 0, 0, f_disp);
    let jmp_rel = (code.len() - jmp_after) as u8;
    unsafe {
        *code.base.add(jmp_after - 1).cast_mut() = jmp_rel;
    }
    code.extend_from_slice(&[0x0f, 0x11]);
    push_base_disp(code, false, 0, 0, dst_disp);
}

const POPCNT_SWAR_BYTES: [u8; 89] = [
    0x48, 0x89, 0xc1, 0x48, 0xd1, 0xe9, 0x48, 0xba, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x48, 0x21, 0xd1, 0x48, 0x29, 0xc8,
    0x48, 0x89, 0xc1, 0x48, 0xc1, 0xe9, 0x02, 0x48, 0xba, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x48, 0x21, 0xd0, 0x48, 0x21,
    0xd1, 0x48, 0x01, 0xc8, 0x48, 0x89, 0xc1, 0x48, 0xc1, 0xe9, 0x04, 0x48, 0x01, 0xc8, 0x48, 0xba, 0x0f, 0x0f, 0x0f, 0x0f, 0x0f, 0x0f,
    0x0f, 0x0f, 0x48, 0x21, 0xd0, 0x48, 0xba, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x48, 0x0f, 0xaf, 0xc2, 0x48, 0xc1, 0xe8,
    0x38,
];

#[cold]
#[inline(never)]
fn buf_popcnt(buf: &mut DebugBuf, w: usize, a_disp: i32, dst_disp: i32, keep: bool) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, w, a_disp);
    code.extend_from_slice(&POPCNT_SWAR_BYTES);
    if !keep {
        if w == 3 {
            emit_store64_mem(code, false, 0, RAX, dst_disp);
        } else {
            emit_store32_mem(code, false, 0, RAX, dst_disp);
        }
    }
}

#[cold]
#[inline(never)]
fn buf_mul_hi(buf: &mut DebugBuf, signed: bool, w: usize, a_disp: i32, b_disp: i32, dst_disp: i32, keep: bool) {
    let code = buf.as_fast_mut();
    match w {
        3 => {
            emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
            emit_load_plain_mem(code, false, 0, RCX, 3, b_disp);
            code.extend_from_slice(&[0x48, 0xf7, if signed { 0xe9 } else { 0xe1 }, 0x48, 0x89, 0xd0]);
            if !keep {
                emit_store64_mem(code, false, 0, RAX, dst_disp);
            }
        }
        2 => {
            emit_load_plain_mem(code, false, 0, RAX, 2, a_disp);
            emit_load_plain_mem(code, false, 0, RCX, 2, b_disp);
            code.extend_from_slice(&[0xf7, if signed { 0xe9 } else { 0xe1 }, 0x89, 0xd0]);
            if !keep {
                emit_store32_mem(code, false, 0, RAX, dst_disp);
            }
        }
        _ => {
            if signed {
                emit_load_signed_mem(code, false, 0, RAX, w, a_disp);
                emit_load_signed_mem(code, false, 0, RCX, w, b_disp);
            } else {
                emit_load_plain_mem(code, false, 0, RAX, w, a_disp);
                emit_load_plain_mem(code, false, 0, RCX, w, b_disp);
            }
            code.extend_from_slice(&[0x0f, 0xaf, 0xc1]);
            let sh = if w == 0 { 8u8 } else { 16u8 };
            code.extend_from_slice(&[0xc1, if signed { 0xf8 } else { 0xe8 }, sh]);
            if !keep {
                emit_store32_mem(code, false, 0, RAX, dst_disp);
            }
        }
    }
}

#[cold]
#[inline(never)]
fn buf_shift128_var(buf: &mut DebugBuf, op: BinaryOp, a_disp: i32, b_disp: i32, dst_disp: i32) {
    let code = buf.as_fast_mut();
    emit_load_plain_mem(code, false, 0, RAX, 3, a_disp);
    emit_load_plain_mem(code, false, 0, RDX, 3, a_disp + 8);
    emit_load_plain_mem(code, false, 0, RCX, 0, b_disp);
    const SHL128_VAR: [u8; 21] = [
        0x48, 0x0f, 0xa5, 0xc2, 0x48, 0xd3, 0xe0, 0x45, 0x31, 0xc9, 0xf6, 0xc1, 0x40, 0x48, 0x0f, 0x45, 0xd0, 0x49, 0x0f, 0x45, 0xc1,
    ];
    const USHR128_VAR: [u8; 21] = [
        0x45, 0x31, 0xc9, 0x48, 0x0f, 0xad, 0xd0, 0x48, 0xd3, 0xea, 0xf6, 0xc1, 0x40, 0x48, 0x0f, 0x45, 0xc2, 0x49, 0x0f, 0x45, 0xd1,
    ];
    const SSHR128_VAR: [u8; 25] = [
        0x49, 0x89, 0xd1, 0x49, 0xc1, 0xf9, 0x3f, 0x48, 0x0f, 0xad, 0xd0, 0x48, 0xd3, 0xfa, 0xf6, 0xc1, 0x40, 0x48, 0x0f, 0x45, 0xc2, 0x49,
        0x0f, 0x45, 0xd1,
    ];
    match op {
        BinaryOp::Ishl => code.extend_from_slice(&SHL128_VAR),
        BinaryOp::Ushr => code.extend_from_slice(&USHR128_VAR),
        _ => code.extend_from_slice(&SSHR128_VAR),
    }
    emit_store64_mem(code, false, 0, RAX, dst_disp);
    emit_store64_mem(code, false, 0, RDX, dst_disp + 8);
}

#[inline(always)]
fn buf_copy_w(buf: &mut DebugBuf, w: usize, from_disp: i32, to_disp: i32, in_rax: bool, keep: bool) {
    let code = buf.as_fast_mut();
    if w <= 2 {
        if !in_rax {
            emit_load_plain_mem(code, false, 0, RAX, 2, from_disp);
        }
        if !keep {
            emit_store32_mem(code, false, 0, RAX, to_disp);
        }
    } else {
        if !in_rax {
            emit_load_plain_mem(code, false, 0, RAX, 3, from_disp);
        }
        if !keep {
            emit_store64_mem(code, false, 0, RAX, to_disp);
        }
    }
}

#[inline(always)]
fn buf_spill_rax_w(buf: &mut DebugBuf, w: usize, disp: i32) {
    if w <= 2 {
        emit_store32_mem(buf.as_fast_mut(), false, 0, RAX, disp);
    } else {
        emit_store64_mem(buf.as_fast_mut(), false, 0, RAX, disp);
    }
}

#[inline(always)]
fn buf_const_store_w(buf: &mut DebugBuf, w: usize, imm: i64, dst_disp: i32, rax: &mut i32, flags: u8, rcx_zero: &mut bool) {
    match w {
        0 => {
            emit_store_imm_mem(buf.as_fast_mut(), false, 0, 0, dst_disp, imm);
            if *rax == dst_disp {
                *rax = 0;
            }
        }
        1 => {
            emit_store_imm_mem(buf.as_fast_mut(), false, 0, 1, dst_disp, imm);
            if *rax == dst_disp {
                *rax = 0;
            }
        }
        2 => {
            if imm == 0 && flags == 0xff {
                buf_zero_store(buf, false, 0, 2, dst_disp, *rcx_zero);
                *rcx_zero = true;
            } else {
                emit_store_imm_mem(buf.as_fast_mut(), false, 0, 2, dst_disp, imm);
            }
            if *rax == dst_disp {
                *rax = 0;
            }
        }
        _ => {
            if imm == 0 && flags == 0xff {
                buf_zero_store(buf, false, 0, 3, dst_disp, *rcx_zero);
                *rcx_zero = true;
                if *rax == dst_disp {
                    *rax = 0;
                }
            } else {
                buf_const_store64(buf, false, 0, imm, dst_disp);
                if i32::try_from(imm).is_err() {
                    *rax = dst_disp;
                } else if *rax == dst_disp {
                    *rax = 0;
                }
            }
        }
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn buf_cast_int_direct(
    buf: &mut DebugBuf,
    is_sext: bool,
    from_w: usize,
    to_w: usize,
    src_disp: i32,
    dst_disp: i32,
    in_rax: bool,
    keep: bool,
) {
    let code = buf.as_fast_mut();
    if is_sext && to_w <= 2 && from_w < 2 {
        if in_rax {
            if from_w == 0 {
                code.put3(0x0f, 0xbe, 0xc0);
            } else {
                code.put3(0x0f, 0xbf, 0xc0);
            }
        } else {
            code.put2(0x0f, if from_w == 0 { 0xbe } else { 0xbf });
            push_base_disp(code, false, 0, RAX, src_disp);
        }
    } else if in_rax && from_w < 3 {
        if is_sext {
            match from_w {
                0 => code.put4(0x48, 0x0f, 0xbe, 0xc0),
                1 => code.put4(0x48, 0x0f, 0xbf, 0xc0),
                _ => code.put3(0x48, 0x63, 0xc0),
            }
        } else {
            match from_w {
                0 => code.put3(0x0f, 0xb6, 0xc0),
                1 => code.put3(0x0f, 0xb7, 0xc0),
                _ => code.put2(0x89, 0xc0),
            }
        }
    } else if is_sext {
        emit_load_signed_mem(code, false, 0, RAX, from_w, src_disp);
    } else {
        emit_load_plain_mem(code, false, 0, RAX, from_w, src_disp);
    }
    if !keep {
        if to_w <= 2 {
            emit_store32_mem(code, false, 0, RAX, dst_disp);
        } else {
            emit_store64_mem(code, false, 0, RAX, dst_disp);
        }
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn buf_icmp_imm_direct(
    buf: &mut DebugBuf,
    cond_idx: usize,
    width: usize,
    a_disp: i32,
    dst_disp: i32,
    imm: i64,
    in_rax: bool,
    keep: bool,
    flags_only: bool,
) {
    let code = buf.as_fast_mut();
    if in_rax {
        if let Ok(imm8) = i8::try_from(imm) {
            match width {
                0 => {
                    if imm8 == 0 {
                        code.put2(0x84, 0xc0);
                    } else {
                        code.put2(0x3c, imm8 as u8);
                    }
                }
                1 => {
                    if imm8 == 0 {
                        code.put3(0x66, 0x85, 0xc0);
                    } else {
                        code.put4(0x66, 0x83, 0xf8, imm8 as u8);
                    }
                }
                2 => {
                    if imm8 == 0 {
                        code.put2(0x85, 0xc0);
                    } else {
                        code.put3(0x83, 0xf8, imm8 as u8);
                    }
                }
                _ => {
                    if imm8 == 0 {
                        code.put3(0x48, 0x85, 0xc0);
                    } else {
                        code.put4(0x48, 0x83, 0xf8, imm8 as u8);
                    }
                }
            }
        } else {
            match width {
                0 => code.put2(0x3c, imm as u8),
                1 => {
                    let b = (imm as u16).to_le_bytes();
                    code.put4(0x66, 0x3d, b[0], b[1]);
                }
                2 => {
                    code.push(0x3d);
                    code.put_u32(imm as i32 as u32);
                }
                _ => {
                    code.put2(0x48, 0x3d);
                    code.put_u32(imm as i32 as u32);
                }
            }
        }
    } else {
        match width {
            0 => {
                code.push(0x80);
                push_base_disp(code, false, 0, 7, a_disp);
                code.push(imm as u8);
            }
            1 => {
                if let Ok(imm8) = i8::try_from(imm) {
                    code.put2(0x66, 0x83);
                    push_base_disp(code, false, 0, 7, a_disp);
                    code.push(imm8 as u8);
                } else {
                    code.put2(0x66, 0x81);
                    push_base_disp(code, false, 0, 7, a_disp);
                    let b = (imm as u16).to_le_bytes();
                    code.put2(b[0], b[1]);
                }
            }
            2 => {
                if let Ok(imm8) = i8::try_from(imm) {
                    code.push(0x83);
                    push_base_disp(code, false, 0, 7, a_disp);
                    code.push(imm8 as u8);
                } else {
                    code.push(0x81);
                    push_base_disp(code, false, 0, 7, a_disp);
                    code.put_u32(imm as i32 as u32);
                }
            }
            _ => {
                if let Ok(imm8) = i8::try_from(imm) {
                    code.put2(0x48, 0x83);
                    push_base_disp(code, false, 0, 7, a_disp);
                    code.push(imm8 as u8);
                } else {
                    code.put2(0x48, 0x81);
                    push_base_disp(code, false, 0, 7, a_disp);
                    code.put_u32(imm as i32 as u32);
                }
            }
        }
    }
    if !flags_only {
        code.put3(0x0f, 0x90 | COND_CODES[cond_idx], 0xc0);
        if !keep {
            emit_store_mem(code, false, 0, 0, RAX, dst_disp);
        }
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn buf_call_direct_pair_w(
    buf: &mut DebugBuf,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    target: nanorust_x86_64::RelocTarget,
    store0: Option<(i32, bool)>,
    store1: Option<(i32, bool)>,
) -> u32 {
    let start = buf.len() as u32;
    let code = buf.as_fast_mut();
    code.push(0xe8);
    code.put_u32(0);
    relocs.push(nanorust_x86_64::CodeReloc {
        offset: start + 1,
        kind: nanorust_x86_64::RelocKind::Plt32,
        target,
        addend: -4,
    });
    if let Some((d0, is64)) = store0 {
        if is64 {
            emit_store64_mem(code, false, 0, RAX, d0);
        } else {
            emit_store32_mem(code, false, 0, RAX, d0);
        }
    }
    if let Some((d1, is64)) = store1 {
        if is64 {
            emit_store64_mem(code, false, 0, RDX, d1);
        } else {
            emit_store32_mem(code, false, 0, RDX, d1);
        }
    }
    start
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn buf_call_indirect_pair_w(
    buf: &mut DebugBuf,
    fn_disp: i32,
    in_rax: bool,
    store0: Option<(i32, bool)>,
    store1: Option<(i32, bool)>,
) -> (u32, u32) {
    if in_rax {
        buf.as_fast_mut().put3(0x49, 0x89, 0xc3);
    } else {
        emit_load_plain_mem(buf.as_fast_mut(), false, 0, 11, 3, fn_disp);
    }
    let start = buf.len() as u32;
    let code = buf.as_fast_mut();
    code.put3(0x41, 0xff, 0xd3);
    let end = start + 3;
    if let Some((d0, is64)) = store0 {
        if is64 {
            emit_store64_mem(code, false, 0, RAX, d0);
        } else {
            emit_store32_mem(code, false, 0, RAX, d0);
        }
    }
    if let Some((d1, is64)) = store1 {
        if is64 {
            emit_store64_mem(code, false, 0, RDX, d1);
        } else {
            emit_store32_mem(code, false, 0, RDX, d1);
        }
    }
    (start, end)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn buf_unary_int_w(buf: &mut DebugBuf, is_not: bool, w: usize, src_disp: i32, dst_disp: i32, in_rax: bool, keep: bool) {
    let code = buf.as_fast_mut();
    if w <= 2 {
        if !in_rax {
            emit_load_plain_mem(code, false, 0, RAX, 2, src_disp);
        }
        code.put2(0xf7, if is_not { 0xd0 } else { 0xd8 });
        if !keep {
            emit_store32_mem(code, false, 0, RAX, dst_disp);
        }
    } else {
        if !in_rax {
            emit_load_plain_mem(code, false, 0, RAX, 3, src_disp);
        }
        code.put3(0x48, 0xf7, if is_not { 0xd0 } else { 0xd8 });
        if !keep {
            emit_store64_mem(code, false, 0, RAX, dst_disp);
        }
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn buf_select_w(
    buf: &mut DebugBuf,
    cond_width: usize,
    val_width: usize,
    cond_disp: i32,
    true_disp: i32,
    false_disp: i32,
    dst_disp: i32,
    cond_in_rax: bool,
    keep: bool,
) {
    buf_test_cond(buf, false, 0, cond_width, cond_disp, cond_in_rax);
    let code = buf.as_fast_mut();
    if val_width <= 2 {
        emit_load_plain_mem(code, false, 0, RAX, 2, true_disp);
        code.put2(0x0f, 0x44);
        push_base_disp(code, false, 0, RAX, false_disp);
        if !keep {
            emit_store32_mem(code, false, 0, RAX, dst_disp);
        }
    } else {
        emit_load_plain_mem(code, false, 0, RAX, 3, true_disp);
        code.put3(0x48, 0x0f, 0x44);
        push_base_disp(code, false, 0, RAX, false_disp);
        if !keep {
            emit_store64_mem(code, false, 0, RAX, dst_disp);
        }
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_cold_cast(
    buf: &mut DebugBuf,
    out_code: &mut Vec<u8>,
    base_len: usize,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    calls: &mut Vec<(u32, u32, u32)>,
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    serial: u32,
    op: CastOp,
    from: Type,
    to: Type,
    ai: usize,
    ri: usize,
    dva: DirectVal,
    can_free: bool,
    cur_bi: u32,
    regs: &mut DirectRegs,
) -> bool {
    let scratch0 = -8i32;
    match op {
        CastOp::Zext if to == Type::I128 && direct_is_int(from) => {
            let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
                return false;
            };
            let w = direct_width(from).unwrap();
            let s = direct_materialize(
                buf,
                dva.kind_only(),
                dva.slot,
                state.val_imm[ai],
                scratch0,
                &mut regs.rax,
                &mut regs.flags,
                &mut regs.rcx_zero,
            );
            buf_zext_to_i128(buf, false, 0, w, s, dst, regs.rax == s, regs.rcx_zero);
            regs.rax = dst;
            regs.rcx_zero = true;
            regs.flags = 0xff;
            true
        }
        CastOp::Sext if to == Type::I128 && direct_is_int(from) => {
            let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
                return false;
            };
            let w = direct_width(from).unwrap();
            let s = direct_materialize(
                buf,
                dva.kind_only(),
                dva.slot,
                state.val_imm[ai],
                scratch0,
                &mut regs.rax,
                &mut regs.flags,
                &mut regs.rcx_zero,
            );
            buf_sext_to_i128(buf, false, 0, w, s, dst);
            regs.rax = dst;
            regs.rcx_zero = false;
            regs.flags = 0xff;
            true
        }
        CastOp::Trunc if from == Type::I128 && direct_is_int(to) => {
            if dva.kind_only() != VK_WIDE {
                return false;
            }
            let Some(dst) = direct_alloc_scalar_freeable(state, alloc, ri, serial, can_free, cur_bi) else {
                return false;
            };
            buf_trunc_from_i128(buf, false, 0, dva.slot, dst, false);
            regs.rax = dst;
            regs.flags = 0xff;
            regs.rcx_zero = false;
            true
        }
        CastOp::Bitcast if from == Type::I128 && to == Type::I128 => {
            if dva.kind_only() != VK_WIDE {
                return false;
            }
            let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
                return false;
            };
            buf_copy128(buf, false, 0, dva.slot, dst);
            if regs.rax == dst || regs.rax == dst + 8 {
                regs.rax = 0;
            }
            true
        }
        CastOp::StoF | CastOp::UtoF if from == Type::I128 && matches!(to, Type::F32 | Type::F64) => {
            if dva.kind_only() != VK_WIDE {
                return false;
            }
            let name = match (op == CastOp::StoF, to == Type::F64) {
                (false, false) => "__floatuntisf",
                (false, true) => "__floatuntidf",
                (true, false) => "__floattisf",
                (true, true) => "__floattidf",
            };
            let Some(dst) = direct_alloc_scalar_freeable(state, alloc, ri, serial, can_free, cur_bi) else {
                return false;
            };
            buf.ensure_at(out_code, base_len, 64);
            buf_arg_load(buf, false, 0, 0, 3, dva.slot);
            buf_arg_load(buf, false, 0, 1, 3, dva.slot + 8);
            let start = buf_call_direct_pair_w(buf, relocs, nanorust_x86_64::RelocTarget::Extern(name), None, None);
            calls.push((start, start + 5, u32::MAX));
            buf_store_xmm(buf, 0, to == Type::F64, dst);
            regs.rax = 0;
            regs.flags = 0xff;
            regs.rcx_zero = false;
            true
        }
        CastOp::FtoSSat | CastOp::FtoUSat if matches!(from, Type::F32 | Type::F64) && to == Type::I128 => {
            let signed = usize::from(op == CastOp::FtoSSat);
            let is_f64 = usize::from(from == Type::F64);
            let name = if signed != 0 { "__fixdfti" } else { "__fixunsdfti" };
            let s = direct_materialize(
                buf,
                dva.kind_only(),
                dva.slot,
                state.val_imm[ai],
                scratch0,
                &mut regs.rax,
                &mut regs.flags,
                &mut regs.rcx_zero,
            );
            let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
                return false;
            };
            direct_emit_stencil_ftoi(
                buf,
                out_code,
                base_len,
                relocs,
                calls,
                crate::stencil::Shape::FloatToWideSat,
                (signed << 1) | is_f64,
                s,
                dst,
                Some(name),
            );
            regs.rax = 0;
            regs.flags = 0xff;
            regs.rcx_zero = false;
            if can_free {
                direct_release_use(state, alloc, ai, cur_bi, serial, &mut regs.rax);
            }
            true
        }
        CastOp::FtoSSat | CastOp::FtoUSat if matches!(from, Type::F32 | Type::F64) && direct_is_int(to) => {
            let signed = usize::from(op == CastOp::FtoSSat);
            let src_prec = usize::from(from == Type::F64);
            let dst_w = direct_width(to).unwrap();
            let s = direct_materialize(
                buf,
                dva.kind_only(),
                dva.slot,
                state.val_imm[ai],
                scratch0,
                &mut regs.rax,
                &mut regs.flags,
                &mut regs.rcx_zero,
            );
            let Some(dst) = direct_alloc_scalar_freeable(state, alloc, ri, serial, can_free, cur_bi) else {
                return false;
            };
            direct_emit_stencil_ftoi(
                buf,
                out_code,
                base_len,
                relocs,
                calls,
                crate::stencil::Shape::FloatToIntSat,
                (signed << 3) | (src_prec << 2) | dst_w,
                s,
                dst,
                None,
            );
            regs.rax = 0;
            regs.flags = 0xff;
            regs.rcx_zero = false;
            if can_free {
                direct_release_use(state, alloc, ai, cur_bi, serial, &mut regs.rax);
            }
            true
        }
        _ => false,
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_stencil_ftoi(
    buf: &mut DebugBuf,
    out_code: &mut Vec<u8>,
    base_len: usize,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    calls: &mut Vec<(u32, u32, u32)>,
    shape: crate::stencil::Shape,
    a: usize,
    src_disp: i32,
    dst_disp: i32,
    ext_name: Option<&'static str>,
) {
    let narrow = ((src_disp.wrapping_add(128) | dst_disp.wrapping_add(128)) as u32) < 256;
    let variant = usize::from(narrow) * crate::stencil::DISP8;
    let baked = crate::stencil::shared_get(false, shape, a, 0, variant);
    let bytes = baked.bytes();
    buf.ensure_at(out_code, base_len, bytes.len() + 32);
    let start = buf.len();
    buf.extend_from_slice(bytes);
    let disps = [src_disp, 0, dst_disp, 0];
    let target = ext_name.map(nanorust_x86_64::RelocTarget::Extern);
    for hole in baked.holes() {
        let at = start + hole.at as usize;
        match hole.kind {
            crate::stencil::HoleKind::Disp(k) => {
                let v = disps[k as usize].to_le_bytes();
                unsafe {
                    std::ptr::copy_nonoverlapping(v.as_ptr(), buf.base.add(at).cast_mut(), 4);
                }
            }
            crate::stencil::HoleKind::Disp8(k) => unsafe {
                *buf.base.add(at).cast_mut() = disps[k as usize] as u8;
            },
            crate::stencil::HoleKind::Reloc(kind, addend, _) => {
                relocs.push(nanorust_x86_64::CodeReloc {
                    offset: at as u32,
                    kind,
                    target: target.expect("reloc target"),
                    addend,
                });
            }
            _ => {}
        }
    }
    if ext_name.is_some() {
        calls.push((start as u32, buf.len() as u32, u32::MAX));
    }
}

#[inline(always)]
fn direct_emit_jmp_target(
    _body: &Body,
    buf: &mut DebugBuf,
    state: &mut DirectState,
    cond: Option<u8>,
    ti: usize,
    _cur_pos: usize,
    _cur_tail_max: u32,
) {
    if ti < state.block_fwd.len() {
        state.block_fwd[ti] = state.serial;
    }
    let code = buf.as_fast_mut();
    match cond {
        None => {
            code.push(0xe9);
            let at = code.len() as u32;
            code.put_u32(0);
            state.branches.push((at, ti as u32, 0));
        }
        Some(cc) => {
            code.put2(0x0f, 0x80 + cc);
            let at = code.len() as u32;
            code.put_u32(0);
            state.branches.push((at, ti as u32, 1));
        }
    }
}

#[inline(always)]
unsafe fn direct_write_compact_prologue(ptr: *mut u8, pro_new: usize, frame_bytes: u64) {
    unsafe {
        *ptr.add(4) = 0x48;
        if pro_new == 8 {
            *ptr.add(5) = 0x83;
            if frame_bytes == 128 {
                *ptr.add(6) = 0xc4;
                *ptr.add(7) = 0x80;
            } else {
                *ptr.add(6) = 0xec;
                *ptr.add(7) = frame_bytes as u8;
            }
        } else {
            *ptr.add(5) = 0x81;
            *ptr.add(6) = 0xec;
            (ptr.add(7) as *mut u32).write_unaligned((frame_bytes as u32).to_le());
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn direct_compact_code(
    out_code: &mut Vec<u8>,
    base_len: usize,
    relocs: &mut [nanorust_x86_64::CodeReloc],
    calls: &mut [(u32, u32, u32)],
    layout: &[nanorust_ir::Block],
    state: &mut DirectState,
    serial: u32,
    pro_old: u32,
    pro_new: u32,
    frame_bytes: u64,
) -> bool {
    let n = state.branches.len();
    let pro_save = pro_old - pro_new;
    if n == 0 && pro_save == 0 {
        return true;
    }
    let old_fn_len = out_code.len() - base_len;
    if n == 0 {
        let ptr = unsafe { out_code.as_mut_ptr().add(base_len) };
        let old_p = pro_old as usize;
        let new_p = pro_new as usize;
        unsafe {
            direct_write_compact_prologue(ptr, new_p, frame_bytes);
            let tail = old_fn_len - old_p;
            if tail > 0 {
                std::ptr::copy(ptr.add(old_p), ptr.add(new_p), tail);
            }
        }
        out_code.truncate(base_len + old_fn_len - pro_save as usize);
        for reloc in relocs.iter_mut() {
            reloc.offset -= pro_save;
        }
        for call in calls.iter_mut() {
            call.0 -= pro_save;
            call.1 -= pro_save;
        }
        if layout.len() > 1 {
            for &blk in layout {
                state.block_off[blk.index()] -= pro_save;
            }
        }
        return true;
    }
    state.branch_prefix.clear();
    state.branch_prefix.reserve(n + 1);
    state.branch_prefix.push(pro_save);
    let mut total_saved = pro_save;
    let mut first_short_idx = n;
    let ptr = unsafe { out_code.as_mut_ptr().add(base_len) };
    for i in 0..n {
        let (at, raw, flags) = state.branches[i];
        let is_jcc = flags & 1;
        let target = if raw & 0x8000_0000 != 0 {
            raw & 0x7fff_ffff
        } else {
            let ti = raw as usize;
            if state.block_seen[ti] != serial {
                return false;
            }
            state.block_off[ti]
        };
        let dist = target as i64 - (at as i64 + 4);
        if (-128..=127).contains(&dist) {
            state.branches[i].2 = is_jcc | 2;
            total_saved += if is_jcc != 0 { 4 } else { 3 };
            if first_short_idx == n {
                first_short_idx = i;
            }
        } else if total_saved == 0 {
            unsafe {
                (ptr.add(at as usize) as *mut u32).write_unaligned((dist as i32).to_le() as u32);
            }
        }
        state.branch_prefix.push(total_saved);
    }
    if total_saved == 0 {
        if !state.switch_tables.is_empty() {
            return direct_patch_switch_tables(ptr, state, serial, false);
        }
        return true;
    }
    let mut bi_br = 0usize;
    if layout.len() > 1 {
        for &blk in layout {
            let bidx = blk.index();
            let old = state.block_off[bidx];
            while bi_br < n && state.branches[bi_br].0 + 4 <= old {
                bi_br += 1;
            }
            state.block_off[bidx] = old - state.branch_prefix[bi_br];
        }
    }
    if !relocs.is_empty() {
        bi_br = 0;
        for reloc in relocs.iter_mut() {
            while bi_br < n && state.branches[bi_br].0 + 4 <= reloc.offset {
                bi_br += 1;
            }
            reloc.offset -= state.branch_prefix[bi_br];
        }
    }
    if !calls.is_empty() {
        bi_br = 0;
        for call in calls.iter_mut() {
            while bi_br < n && state.branches[bi_br].0 + 4 <= call.0 {
                bi_br += 1;
            }
            let d = state.branch_prefix[bi_br];
            call.0 -= d;
            call.1 -= d;
        }
    }
    let mut src: usize;
    let mut dst: usize;
    let start_i: usize;
    if pro_save > 0 {
        unsafe {
            direct_write_compact_prologue(ptr, pro_new as usize, frame_bytes);
        }
        src = pro_old as usize;
        dst = pro_new as usize;
        start_i = 0;
    } else {
        for i in 0..first_short_idx {
            let (at, raw, _) = state.branches[i];
            let new_target = if raw & 0x8000_0000 != 0 {
                let t = raw & 0x7fff_ffff;
                let ti = state.branches.partition_point(|&(bat, _, _)| bat + 4 <= t);
                t - state.branch_prefix[ti]
            } else {
                state.block_off[raw as usize]
            };
            let rel = (new_target as i64 - (at as i64 + 4)) as i32;
            unsafe {
                (ptr.add(at as usize) as *mut u32).write_unaligned(rel.to_le() as u32);
            }
        }
        let (fs_at, _, fs_flags) = state.branches[first_short_idx];
        let start_off = (fs_at - if (fs_flags & 1) != 0 { 2 } else { 1 }) as usize;
        src = start_off;
        dst = start_off;
        start_i = first_short_idx;
    }
    for i in start_i..n {
        let (at, raw, flags) = state.branches[i];
        let is_jcc = flags & 1;
        let op_start = (at - if is_jcc != 0 { 2 } else { 1 }) as usize;
        let chunk = op_start - src;
        if chunk > 0 {
            if dst != src {
                unsafe {
                    std::ptr::copy(ptr.add(src), ptr.add(dst), chunk);
                }
            }
            dst += chunk;
        }
        let new_target = if raw & 0x8000_0000 != 0 {
            let t = raw & 0x7fff_ffff;
            let ti = state.branches.partition_point(|&(bat, _, _)| bat + 4 <= t);
            t - state.branch_prefix[ti]
        } else {
            state.block_off[raw as usize]
        };
        if flags & 2 != 0 {
            let rel = new_target as i64 - (dst as i64 + 2);
            debug_assert!((-128..=127).contains(&rel));
            let op = if is_jcc != 0 {
                0x70 + (unsafe { *ptr.add(at as usize - 1) } - 0x80)
            } else {
                0xeb
            };
            unsafe {
                *ptr.add(dst) = op;
                *ptr.add(dst + 1) = rel as i8 as u8;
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
                        *ptr.add(dst) = 0xe9;
                    }
                }
                dst += 1;
            }
            let rel = (new_target as i64 - (dst as i64 + 4)) as i32;
            unsafe {
                (ptr.add(dst) as *mut u32).write_unaligned(rel.to_le() as u32);
            }
            dst += 4;
        }
        src = (at + 4) as usize;
    }
    let tail = old_fn_len - src;
    if tail > 0 && dst != src {
        unsafe {
            std::ptr::copy(ptr.add(src), ptr.add(dst), tail);
        }
    }
    dst += tail;
    out_code.truncate(base_len + dst);
    if !state.switch_tables.is_empty() {
        return direct_patch_switch_tables(ptr, state, serial, true);
    }
    true
}

#[cold]
#[inline(never)]
fn direct_patch_switch_tables(ptr: *mut u8, state: &DirectState, serial: u32, compacted: bool) -> bool {
    for &(old_tbl_base, t_start, span) in &state.switch_tables {
        let tbl_base = if compacted {
            let bi = state.branches.partition_point(|&(bat, _, _)| bat + 4 <= old_tbl_base);
            old_tbl_base - state.branch_prefix[bi]
        } else {
            old_tbl_base
        };
        let ts = t_start as usize;
        let base_i64 = i64::from(tbl_base);
        let tb = tbl_base as usize;
        for k in 0..span as usize {
            let ti = state.switch_targets[ts + k] as usize;
            if state.block_seen[ti] != serial {
                return false;
            }
            let rel = (i64::from(state.block_off[ti]) - base_i64) as i32;
            unsafe {
                (ptr.add(tb + k * 4) as *mut u32).write_unaligned(rel.to_le() as u32);
            }
        }
    }
    true
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_materialize_cold(
    buf: &mut DebugBuf,
    kind: u32,
    slot: i32,
    imm: i64,
    scratch_disp: i32,
    rax: &mut i32,
    flags: &mut u8,
    rcx_zero: &mut bool,
) -> i32 {
    if (kind & VK_KIND_MASK) == VK_CONST {
        if imm == 0 && *flags == 0xff {
            buf_zero_store(buf, false, 0, 3, scratch_disp, *rcx_zero);
            *rcx_zero = true;
            if *rax == scratch_disp {
                *rax = 0;
            }
        } else {
            buf_const_store64(buf, false, 0, imm, scratch_disp);
            if i32::try_from(imm).is_err() {
                *rax = scratch_disp;
            } else if *rax == scratch_disp {
                *rax = 0;
            }
        }
        scratch_disp
    } else {
        buf_stack_addr_store(buf, false, 0, slot, scratch_disp);
        *rax = scratch_disp;
        scratch_disp
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn direct_materialize(
    buf: &mut DebugBuf,
    kind: u32,
    slot: i32,
    imm: i64,
    scratch_disp: i32,
    rax: &mut i32,
    flags: &mut u8,
    rcx_zero: &mut bool,
) -> i32 {
    if (kind & VK_KIND_MASK) == VK_SLOT {
        return slot;
    }
    direct_materialize_cold(buf, kind, slot, imm, scratch_disp, rax, flags, rcx_zero)
}

struct DirectAlloc {
    local_free_mask: u16,
    local_cursor: u32,
    local_limit: u32,
    fast_cursor: u32,
    cursor: u64,
}

impl DirectAlloc {
    #[inline(always)]
    fn alloc_slot(&mut self) -> Option<i32> {
        let fc = self.fast_cursor;
        if fc < 128 {
            let next = fc + 8;
            self.fast_cursor = next;
            if u64::from(next) > self.cursor {
                self.cursor = u64::from(next);
            }
            return Some(-(next as i32));
        }
        let next = self.cursor.max(128) + 8;
        if next > (1u64 << 29) {
            return None;
        }
        self.cursor = next;
        Some(-(next as i32))
    }

    #[inline(always)]
    fn alloc_local_slot(&mut self) -> Option<i32> {
        if self.local_free_mask != 0 {
            let bit = self.local_free_mask.trailing_zeros();
            self.local_free_mask &= self.local_free_mask - 1;
            return Some(-24 - ((bit as i32) << 3));
        }
        let lc = self.local_cursor;
        if lc < self.local_limit {
            let next = lc + 8;
            self.local_cursor = next;
            if u64::from(next) > self.cursor {
                self.cursor = u64::from(next);
            }
            return Some(-(next as i32));
        }
        self.alloc_slot()
    }

    #[inline(always)]
    fn free_slot(&mut self, disp: i32) {
        if (-128..=-24).contains(&disp) {
            let bit = ((-disp - 24) >> 3) as u32;
            debug_assert_eq!(self.local_free_mask & (1u16 << bit), 0);
            self.local_free_mask |= 1u16 << bit;
        }
    }

    #[inline(always)]
    fn alloc_wide(&mut self) -> Option<i32> {
        let fc = self.fast_cursor;
        if fc + 16 <= 128 {
            let next = fc + 16;
            self.fast_cursor = next;
            if u64::from(next) > self.cursor {
                self.cursor = u64::from(next);
            }
            return Some(-(next as i32));
        }
        let next = self.cursor.max(128) + 16;
        if next > (1u64 << 29) {
            return None;
        }
        self.cursor = next;
        Some(-(next as i32))
    }
}

#[inline(always)]
fn direct_resolve_alias_idx(values: &[nanorust_ir::ValueData], v: nanorust_ir::Value) -> usize {
    let mut vi = v.index();
    if matches!(unsafe { values.get_unchecked(vi).def }, ValueDef::Alias(_)) {
        while let ValueDef::Alias(next) = unsafe { values.get_unchecked(vi).def } {
            vi = next.index();
        }
    }
    vi
}

#[cold]
#[inline(never)]
fn direct_fold_aliases_into_use_cnt(values: &[nanorust_ir::ValueData], use_cnt: &mut [u8]) {
    for (vi, vd) in values.iter().enumerate() {
        if matches!(vd.def, ValueDef::Alias(_)) {
            let c = use_cnt[vi];
            if c != 0 {
                use_cnt[vi] = 0;
                let mut cur = vi;
                while let ValueDef::Alias(next) = values[cur].def {
                    cur = next.index();
                }
                use_cnt[cur] = use_cnt[cur].saturating_add(c);
            }
        }
    }
}

#[inline(never)]
fn direct_count_uses_flat(body: &Body, use_cnt: &mut [u8]) -> bool {
    let pool = body.pool.as_slice();
    let values = body.values.raw.as_slice();
    use_cnt[..values.len()].fill(0);
    for inst in &body.insts {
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
            | InstData::Switch { arg, .. } => {
                let s = unsafe { use_cnt.get_unchecked_mut(arg.index()) };
                *s = s.saturating_add(1);
            }
            InstData::Binary { args: [a, b], .. }
            | InstData::Overflow { args: [a, b], .. }
            | InstData::Icmp { args: [a, b], .. }
            | InstData::Fcmp { args: [a, b], .. }
            | InstData::Store { args: [a, b], .. }
            | InstData::AtomicStore { args: [a, b], .. }
            | InstData::AtomicRmw { args: [a, b], .. } => {
                let sa = unsafe { use_cnt.get_unchecked_mut(a.index()) };
                *sa = sa.saturating_add(1);
                let sb = unsafe { use_cnt.get_unchecked_mut(b.index()) };
                *sb = sb.saturating_add(1);
            }
            InstData::Select { args: [a, b, c] }
            | InstData::Memcpy { args: [a, b, c] }
            | InstData::Memmove { args: [a, b, c] }
            | InstData::Memset { args: [a, b, c] }
            | InstData::AtomicCas { args: [a, b, c], .. } => {
                let sa = unsafe { use_cnt.get_unchecked_mut(a.index()) };
                *sa = sa.saturating_add(1);
                let sb = unsafe { use_cnt.get_unchecked_mut(b.index()) };
                *sb = sb.saturating_add(1);
                let sc = unsafe { use_cnt.get_unchecked_mut(c.index()) };
                *sc = sc.saturating_add(1);
            }
            InstData::Call { args, .. } | InstData::Invoke { args, .. } | InstData::Return { args } => {
                let start = args.start as usize;
                let end = start + args.len as usize;
                for &v in &pool[start..end] {
                    let s = unsafe { use_cnt.get_unchecked_mut(v.index()) };
                    *s = s.saturating_add(1);
                }
            }
            InstData::TailCall { .. }
            | InstData::Vector { .. }
            | InstData::VectorShift { .. }
            | InstData::Splat { .. }
            | InstData::ExtractLane { .. }
            | InstData::InsertLane { .. }
            | InstData::Shuffle { .. }
            | InstData::Movemask { .. }
            | InstData::VectorReduce { .. }
            | InstData::Kernel { .. }
            | InstData::X86 { .. }
            | InstData::Arm { .. } => {
                return false;
            }
        }
    }
    for bc in &body.block_calls {
        if !bc.args.is_empty() {
            let start = bc.args.start as usize;
            let end = start + bc.args.len as usize;
            for &v in &pool[start..end] {
                let s = unsafe { use_cnt.get_unchecked_mut(v.index()) };
                *s = s.saturating_add(1);
            }
        }
    }
    if values.iter().any(|v| matches!(v.def, ValueDef::Alias(_))) {
        direct_fold_aliases_into_use_cnt(values, use_cnt);
    }
    true
}

#[inline(never)]
fn direct_next_forwards_stack_load(
    body: &Body,
    state: &DirectState,
    serial: u32,
    insts: &[nanorust_ir::Inst],
    idx: usize,
    res: nanorust_ir::Value,
) -> bool {
    let mut k = idx + 1;
    let mut rem = 4usize;
    while k < insts.len() && rem > 0 {
        let sk_i = unsafe { insts.get_unchecked(k).index() };
        let sk_d = unsafe { *body.insts.raw.get_unchecked(sk_i) };
        match sk_d {
            InstData::Iconst { ty, .. } if ty != Type::I128 && direct_width(ty).is_some() => {
                let sk_ri = unsafe { body.pool.get_unchecked(body.results.raw.get_unchecked(sk_i).start as usize).index() };
                if state.vals[sk_ri].is_pinned(serial) {
                    return false;
                }
                k += 1;
                rem -= 1;
            }
            InstData::Fconst { ty, .. } if direct_width(ty).is_some() => {
                let sk_ri = unsafe { body.pool.get_unchecked(body.results.raw.get_unchecked(sk_i).start as usize).index() };
                if state.vals[sk_ri].is_pinned(serial) {
                    return false;
                }
                k += 1;
                rem -= 1;
            }
            InstData::StackAddr { .. } => {
                let sk_ri = unsafe { body.pool.get_unchecked(body.results.raw.get_unchecked(sk_i).start as usize).index() };
                if state.vals[sk_ri].is_pinned(serial) {
                    return false;
                }
                k += 1;
                rem -= 1;
            }
            _ => break,
        }
    }
    if k >= insts.len() {
        return false;
    }
    let next_data = unsafe { *body.insts.raw.get_unchecked(insts.get_unchecked(k).index()) };
    match next_data {
        InstData::Icmp { args: [a, b], .. } | InstData::Fcmp { args: [a, b], .. } => a == res || b == res,
        InstData::Brif { cond, .. } => cond == res,
        InstData::Return { args } => body.list(args).contains(&res),
        InstData::Call { args, .. } | InstData::Invoke { args, .. } => body.list(args).contains(&res),
        InstData::Jump { dest } => body.block_call_args(dest).contains(&res),
        InstData::Binary { args: [a, b], .. } | InstData::Overflow { args: [a, b], .. } => a == res || b == res,
        InstData::Unary { arg, .. } | InstData::Switch { arg, .. } => arg == res,
        InstData::Cast { op, arg, .. } => arg == res && op != CastOp::Bitcast,
        InstData::Store { args: [v, a], .. } | InstData::AtomicStore { args: [v, a], .. } => v == res || a == res,
        InstData::Load { addr, .. } | InstData::AtomicLoad { addr, .. } => addr == res,
        InstData::Select { args: [c, t, f] } => c == res || t == res || f == res,
        _ => false,
    }
}

#[inline(always)]
fn direct_release_use(state: &mut DirectState, alloc: &mut DirectAlloc, vi: usize, cur_bi: u32, serial: u32, rax: &mut i32) {
    let cnt = unsafe { state.use_cnt.get_unchecked_mut(vi) };
    if *cnt > 0 && *cnt < 255 {
        *cnt -= 1;
        if *cnt == 0 {
            let dv = unsafe { *state.vals.get_unchecked(vi) };
            if (dv.tag & (TAG_SERIAL_MASK | KF_FREEABLE)) == (serial | KF_FREEABLE) && unsafe { *state.def_blk.get_unchecked(vi) } == cur_bi
            {
                unsafe {
                    state.vals.get_unchecked_mut(vi).tag &= !KF_FREEABLE;
                }
                alloc.free_slot(dv.slot);
                if *rax == dv.slot {
                    *rax = 0;
                }
            }
        }
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn direct_next_consumes_rax(
    module: &Module,
    body: &Body,
    sig: &Signature,
    state: &DirectState,
    serial: u32,
    insts: &[nanorust_ir::Inst],
    idx: usize,
    res: nanorust_ir::Value,
    has_uses: bool,
) -> bool {
    let ri = res.index();
    if state.vals[ri].is_pinned(serial) {
        return false;
    }
    let k0 = idx + 1;
    if k0 >= insts.len() {
        return false;
    }
    let single_use = has_uses && unsafe { *state.use_cnt.get_unchecked(ri) } == 1;
    if !single_use && k0 + 1 < insts.len() {
        return false;
    }
    let mut k = k0;
    let mut rem = 4usize;
    while k < insts.len() && rem > 0 {
        let sk_i = unsafe { insts.get_unchecked(k).index() };
        let sk_d = unsafe { *body.insts.raw.get_unchecked(sk_i) };
        match sk_d {
            InstData::Iconst { ty, .. } if ty != Type::I128 && direct_width(ty).is_some() => {
                let sk_ri = unsafe { body.pool.get_unchecked(body.results.raw.get_unchecked(sk_i).start as usize).index() };
                if state.vals[sk_ri].is_pinned(serial) {
                    return false;
                }
                k += 1;
                rem -= 1;
            }
            InstData::Fconst { ty, .. } if direct_width(ty).is_some() => {
                let sk_ri = unsafe { body.pool.get_unchecked(body.results.raw.get_unchecked(sk_i).start as usize).index() };
                if state.vals[sk_ri].is_pinned(serial) {
                    return false;
                }
                k += 1;
                rem -= 1;
            }
            InstData::StackAddr { .. } => {
                let sk_ri = unsafe { body.pool.get_unchecked(body.results.raw.get_unchecked(sk_i).start as usize).index() };
                if state.vals[sk_ri].is_pinned(serial) {
                    return false;
                }
                k += 1;
                rem -= 1;
            }
            _ => break,
        }
    }
    if k >= insts.len() {
        return false;
    }
    let next_data = unsafe { *body.insts.raw.get_unchecked(insts.get_unchecked(k).index()) };
    if let InstData::Return { args } = next_data {
        let list = body.list(args);
        if list.len() == 1 && list[0] == res {
            let ty = unsafe { body.values.raw.get_unchecked(ri).ty };
            if !matches!(ty, Type::F32 | Type::F64 | Type::I128) && direct_extend_kind(sig.returns[0].kind, ty) == Some(3) {
                return true;
            }
        }
        return false;
    }
    if !single_use {
        return false;
    }
    let skipped = k > idx + 1;
    let other_safe_slot_or_imm32 = |v: nanorust_ir::Value| -> bool {
        let vi = v.index();
        let dv = unsafe { *state.vals.get_unchecked(vi) };
        if dv.matches(serial) {
            return match dv.kind_only() {
                VK_SLOT => true,
                VK_CONST => i32::try_from(unsafe { *state.val_imm.get_unchecked(vi) }).is_ok(),
                _ => false,
            };
        }
        if skipped
            && let ValueDef::Result(di, 0) = unsafe { body.values.raw.get_unchecked(vi).def }
            && let InstData::Iconst { ty, imm } = unsafe { *body.insts.raw.get_unchecked(di.index()) }
        {
            return ty != Type::I128 && i32::try_from(signed_bits_fast(ty, imm as u64)).is_ok();
        }
        false
    };
    match next_data {
        InstData::Brif { cond, .. } if cond == res => direct_width(unsafe { body.values.raw.get_unchecked(ri).ty }).is_some(),
        InstData::Jump { dest } => {
            let ty = unsafe { body.values.raw.get_unchecked(ri).ty };
            if matches!(ty, Type::F32 | Type::F64 | Type::I128) || direct_width(ty).is_none() {
                return false;
            }
            let args = body.block_call_args(dest);
            args.first() == Some(&res)
        }
        InstData::Store { args: [v, a], offset, .. } if v == res && a != res => {
            let vty = unsafe { body.values.raw.get_unchecked(ri).ty };
            if vty == Type::I128 || direct_width(vty).is_none() {
                return false;
            }
            let ai = a.index();
            let dva = unsafe { *state.vals.get_unchecked(ai) };
            if dva.matches(serial) {
                return match dva.kind_only() {
                    VK_STACK => offset.abs() <= 0x1000_0000,
                    VK_SLOT => true,
                    _ => false,
                };
            }
            if skipped
                && offset.abs() <= 0x1000_0000
                && let ValueDef::Result(di, 0) = unsafe { body.values.raw.get_unchecked(ai).def }
                && let InstData::StackAddr { slot, offset: so } = unsafe { *body.insts.raw.get_unchecked(di.index()) }
            {
                return state.stack_slots[slot.index()]
                    .checked_add(so)
                    .is_some_and(|d| d.abs() <= 0x1000_0000);
            }
            false
        }
        InstData::Load { ty, addr, .. } if addr == res => ty != Type::I128 && direct_width(ty).is_some(),
        InstData::Binary { op, args: [a, b] }
            if matches!(
                op,
                BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Imul
            ) =>
        {
            let ty = unsafe { body.values.raw.get_unchecked(a.index()).ty };
            if !direct_is_int(ty) {
                return false;
            }
            if a == res && b != res {
                other_safe_slot_or_imm32(b)
            } else if b == res && a != res && op != BinaryOp::Isub {
                other_safe_slot_or_imm32(a)
            } else {
                false
            }
        }
        InstData::Icmp { args: [a, b], .. } => {
            let ty = unsafe { body.values.raw.get_unchecked(a.index()).ty };
            if !direct_is_int(ty) {
                return false;
            }
            if a == res && b != res {
                other_safe_slot_or_imm32(b)
            } else if b == res && a != res {
                other_safe_slot_or_imm32(a)
            } else {
                false
            }
        }
        InstData::Cast {
            op: op @ (CastOp::Zext | CastOp::Sext | CastOp::Trunc | CastOp::Bitcast),
            to,
            arg,
        } if arg == res => {
            let from = unsafe { body.values.raw.get_unchecked(ri).ty };
            direct_is_int(from) && direct_is_int(to) && (op != CastOp::Bitcast || from.bytes() == to.bytes())
        }
        InstData::Call {
            callee: Callee::Direct(cid),
            args,
        }
        | InstData::Invoke {
            callee: Callee::Direct(cid),
            args,
            ..
        } => {
            let ty = unsafe { body.values.raw.get_unchecked(ri).ty };
            if !direct_is_int(ty) {
                return false;
            }
            let csig = &module.func(cid).sig;
            let list = body.list(args);
            if list.len() != csig.params.len() {
                return false;
            }
            let mut ri_arg = 0usize;
            for (&a, p) in list.iter().zip(&csig.params) {
                if matches!(p.ty, Type::F32 | Type::F64) {
                    return false;
                }
                if a == res {
                    return ri_arg < 6 && direct_extend_kind(p.kind, ty).is_some();
                }
                if p.ty == Type::I128 {
                    ri_arg += 2;
                } else {
                    ri_arg += 1;
                }
                if ri_arg >= 6 {
                    return false;
                }
            }
            false
        }
        _ => false,
    }
}

#[cold]
#[inline(never)]
fn direct_ensure_val_cold(body: &Body, state: &mut DirectState, alloc: &mut DirectAlloc, mut vi: usize) -> Option<usize> {
    let serial_tag = state.serial;
    while let ValueDef::Alias(next) = body.values.raw[vi].def {
        vi = next.index();
    }
    if state.vals[vi].matches(serial_tag) {
        return Some(vi);
    }
    let ty = body.values.raw[vi].ty;
    if let ValueDef::Result(def_inst, 0) = body.values.raw[vi].def {
        match body.insts[def_inst] {
            InstData::Iconst { ty: cty, imm } if cty != Type::I128 && direct_width(cty).is_some() => {
                state.vals[vi].set(serial_tag, VK_CONST, 0);
                state.val_imm[vi] = signed_bits_fast(cty, imm as u64);
                return Some(vi);
            }
            InstData::Fconst { ty: cty, bits } if direct_width(cty).is_some() => {
                state.vals[vi].set(serial_tag, VK_CONST, 0);
                state.val_imm[vi] = signed_bits_fast(cty, bits);
                return Some(vi);
            }
            InstData::StackAddr { slot, offset } => {
                let disp = state.stack_slots[slot.index()].checked_add(offset)?;
                if disp.abs() <= 0x1000_0000 {
                    state.vals[vi].set(serial_tag, VK_STACK, disp);
                    return Some(vi);
                }
            }
            _ => {}
        }
    }
    if ty == Type::I128 {
        let disp = alloc.alloc_wide()?;
        state.vals[vi].set(serial_tag, VK_WIDE | KF_PINNED, disp);
        Some(vi)
    } else if direct_width(ty).is_some() {
        let disp = alloc.alloc_slot()?;
        state.vals[vi].set(serial_tag, VK_SLOT | KF_PINNED, disp);
        Some(vi)
    } else {
        None
    }
}

#[inline(always)]
fn direct_resolve(body: &Body, state: &mut DirectState, alloc: &mut DirectAlloc, v: nanorust_ir::Value) -> Option<usize> {
    let vi = v.index();
    if unsafe { state.vals.get_unchecked(vi).matches(state.serial) } {
        return Some(vi);
    }
    direct_ensure_val_cold(body, state, alloc, vi)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_edge(
    buf: &mut DebugBuf,
    out_code: &mut Vec<u8>,
    base_len: usize,
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    body: &Body,
    call: BlockCall,
    next_blk: Option<nanorust_ir::Block>,
    fall: bool,
    cur_pos: usize,
    cur_tail_max: u32,
    rax: &mut i32,
    flags: u8,
    rcx_zero: &mut bool,
) -> bool {
    let data = body.block_call(call);
    let ti = data.block.index();
    let serial = state.serial;
    if ti < state.block_fwd.len() {
        state.block_fwd[ti] = serial;
    }
    let args = body.list(data.args);
    let params = &body.blocks.raw[ti].params;
    if args.len() != params.len() {
        return false;
    }
    if args.len() > 1 {
        let values = body.values.raw.as_slice();
        for (j, &arg) in args.iter().enumerate() {
            let ai = direct_resolve_alias_idx(values, arg);
            for (i, &p) in params.iter().enumerate() {
                if i != j && p.index() == ai {
                    return false;
                }
            }
        }
    }
    if !args.is_empty() {
        buf.ensure_at(out_code, base_len, args.len().saturating_mul(28) + 32);
        for (&param, &arg) in params.iter().zip(args.iter()) {
            let Some(ai) = direct_resolve(body, state, alloc, arg) else {
                return false;
            };
            let pi = param.index();
            let pty = body.values.raw[pi].ty;
            let wide = matches!(pty, Type::I128);
            let pw = if wide {
                3
            } else {
                let Some(w) = direct_width(pty) else {
                    return false;
                };
                w
            };
            if !state.vals[pi].matches(serial) {
                if wide {
                    let Some(disp) = alloc.alloc_wide() else {
                        return false;
                    };
                    state.vals[pi].set(serial, VK_WIDE | KF_PINNED, disp);
                } else {
                    let Some(disp) = alloc.alloc_slot() else {
                        return false;
                    };
                    state.vals[pi].set(serial, VK_SLOT | KF_PINNED, disp);
                }
            }
            let to = state.vals[pi].slot;
            let akind = state.vals[ai].kind_only();
            let aslot = state.vals[ai].slot;
            if wide {
                if akind != VK_WIDE {
                    return false;
                }
                if aslot != to {
                    buf_copy128(buf, false, 0, aslot, to);
                }
            } else {
                match akind {
                    VK_CONST => {
                        let imm = state.val_imm[ai];
                        buf_const_store_w(buf, pw, imm, to, rax, flags, rcx_zero);
                    }
                    VK_STACK => {
                        buf_stack_addr_store(buf, false, 0, aslot, to);
                        *rax = to;
                    }
                    VK_SLOT => {
                        if aslot == 1 {
                            buf_spill_rax_w(buf, pw, to);
                            *rax = to;
                        } else if aslot != to {
                            let in_rax = *rax == aslot;
                            buf_copy_w(buf, pw, aslot, to, in_rax, false);
                            *rax = to;
                        }
                    }
                    _ => return false,
                }
            }
        }
    }
    if !fall || next_blk != Some(data.block) {
        buf.ensure_at(out_code, base_len, 16);
        direct_emit_jmp_target(body, buf, state, None, ti, cur_pos, cur_tail_max);
        *rax = 0;
        *rcx_zero = false;
    }
    true
}

#[inline(always)]
fn direct_alloc_scalar(vals: &mut [DirectVal], alloc: &mut DirectAlloc, vi: usize, serial: u32) -> Option<i32> {
    let dv = unsafe { vals.get_unchecked_mut(vi) };
    if dv.is_pinned(serial) {
        return Some(dv.slot);
    }
    let disp = alloc.alloc_slot()?;
    dv.set(serial, VK_SLOT, disp);
    Some(disp)
}

#[inline(always)]
fn direct_alloc_scalar_freeable(
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    vi: usize,
    serial: u32,
    has_uses: bool,
    cur_bi: u32,
) -> Option<i32> {
    let dv = unsafe { state.vals.get_unchecked_mut(vi) };
    if dv.is_pinned(serial) {
        return Some(dv.slot);
    }
    let disp = if has_uses && cur_bi != u32::MAX {
        let uc = unsafe { *state.use_cnt.get_unchecked(vi) };
        if uc > 0 && uc < 255 {
            alloc.alloc_local_slot()?
        } else {
            alloc.alloc_slot()?
        }
    } else {
        alloc.alloc_slot()?
    };
    if has_uses && cur_bi != u32::MAX && (-128..=-24).contains(&disp) {
        dv.set(serial, VK_SLOT | KF_FREEABLE, disp);
        unsafe {
            *state.def_blk.get_unchecked_mut(vi) = cur_bi;
        }
    } else {
        dv.set(serial, VK_SLOT, disp);
    }
    Some(disp)
}

struct DirectRegs {
    rax: i32,
    flags: u8,
    rcx_zero: bool,
}

#[inline]
fn direct_alloc_wide(vals: &mut [DirectVal], alloc: &mut DirectAlloc, vi: usize, serial: u32) -> Option<i32> {
    let dv = &mut vals[vi];
    if dv.is_pinned(serial) {
        Some(dv.slot)
    } else {
        let disp = alloc.alloc_wide()?;
        dv.set(serial, VK_WIDE, disp);
        Some(disp)
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_binary_cold(
    buf: &mut DebugBuf,
    out_code: &mut Vec<u8>,
    base_len: usize,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    calls: &mut Vec<(u32, u32, u32)>,
    body: &Body,
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    serial: u32,
    op: BinaryOp,
    ty: Type,
    ai: usize,
    bi_v: usize,
    ri: usize,
    has_uses: bool,
    cur_bi: u32,
    regs: &mut DirectRegs,
) -> bool {
    let values = body.values.as_slice();
    let insts_data = body.insts.as_slice();
    if ty == Type::I128 {
        if state.vals[ai].kind_only() == VK_WIDE && state.vals[bi_v].kind_only() == VK_WIDE {
            if matches!(
                op,
                BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor
            ) {
                let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
                    return false;
                };
                buf_bin128(buf, op, state.vals[ai].slot, state.vals[bi_v].slot, dst);
                regs.rax = 0;
                regs.flags = 0xff;
                regs.rcx_zero = false;
                return true;
            }
            if op == BinaryOp::Imul {
                let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
                    return false;
                };
                buf_imul128(buf, state.vals[ai].slot, state.vals[bi_v].slot, dst);
                regs.rax = 0;
                regs.flags = 0xff;
                regs.rcx_zero = false;
                return true;
            }
            if matches!(op, BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem) {
                let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
                    return false;
                };
                let name = match op {
                    BinaryOp::Udiv => "__udivti3",
                    BinaryOp::Sdiv => "__divti3",
                    BinaryOp::Urem => "__umodti3",
                    _ => "__modti3",
                };
                let a_slot = state.vals[ai].slot;
                let b_slot = state.vals[bi_v].slot;
                buf.ensure_at(out_code, base_len, 96);
                buf_arg_load(buf, false, 0, 0, 3, a_slot);
                buf_arg_load(buf, false, 0, 1, 3, a_slot + 8);
                buf_arg_load(buf, false, 0, 2, 3, b_slot);
                buf_arg_load(buf, false, 0, 3, 3, b_slot + 8);
                let start = buf_call_direct_pair_w(
                    buf,
                    relocs,
                    nanorust_x86_64::RelocTarget::Extern(name),
                    Some((dst, true)),
                    Some((dst + 8, true)),
                );
                calls.push((start, start + 5, u32::MAX));
                regs.rax = 0;
                regs.flags = 0xff;
                regs.rcx_zero = false;
                return true;
            }
        }
        if matches!(op, BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr) && state.vals[ai].kind_only() == VK_WIDE {
            let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
                return false;
            };
            buf.ensure_at(out_code, base_len, 96);
            if let ValueDef::Result(di, 0) = values.raw[bi_v].def
                && let InstData::Iconst { imm, .. } = insts_data[di]
            {
                buf_shift128_imm(buf, op, state.vals[ai].slot, imm as u32, dst);
            } else {
                let b_kind = state.vals[bi_v].kind_only();
                let b_slot = if b_kind == VK_WIDE {
                    state.vals[bi_v].slot
                } else {
                    direct_materialize(
                        buf,
                        b_kind,
                        state.vals[bi_v].slot,
                        state.val_imm[bi_v],
                        -8,
                        &mut regs.rax,
                        &mut regs.flags,
                        &mut regs.rcx_zero,
                    )
                };
                buf_shift128_var(buf, op, state.vals[ai].slot, b_slot, dst);
            }
            regs.rax = 0;
            regs.flags = 0xff;
            regs.rcx_zero = false;
            return true;
        }
        return false;
    }
    let op_byte = match op {
        BinaryOp::Fadd => 0x58u8,
        BinaryOp::Fsub => 0x5cu8,
        BinaryOp::Fmul => 0x59u8,
        BinaryOp::Fdiv => 0x5eu8,
        _ => return false,
    };
    let a_slot = direct_materialize(
        buf,
        state.vals[ai].kind_only(),
        state.vals[ai].slot,
        state.val_imm[ai],
        -8,
        &mut regs.rax,
        &mut regs.flags,
        &mut regs.rcx_zero,
    );
    let b_slot = direct_materialize(
        buf,
        state.vals[bi_v].kind_only(),
        state.vals[bi_v].slot,
        state.val_imm[bi_v],
        -16,
        &mut regs.rax,
        &mut regs.flags,
        &mut regs.rcx_zero,
    );
    let Some(dst) = direct_alloc_scalar_freeable(state, alloc, ri, serial, has_uses, cur_bi) else {
        return false;
    };
    buf_fbin(buf, ty == Type::F64, op_byte, a_slot, b_slot, dst);
    if regs.rax == dst {
        regs.rax = 0;
    }
    regs.flags = 0xff;
    if has_uses {
        direct_release_use(state, alloc, ai, cur_bi, serial, &mut regs.rax);
        direct_release_use(state, alloc, bi_v, cur_bi, serial, &mut regs.rax);
    }
    true
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_unary(
    buf: &mut DebugBuf,
    out_code: &mut Vec<u8>,
    base_len: usize,
    body: &Body,
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    serial: u32,
    op: UnaryOp,
    arg: nanorust_ir::Value,
    ii: usize,
    has_uses: bool,
    cur_bi: u32,
    regs: &mut DirectRegs,
) -> bool {
    let Some(ai) = direct_resolve(body, state, alloc, arg) else {
        return false;
    };
    let ty = body.values.raw[ai].ty;
    let ri = body.pool[body.results.raw[ii].start as usize].index();
    if ty == Type::I128 {
        if !matches!(op, UnaryOp::Ineg | UnaryOp::Bnot) || state.vals[ai].kind_only() != VK_WIDE {
            return false;
        }
        let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
            return false;
        };
        buf_unary128(buf, op == UnaryOp::Bnot, state.vals[ai].slot, dst);
        regs.rax = 0;
        regs.flags = 0xff;
        regs.rcx_zero = false;
        return true;
    }
    if matches!(ty, Type::F32 | Type::F64) {
        if !matches!(op, UnaryOp::Fneg | UnaryOp::Fabs | UnaryOp::Sqrt) {
            return false;
        }
        let a_slot = direct_materialize(
            buf,
            state.vals[ai].kind_only(),
            state.vals[ai].slot,
            state.val_imm[ai],
            -8,
            &mut regs.rax,
            &mut regs.flags,
            &mut regs.rcx_zero,
        );
        let Some(dst) = direct_alloc_scalar(&mut state.vals, alloc, ri, serial) else {
            return false;
        };
        let is_f64 = ty == Type::F64;
        if op == UnaryOp::Sqrt {
            buf_fsqrt(buf, is_f64, a_slot, dst);
            if regs.rax == dst {
                regs.rax = 0;
            }
        } else {
            buf_fsign(buf, op == UnaryOp::Fneg, is_f64, a_slot, dst);
            regs.rax = dst;
            regs.flags = 0xff;
            regs.rcx_zero = false;
        }
        return true;
    }
    if !direct_is_int(ty) {
        return false;
    }
    if matches!(op, UnaryOp::Ineg | UnaryOp::Bnot) && state.vals[ai].kind_only() == VK_CONST && !state.vals[ri].is_pinned(serial) {
        let c = state.val_imm[ai] as u64;
        let v = if op == UnaryOp::Ineg { c.wrapping_neg() } else { !c };
        state.vals[ri].set(serial, VK_CONST, 0);
        state.val_imm[ri] = signed_bits_fast(ty, v);
        return true;
    }
    let w = direct_width(ty).unwrap();
    let a_slot = direct_materialize(
        buf,
        state.vals[ai].kind_only(),
        state.vals[ai].slot,
        state.val_imm[ai],
        -8,
        &mut regs.rax,
        &mut regs.flags,
        &mut regs.rcx_zero,
    );
    let Some(dst) = direct_alloc_scalar_freeable(state, alloc, ri, serial, has_uses, cur_bi) else {
        return false;
    };
    if matches!(op, UnaryOp::Clz | UnaryOp::Ctz | UnaryOp::Popcnt) {
        if op == UnaryOp::Clz {
            buf_clz(buf, w, a_slot, dst, false);
        } else if op == UnaryOp::Ctz {
            buf_ctz(buf, w, a_slot, dst, false);
        } else {
            buf.ensure_at(out_code, base_len, 128);
            buf_popcnt(buf, w, a_slot, dst, false);
        }
    } else if op == UnaryOp::Bswap {
        buf_bswap(buf, w, a_slot, dst, regs.rax == a_slot, false);
    } else {
        buf_unary_int_w(buf, op == UnaryOp::Bnot, w, a_slot, dst, regs.rax == a_slot, false);
    }
    regs.rax = dst;
    regs.flags = 0xff;
    regs.rcx_zero = false;
    if has_uses {
        direct_release_use(state, alloc, ai, cur_bi, serial, &mut regs.rax);
    }
    true
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_select(
    buf: &mut DebugBuf,
    body: &Body,
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    serial: u32,
    args: [nanorust_ir::Value; 3],
    ii: usize,
    has_uses: bool,
    cur_bi: u32,
    regs: &mut DirectRegs,
) -> bool {
    let [c, t, fv] = args;
    let Some(ci) = direct_resolve(body, state, alloc, c) else {
        return false;
    };
    let Some(ti) = direct_resolve(body, state, alloc, t) else {
        return false;
    };
    let Some(fi) = direct_resolve(body, state, alloc, fv) else {
        return false;
    };
    let values = body.values.as_slice();
    let Some(cw) = direct_width(values.raw[ci].ty) else {
        return false;
    };
    let ri = body.pool[body.results.raw[ii].start as usize].index();
    if values.raw[ti].ty == Type::I128 {
        if state.vals[ti].kind_only() != VK_WIDE || state.vals[fi].kind_only() != VK_WIDE {
            return false;
        }
        let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
            return false;
        };
        let mut c_slot = state.vals[ci].slot;
        if state.vals[ci].kind_only() != VK_SLOT {
            c_slot = direct_materialize(
                buf,
                state.vals[ci].kind_only(),
                state.vals[ci].slot,
                state.val_imm[ci],
                -8,
                &mut regs.rax,
                &mut regs.flags,
                &mut regs.rcx_zero,
            );
        }
        buf_select128(buf, cw, c_slot, state.vals[ti].slot, state.vals[fi].slot, dst);
        regs.rax = 0;
        regs.flags = 0xff;
        regs.rcx_zero = false;
        return true;
    }
    let Some(vw) = direct_width(values.raw[ti].ty) else {
        return false;
    };
    let Some(dst) = direct_alloc_scalar_freeable(state, alloc, ri, serial, has_uses, cur_bi) else {
        return false;
    };
    let mut c_slot = state.vals[ci].slot;
    if state.vals[ci].kind_only() != VK_SLOT {
        c_slot = direct_materialize(
            buf,
            state.vals[ci].kind_only(),
            state.vals[ci].slot,
            state.val_imm[ci],
            -8,
            &mut regs.rax,
            &mut regs.flags,
            &mut regs.rcx_zero,
        );
    }
    let mut t_slot = state.vals[ti].slot;
    if state.vals[ti].kind_only() != VK_SLOT {
        let ts = if c_slot != -8 { -8 } else { -16 };
        t_slot = direct_materialize(
            buf,
            state.vals[ti].kind_only(),
            state.vals[ti].slot,
            state.val_imm[ti],
            ts,
            &mut regs.rax,
            &mut regs.flags,
            &mut regs.rcx_zero,
        );
    }
    let mut f_slot = state.vals[fi].slot;
    if state.vals[fi].kind_only() != VK_SLOT {
        let fs = if c_slot != -16 && t_slot != -16 {
            -16
        } else if c_slot != -8 && t_slot != -8 {
            -8
        } else {
            let Some(d) = alloc.alloc_slot() else {
                return false;
            };
            d
        };
        f_slot = direct_materialize(
            buf,
            state.vals[fi].kind_only(),
            state.vals[fi].slot,
            state.val_imm[fi],
            fs,
            &mut regs.rax,
            &mut regs.flags,
            &mut regs.rcx_zero,
        );
    }
    let cond_in_rax = regs.rax == c_slot && c_slot != t_slot && c_slot != f_slot;
    buf_select_w(buf, cw, vw, c_slot, t_slot, f_slot, dst, cond_in_rax, false);
    regs.rax = dst;
    regs.flags = 0xff;
    if has_uses {
        direct_release_use(state, alloc, ci, cur_bi, serial, &mut regs.rax);
        direct_release_use(state, alloc, ti, cur_bi, serial, &mut regs.rax);
        direct_release_use(state, alloc, fi, cur_bi, serial, &mut regs.rax);
    }
    true
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_overflow(
    buf: &mut DebugBuf,
    body: &Body,
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    serial: u32,
    op: OverflowOp,
    args: [nanorust_ir::Value; 2],
    ii: usize,
    next_inst: Option<nanorust_ir::Inst>,
    has_uses: bool,
    regs: &mut DirectRegs,
) -> bool {
    let [a, b] = args;
    let Some(ai) = direct_resolve(body, state, alloc, a) else {
        return false;
    };
    let Some(bi_v) = direct_resolve(body, state, alloc, b) else {
        return false;
    };
    let ty = body.values.raw[ai].ty;
    let rs = body.results.raw[ii].start as usize;
    let res0 = body.pool[rs];
    let res1 = body.pool[rs + 1];
    let fused = next_inst.is_some_and(|next| matches!(body.insts[next], InstData::Brif { cond: bc, .. } if bc == res1));
    let only_flags = fused && has_uses && state.use_cnt[res1.index()] == 1 && !state.vals[res1.index()].is_pinned(serial);
    if ty == Type::I128 {
        let op_idx = match op {
            OverflowOp::Uadd => 0usize,
            OverflowOp::Sadd => 1,
            OverflowOp::Usub => 2,
            OverflowOp::Ssub => 3,
            _ => return false,
        };
        if state.vals[ai].kind_only() != VK_WIDE || state.vals[bi_v].kind_only() != VK_WIDE {
            return false;
        }
        let Some(dst) = direct_alloc_wide(&mut state.vals, alloc, res0.index(), serial) else {
            return false;
        };
        let flag_slot = if only_flags {
            0
        } else {
            let Some(s) = direct_alloc_scalar(&mut state.vals, alloc, res1.index(), serial) else {
                return false;
            };
            s
        };
        buf_overflow128(buf, op_idx, only_flags, state.vals[ai].slot, state.vals[bi_v].slot, dst, flag_slot);
        regs.rax = 0;
        regs.rcx_zero = false;
        regs.flags = if fused {
            if op_idx == 0 || op_idx == 2 { 0x02 } else { 0x00 }
        } else {
            0xff
        };
        return true;
    }
    if !direct_is_int(ty) {
        return false;
    }
    let w = direct_width(ty).unwrap();
    let Some(dst) = direct_alloc_scalar(&mut state.vals, alloc, res0.index(), serial) else {
        return false;
    };
    let flag_slot = if only_flags {
        0
    } else {
        let Some(s) = direct_alloc_scalar(&mut state.vals, alloc, res1.index(), serial) else {
            return false;
        };
        s
    };
    let op_idx = match op {
        OverflowOp::Uadd => 0usize,
        OverflowOp::Sadd => 1,
        OverflowOp::Usub => 2,
        OverflowOp::Ssub => 3,
        OverflowOp::Umul => 4,
        OverflowOp::Smul => 5,
    };
    let imm_pair = if op_idx <= 3 && state.vals[bi_v].kind_only() == VK_CONST && i32::try_from(state.val_imm[bi_v]).is_ok() {
        Some((ai, state.val_imm[bi_v]))
    } else if op_idx <= 1 && state.vals[ai].kind_only() == VK_CONST && i32::try_from(state.val_imm[ai]).is_ok() {
        Some((bi_v, state.val_imm[ai]))
    } else {
        None
    };
    if let Some((fi, imm)) = imm_pair {
        let f_slot = direct_materialize(
            buf,
            state.vals[fi].kind_only(),
            state.vals[fi].slot,
            state.val_imm[fi],
            -8,
            &mut regs.rax,
            &mut regs.flags,
            &mut regs.rcx_zero,
        );
        let in_rax = regs.rax == f_slot;
        buf_overflow_imm(buf, false, 0, op_idx, w, in_rax, only_flags, f_slot, dst, flag_slot, imm);
    } else {
        let mut a_slot = direct_materialize(
            buf,
            state.vals[ai].kind_only(),
            state.vals[ai].slot,
            state.val_imm[ai],
            -8,
            &mut regs.rax,
            &mut regs.flags,
            &mut regs.rcx_zero,
        );
        let mut b_slot = direct_materialize(
            buf,
            state.vals[bi_v].kind_only(),
            state.vals[bi_v].slot,
            state.val_imm[bi_v],
            -16,
            &mut regs.rax,
            &mut regs.flags,
            &mut regs.rcx_zero,
        );
        if op_idx <= 1 && regs.rax == b_slot && regs.rax != a_slot {
            std::mem::swap(&mut a_slot, &mut b_slot);
        }
        let in_rax = regs.rax == a_slot;
        buf_overflow_mem(buf, false, 0, op_idx, w, in_rax, only_flags, true, a_slot, b_slot, dst, flag_slot);
    }
    regs.rax = dst;
    regs.rcx_zero = false;
    regs.flags = if fused {
        if op_idx == 0 || op_idx == 2 { 0x02 } else { 0x00 }
    } else {
        0xff
    };
    true
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_call_or_invoke(
    buf: &mut DebugBuf,
    out_code: &mut Vec<u8>,
    base_len: usize,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    calls: &mut Vec<(u32, u32, u32)>,
    pads: &mut Vec<(u32, BlockCall)>,
    module: &Module,
    body: &Body,
    sig: &Signature,
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    serial: u32,
    inst: nanorust_ir::Inst,
    inst_data: InstData,
    insts: &[nanorust_ir::Inst],
    idx: usize,
    next_blk: Option<nanorust_ir::Block>,
    position: usize,
    has_uses: bool,
    can_free: bool,
    cur_bi: u32,
    max_outgoing: &mut usize,
    regs: &mut DirectRegs,
) -> bool {
    let (callee, args, invoke_dests) = match inst_data {
        InstData::Call { callee, args } => (callee, args, None),
        InstData::Invoke {
            callee,
            args,
            normal,
            cleanup,
        } => (callee, args, Some((normal, cleanup))),
        _ => return false,
    };
    let is_invoke = invoke_dests.is_some();
    let csig = match callee {
        Callee::Direct(id) => &module.func(id).sig,
        Callee::Indirect(sig_id) => module.sig(sig_id),
    };
    if csig.call_conv != CallConv::C || csig.variadic.is_some() || csig.returns.len() > 2 {
        return false;
    }
    let values = body.values.as_slice();
    let list = body.list(args);
    let skip = usize::from(matches!(callee, Callee::Indirect(_)));
    if list.len() != skip + csig.params.len() {
        return false;
    }
    for p in &csig.params {
        if !matches!(
            p.kind,
            ParamKind::Plain | ParamKind::Sret | ParamKind::Zext | ParamKind::Sext | ParamKind::NoAlias { .. }
        ) {
            return false;
        }
        if p.ty != Type::I128 && direct_width(p.ty).is_none() {
            return false;
        }
    }
    for (ri, r) in csig.returns.iter().enumerate() {
        if !matches!(r.kind, ParamKind::Plain | ParamKind::Zext | ParamKind::Sext) {
            return false;
        }
        if r.ty == Type::I128 {
            if ri != 0 || csig.returns.len() != 1 {
                return false;
            }
        } else if direct_width(r.ty).is_none() {
            return false;
        }
    }
    buf.ensure_at(out_code, base_len, list.len().saturating_mul(28) + 128);
    let fn_slot = if skip == 1 {
        let Some(fi) = direct_resolve(body, state, alloc, list[0]) else {
            return false;
        };
        Some(direct_materialize(
            buf,
            state.vals[fi].kind_only(),
            state.vals[fi].slot,
            state.val_imm[fi],
            -8,
            &mut regs.rax,
            &mut regs.flags,
            &mut regs.rcx_zero,
        ))
    } else {
        None
    };
    let mut ri_arg = 0usize;
    let mut xi_arg = 0usize;
    let mut stack_out_words = 0usize;
    for (&arg, param) in list[skip..].iter().zip(&csig.params) {
        let is_float = matches!(param.ty, Type::F32 | Type::F64);
        let Some(ai) = direct_resolve(body, state, alloc, arg) else {
            return false;
        };
        let ty = values.raw[ai].ty;
        if is_float {
            let is_f64 = ty == Type::F64;
            let from = direct_materialize(
                buf,
                state.vals[ai].kind_only(),
                state.vals[ai].slot,
                state.val_imm[ai],
                -16,
                &mut regs.rax,
                &mut regs.flags,
                &mut regs.rcx_zero,
            );
            if xi_arg < 8 {
                buf_load_xmm(buf, xi_arg as u8, is_f64, from);
                xi_arg += 1;
            } else {
                let off = 8 * stack_out_words as i32;
                emit_load_plain_mem(buf.as_fast_mut(), false, 0, R10, if is_f64 { 3 } else { 2 }, from);
                buf_store_rsp_off(buf, R10, off);
                stack_out_words += 1;
            }
        } else if ty == Type::I128 {
            if state.vals[ai].kind_only() != VK_WIDE {
                return false;
            }
            let from = state.vals[ai].slot;
            if ri_arg + 2 <= 6 {
                buf_arg_load(buf, false, 0, ri_arg, 3, from);
                buf_arg_load(buf, false, 0, ri_arg + 1, 3, from + 8);
                ri_arg += 2;
            } else {
                stack_out_words = stack_out_words.next_multiple_of(2);
                emit_load_plain_mem(buf.as_fast_mut(), false, 0, R10, 3, from);
                buf_store_rsp_off(buf, R10, 8 * stack_out_words as i32);
                emit_load_plain_mem(buf.as_fast_mut(), false, 0, R10, 3, from + 8);
                buf_store_rsp_off(buf, R10, 8 * (stack_out_words + 1) as i32);
                stack_out_words += 2;
            }
        } else if ri_arg < 6 {
            match state.vals[ai].kind_only() {
                VK_CONST => {
                    buf_arg_imm(buf, ri_arg, direct_extend_const(param.kind, ty, state.val_imm[ai]));
                }
                VK_STACK => {
                    buf_arg_stack_addr(buf, false, 0, ri_arg, state.vals[ai].slot);
                }
                VK_SLOT => {
                    let from = state.vals[ai].slot;
                    let Some(kind) = direct_extend_kind(param.kind, ty) else {
                        return false;
                    };
                    if regs.rax == from {
                        buf_arg_from_rax_kind(buf, ri_arg, kind);
                    } else {
                        buf_arg_load(buf, false, 0, ri_arg, kind, from);
                    }
                }
                _ => return false,
            }
            ri_arg += 1;
        } else {
            let off = 8 * stack_out_words as i32;
            match state.vals[ai].kind_only() {
                VK_CONST => {
                    let imm = direct_extend_const(param.kind, ty, state.val_imm[ai]);
                    emit_mov_imm_kind(buf.as_fast_mut(), R10, if i32::try_from(imm).is_ok() { 2 } else { 3 }, imm);
                    buf_store_rsp_off(buf, R10, off);
                }
                VK_STACK => {
                    let c = buf.as_fast_mut();
                    push_rex(c, true, R10, 0);
                    c.push(0x8d);
                    push_base_disp(c, false, 0, R10, state.vals[ai].slot);
                    buf_store_rsp_off(buf, R10, off);
                }
                VK_SLOT => {
                    let Some(kind) = direct_extend_kind(param.kind, ty) else {
                        return false;
                    };
                    let from = state.vals[ai].slot;
                    if kind < 4 {
                        emit_load_plain_mem(buf.as_fast_mut(), false, 0, R10, kind, from);
                    } else {
                        emit_load_signed_mem(buf.as_fast_mut(), false, 0, R10, kind - 4, from);
                    }
                    buf_store_rsp_off(buf, R10, off);
                }
                _ => return false,
            }
            stack_out_words += 1;
        }
    }
    if stack_out_words > *max_outgoing {
        *max_outgoing = stack_out_words;
    }
    if can_free {
        for &arg in &list[skip..] {
            let ai = direct_resolve_alias_idx(&values.raw, arg);
            direct_release_use(state, alloc, ai, cur_bi, serial, &mut regs.rax);
        }
    }
    let res_slice = body.inst_results(inst);
    let mut store0: Option<(i32, bool)> = None;
    let mut store1: Option<(i32, bool)> = None;
    let mut xstore0: Option<(i32, bool)> = None;
    let mut xstore1: Option<(i32, bool)> = None;
    let mut res_wide = false;
    let mut keep_ret = false;
    match res_slice {
        [] => {}
        [res] => {
            let ri = res.index();
            let rty = csig.returns[0].ty;
            if has_uses && state.use_cnt[ri] == 0 && !state.vals[ri].is_pinned(serial) {
                res_wide = true;
            } else if rty == Type::I128 {
                let Some(d) = direct_alloc_wide(&mut state.vals, alloc, ri, serial) else {
                    return false;
                };
                store0 = Some((d, true));
                store1 = Some((d + 8, true));
                res_wide = true;
            } else if matches!(rty, Type::F32 | Type::F64) {
                let Some(d) = direct_alloc_scalar_freeable(state, alloc, ri, serial, can_free, cur_bi) else {
                    return false;
                };
                xstore0 = Some((d, rty == Type::F64));
                res_wide = true;
            } else if !is_invoke && direct_next_consumes_rax(module, body, sig, state, serial, insts, idx, *res, has_uses) {
                state.vals[ri].set(serial, VK_SLOT, 1);
                keep_ret = true;
            } else {
                let Some(d) = direct_alloc_scalar_freeable(state, alloc, ri, serial, can_free, cur_bi) else {
                    return false;
                };
                store0 = Some((d, matches!(rty, Type::I64 | Type::Ptr)));
            }
        }
        [r0, r1] => {
            let mut gpr_idx = 0usize;
            let mut xmm_idx = 0usize;
            for (k, &r) in [r0, r1].iter().enumerate() {
                let ri = r.index();
                let rty = csig.returns[k].ty;
                let Some(d) = direct_alloc_scalar_freeable(state, alloc, ri, serial, can_free, cur_bi) else {
                    return false;
                };
                if matches!(rty, Type::F32 | Type::F64) {
                    if xmm_idx == 0 {
                        xstore0 = Some((d, rty == Type::F64));
                    } else {
                        xstore1 = Some((d, rty == Type::F64));
                    }
                    xmm_idx += 1;
                } else {
                    let is64 = matches!(rty, Type::I64 | Type::Ptr);
                    if gpr_idx == 0 {
                        store0 = Some((d, is64));
                    } else {
                        store1 = Some((d, is64));
                    }
                    gpr_idx += 1;
                }
            }
        }
        _ => return false,
    }
    let pad = if let Some((_, cleanup)) = invoke_dests {
        let c_call = body.block_call(cleanup);
        let cti = c_call.block.index();
        if !body.list(c_call.args).is_empty() || body.blocks[c_call.block].params.is_empty() {
            return false;
        }
        if cti < state.block_fwd.len() {
            state.block_fwd[cti] = serial;
        }
        let pid = pads.len() as u32;
        pads.push((0, cleanup));
        pid
    } else {
        u32::MAX
    };
    let (call_start, call_end) = match callee {
        Callee::Direct(callee_id) => {
            let start = buf_call_direct_pair_w(
                buf,
                relocs,
                nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Func(callee_id)),
                store0,
                store1,
            );
            (start, start + 5)
        }
        Callee::Indirect(_) => {
            let fs = fn_slot.unwrap();
            let fn_in_rax = regs.rax == fs;
            let pair = buf_call_indirect_pair_w(buf, fs, fn_in_rax, store0, store1);
            if can_free {
                let fi = direct_resolve_alias_idx(&values.raw, list[0]);
                direct_release_use(state, alloc, fi, cur_bi, serial, &mut regs.rax);
            }
            pair
        }
    };
    if let Some((d, is_f64)) = xstore0 {
        buf_store_xmm(buf, 0, is_f64, d);
    }
    if let Some((d, is_f64)) = xstore1 {
        buf_store_xmm(buf, 1, is_f64, d);
    }
    calls.push((call_start, call_end, pad));
    regs.rax = if keep_ret {
        1
    } else if res_wide {
        0
    } else {
        store0.map_or(0, |s| s.0)
    };
    regs.flags = 0xff;
    regs.rcx_zero = false;
    if let Some((normal, _)) = invoke_dests
        && !direct_emit_edge(
            buf,
            out_code,
            base_len,
            state,
            alloc,
            body,
            normal,
            next_blk,
            true,
            position,
            0,
            &mut regs.rax,
            regs.flags,
            &mut regs.rcx_zero,
        )
    {
        return false;
    }
    true
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_memop(
    buf: &mut DebugBuf,
    out_code: &mut Vec<u8>,
    base_len: usize,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    calls: &mut Vec<(u32, u32, u32)>,
    body: &Body,
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    serial: u32,
    inst_data: InstData,
    regs: &mut DirectRegs,
) -> bool {
    let _ = serial;
    match inst_data {
        InstData::Memcpy { args } | InstData::Memmove { args } => {
            let is_move = matches!(inst_data, InstData::Memmove { .. });
            let Some(a0) = direct_resolve(body, state, alloc, args[0]) else {
                return false;
            };
            let Some(a1) = direct_resolve(body, state, alloc, args[1]) else {
                return false;
            };
            let Some(a2) = direct_resolve(body, state, alloc, args[2]) else {
                return false;
            };
            if !is_move && state.vals[a2].kind_only() == VK_CONST {
                let len = state.val_imm[a2];
                if len == 0 {
                    return true;
                }
                if (1..=128).contains(&len) {
                    let dst = if state.vals[a0].kind_only() == VK_STACK {
                        CopyAddr::Stack(state.vals[a0].slot)
                    } else {
                        let s = direct_materialize(
                            buf,
                            state.vals[a0].kind_only(),
                            state.vals[a0].slot,
                            state.val_imm[a0],
                            -8,
                            &mut regs.rax,
                            &mut regs.flags,
                            &mut regs.rcx_zero,
                        );
                        if regs.rax == s { CopyAddr::Rax } else { CopyAddr::Slot(s) }
                    };
                    let src = if state.vals[a1].kind_only() == VK_STACK {
                        CopyAddr::Stack(state.vals[a1].slot)
                    } else {
                        let s = direct_materialize(
                            buf,
                            state.vals[a1].kind_only(),
                            state.vals[a1].slot,
                            state.val_imm[a1],
                            -16,
                            &mut regs.rax,
                            &mut regs.flags,
                            &mut regs.rcx_zero,
                        );
                        if regs.rax == s && !matches!(dst, CopyAddr::Rax) {
                            CopyAddr::Rax
                        } else {
                            CopyAddr::Slot(s)
                        }
                    };
                    buf.ensure_at(out_code, base_len, 256);
                    buf_memcpy_direct(buf, false, 0, dst, src, len as usize);
                    regs.rax = 0;
                    regs.flags = 0xff;
                    regs.rcx_zero = false;
                    return true;
                }
            }
            for (reg_i, ai) in [a0, a1, a2].into_iter().enumerate() {
                match state.vals[ai].kind_only() {
                    VK_CONST => buf_arg_imm(buf, reg_i, state.val_imm[ai]),
                    VK_STACK => buf_arg_stack_addr(buf, false, 0, reg_i, state.vals[ai].slot),
                    VK_SLOT => {
                        let from = state.vals[ai].slot;
                        if regs.rax == from {
                            buf_arg_from_rax_kind(buf, reg_i, 3);
                        } else {
                            buf_arg_load(buf, false, 0, reg_i, 3, from);
                        }
                    }
                    _ => return false,
                }
            }
            let name = if is_move { "memmove" } else { "memcpy" };
            let start = buf_call_direct_pair(buf, relocs, false, 0, nanorust_x86_64::RelocTarget::Extern(name), None, None);
            calls.push((start, start + 5, u32::MAX));
            regs.rax = 0;
            regs.flags = 0xff;
            regs.rcx_zero = false;
            true
        }
        InstData::Memset { args } => {
            let Some(a0) = direct_resolve(body, state, alloc, args[0]) else {
                return false;
            };
            let Some(a1) = direct_resolve(body, state, alloc, args[1]) else {
                return false;
            };
            let Some(a2) = direct_resolve(body, state, alloc, args[2]) else {
                return false;
            };
            if state.vals[a2].kind_only() == VK_CONST {
                let len = state.val_imm[a2];
                if len == 0 {
                    return true;
                }
                if (1..=128).contains(&len) {
                    let dst = if state.vals[a0].kind_only() == VK_STACK {
                        CopyAddr::Stack(state.vals[a0].slot)
                    } else {
                        let s = direct_materialize(
                            buf,
                            state.vals[a0].kind_only(),
                            state.vals[a0].slot,
                            state.val_imm[a0],
                            -8,
                            &mut regs.rax,
                            &mut regs.flags,
                            &mut regs.rcx_zero,
                        );
                        if regs.rax == s { CopyAddr::Rax } else { CopyAddr::Slot(s) }
                    };
                    let (val_imm, val_slot) = if state.vals[a1].kind_only() == VK_CONST {
                        (Some(state.val_imm[a1] as u8), 0)
                    } else {
                        (
                            None,
                            direct_materialize(
                                buf,
                                state.vals[a1].kind_only(),
                                state.vals[a1].slot,
                                state.val_imm[a1],
                                -16,
                                &mut regs.rax,
                                &mut regs.flags,
                                &mut regs.rcx_zero,
                            ),
                        )
                    };
                    buf.ensure_at(out_code, base_len, 256);
                    buf_memset_direct(buf, false, 0, dst, val_imm, val_slot, len as usize);
                    regs.rax = 0;
                    regs.flags = 0xff;
                    regs.rcx_zero = false;
                    return true;
                }
            }
            for (reg_i, ai) in [a0, a1, a2].into_iter().enumerate() {
                let kind = if reg_i == 1 { 0 } else { 3 };
                match state.vals[ai].kind_only() {
                    VK_CONST => {
                        let imm = if reg_i == 1 { state.val_imm[ai] & 0xff } else { state.val_imm[ai] };
                        buf_arg_imm(buf, reg_i, imm);
                    }
                    VK_STACK => buf_arg_stack_addr(buf, false, 0, reg_i, state.vals[ai].slot),
                    VK_SLOT => {
                        let from = state.vals[ai].slot;
                        if regs.rax == from {
                            buf_arg_from_rax_kind(buf, reg_i, kind);
                        } else {
                            buf_arg_load(buf, false, 0, reg_i, kind, from);
                        }
                    }
                    _ => return false,
                }
            }
            let start = buf_call_direct_pair(buf, relocs, false, 0, nanorust_x86_64::RelocTarget::Extern("memset"), None, None);
            calls.push((start, start + 5, u32::MAX));
            regs.rax = 0;
            regs.flags = 0xff;
            regs.rcx_zero = false;
            true
        }
        _ => false,
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_switch(
    buf: &mut DebugBuf,
    out_code: &mut Vec<u8>,
    base_len: usize,
    body: &Body,
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    serial: u32,
    arg: nanorust_ir::Value,
    table: nanorust_ir::JumpTable,
    next_blk: Option<nanorust_ir::Block>,
    position: usize,
    regs: &mut DirectRegs,
) -> bool {
    let _ = serial;
    let Some(ai) = direct_resolve(body, state, alloc, arg) else {
        return false;
    };
    let sw = &body.jump_tables[table];
    let Some(w) = direct_width(body.values.raw[ai].ty) else {
        return false;
    };
    let slot = direct_materialize(
        buf,
        state.vals[ai].kind_only(),
        state.vals[ai].slot,
        state.val_imm[ai],
        -8,
        &mut regs.rax,
        &mut regs.flags,
        &mut regs.rcx_zero,
    );
    let any_case_args = sw.cases.iter().any(|&(_, c)| !body.block_call_args(c).is_empty());
    let def_tail = (body.block_call_args(sw.default).len() as u32).saturating_mul(32).saturating_add(5);
    if !any_case_args {
        if !(regs.rax == slot && w == 3) {
            buf_load_rax(buf, false, 0, w, slot);
        }
        let n_cases = sw.cases.len();
        if n_cases >= 8 && body.block_call_args(sw.default).is_empty() {
            let mut min_k = u64::MAX;
            let mut max_k = 0u64;
            let mut fits_u64 = true;
            for &(key, _) in &sw.cases {
                if key > u128::from(u64::MAX) {
                    fits_u64 = false;
                    break;
                }
                let k = key as u64;
                if k < min_k {
                    min_k = k;
                }
                if k > max_k {
                    max_k = k;
                }
            }
            if fits_u64
                && min_k <= i32::MAX as u64
                && let Some(span_u64) = (max_k - min_k).checked_add(1)
                && span_u64 <= 512
                && span_u64 * 4 + 24 < (n_cases as u64) * 9
            {
                let span = span_u64 as usize;
                let def_ti = body.block_call(sw.default).block.index();
                buf.ensure_at(out_code, base_len, span * 4 + 48);
                if min_k != 0 {
                    if min_k <= 127 {
                        buf.extend_from_slice(&[0x48, 0x83, 0xe8, min_k as u8]);
                    } else {
                        buf.extend_from_slice(&[0x48, 0x2d]);
                        buf.extend_from_slice(&(min_k as i32).to_le_bytes());
                    }
                }
                if span <= 127 {
                    buf.extend_from_slice(&[0x48, 0x83, 0xf8, span as u8]);
                } else {
                    buf.extend_from_slice(&[0x48, 0x3d]);
                    buf.extend_from_slice(&(span as u32).to_le_bytes());
                }
                direct_emit_jmp_target(body, buf, state, Some(3), def_ti, position, 0);
                buf.extend_from_slice(&[
                    0x48, 0x8d, 0x0d, 0x09, 0x00, 0x00, 0x00, 0x48, 0x63, 0x04, 0x81, 0x48, 0x01, 0xc8, 0xff, 0xe0,
                ]);
                let tbl_base = buf.len() as u32;
                let t_start = state.switch_targets.len() as u32;
                state.switch_targets.resize(t_start as usize + span, def_ti as u32);
                for &(key, c) in &sw.cases {
                    let ti = body.block_call(c).block.index();
                    if ti < state.block_fwd.len() {
                        state.block_fwd[ti] = state.serial;
                    }
                    let off = ((key as u64) - min_k) as usize;
                    state.switch_targets[t_start as usize + off] = ti as u32;
                }
                state.switch_tables.push((tbl_base, t_start, span as u32));
                let code = buf.as_fast_mut();
                for _ in 0..span {
                    code.put_u32(0);
                }
                regs.rax = 0;
                regs.flags = 0xff;
                regs.rcx_zero = false;
                return true;
            }
        }
        buf.ensure_at(out_code, base_len, n_cases.saturating_mul(24) + 32);
        for (ci_sw, &(key, c)) in sw.cases.iter().enumerate() {
            let key64 = key as u64 as i64;
            if key64 == 0 {
                if w <= 2 {
                    buf.extend_from_slice(&[0x85, 0xc0]);
                } else {
                    buf.extend_from_slice(&[0x48, 0x85, 0xc0]);
                }
            } else if let Ok(v8) = i8::try_from(key64) {
                if w <= 2 && v8 >= 0 {
                    buf.extend_from_slice(&[0x83, 0xf8, v8 as u8]);
                } else {
                    buf.extend_from_slice(&[0x48, 0x83, 0xf8, v8 as u8]);
                }
            } else if let Ok(v32) = i32::try_from(key64) {
                if w <= 2 && v32 >= 0 {
                    buf.push(0x3d);
                    buf.extend_from_slice(&v32.to_le_bytes());
                } else {
                    buf.extend_from_slice(&[0x48, 0x3d]);
                    buf.extend_from_slice(&v32.to_le_bytes());
                }
            } else {
                buf.extend_from_slice(&[0x48, 0xb9]);
                buf.extend_from_slice(&key64.to_le_bytes());
                buf.extend_from_slice(&[0x48, 0x39, 0xc8]);
            }
            let rem_tail = ((n_cases - ci_sw - 1) as u32).saturating_mul(20).saturating_add(def_tail);
            direct_emit_jmp_target(body, buf, state, Some(4), body.block_call(c).block.index(), position, rem_tail);
        }
        regs.rax = 0;
        regs.flags = 0xff;
        regs.rcx_zero = false;
        if !direct_emit_edge(
            buf,
            out_code,
            base_len,
            state,
            alloc,
            body,
            sw.default,
            next_blk,
            true,
            position,
            0,
            &mut regs.rax,
            regs.flags,
            &mut regs.rcx_zero,
        ) {
            return false;
        }
    } else {
        let n_cases = sw.cases.len();
        for (ci_sw, &(key, c)) in sw.cases.iter().enumerate() {
            buf.ensure_at(out_code, base_len, 48);
            buf_load_rax(buf, false, 0, w, slot);
            let key64 = key as u64 as i64;
            if let Ok(v8) = i8::try_from(key64) {
                buf.extend_from_slice(&[0x48, 0x83, 0xf8, v8 as u8]);
            } else if let Ok(v32) = i32::try_from(key64) {
                buf.extend_from_slice(&[0x48, 0x3d]);
                buf.extend_from_slice(&v32.to_le_bytes());
            } else {
                buf.extend_from_slice(&[0x48, 0xb9]);
                buf.extend_from_slice(&key64.to_le_bytes());
                buf.extend_from_slice(&[0x48, 0x39, 0xc8]);
            }
            let cargs = body.block_call_args(c);
            if cargs.is_empty() {
                let rem_tail = if ci_sw + 1 < n_cases { u32::MAX } else { def_tail };
                direct_emit_jmp_target(body, buf, state, Some(4), body.block_call(c).block.index(), position, rem_tail);
            } else {
                buf.extend_from_slice(&[0x0f, 0x85, 0, 0, 0, 0]);
                let skip_at = buf.len() as u32 - 4;
                let skip_idx = state.branches.len();
                state.branches.push((skip_at, u32::MAX, 1));
                regs.rax = 0;
                regs.flags = 0xff;
                regs.rcx_zero = false;
                if !direct_emit_edge(
                    buf,
                    out_code,
                    base_len,
                    state,
                    alloc,
                    body,
                    c,
                    None,
                    false,
                    position,
                    0,
                    &mut regs.rax,
                    regs.flags,
                    &mut regs.rcx_zero,
                ) {
                    return false;
                }
                let after_off = buf.len() as u32;
                state.branches[skip_idx].1 = after_off | 0x8000_0000;
            }
        }
        regs.rax = 0;
        regs.flags = 0xff;
        regs.rcx_zero = false;
        if !direct_emit_edge(
            buf,
            out_code,
            base_len,
            state,
            alloc,
            body,
            sw.default,
            next_blk,
            true,
            position,
            0,
            &mut regs.rax,
            regs.flags,
            &mut regs.rcx_zero,
        ) {
            return false;
        }
    }
    regs.rax = 0;
    regs.flags = 0xff;
    regs.rcx_zero = false;
    true
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn direct_emit_atomic_or_tls(
    buf: &mut DebugBuf,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    calls: &mut Vec<(u32, u32, u32)>,
    body: &Body,
    state: &mut DirectState,
    alloc: &mut DirectAlloc,
    serial: u32,
    inst_data: InstData,
    ii: usize,
    regs: &mut DirectRegs,
) -> bool {
    match inst_data {
        InstData::AtomicRmw {
            ty, op, args: [addr, val], ..
        } if direct_is_int(ty) && matches!(op, RmwOp::Xchg | RmwOp::Add | RmwOp::Sub) => {
            let Some(ai) = direct_resolve(body, state, alloc, addr) else {
                return false;
            };
            let Some(vi) = direct_resolve(body, state, alloc, val) else {
                return false;
            };
            let w = direct_width(ty).unwrap();
            let ri = body.pool[body.results.raw[ii].start as usize].index();
            let a_slot = direct_materialize(
                buf,
                state.vals[ai].kind_only(),
                state.vals[ai].slot,
                state.val_imm[ai],
                -8,
                &mut regs.rax,
                &mut regs.flags,
                &mut regs.rcx_zero,
            );
            let v_slot = direct_materialize(
                buf,
                state.vals[vi].kind_only(),
                state.vals[vi].slot,
                state.val_imm[vi],
                -16,
                &mut regs.rax,
                &mut regs.flags,
                &mut regs.rcx_zero,
            );
            let Some(dst) = direct_alloc_scalar(&mut state.vals, alloc, ri, serial) else {
                return false;
            };
            buf_atomic_rmw(buf, op, w, a_slot, v_slot, dst);
            regs.rax = dst;
            regs.flags = 0xff;
            regs.rcx_zero = false;
            true
        }
        InstData::AtomicCas {
            ty,
            args: [addr, exp, des],
            ..
        } if direct_is_int(ty) => {
            let Some(ai) = direct_resolve(body, state, alloc, addr) else {
                return false;
            };
            let Some(ei) = direct_resolve(body, state, alloc, exp) else {
                return false;
            };
            let Some(di) = direct_resolve(body, state, alloc, des) else {
                return false;
            };
            let w = direct_width(ty).unwrap();
            let rs = body.results.raw[ii].start as usize;
            let r0 = body.pool[rs].index();
            let r1 = body.pool[rs + 1].index();
            let a_slot = direct_materialize(
                buf,
                state.vals[ai].kind_only(),
                state.vals[ai].slot,
                state.val_imm[ai],
                -8,
                &mut regs.rax,
                &mut regs.flags,
                &mut regs.rcx_zero,
            );
            let e_slot = direct_materialize(
                buf,
                state.vals[ei].kind_only(),
                state.vals[ei].slot,
                state.val_imm[ei],
                -16,
                &mut regs.rax,
                &mut regs.flags,
                &mut regs.rcx_zero,
            );
            let d_slot = if state.vals[di].kind_only() == VK_SLOT {
                state.vals[di].slot
            } else {
                let Some(tmp) = alloc.alloc_slot() else {
                    return false;
                };
                direct_materialize(
                    buf,
                    state.vals[di].kind_only(),
                    state.vals[di].slot,
                    state.val_imm[di],
                    tmp,
                    &mut regs.rax,
                    &mut regs.flags,
                    &mut regs.rcx_zero,
                );
                tmp
            };
            let Some(dst0) = direct_alloc_scalar(&mut state.vals, alloc, r0, serial) else {
                return false;
            };
            let Some(dst1) = direct_alloc_scalar(&mut state.vals, alloc, r1, serial) else {
                return false;
            };
            buf_atomic_cas(buf, w, a_slot, e_slot, d_slot, dst0, dst1);
            regs.rax = dst1;
            regs.flags = 0xff;
            regs.rcx_zero = false;
            true
        }
        InstData::TlsAddr { data } => {
            let ri = body.pool[body.results.raw[ii].start as usize].index();
            let start = buf.len() as u32;
            buf.extend_from_slice(&[0x66, 0x48, 0x8d, 0x3d, 0, 0, 0, 0]);
            relocs.push(nanorust_x86_64::CodeReloc {
                offset: start + 4,
                kind: nanorust_x86_64::RelocKind::TlsGd,
                target: nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Data(data)),
                addend: -4,
            });
            buf.extend_from_slice(&[0x66, 0x66, 0x48, 0xe8, 0, 0, 0, 0]);
            relocs.push(nanorust_x86_64::CodeReloc {
                offset: start + 12,
                kind: nanorust_x86_64::RelocKind::Plt32,
                target: nanorust_x86_64::RelocTarget::Extern("__tls_get_addr"),
                addend: -4,
            });
            calls.push((start, buf.len() as u32, u32::MAX));
            let Some(dst) = direct_alloc_scalar(&mut state.vals, alloc, ri, serial) else {
                return false;
            };
            buf_spill_rax(buf, false, 0, dst);
            regs.rax = dst;
            regs.flags = 0xff;
            regs.rcx_zero = false;
            true
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments, unused_assignments)]
pub(crate) fn try_compile_direct_single_pass(
    state: &mut DirectState,
    out_code: &mut Vec<u8>,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    calls: &mut Vec<(u32, u32, u32)>,
    pads: &mut Vec<(u32, BlockCall)>,
    module: &Module,
    func: FuncId,
) -> bool {
    let function = module.func(func);
    let Some(body) = &function.body else {
        return false;
    };
    let sig = &function.sig;
    if sig.call_conv != CallConv::C || sig.variadic.is_some() || sig.returns.len() > 2 || body.layout.is_empty() {
        return false;
    }
    let entry = body.entry();
    if body.layout[0] != entry {
        return false;
    }
    let entry_params = &body.blocks[entry].params;
    if entry_params.len() != sig.params.len() {
        return false;
    }
    for p in &sig.params {
        if !matches!(
            p.kind,
            ParamKind::Plain | ParamKind::Sret | ParamKind::Zext | ParamKind::Sext | ParamKind::NoAlias { .. }
        ) {
            return false;
        }
        if p.ty != Type::I128 && direct_width(p.ty).is_none() {
            return false;
        }
    }
    for (ri, r) in sig.returns.iter().enumerate() {
        if !matches!(r.kind, ParamKind::Plain | ParamKind::Zext | ParamKind::Sext) {
            return false;
        }
        if r.ty == Type::I128 {
            if ri != 0 || sig.returns.len() != 1 {
                return false;
            }
        } else if direct_width(r.ty).is_none() {
            return false;
        }
    }

    let val_count = body.values.len();
    let blk_count = body.blocks.len();
    if state.vals.len() < val_count {
        let cap = val_count.max(128);
        state.vals.resize(cap, DirectVal::default());
        state.val_imm.resize(cap, 0);
        state.use_cnt.resize(cap, 0);
        state.def_blk.resize(cap, 0);
    }

    let has_sret = sig.returns.is_empty() && sig.params.first().is_some_and(|p| p.kind == ParamKind::Sret);
    let scratch0 = -8i32;
    let scratch1 = -16i32;
    let mut cursor = 16u64;

    let n_slots = body.slots.len();
    let mut total_small_slots = 0u64;
    for slot in &body.slots {
        if slot.align > 16 {
            return false;
        }
        if slot.size > 0 && slot.size <= 32 {
            total_small_slots += u64::from(slot.size).next_multiple_of(u64::from(slot.align.max(1)));
        }
    }

    state.stack_slots.clear();
    let mut has_large_slots = false;
    if n_slots > 0 {
        state.stack_slots.resize(n_slots, 0);
        let small_limit = if total_small_slots <= 64 { 128u64 } else { 80u64 };
        for (si, slot) in body.slots.iter().enumerate() {
            if slot.size > 0 && slot.size <= 32 {
                let align = u64::from(slot.align.max(1));
                let next = (cursor + u64::from(slot.size)).div_ceil(align) * align;
                if next <= small_limit {
                    cursor = next;
                    state.stack_slots[si] = -(cursor as i32);
                } else {
                    has_large_slots = true;
                }
            } else {
                has_large_slots = true;
            }
        }
        cursor = cursor.next_multiple_of(8);
    }
    let fast_cursor = cursor.min(128) as u32;
    if has_large_slots {
        cursor = cursor.max(128);
        for (si, slot) in body.slots.iter().enumerate() {
            if state.stack_slots[si] != 0 {
                continue;
            }
            let align = u64::from(slot.align.max(1));
            cursor = (cursor + u64::from(slot.size)).div_ceil(align) * align;
            if cursor > (1u64 << 29) {
                return false;
            }
            state.stack_slots[si] = -(cursor as i32);
        }
        cursor = cursor.next_multiple_of(8);
    }

    let layout = body.layout.as_slice();
    let multi_block = layout.len() > 1;
    let has_uses = body.insts.len() >= 8 || (multi_block && body.insts.len() >= 5);
    if has_uses && !direct_count_uses_flat(body, &mut state.use_cnt) {
        return false;
    }
    let (local_cursor, local_limit, perm_fast_cursor) = if has_uses && multi_block && val_count > 14 && fast_cursor + 24 <= 128 {
        let avail = 128 - fast_cursor;
        let local_bytes = if avail >= 72 {
            48
        } else if avail >= 48 {
            24
        } else {
            16
        };
        (fast_cursor, fast_cursor + local_bytes, fast_cursor + local_bytes)
    } else {
        (128, 128, fast_cursor)
    };
    debug_assert!(
        local_cursor == local_limit || (local_cursor < local_limit && local_limit <= perm_fast_cursor && perm_fast_cursor <= 128)
    );
    let mut alloc = DirectAlloc {
        local_free_mask: 0,
        local_cursor,
        local_limit,
        fast_cursor: perm_fast_cursor,
        cursor,
    };
    let max_frame_est = (alloc.cursor + (val_count as u64) * 8 + 128).div_ceil(16) * 16;
    let prologue_kind: u8 = if !multi_block && alloc.cursor + (val_count as u64) * 8 <= 112 && body.insts.len() <= 16 {
        0
    } else if max_frame_est < 3968 {
        1
    } else {
        2
    };
    if multi_block && state.block_seen.len() < blk_count {
        let cap = blk_count.max(32);
        state.block_seen.resize(cap, 0);
        state.block_fwd.resize(cap, 0);
        state.block_off.resize(cap, 0);
    }
    if state.serial == 0xffff_ffe0 {
        for dv in &mut state.vals {
            dv.tag = 0;
        }
        state.block_seen.fill(0);
        state.block_fwd.fill(0);
        state.serial = 0;
    }
    state.serial += 32;
    let serial = state.serial;
    state.branches.clear();
    state.switch_tables.clear();
    state.switch_targets.clear();

    let base_len = out_code.len();
    relocs.clear();
    calls.clear();
    pads.clear();

    let reserve_hint = body.insts.len().saturating_mul(20).saturating_add(128);
    let mut buf = DebugBuf::open_at(out_code, base_len, reserve_hint);

    if prologue_kind == 0 {
        buf.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0]);
    } else if prologue_kind == 1 {
        buf.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0, 0, 0, 0]);
    } else {
        buf.extend_from_slice(&[
            0x55, 0x48, 0x89, 0xe5, 0x4c, 0x8d, 0x9c, 0x24, 0, 0, 0, 0, 0x4c, 0x39, 0xdc, 0x74, 0x11, 0x48, 0x81, 0xec, 0x00, 0x10, 0x00,
            0x00, 0x48, 0x83, 0x0c, 0x24, 0x00, 0x4c, 0x39, 0xdc, 0x75, 0xef, 0x48, 0x81, 0xec, 0, 0, 0, 0, 0x48, 0x83, 0x0c, 0x24, 0x00,
        ]);
    }

    let values = body.values.as_slice();
    let insts_data = body.insts.as_slice();
    let results_tbl = body.results.as_slice();
    let pool = body.pool.as_slice();

    macro_rules! bail {
        ($reason:expr) => {{
            let _ = $reason;
            buf.sync_at(out_code, base_len);
            out_code.truncate(base_len);
            relocs.clear();
            calls.clear();
            pads.clear();
            return false;
        }};
    }

    let mut rax: i32 = 0;

    let mut cur_bi_u32 = u32::MAX;
    let mut can_free = has_uses;
    macro_rules! alloc_scalar {
        ($vi:expr) => {{
            let Some(disp) = direct_alloc_scalar_freeable(state, &mut alloc, $vi, serial, can_free, cur_bi_u32) else {
                bail!(1);
            };
            disp
        }};
    }
    macro_rules! release_use {
        ($vi:expr) => {{
            if can_free {
                direct_release_use(state, &mut alloc, $vi, cur_bi_u32, serial, &mut rax);
            }
        }};
    }

    macro_rules! alloc_wide {
        ($vi:expr) => {{
            let Some(disp) = direct_alloc_wide(&mut state.vals, &mut alloc, $vi, serial) else {
                bail!(2);
            };
            disp
        }};
    }

    let mut reg_i = 0usize;
    let mut xmm_i = 0usize;
    let mut stack_in_words = 0usize;
    let mut sret_slot = 0i32;
    for (pi_idx, (&param, abi)) in entry_params.iter().zip(&sig.params).enumerate() {
        let pi = param.index();
        if matches!(values.raw[pi].def, ValueDef::Alias(_)) {
            bail!(3);
        }
        let is_sret_param = has_sret && pi_idx == 0;
        buf.ensure_at(out_code, base_len, 32);
        if matches!(abi.ty, Type::F32 | Type::F64) {
            if xmm_i < 8 {
                let disp = alloc_scalar!(pi);
                buf_store_xmm(&mut buf, xmm_i as u8, abi.ty == Type::F64, disp);
                xmm_i += 1;
            } else {
                let in_disp = 16 + 8 * stack_in_words as i32;
                stack_in_words += 1;
                state.vals[pi].set(serial, VK_SLOT, in_disp);
            }
        } else if abi.ty == Type::I128 {
            if reg_i + 2 <= 6 {
                let disp = alloc_wide!(pi);
                buf_store_arg_reg(&mut buf, reg_i, 3, disp);
                buf_store_arg_reg(&mut buf, reg_i + 1, 3, disp + 8);
                reg_i += 2;
            } else {
                stack_in_words = stack_in_words.next_multiple_of(2);
                let in_disp = 16 + 8 * stack_in_words as i32;
                stack_in_words += 2;
                state.vals[pi].set(serial, VK_WIDE, in_disp);
            }
        } else if reg_i < 6 {
            let disp = alloc_scalar!(pi);
            if is_sret_param {
                sret_slot = disp;
            }
            let pw = if matches!(abi.ty, Type::I8 | Type::I16 | Type::I32) { 2 } else { 3 };
            buf_store_arg_reg(&mut buf, reg_i, pw, disp);
            reg_i += 1;
        } else {
            let in_disp = 16 + 8 * stack_in_words as i32;
            stack_in_words += 1;
            state.vals[pi].set(serial, VK_SLOT, in_disp);
            if is_sret_param {
                sret_slot = in_disp;
            }
        }
    }

    let mut max_outgoing = 0usize;
    for (position, &block) in layout.iter().enumerate() {
        let bi = block.index();
        cur_bi_u32 = bi as u32;
        if multi_block {
            state.block_seen[bi] = serial;
            state.block_off[bi] = buf.len() as u32;
            if position > 0 {
                if can_free && state.block_fwd[bi] != serial {
                    can_free = false;
                    alloc.local_free_mask = 0;
                }
                for &param in &body.blocks.raw[bi].params {
                    let pi = param.index();
                    if matches!(values.raw[pi].def, ValueDef::Alias(_)) {
                        bail!(4);
                    }
                    if !state.vals[pi].matches(serial) {
                        let pty = values.raw[pi].ty;
                        if pty == Type::I128 {
                            let Some(disp) = alloc.alloc_wide() else {
                                bail!(2);
                            };
                            state.vals[pi].set(serial, VK_WIDE | KF_PINNED, disp);
                        } else if direct_width(pty).is_some() {
                            let Some(disp) = alloc.alloc_slot() else {
                                bail!(1);
                            };
                            state.vals[pi].set(serial, VK_SLOT | KF_PINNED, disp);
                        } else {
                            bail!(5);
                        }
                    }
                }
            }
        }
        let next_blk = layout.get(position + 1).copied();
        let insts = body.blocks.raw[bi].insts.as_slice();
        rax = 0;
        let mut flags: u8 = 0xff;
        let mut rcx_zero = false;

        buf.ensure_at(out_code, base_len, insts.len().saturating_mul(52).saturating_add(160));
        for (idx, &inst) in insts.iter().enumerate() {
            let ii = inst.index();
            let inst_data = unsafe { *insts_data.raw.get_unchecked(ii) };
            'emit: {
                match inst_data {
                    InstData::Iconst { ty, imm } => {
                        let ri = unsafe { pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize).index() };
                        if ty == Type::I128 {
                            let lo = imm as i64;
                            let hi = (imm >> 64) as i64;
                            let dst = alloc_wide!(ri);
                            if lo == 0 && flags == 0xff {
                                buf_zero_store(&mut buf, false, 0, 3, dst, rcx_zero);
                                rcx_zero = true;
                            } else {
                                buf_const_store64(&mut buf, false, 0, lo, dst);
                            }
                            if hi == 0 && flags == 0xff {
                                buf_zero_store(&mut buf, false, 0, 3, dst + 8, rcx_zero);
                                rcx_zero = true;
                            } else {
                                buf_const_store64(&mut buf, false, 0, hi, dst + 8);
                            }
                            if i32::try_from(lo).is_err() || i32::try_from(hi).is_err() || rax == dst || rax == dst + 8 {
                                rax = 0;
                            }
                        } else if direct_width(ty).is_some() {
                            if state.vals[ri].is_pinned(serial) {
                                let dst = state.vals[ri].slot;
                                let v = signed_bits_fast(ty, imm as u64);
                                buf_const_store64(&mut buf, false, 0, v, dst);
                                if i32::try_from(v).is_err() || rax == dst {
                                    rax = 0;
                                }
                            } else {
                                state.vals[ri].set(serial, VK_CONST, 0);
                                state.val_imm[ri] = signed_bits_fast(ty, imm as u64);
                            }
                        } else {
                            bail!(6);
                        }
                    }
                    InstData::Fconst { ty, bits } => {
                        let ri = unsafe { pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize).index() };
                        if direct_width(ty).is_some() {
                            if state.vals[ri].is_pinned(serial) {
                                let dst = state.vals[ri].slot;
                                let v = signed_bits_fast(ty, bits);
                                buf_const_store64(&mut buf, false, 0, v, dst);
                                if i32::try_from(v).is_err() || rax == dst {
                                    rax = 0;
                                }
                            } else {
                                state.vals[ri].set(serial, VK_CONST, 0);
                                state.val_imm[ri] = signed_bits_fast(ty, bits);
                            }
                        } else {
                            bail!(7);
                        }
                    }
                    InstData::StackAddr { slot, offset } => {
                        let ri = unsafe { pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize).index() };
                        let Some(disp) = state.stack_slots[slot.index()].checked_add(offset) else {
                            bail!(8);
                        };
                        if disp.abs() > 0x1000_0000 {
                            bail!(8);
                        }
                        if state.vals[ri].is_pinned(serial) {
                            let dst = state.vals[ri].slot;
                            buf_stack_addr_store(&mut buf, false, 0, disp, dst);
                            rax = dst;
                        } else {
                            state.vals[ri].set(serial, VK_STACK, disp);
                        }
                    }
                    InstData::DataAddr { data, offset } => {
                        let res = unsafe { *pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize) };
                        let ri = res.index();
                        let keep = direct_next_consumes_rax(module, body, sig, state, serial, insts, idx, res, has_uses);
                        let dst = if keep {
                            state.vals[ri].set(serial, VK_SLOT, 1);
                            1
                        } else {
                            alloc_scalar!(ri)
                        };
                        let local = module.datas[data].linkage == Linkage::Local;
                        buf_symbol_addr(
                            &mut buf,
                            relocs,
                            false,
                            0,
                            local,
                            nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Data(data)),
                            i64::from(offset),
                            dst,
                            keep,
                        );
                        rax = dst;
                        flags = 0xff;
                        rcx_zero = false;
                    }
                    InstData::FuncAddr { func: target_func } => {
                        let res = unsafe { *pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize) };
                        let ri = res.index();
                        let keep = direct_next_consumes_rax(module, body, sig, state, serial, insts, idx, res, has_uses);
                        let dst = if keep {
                            state.vals[ri].set(serial, VK_SLOT, 1);
                            1
                        } else {
                            alloc_scalar!(ri)
                        };
                        let local = module.funcs[target_func].linkage == Linkage::Local;
                        buf_symbol_addr(
                            &mut buf,
                            relocs,
                            false,
                            0,
                            local,
                            nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Func(target_func)),
                            0,
                            dst,
                            keep,
                        );
                        rax = dst;
                        flags = 0xff;
                        rcx_zero = false;
                    }
                    InstData::Load { ty, addr, .. } | InstData::AtomicLoad { ty, addr, .. } => {
                        let offset = match inst_data {
                            InstData::Load { offset, .. } => offset,
                            _ => 0,
                        };
                        let Some(ai) = direct_resolve(body, state, &mut alloc, addr) else {
                            bail!(9);
                        };
                        let res = unsafe { *pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize) };
                        let ri = res.index();
                        let dva = unsafe { *state.vals.get_unchecked(ai) };
                        if ty == Type::I128 {
                            if matches!(inst_data, InstData::AtomicLoad { .. }) {
                                bail!(10);
                            }
                            let dst = alloc_wide!(ri);
                            if dva.kind_only() == VK_STACK && offset.abs() <= 0x1000_0000 {
                                buf_copy128(&mut buf, false, 0, dva.slot + offset, dst);
                            } else {
                                let base_slot = direct_materialize(
                                    &mut buf,
                                    dva.kind_only(),
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let in_rax = rax == base_slot;
                                buf_load128_base(&mut buf, false, 0, base_slot, offset, dst, in_rax);
                                if !in_rax {
                                    rcx_zero = false;
                                }
                            }
                            if rax == dst {
                                rax = 0;
                            }
                            release_use!(ai);
                        } else if let Some(w) = direct_width(ty) {
                            if dva.kind_only() == VK_STACK && offset.abs() <= 0x1000_0000 {
                                let stack_disp = dva.slot + offset;
                                if matches!(inst_data, InstData::Load { .. })
                                    && has_uses
                                    && stack_disp < 0
                                    && rax != stack_disp
                                    && state.use_cnt[ri] == 1
                                    && !state.vals[ri].is_pinned(serial)
                                    && direct_next_forwards_stack_load(body, state, serial, insts, idx, res)
                                {
                                    state.vals[ri].set(serial, VK_SLOT, stack_disp);
                                    release_use!(ai);
                                    break 'emit;
                                }
                            }
                            let keep = direct_next_consumes_rax(module, body, sig, state, serial, insts, idx, res, has_uses);
                            let dst = if keep {
                                state.vals[ri].set(serial, VK_SLOT, 1);
                                1
                            } else {
                                alloc_scalar!(ri)
                            };
                            if dva.kind_only() == VK_STACK && offset.abs() <= 0x1000_0000 {
                                buf_load_slot(&mut buf, false, 0, w, dva.slot + offset, dst, keep);
                            } else {
                                let base_slot = direct_materialize(
                                    &mut buf,
                                    dva.kind_only(),
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                buf_load_base(&mut buf, false, 0, w, base_slot, offset, dst, rax == base_slot, keep);
                            }
                            rax = dst;
                            flags = 0xff;
                            rcx_zero = false;
                            release_use!(ai);
                        } else {
                            bail!(10);
                        }
                    }
                    InstData::Fence { order } => {
                        if order == AtomicOrdering::SeqCst {
                            buf.as_fast_mut().put3(0x0f, 0xae, 0xf0);
                        }
                    }
                    InstData::Store { args, .. } | InstData::AtomicStore { args, .. } => {
                        let (offset, seq_cst) = match inst_data {
                            InstData::Store { offset, .. } => (offset, false),
                            InstData::AtomicStore { order, .. } => (0, order == AtomicOrdering::SeqCst),
                            _ => unreachable!(),
                        };
                        let Some(vi) = direct_resolve(body, state, &mut alloc, args[0]) else {
                            bail!(11);
                        };
                        let Some(ai) = direct_resolve(body, state, &mut alloc, args[1]) else {
                            bail!(11);
                        };
                        let val_ty = unsafe { values.raw.get_unchecked(vi).ty };
                        let dvv = unsafe { *state.vals.get_unchecked(vi) };
                        let dva = unsafe { *state.vals.get_unchecked(ai) };
                        if val_ty == Type::I128 {
                            if matches!(inst_data, InstData::AtomicStore { .. }) || dvv.kind_only() != VK_WIDE {
                                bail!(12);
                            }
                            let val_slot = dvv.slot;
                            if dva.kind_only() == VK_STACK && offset.abs() <= 0x1000_0000 {
                                buf_copy128(&mut buf, false, 0, val_slot, dva.slot + offset);
                            } else {
                                let base_slot = direct_materialize(
                                    &mut buf,
                                    dva.kind_only(),
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let in_rax = rax == base_slot;
                                buf_store128_base(&mut buf, false, 0, base_slot, offset, val_slot, in_rax);
                                if !in_rax {
                                    rcx_zero = false;
                                }
                            }
                        } else if let Some(w) = direct_width(val_ty) {
                            let stack_disp = (dva.kind_only() == VK_STACK && offset.abs() <= 0x1000_0000).then(|| dva.slot + offset);
                            let val_imm = if dvv.kind_only() == VK_CONST {
                                i32::try_from(state.val_imm[vi]).ok()
                            } else {
                                None
                            };
                            match (stack_disp, val_imm) {
                                (Some(disp), Some(imm)) => {
                                    if imm == 0 && flags == 0xff && w >= 2 {
                                        buf_zero_store(&mut buf, false, 0, w, disp, rcx_zero);
                                        rcx_zero = true;
                                    } else {
                                        buf_store_slot_imm(&mut buf, false, 0, w, disp, i64::from(imm));
                                    }
                                    if rax != 0 && (rax - disp).abs() < 8 {
                                        rax = 0;
                                    }
                                }
                                (Some(disp), None) => {
                                    let val_slot = direct_materialize(
                                        &mut buf,
                                        dvv.kind_only(),
                                        dvv.slot,
                                        state.val_imm[vi],
                                        scratch0,
                                        &mut rax,
                                        &mut flags,
                                        &mut rcx_zero,
                                    );
                                    let in_rax = rax == val_slot;
                                    buf_store_slot(&mut buf, false, 0, w, disp, val_slot, in_rax);
                                    rax = if val_slot == 1 || (w < 3 && (val_slot - disp).abs() < 8) {
                                        0
                                    } else {
                                        val_slot
                                    };
                                    flags = 0xff;
                                    rcx_zero = false;
                                }
                                (None, Some(imm)) => {
                                    let base_slot = direct_materialize(
                                        &mut buf,
                                        dva.kind_only(),
                                        dva.slot,
                                        state.val_imm[ai],
                                        scratch0,
                                        &mut rax,
                                        &mut flags,
                                        &mut rcx_zero,
                                    );
                                    let in_rax = rax == base_slot;
                                    if imm == 0 && flags == 0xff && w >= 2 {
                                        buf_zero_store_base(&mut buf, false, 0, w, base_slot, offset, in_rax, rcx_zero);
                                        rcx_zero = true;
                                    } else {
                                        buf_store_base_imm(&mut buf, false, 0, w, base_slot, offset, i64::from(imm), in_rax);
                                        rcx_zero = false;
                                    }
                                    rax = base_slot;
                                    flags = 0xff;
                                }
                                (None, None) => {
                                    let val_slot = direct_materialize(
                                        &mut buf,
                                        dvv.kind_only(),
                                        dvv.slot,
                                        state.val_imm[vi],
                                        scratch0,
                                        &mut rax,
                                        &mut flags,
                                        &mut rcx_zero,
                                    );
                                    let base_slot = direct_materialize(
                                        &mut buf,
                                        dva.kind_only(),
                                        dva.slot,
                                        state.val_imm[ai],
                                        scratch1,
                                        &mut rax,
                                        &mut flags,
                                        &mut rcx_zero,
                                    );
                                    if rax == base_slot && base_slot != val_slot {
                                        buf_store_base_rax(&mut buf, false, 0, w, val_slot, offset);
                                        rcx_zero = false;
                                    } else {
                                        let in_rax = rax == val_slot;
                                        buf_store_base(&mut buf, false, 0, w, base_slot, offset, val_slot, in_rax);
                                        rax = if val_slot == 1 { 0 } else { val_slot };
                                        flags = 0xff;
                                        rcx_zero = false;
                                    }
                                }
                            }
                            if seq_cst {
                                buf.as_fast_mut().put3(0x0f, 0xae, 0xf0);
                            }
                            release_use!(vi);
                            release_use!(ai);
                        } else {
                            bail!(13);
                        }
                    }
                    InstData::Binary { op, args: [a, b] } => {
                        let Some(ai) = direct_resolve(body, state, &mut alloc, a) else {
                            bail!(14);
                        };
                        let Some(bi_v) = direct_resolve(body, state, &mut alloc, b) else {
                            bail!(14);
                        };
                        let ty = unsafe { values.raw.get_unchecked(ai).ty };
                        let ri = unsafe { pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize).index() };
                        if matches!(ty, Type::I128 | Type::F32 | Type::F64) {
                            let mut regs = DirectRegs { rax, flags, rcx_zero };
                            if !direct_emit_binary_cold(
                                &mut buf, out_code, base_len, relocs, calls, body, state, &mut alloc, serial, op, ty, ai, bi_v, ri,
                                can_free, cur_bi_u32, &mut regs,
                            ) {
                                bail!(15);
                            }
                            rax = regs.rax;
                            flags = regs.flags;
                            rcx_zero = regs.rcx_zero;
                            break 'emit;
                        }
                        if !direct_is_int(ty) {
                            bail!(15);
                        }
                        let dva = unsafe { *state.vals.get_unchecked(ai) };
                        let dvb = unsafe { *state.vals.get_unchecked(bi_v) };
                        let ka = dva.kind_only();
                        let kb = dvb.kind_only();
                        if op == BinaryOp::Iadd && matches!(ty, Type::I64 | Type::Ptr) {
                            let folded = match (ka, kb) {
                                (VK_STACK, VK_CONST) if (-0x1000_0000..=0x1000_0000).contains(&state.val_imm[bi_v]) => {
                                    dva.slot.checked_add(state.val_imm[bi_v] as i32).filter(|s| s.abs() <= 0x1000_0000)
                                }
                                (VK_CONST, VK_STACK) if (-0x1000_0000..=0x1000_0000).contains(&state.val_imm[ai]) => {
                                    dvb.slot.checked_add(state.val_imm[ai] as i32).filter(|s| s.abs() <= 0x1000_0000)
                                }
                                _ => None,
                            };
                            if let Some(disp) = folded
                                && !state.vals[ri].is_pinned(serial)
                            {
                                state.vals[ri].set(serial, VK_STACK, disp);
                                break 'emit;
                            }
                        }
                        if ka == VK_CONST
                            && kb == VK_CONST
                            && !state.vals[ri].is_pinned(serial)
                            && let Some(val) = direct_fold_binary(op, ty, state.val_imm[ai], state.val_imm[bi_v])
                        {
                            state.vals[ri].set(serial, VK_CONST, 0);
                            state.val_imm[ri] = val;
                            break 'emit;
                        }
                        let res = unsafe { *pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize) };
                        let w = direct_width(ty).unwrap();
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
                                let imm_pair = if kb == VK_CONST && i32::try_from(state.val_imm[bi_v]).is_ok() {
                                    Some((ai, dva, state.val_imm[bi_v]))
                                } else if comm && ka == VK_CONST && i32::try_from(state.val_imm[ai]).is_ok() {
                                    Some((bi_v, dvb, state.val_imm[ai]))
                                } else {
                                    None
                                };
                                if let Some((fi, dvf, imm)) = imm_pair {
                                    if (op_idx == 5 || op_idx == 2) && imm == 0 && flags == 0xff {
                                        let dst = alloc_scalar!(ri);
                                        buf_zero_store(&mut buf, false, 0, 3, dst, rcx_zero);
                                        rcx_zero = true;
                                        if rax == dst {
                                            rax = 0;
                                        }
                                        release_use!(ai);
                                        release_use!(bi_v);
                                        break 'emit;
                                    }
                                    let keep = direct_next_consumes_rax(module, body, sig, state, serial, insts, idx, res, has_uses);
                                    let dst = if keep {
                                        state.vals[ri].set(serial, VK_SLOT, 1);
                                        1
                                    } else {
                                        alloc_scalar!(ri)
                                    };
                                    let f_slot = direct_materialize(
                                        &mut buf,
                                        dvf.kind_only(),
                                        dvf.slot,
                                        state.val_imm[fi],
                                        scratch0,
                                        &mut rax,
                                        &mut flags,
                                        &mut rcx_zero,
                                    );
                                    buf_bin_imm(&mut buf, false, 0, op_idx, w == 3, f_slot, dst, imm, rax == f_slot, keep);
                                    rax = dst;
                                } else {
                                    let keep = direct_next_consumes_rax(module, body, sig, state, serial, insts, idx, res, has_uses);
                                    let dst = if keep {
                                        state.vals[ri].set(serial, VK_SLOT, 1);
                                        1
                                    } else {
                                        alloc_scalar!(ri)
                                    };
                                    let mut a_s = direct_materialize(
                                        &mut buf,
                                        ka,
                                        dva.slot,
                                        state.val_imm[ai],
                                        scratch0,
                                        &mut rax,
                                        &mut flags,
                                        &mut rcx_zero,
                                    );
                                    let mut b_s = direct_materialize(
                                        &mut buf,
                                        kb,
                                        dvb.slot,
                                        state.val_imm[bi_v],
                                        scratch1,
                                        &mut rax,
                                        &mut flags,
                                        &mut rcx_zero,
                                    );
                                    if comm && rax == b_s && rax != a_s {
                                        std::mem::swap(&mut a_s, &mut b_s);
                                    }
                                    buf_bin_mem(&mut buf, false, 0, op_idx, w == 3, a_s, b_s, dst, rax == a_s, keep);
                                    rax = dst;
                                }
                                flags = 0xff;
                                rcx_zero = false;
                                release_use!(ai);
                                release_use!(bi_v);
                            }
                            BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr => {
                                let dst = alloc_scalar!(ri);
                                let op_idx = match op {
                                    BinaryOp::Ishl => 0,
                                    BinaryOp::Ushr => 1,
                                    BinaryOp::Sshr => 2,
                                    BinaryOp::Rotl => 3,
                                    _ => 4,
                                };
                                let can_chain = op_idx == 0 || op_idx >= 3 || w >= 2;
                                let a_slot = direct_materialize(
                                    &mut buf,
                                    ka,
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                if kb == VK_CONST {
                                    let amt = ((state.val_imm[bi_v] as u64) & ((8u64 << w) - 1)) as u8;
                                    let in_rax = can_chain && rax == a_slot;
                                    if amt == 0 {
                                        buf_copy_w(&mut buf, w, a_slot, dst, in_rax, false);
                                    } else {
                                        buf_shift_imm(&mut buf, false, 0, op_idx, w, a_slot, dst, amt, in_rax, false);
                                    }
                                } else {
                                    let b_slot = direct_materialize(
                                        &mut buf,
                                        kb,
                                        dvb.slot,
                                        state.val_imm[bi_v],
                                        scratch1,
                                        &mut rax,
                                        &mut flags,
                                        &mut rcx_zero,
                                    );
                                    buf_shift_var(&mut buf, op_idx, w, a_slot, b_slot, dst, can_chain && rax == a_slot);
                                }
                                rax = dst;
                                flags = 0xff;
                                rcx_zero = false;
                                release_use!(ai);
                                release_use!(bi_v);
                            }
                            BinaryOp::Umulhi | BinaryOp::Smulhi => {
                                let dst = alloc_scalar!(ri);
                                let a_slot = direct_materialize(
                                    &mut buf,
                                    ka,
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let b_slot = direct_materialize(
                                    &mut buf,
                                    kb,
                                    dvb.slot,
                                    state.val_imm[bi_v],
                                    scratch1,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                buf_mul_hi(&mut buf, op == BinaryOp::Smulhi, w, a_slot, b_slot, dst, false);
                                rax = dst;
                                flags = 0xff;
                                rcx_zero = false;
                                release_use!(ai);
                                release_use!(bi_v);
                            }
                            BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem => {
                                let dst = alloc_scalar!(ri);
                                let a_slot = direct_materialize(
                                    &mut buf,
                                    ka,
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let b_slot = direct_materialize(
                                    &mut buf,
                                    kb,
                                    dvb.slot,
                                    state.val_imm[bi_v],
                                    scratch1,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let signed = matches!(op, BinaryOp::Sdiv | BinaryOp::Srem);
                                let is_rem = matches!(op, BinaryOp::Urem | BinaryOp::Srem);
                                buf_div_rem(&mut buf, signed, is_rem, w, a_slot, b_slot, dst);
                                rax = if is_rem { 0 } else { dst };
                                flags = 0xff;
                                rcx_zero = false;
                                release_use!(ai);
                                release_use!(bi_v);
                            }
                            _ => bail!(16),
                        }
                    }
                    InstData::Unary {
                        op:
                            op @ (UnaryOp::Ineg
                            | UnaryOp::Bnot
                            | UnaryOp::Bswap
                            | UnaryOp::Clz
                            | UnaryOp::Ctz
                            | UnaryOp::Popcnt
                            | UnaryOp::Fneg
                            | UnaryOp::Fabs
                            | UnaryOp::Sqrt),
                        arg,
                    } => {
                        let mut regs = DirectRegs { rax, flags, rcx_zero };
                        if !direct_emit_unary(
                            &mut buf, out_code, base_len, body, state, &mut alloc, serial, op, arg, ii, can_free, cur_bi_u32, &mut regs,
                        ) {
                            bail!(18);
                        }
                        rax = regs.rax;
                        flags = regs.flags;
                        rcx_zero = regs.rcx_zero;
                    }
                    InstData::Cast { op, to, arg } => {
                        let Some(ai) = direct_resolve(body, state, &mut alloc, arg) else {
                            bail!(19);
                        };
                        let from = unsafe { values.raw.get_unchecked(ai).ty };
                        let ri = unsafe { pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize).index() };
                        let dva = unsafe { *state.vals.get_unchecked(ai) };
                        if dva.kind_only() == VK_CONST
                            && !state.vals[ri].is_pinned(serial)
                            && let Some(val) = direct_fold_cast(op, from, to, state.val_imm[ai])
                        {
                            state.vals[ri].set(serial, VK_CONST, 0);
                            state.val_imm[ri] = val;
                            break 'emit;
                        }
                        match op {
                            _ if from == Type::I128 || to == Type::I128 || matches!(op, CastOp::FtoSSat | CastOp::FtoUSat) => {
                                let mut regs = DirectRegs { rax, flags, rcx_zero };
                                if !direct_emit_cold_cast(
                                    &mut buf, out_code, base_len, relocs, calls, state, &mut alloc, serial, op, from, to, ai, ri, dva,
                                    can_free, cur_bi_u32, &mut regs,
                                ) {
                                    bail!(21);
                                }
                                rax = regs.rax;
                                flags = regs.flags;
                                rcx_zero = regs.rcx_zero;
                            }
                            CastOp::Trunc | CastOp::Bitcast if direct_width(from).is_some() && direct_width(to).is_some() => {
                                if op == CastOp::Bitcast && from.bytes() != to.bytes() {
                                    bail!(21);
                                }
                                if op == CastOp::Bitcast && !state.vals[ri].is_pinned(serial) {
                                    let ka = dva.kind_only();
                                    if ka == VK_STACK {
                                        state.vals[ri].set(serial, VK_STACK, dva.slot);
                                        release_use!(ai);
                                        break 'emit;
                                    }
                                    if ka == VK_SLOT && dva.slot != 1 {
                                        if (dva.tag & KF_PINNED) == 0 {
                                            state.vals[ai].tag &= !KF_FREEABLE;
                                            state.vals[ri].set(serial, VK_SLOT, dva.slot);
                                            break 'emit;
                                        }
                                        let res = unsafe { *pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize) };
                                        if has_uses
                                            && state.use_cnt[ri] == 1
                                            && direct_next_forwards_stack_load(body, state, serial, insts, idx, res)
                                        {
                                            state.vals[ri].set(serial, VK_SLOT, dva.slot);
                                            break 'emit;
                                        }
                                    }
                                }
                                let res = unsafe { *pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize) };
                                let to_w = direct_width(to).unwrap();
                                let s = direct_materialize(
                                    &mut buf,
                                    dva.kind_only(),
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let keep = direct_next_consumes_rax(module, body, sig, state, serial, insts, idx, res, has_uses);
                                let dst = if keep {
                                    state.vals[ri].set(serial, VK_SLOT, 1);
                                    1
                                } else {
                                    alloc_scalar!(ri)
                                };
                                buf_copy_w(&mut buf, to_w, s, dst, rax == s, keep);
                                rax = dst;
                                flags = 0xff;
                                rcx_zero = false;
                                release_use!(ai);
                            }
                            CastOp::Fpromote if from == Type::F32 && to == Type::F64 => {
                                let s = direct_materialize(
                                    &mut buf,
                                    dva.kind_only(),
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let dst = alloc_scalar!(ri);
                                buf_fcvt(&mut buf, true, s, dst);
                                if rax == dst {
                                    rax = 0;
                                }
                            }
                            CastOp::Fdemote if from == Type::F64 && to == Type::F32 => {
                                let s = direct_materialize(
                                    &mut buf,
                                    dva.kind_only(),
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let dst = alloc_scalar!(ri);
                                buf_fcvt(&mut buf, false, s, dst);
                                if rax == dst {
                                    rax = 0;
                                }
                            }
                            CastOp::StoF if direct_is_int(from) && matches!(to, Type::F32 | Type::F64) => {
                                let s = direct_materialize(
                                    &mut buf,
                                    dva.kind_only(),
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let dst = alloc_scalar!(ri);
                                buf_itof(&mut buf, true, direct_width(from).unwrap(), to == Type::F64, s, dst);
                                rax = 0;
                                flags = 0xff;
                                rcx_zero = false;
                            }
                            CastOp::UtoF if direct_is_int(from) && matches!(to, Type::F32 | Type::F64) => {
                                let s = direct_materialize(
                                    &mut buf,
                                    dva.kind_only(),
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let dst = alloc_scalar!(ri);
                                let w = direct_width(from).unwrap();
                                if w < 3 {
                                    buf_itof(&mut buf, false, w, to == Type::F64, s, dst);
                                } else {
                                    buf_utof64(&mut buf, to == Type::F64, s, dst);
                                }
                                rax = 0;
                                flags = 0xff;
                                rcx_zero = false;
                            }
                            CastOp::Zext | CastOp::Sext if direct_is_int(from) && direct_is_int(to) => {
                                let res = unsafe { *pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize) };
                                let w = direct_width(from).unwrap();
                                let to_w = direct_width(to).unwrap();
                                let s = direct_materialize(
                                    &mut buf,
                                    dva.kind_only(),
                                    dva.slot,
                                    state.val_imm[ai],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let keep = direct_next_consumes_rax(module, body, sig, state, serial, insts, idx, res, has_uses);
                                let dst = if keep {
                                    state.vals[ri].set(serial, VK_SLOT, 1);
                                    1
                                } else {
                                    alloc_scalar!(ri)
                                };
                                buf_cast_int_direct(&mut buf, op == CastOp::Sext, w, to_w, s, dst, rax == s, keep);
                                rax = dst;
                                flags = 0xff;
                                rcx_zero = false;
                                release_use!(ai);
                            }
                            _ => bail!(22),
                        }
                    }
                    InstData::Icmp { cond, args: [a, b] } => {
                        let Some(ai) = direct_resolve(body, state, &mut alloc, a) else {
                            bail!(23);
                        };
                        let Some(bi_v) = direct_resolve(body, state, &mut alloc, b) else {
                            bail!(23);
                        };
                        let ty = unsafe { values.raw.get_unchecked(ai).ty };
                        let res = unsafe { *pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize) };
                        let ri = res.index();
                        let dva = unsafe { *state.vals.get_unchecked(ai) };
                        let dvb = unsafe { *state.vals.get_unchecked(bi_v) };
                        if ty == Type::I128 {
                            if dva.kind_only() == VK_WIDE && dvb.kind_only() == VK_WIDE {
                                let dst = alloc_scalar!(ri);
                                if matches!(cond, IntCC::Eq | IntCC::Ne) {
                                    buf_icmp128_eq_ne(&mut buf, cond == IntCC::Ne, dva.slot, dvb.slot, dst);
                                } else {
                                    buf_icmp128_ord(&mut buf, cond, dva.slot, dvb.slot, dst);
                                }
                                rax = dst;
                                flags = 0xff;
                                rcx_zero = false;
                                break 'emit;
                            }
                            bail!(24);
                        }
                        if !direct_is_int(ty) {
                            bail!(24);
                        }
                        let w = direct_width(ty).unwrap();
                        let fused = insts
                            .get(idx + 1)
                            .is_some_and(|&next| matches!(insts_data[next], InstData::Brif { cond: bc, .. } if bc == res));
                        let a_is_c = dva.kind_only() == VK_CONST;
                        let b_is_c = dvb.kind_only() == VK_CONST;
                        let (cond, lhs, dvl, rhs, dvr) = if a_is_c && !b_is_c {
                            (direct_swap_cond(cond), bi_v, dvb, ai, dva)
                        } else {
                            (cond, ai, dva, bi_v, dvb)
                        };
                        let mut cidx = direct_cond_index(cond);
                        let cmp_imm = if dvr.kind_only() == VK_CONST {
                            let imm = state.val_imm[rhs];
                            let signed = (2..6).contains(&cidx);
                            let adj = match (w, signed) {
                                (0, false) => imm & 0xff,
                                (1, false) => imm & 0xffff,
                                _ => imm,
                            };
                            i32::try_from(adj).ok().map(i64::from)
                        } else {
                            None
                        };
                        let flags_only = fused && has_uses && state.use_cnt[ri] == 1 && !state.vals[ri].is_pinned(serial);
                        let keep = !flags_only && direct_next_consumes_rax(module, body, sig, state, serial, insts, idx, res, has_uses);
                        let dst = if flags_only {
                            0
                        } else if keep {
                            state.vals[ri].set(serial, VK_SLOT, 1);
                            1
                        } else {
                            alloc_scalar!(ri)
                        };
                        if let Some(imm) = cmp_imm {
                            let a_slot = direct_materialize(
                                &mut buf,
                                dvl.kind_only(),
                                dvl.slot,
                                state.val_imm[lhs],
                                scratch0,
                                &mut rax,
                                &mut flags,
                                &mut rcx_zero,
                            );
                            buf_icmp_imm_direct(&mut buf, cidx, w, a_slot, dst, imm, rax == a_slot, keep, flags_only);
                            if !flags_only {
                                rax = dst;
                            }
                        } else {
                            let mut a_s = direct_materialize(
                                &mut buf,
                                dvl.kind_only(),
                                dvl.slot,
                                state.val_imm[lhs],
                                scratch0,
                                &mut rax,
                                &mut flags,
                                &mut rcx_zero,
                            );
                            let mut b_s = direct_materialize(
                                &mut buf,
                                dvr.kind_only(),
                                dvr.slot,
                                state.val_imm[rhs],
                                scratch1,
                                &mut rax,
                                &mut flags,
                                &mut rcx_zero,
                            );
                            if rax == b_s && rax != a_s {
                                const SWAP_COND: [usize; 10] = [0, 1, 4, 5, 2, 3, 8, 9, 6, 7];
                                std::mem::swap(&mut a_s, &mut b_s);
                                cidx = SWAP_COND[cidx];
                            }
                            buf_icmp_mem(&mut buf, false, 0, cidx, w, a_s, b_s, dst, rax == a_s, keep, flags_only);
                            rax = if flags_only { 0 } else { dst };
                        }
                        flags = if fused { COND_CODES[cidx] } else { 0xff };
                        rcx_zero = false;
                        release_use!(ai);
                        release_use!(bi_v);
                    }
                    InstData::Fcmp { cond, args: [a, b] } => {
                        let Some(ai) = direct_resolve(body, state, &mut alloc, a) else {
                            bail!(23);
                        };
                        let Some(bi_v) = direct_resolve(body, state, &mut alloc, b) else {
                            bail!(23);
                        };
                        let ty = unsafe { values.raw.get_unchecked(ai).ty };
                        if !matches!(ty, Type::F32 | Type::F64) {
                            bail!(24);
                        }
                        let ri = unsafe { pool.get_unchecked(results_tbl.raw.get_unchecked(ii).start as usize).index() };
                        let dva = unsafe { *state.vals.get_unchecked(ai) };
                        let dvb = unsafe { *state.vals.get_unchecked(bi_v) };
                        let a_s = direct_materialize(
                            &mut buf,
                            dva.kind_only(),
                            dva.slot,
                            state.val_imm[ai],
                            scratch0,
                            &mut rax,
                            &mut flags,
                            &mut rcx_zero,
                        );
                        let b_s = direct_materialize(
                            &mut buf,
                            dvb.kind_only(),
                            dvb.slot,
                            state.val_imm[bi_v],
                            scratch1,
                            &mut rax,
                            &mut flags,
                            &mut rcx_zero,
                        );
                        let dst = alloc_scalar!(ri);
                        buf_fcmp(&mut buf, cond, ty == Type::F64, a_s, b_s, dst, false);
                        rax = dst;
                        flags = 0xff;
                        rcx_zero = false;
                    }
                    InstData::Select { args } => {
                        let mut regs = DirectRegs { rax, flags, rcx_zero };
                        if !direct_emit_select(&mut buf, body, state, &mut alloc, serial, args, ii, can_free, cur_bi_u32, &mut regs) {
                            bail!(25);
                        }
                        rax = regs.rax;
                        flags = regs.flags;
                        rcx_zero = regs.rcx_zero;
                    }
                    InstData::Overflow { op, args } => {
                        let mut regs = DirectRegs { rax, flags, rcx_zero };
                        if !direct_emit_overflow(
                            &mut buf,
                            body,
                            state,
                            &mut alloc,
                            serial,
                            op,
                            args,
                            ii,
                            insts.get(idx + 1).copied(),
                            has_uses,
                            &mut regs,
                        ) {
                            bail!(29);
                        }
                        rax = regs.rax;
                        flags = regs.flags;
                        rcx_zero = regs.rcx_zero;
                    }
                    InstData::Call { .. } | InstData::Invoke { .. } => {
                        let mut regs = DirectRegs { rax, flags, rcx_zero };
                        if !direct_emit_call_or_invoke(
                            &mut buf,
                            out_code,
                            base_len,
                            relocs,
                            calls,
                            pads,
                            module,
                            body,
                            sig,
                            state,
                            &mut alloc,
                            serial,
                            inst,
                            inst_data,
                            insts,
                            idx,
                            next_blk,
                            position,
                            has_uses,
                            can_free,
                            cur_bi_u32,
                            &mut max_outgoing,
                            &mut regs,
                        ) {
                            bail!(43);
                        }
                        rax = regs.rax;
                        flags = regs.flags;
                        rcx_zero = regs.rcx_zero;
                    }
                    InstData::Memcpy { .. } | InstData::Memmove { .. } | InstData::Memset { .. } => {
                        let mut regs = DirectRegs { rax, flags, rcx_zero };
                        if !direct_emit_memop(
                            &mut buf, out_code, base_len, relocs, calls, body, state, &mut alloc, serial, inst_data, &mut regs,
                        ) {
                            bail!(46);
                        }
                        rax = regs.rax;
                        flags = regs.flags;
                        rcx_zero = regs.rcx_zero;
                    }
                    InstData::Jump { dest } => {
                        if !direct_emit_edge(
                            &mut buf,
                            out_code,
                            base_len,
                            state,
                            &mut alloc,
                            body,
                            dest,
                            next_blk,
                            true,
                            position,
                            0,
                            &mut rax,
                            flags,
                            &mut rcx_zero,
                        ) {
                            bail!(50);
                        }
                    }
                    InstData::Brif {
                        cond,
                        then_dest,
                        else_dest,
                    } => {
                        let cc = if flags != 0xff {
                            let c = flags;
                            flags = 0xff;
                            c
                        } else {
                            let Some(ci) = direct_resolve(body, state, &mut alloc, cond) else {
                                bail!(51);
                            };
                            let dvc = unsafe { *state.vals.get_unchecked(ci) };
                            if dvc.kind_only() == VK_CONST {
                                let target = if state.val_imm[ci] != 0 { then_dest } else { else_dest };
                                if !direct_emit_edge(
                                    &mut buf,
                                    out_code,
                                    base_len,
                                    state,
                                    &mut alloc,
                                    body,
                                    target,
                                    next_blk,
                                    true,
                                    position,
                                    0,
                                    &mut rax,
                                    flags,
                                    &mut rcx_zero,
                                ) {
                                    bail!(52);
                                }
                                break 'emit;
                            }
                            let Some(w) = direct_width(values.raw[ci].ty) else {
                                bail!(53);
                            };
                            let cs = direct_materialize(
                                &mut buf,
                                dvc.kind_only(),
                                dvc.slot,
                                state.val_imm[ci],
                                scratch0,
                                &mut rax,
                                &mut flags,
                                &mut rcx_zero,
                            );
                            buf_test_cond(&mut buf, false, 0, w, cs, rax == cs);
                            5u8
                        };
                        let then_args = body.block_call_args(then_dest);
                        let else_args = body.block_call_args(else_dest);
                        let then_blk = body.block_call(then_dest).block;
                        let else_blk = body.block_call(else_dest).block;
                        if multi_block {
                            state.block_fwd[then_blk.index()] = serial;
                            state.block_fwd[else_blk.index()] = serial;
                        }
                        if then_args.is_empty() && else_args.is_empty() {
                            if next_blk == Some(then_blk) {
                                direct_emit_jmp_target(body, &mut buf, state, Some(cc ^ 1), else_blk.index(), position, 0);
                            } else if next_blk == Some(else_blk) {
                                direct_emit_jmp_target(body, &mut buf, state, Some(cc), then_blk.index(), position, 0);
                            } else {
                                direct_emit_jmp_target(body, &mut buf, state, Some(cc), then_blk.index(), position, 5);
                                direct_emit_jmp_target(body, &mut buf, state, None, else_blk.index(), position, 0);
                            }
                        } else if then_args.is_empty() {
                            let else_tail = (else_args.len() as u32).saturating_mul(32).saturating_add(5);
                            direct_emit_jmp_target(body, &mut buf, state, Some(cc), then_blk.index(), position, else_tail);
                            if !direct_emit_edge(
                                &mut buf,
                                out_code,
                                base_len,
                                state,
                                &mut alloc,
                                body,
                                else_dest,
                                next_blk,
                                true,
                                position,
                                0,
                                &mut rax,
                                flags,
                                &mut rcx_zero,
                            ) {
                                bail!(54);
                            }
                        } else if else_args.is_empty() {
                            let then_tail = (then_args.len() as u32).saturating_mul(32).saturating_add(5);
                            direct_emit_jmp_target(body, &mut buf, state, Some(cc ^ 1), else_blk.index(), position, then_tail);
                            if !direct_emit_edge(
                                &mut buf,
                                out_code,
                                base_len,
                                state,
                                &mut alloc,
                                body,
                                then_dest,
                                next_blk,
                                true,
                                position,
                                0,
                                &mut rax,
                                flags,
                                &mut rcx_zero,
                            ) {
                                bail!(55);
                            }
                        } else {
                            buf.as_fast_mut().put2(0x0f, 0x80 + (cc ^ 1));
                            buf.as_fast_mut().put_u32(0);
                            let skip_at = buf.len() as u32 - 4;
                            let skip_idx = state.branches.len();
                            state.branches.push((skip_at, u32::MAX, 1));
                            if !direct_emit_edge(
                                &mut buf,
                                out_code,
                                base_len,
                                state,
                                &mut alloc,
                                body,
                                then_dest,
                                next_blk,
                                false,
                                position,
                                0,
                                &mut rax,
                                flags,
                                &mut rcx_zero,
                            ) {
                                bail!(56);
                            }
                            let else_off = buf.len() as u32;
                            state.branches[skip_idx].1 = else_off | 0x8000_0000;
                            rax = 0;
                            flags = 0xff;
                            rcx_zero = false;
                            if !direct_emit_edge(
                                &mut buf,
                                out_code,
                                base_len,
                                state,
                                &mut alloc,
                                body,
                                else_dest,
                                next_blk,
                                true,
                                position,
                                0,
                                &mut rax,
                                flags,
                                &mut rcx_zero,
                            ) {
                                bail!(57);
                            }
                        }
                    }
                    InstData::Switch { arg, table } => {
                        let mut regs = DirectRegs { rax, flags, rcx_zero };
                        if !direct_emit_switch(
                            &mut buf, out_code, base_len, body, state, &mut alloc, serial, arg, table, next_blk, position, &mut regs,
                        ) {
                            bail!(59);
                        }
                        rax = regs.rax;
                        flags = regs.flags;
                        rcx_zero = regs.rcx_zero;
                    }
                    InstData::Return { args } => {
                        let list = body.list(args);
                        match list {
                            [] => {
                                if has_sret {
                                    buf_ret_slot(&mut buf, false, 0, false, 3, sret_slot);
                                } else {
                                    buf.as_fast_mut().put2(0xc9, 0xc3);
                                }
                            }
                            [v0] => {
                                let Some(vi) = direct_resolve(body, state, &mut alloc, *v0) else {
                                    bail!(61);
                                };
                                let ty = values.raw[vi].ty;
                                let dvv = state.vals[vi];
                                if matches!(ty, Type::F32 | Type::F64) {
                                    let s = direct_materialize(
                                        &mut buf,
                                        dvv.kind_only(),
                                        dvv.slot,
                                        state.val_imm[vi],
                                        scratch0,
                                        &mut rax,
                                        &mut flags,
                                        &mut rcx_zero,
                                    );
                                    buf_load_xmm(&mut buf, 0, ty == Type::F64, s);
                                    buf.as_fast_mut().put2(0xc9, 0xc3);
                                } else if ty == Type::I128 {
                                    if dvv.kind_only() != VK_WIDE {
                                        bail!(61);
                                    }
                                    buf_ret_pair(&mut buf, false, 0, false, 3, dvv.slot, 3, dvv.slot + 8);
                                } else {
                                    let Some(kind) = direct_extend_kind(sig.returns[0].kind, ty) else {
                                        bail!(61);
                                    };
                                    match dvv.kind_only() {
                                        VK_CONST => {
                                            buf_ret_imm(&mut buf, false, direct_extend_const(sig.returns[0].kind, ty, state.val_imm[vi]))
                                        }
                                        VK_STACK => buf_ret_stack_addr(&mut buf, false, 0, false, dvv.slot),
                                        VK_SLOT => {
                                            if rax == dvv.slot && kind == 3 {
                                                buf.as_fast_mut().put2(0xc9, 0xc3);
                                            } else {
                                                buf_ret_slot(&mut buf, false, 0, false, kind, dvv.slot);
                                            }
                                        }
                                        _ => bail!(61),
                                    }
                                }
                            }
                            [v0, v1] => {
                                let Some(i0) = direct_resolve(body, state, &mut alloc, *v0) else {
                                    bail!(61);
                                };
                                let Some(i1) = direct_resolve(body, state, &mut alloc, *v1) else {
                                    bail!(61);
                                };
                                let t0 = values.raw[i0].ty;
                                let t1 = values.raw[i1].ty;
                                let dv0 = state.vals[i0];
                                let dv1 = state.vals[i1];
                                let s0 = direct_materialize(
                                    &mut buf,
                                    dv0.kind_only(),
                                    dv0.slot,
                                    state.val_imm[i0],
                                    scratch0,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let s1 = direct_materialize(
                                    &mut buf,
                                    dv1.kind_only(),
                                    dv1.slot,
                                    state.val_imm[i1],
                                    scratch1,
                                    &mut rax,
                                    &mut flags,
                                    &mut rcx_zero,
                                );
                                let f0 = matches!(t0, Type::F32 | Type::F64);
                                let f1 = matches!(t1, Type::F32 | Type::F64);
                                if !f0 && !f1 {
                                    let Some(k0) = direct_extend_kind(sig.returns[0].kind, t0) else {
                                        bail!(61);
                                    };
                                    let Some(k1) = direct_extend_kind(sig.returns[1].kind, t1) else {
                                        bail!(61);
                                    };
                                    buf_ret_pair(&mut buf, false, 0, false, k0, s0, k1, s1);
                                } else {
                                    let mut xi = 0u8;
                                    if f0 {
                                        buf_load_xmm(&mut buf, xi, t0 == Type::F64, s0);
                                        xi += 1;
                                    } else {
                                        let Some(k0) = direct_extend_kind(sig.returns[0].kind, t0) else {
                                            bail!(61);
                                        };
                                        let c = buf.as_fast_mut();
                                        if k0 <= 3 {
                                            emit_load_plain_mem(c, false, 0, RAX, k0, s0);
                                        } else {
                                            emit_load_signed_mem(c, false, 0, RAX, k0 - 4, s0);
                                        }
                                    }
                                    if f1 {
                                        buf_load_xmm(&mut buf, xi, t1 == Type::F64, s1);
                                    } else {
                                        let Some(k1) = direct_extend_kind(sig.returns[1].kind, t1) else {
                                            bail!(61);
                                        };
                                        let c = buf.as_fast_mut();
                                        if k1 <= 3 {
                                            emit_load_plain_mem(c, false, 0, RAX, k1, s1);
                                        } else {
                                            emit_load_signed_mem(c, false, 0, RAX, k1 - 4, s1);
                                        }
                                    }
                                    buf.as_fast_mut().put2(0xc9, 0xc3);
                                }
                            }
                            _ => bail!(61),
                        }
                        rax = 0;
                        flags = 0xff;
                        rcx_zero = false;
                    }
                    InstData::AtomicRmw { .. } | InstData::AtomicCas { .. } | InstData::TlsAddr { .. } => {
                        let mut regs = DirectRegs { rax, flags, rcx_zero };
                        if !direct_emit_atomic_or_tls(&mut buf, relocs, calls, body, state, &mut alloc, serial, inst_data, ii, &mut regs) {
                            bail!(62);
                        }
                        rax = regs.rax;
                        flags = regs.flags;
                        rcx_zero = regs.rcx_zero;
                    }
                    InstData::Trap | InstData::Unreachable => {
                        buf.as_fast_mut().put2(0x0f, 0x0b);
                        rax = 0;
                        flags = 0xff;
                        rcx_zero = false;
                    }
                    _ => bail!(62),
                }
            }
        }
    }

    buf.sync_at(out_code, base_len);

    let frame_bytes = (alloc.cursor + 8 * max_outgoing as u64).div_ceil(16) * 16;
    let mut pro_old = 0u32;
    let mut pro_new = 0u32;
    if prologue_kind == 0 {
        if frame_bytes > 128 {
            out_code.truncate(base_len);
            relocs.clear();
            calls.clear();
            pads.clear();
            return false;
        }
        if frame_bytes == 128 {
            out_code[base_len + 6] = 0xc4;
            out_code[base_len + 7] = 0x80;
        } else {
            out_code[base_len + 7] = frame_bytes as u8;
        }
    } else if prologue_kind == 1 {
        if frame_bytes >= 4096 {
            out_code.truncate(base_len);
            relocs.clear();
            calls.clear();
            pads.clear();
            return false;
        }
        if frame_bytes <= 128 {
            pro_old = 11;
            pro_new = 8;
        } else {
            out_code[base_len + 7..base_len + 11].copy_from_slice(&(frame_bytes as u32).to_le_bytes());
        }
    } else {
        if frame_bytes > (1u64 << 30) {
            out_code.truncate(base_len);
            relocs.clear();
            calls.clear();
            pads.clear();
            return false;
        }
        if frame_bytes < 4096 {
            pro_old = 46;
            pro_new = if frame_bytes <= 128 { 8 } else { 11 };
        } else {
            let pages = frame_bytes / 4096;
            let rem = (frame_bytes % 4096) as u32;
            let span = -((pages * 4096) as i32);
            out_code[base_len + 8..base_len + 12].copy_from_slice(&span.to_le_bytes());
            out_code[base_len + 37..base_len + 41].copy_from_slice(&rem.to_le_bytes());
        }
    }

    if !direct_compact_code(
        out_code,
        base_len,
        relocs,
        calls,
        layout,
        state,
        serial,
        pro_old,
        pro_new,
        frame_bytes,
    ) {
        out_code.truncate(base_len);
        relocs.clear();
        calls.clear();
        pads.clear();
        return false;
    }

    if multi_block && !pads.is_empty() {
        let mut pbuf = DebugBuf::open_at(out_code, base_len, pads.len().saturating_mul(24) + 32);
        for pad_idx in 0..pads.len() {
            let call = pads[pad_idx].1;
            let target = body.block_call(call).block;
            let ti = target.index();
            if state.block_seen[ti] != serial {
                pbuf.sync_at(out_code, base_len);
                out_code.truncate(base_len);
                relocs.clear();
                calls.clear();
                pads.clear();
                return false;
            }
            let exc = body.blocks.raw[ti].params[0].index();
            if !state.vals[exc].matches(serial) || state.vals[exc].kind_only() != VK_SLOT {
                pbuf.sync_at(out_code, base_len);
                out_code.truncate(base_len);
                relocs.clear();
                calls.clear();
                pads.clear();
                return false;
            }
            pbuf.ensure_at(out_code, base_len, 32);
            pads[pad_idx].0 = pbuf.len() as u32;
            buf_spill_rax(&mut pbuf, false, 0, state.vals[exc].slot);
            let rel = state.block_off[ti] as i64 - (pbuf.len() as i64 + 2);
            if let Ok(rel8) = i8::try_from(rel) {
                pbuf.as_fast_mut().put2(0xeb, rel8 as u8);
            } else {
                pbuf.push(0xe9);
                let at = pbuf.len() as u32;
                let rel32 = (state.block_off[ti] as i64 - (at as i64 + 4)) as i32;
                pbuf.as_fast_mut().put_u32(rel32 as u32);
            }
        }
        pbuf.sync_at(out_code, base_len);
    }

    true
}
