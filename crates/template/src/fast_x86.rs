use nanorust_ir::{BinaryOp, Body, CallConv, CastOp, InstData, ParamKind, Signature, Type, UnaryOp, ValueDef};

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

#[inline(always)]
fn push_rex(code: &mut Vec<u8>, is64: bool, reg: u8, rm: u8) {
    let bits = (u8::from(is64) << 3) | (((reg >> 3) & 1) << 2) | ((rm >> 3) & 1);
    if bits != 0 {
        code.push(0x40 | bits);
    }
}

#[inline(always)]
fn push_base_disp(code: &mut Vec<u8>, use_rsp: bool, reg: u8, disp: i32) {
    let r = (reg & 7) << 3;
    if (-128..=127).contains(&disp) {
        if use_rsp {
            code.extend_from_slice(&[0x44 | r, 0x24, disp as i8 as u8]);
        } else {
            code.extend_from_slice(&[0x45 | r, disp as i8 as u8]);
        }
    } else {
        let d = disp.to_le_bytes();
        if use_rsp {
            code.extend_from_slice(&[0x84 | r, 0x24, d[0], d[1], d[2], d[3]]);
        } else {
            code.extend_from_slice(&[0x85 | r, d[0], d[1], d[2], d[3]]);
        }
    }
}

#[inline(always)]
fn emit_load_plain_mem(code: &mut Vec<u8>, use_rsp: bool, dst: u8, width: usize, disp: i32) {
    match width {
        0 => {
            push_rex(code, false, dst, 0);
            code.extend_from_slice(&[0x0f, 0xb6]);
            push_base_disp(code, use_rsp, dst, disp);
        }
        1 => {
            push_rex(code, false, dst, 0);
            code.extend_from_slice(&[0x0f, 0xb7]);
            push_base_disp(code, use_rsp, dst, disp);
        }
        2 => {
            push_rex(code, false, dst, 0);
            code.push(0x8b);
            push_base_disp(code, use_rsp, dst, disp);
        }
        _ => {
            push_rex(code, true, dst, 0);
            code.push(0x8b);
            push_base_disp(code, use_rsp, dst, disp);
        }
    }
}

const COND_CODES: [u8; 10] = [0x04, 0x05, 0x0c, 0x0e, 0x0f, 0x0d, 0x02, 0x06, 0x07, 0x03];
const ALU_RM_OPS: [u8; 5] = [0x03, 0x2b, 0x23, 0x0b, 0x33];
const ALU_RAX_IMM32_OPS: [u8; 5] = [0x05, 0x2d, 0x25, 0x0d, 0x35];
const SHIFT_EXTS: [u8; 3] = [4, 5, 7];

#[inline(always)]
fn push_reg_disp(code: &mut Vec<u8>, base: u8, reg: u8, disp: i32) {
    let b = base & 7;
    let r = (reg & 7) << 3;
    if disp == 0 && b != 5 {
        code.push(r | b);
        if b == 4 {
            code.push(0x24);
        }
    } else if (-128..=127).contains(&disp) {
        code.push(0x40 | r | b);
        if b == 4 {
            code.push(0x24);
        }
        code.push(disp as i8 as u8);
    } else {
        code.push(0x80 | r | b);
        if b == 4 {
            code.push(0x24);
        }
        code.extend_from_slice(&disp.to_le_bytes());
    }
}

#[inline(always)]
fn emit_load_plain_base(code: &mut Vec<u8>, base: u8, dst: u8, width: usize, disp: i32) {
    match width {
        0 => {
            push_rex(code, false, dst, base);
            code.extend_from_slice(&[0x0f, 0xb6]);
        }
        1 => {
            push_rex(code, false, dst, base);
            code.extend_from_slice(&[0x0f, 0xb7]);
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
fn emit_load_signed_mem(code: &mut Vec<u8>, use_rsp: bool, dst: u8, width: usize, disp: i32) {
    match width {
        0 => {
            push_rex(code, true, dst, 0);
            code.extend_from_slice(&[0x0f, 0xbe]);
        }
        1 => {
            push_rex(code, true, dst, 0);
            code.extend_from_slice(&[0x0f, 0xbf]);
        }
        2 => {
            push_rex(code, true, dst, 0);
            code.push(0x63);
        }
        _ => {
            push_rex(code, true, dst, 0);
            code.push(0x8b);
        }
    }
    push_base_disp(code, use_rsp, dst, disp);
}

#[inline(always)]
fn emit_store_base(code: &mut Vec<u8>, base: u8, width: usize, src: u8, disp: i32) {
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
fn emit_store_mem(code: &mut Vec<u8>, use_rsp: bool, width: usize, src: u8, disp: i32) {
    let base = if use_rsp { 4 } else { 5 };
    emit_store_base(code, base, width, src, disp);
}

#[inline(always)]
fn emit_store_imm_base(code: &mut Vec<u8>, base: u8, width: usize, disp: i32, imm: i64) {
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
            code.extend_from_slice(&(imm as u16).to_le_bytes());
        }
        2 => {
            push_rex(code, false, 0, base);
            code.push(0xc7);
            push_reg_disp(code, base, 0, disp);
            code.extend_from_slice(&(imm as i32).to_le_bytes());
        }
        _ => {
            push_rex(code, true, 0, base);
            code.push(0xc7);
            push_reg_disp(code, base, 0, disp);
            code.extend_from_slice(&(imm as i32).to_le_bytes());
        }
    }
}

#[inline(always)]
fn emit_store64_mem(code: &mut Vec<u8>, use_rsp: bool, src: u8, disp: i32) {
    push_rex(code, true, src, 0);
    code.push(0x89);
    push_base_disp(code, use_rsp, src, disp);
}

#[inline(always)]
fn emit_mov64_rr(code: &mut Vec<u8>, dst: u8, src: u8) {
    push_rex(code, true, src, dst);
    code.extend_from_slice(&[0x89, 0xc0 | ((src & 7) << 3) | (dst & 7)]);
}

#[inline(always)]
fn emit_mov_imm_kind(code: &mut Vec<u8>, dst: u8, kind: usize, imm: i64) {
    match kind {
        0 => {
            if dst >= 8 {
                code.push(0x45);
            }
            let d = dst & 7;
            code.extend_from_slice(&[0x31, 0xc0 | (d << 3) | d]);
        }
        1 => {
            if dst >= 8 {
                code.push(0x41);
            }
            code.push(0xb8 | (dst & 7));
            code.extend_from_slice(&(imm as u32).to_le_bytes());
        }
        2 => {
            push_rex(code, true, 0, dst);
            code.extend_from_slice(&[0xc7, 0xc0 | (dst & 7)]);
            code.extend_from_slice(&(imm as i32).to_le_bytes());
        }
        _ => {
            push_rex(code, true, 0, dst);
            code.push(0xb8 | (dst & 7));
            code.extend_from_slice(&imm.to_le_bytes());
        }
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_emit_hot_shape(
    code: &mut Vec<u8>,
    relocs: &mut Vec<nanorust_x86_64::CodeReloc>,
    use_rsp: bool,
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
    match shape {
        Shape::Prologue => {
            code.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0, 0, 0, 0]);
            true
        }
        Shape::Epilogue => {
            code.extend_from_slice(&[0x48, 0x89, 0xec, 0x5d, 0xc3]);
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
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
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
        Shape::ArgLoad if b <= 3 => {
            let dst = if a < ARG_REGS.len() { ARG_REGS[a] } else { RAX };
            emit_load_plain_mem(code, use_rsp, dst, b, disps[0]);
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
            emit_store64_mem(code, use_rsp, src, disps[2]);
            true
        }
        Shape::LoadRax if b <= 3 => {
            emit_load_plain_mem(code, use_rsp, RAX, b, disps[0]);
            true
        }
        Shape::LoadRaxFromReg if a < ALL_HW_REGS.len() => {
            emit_mov64_rr(code, RAX, ALL_HW_REGS[a]);
            true
        }
        Shape::RetSlot if a <= 3 => {
            emit_load_plain_mem(code, use_rsp, RAX, a, disps[0]);
            if b != 0 {
                code.push(0xc3);
            } else {
                code.extend_from_slice(&[0x48, 0x89, 0xec, 0x5d, 0xc3]);
            }
            true
        }
        Shape::RetImm => {
            emit_mov_imm_kind(code, RAX, a, imm);
            if b != 0 {
                code.push(0xc3);
            } else {
                code.extend_from_slice(&[0x48, 0x89, 0xec, 0x5d, 0xc3]);
            }
            true
        }
        Shape::RetReg if a < ALL_HW_REGS.len() => {
            emit_mov64_rr(code, RAX, ALL_HW_REGS[a]);
            if b != 0 {
                code.push(0xc3);
            } else {
                code.extend_from_slice(&[0x48, 0x89, 0xec, 0x5d, 0xc3]);
            }
            true
        }
        Shape::Copy => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, RAX, 3, disps[0]);
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
            }
            true
        }
        Shape::BinImm8 if a < 5 && b <= 1 => {
            let is64 = b != 0;
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, RAX, if is64 { 3 } else { 2 }, disps[0]);
            }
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
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
            }
            true
        }
        Shape::Bin if a < 5 && b <= 1 => {
            let is64 = b != 0;
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, RAX, if is64 { 3 } else { 2 }, disps[0]);
            }
            if is64 {
                code.push(0x48);
            }
            code.push(ALU_RM_OPS[a]);
            push_base_disp(code, use_rsp, RAX, disps[1]);
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
            }
            true
        }
        Shape::BinImm if a < 5 && b <= 1 => {
            let is64 = b != 0;
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, RAX, if is64 { 3 } else { 2 }, disps[0]);
            }
            if is64 {
                code.push(0x48);
            }
            code.push(ALU_RAX_IMM32_OPS[a]);
            code.extend_from_slice(&(imm as i32).to_le_bytes());
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
            }
            true
        }
        Shape::ShiftImm if a < 3 && b <= 3 => {
            if !(a == 0 || b >= 2) || variant & IN_RAX == 0 {
                if a == 2 && b < 2 {
                    emit_load_signed_mem(code, use_rsp, RAX, b, disps[0]);
                } else {
                    emit_load_plain_mem(code, use_rsp, RAX, b, disps[0]);
                }
            }
            let modrm = 0xc0 | (SHIFT_EXTS[a] << 3);
            if b == 3 {
                code.push(0x48);
            }
            let amt = imm as u8;
            if amt == 1 {
                code.extend_from_slice(&[0xd1, modrm]);
            } else {
                code.extend_from_slice(&[0xc1, modrm, amt]);
            }
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
            }
            true
        }
        Shape::Const32 => {
            code.extend_from_slice(&[0x48, 0xc7]);
            push_base_disp(code, use_rsp, 0, disps[2]);
            code.extend_from_slice(&(imm as i32).to_le_bytes());
            true
        }
        Shape::Const64 if a <= 1 => {
            let reg = if a == 0 { RAX } else { RCX };
            code.extend_from_slice(&[0x48, 0xb8 | reg]);
            code.extend_from_slice(&imm.to_le_bytes());
            if a != 0 || variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, reg, disps[2]);
            }
            true
        }
        Shape::StackAddr => {
            code.extend_from_slice(&[0x48, 0x8d]);
            push_base_disp(code, use_rsp, RAX, disps[0]);
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
            }
            true
        }
        Shape::ArgStackAddr => {
            let dst = if a < ARG_REGS.len() { ARG_REGS[a] } else { RAX };
            push_rex(code, true, dst, 0);
            code.push(0x8d);
            push_base_disp(code, use_rsp, dst, disps[0]);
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
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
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
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
            }
            true
        }
        Shape::LoadSlot | Shape::Zext if b <= 3 => {
            emit_load_plain_mem(code, use_rsp, RAX, b, disps[0]);
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
            }
            true
        }
        Shape::Sext if b <= 3 => {
            emit_load_signed_mem(code, use_rsp, RAX, b, disps[0]);
            if variant & KEEP == 0 {
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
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
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
            }
            true
        }
        Shape::Load if b <= 3 => {
            if a < 2 {
                if variant & IN_RAX == 0 {
                    emit_load_plain_mem(code, use_rsp, RAX, 3, disps[0]);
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
                emit_store64_mem(code, use_rsp, RAX, disps[2]);
            }
            true
        }
        Shape::StoreSlot if b <= 3 => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, RAX, 3, disps[1]);
            }
            emit_store_mem(code, use_rsp, b, RAX, disps[0]);
            true
        }
        Shape::Store if b <= 3 => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, RAX, 3, disps[1]);
            }
            if a < 2 {
                emit_load_plain_mem(code, use_rsp, RCX, 3, disps[0]);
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
            emit_store_imm_base(code, if use_rsp { 4 } else { 5 }, b, disps[0], imm);
            true
        }
        Shape::StoreImm if b <= 3 => {
            if a < 2 {
                if variant & IN_RAX == 0 {
                    emit_load_plain_mem(code, use_rsp, RAX, 3, disps[0]);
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
                emit_load_plain_mem(code, use_rsp, RAX, 3, disps[0]);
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
                    push_base_disp(code, use_rsp, 7, disps[0]);
                    code.push(0);
                }
                1 => {
                    code.extend_from_slice(&[0x66, 0x83]);
                    push_base_disp(code, use_rsp, 7, disps[0]);
                    code.push(0);
                }
                2 => {
                    code.push(0x83);
                    push_base_disp(code, use_rsp, 7, disps[0]);
                    code.push(0);
                }
                _ => {
                    code.extend_from_slice(&[0x48, 0x83]);
                    push_base_disp(code, use_rsp, 7, disps[0]);
                    code.push(0);
                }
            }
            true
        }
        Shape::Icmp | Shape::IcmpFlags if a < 10 && b <= 3 => {
            if variant & IN_RAX == 0 {
                emit_load_plain_mem(code, use_rsp, RAX, 3, disps[0]);
            }
            match b {
                0 => code.push(0x3a),
                1 => code.extend_from_slice(&[0x66, 0x3b]),
                2 => code.push(0x3b),
                _ => code.extend_from_slice(&[0x48, 0x3b]),
            }
            push_base_disp(code, use_rsp, RAX, disps[1]);
            if shape == Shape::Icmp {
                code.extend_from_slice(&[0x0f, 0x90 | COND_CODES[a], 0xc0]);
                if variant & KEEP == 0 {
                    emit_store64_mem(code, use_rsp, RAX, disps[2]);
                }
            }
            true
        }
        Shape::IcmpImm8 | Shape::IcmpImmFlags8 if a < 10 && b <= 3 => {
            let signed = (2..6).contains(&a);
            if b < 2 || variant & IN_RAX == 0 {
                if b < 2 && signed {
                    emit_load_signed_mem(code, use_rsp, RAX, b, disps[0]);
                } else {
                    emit_load_plain_mem(code, use_rsp, RAX, b, disps[0]);
                }
            }
            if b == 3 {
                code.extend_from_slice(&[0x48, 0x83, 0xf8, imm as i8 as u8]);
            } else {
                code.extend_from_slice(&[0x83, 0xf8, imm as i8 as u8]);
            }
            if shape == Shape::IcmpImm8 {
                code.extend_from_slice(&[0x0f, 0x90 | COND_CODES[a], 0xc0]);
                if variant & KEEP == 0 {
                    emit_store64_mem(code, use_rsp, RAX, disps[2]);
                }
            }
            true
        }
        Shape::IcmpImm | Shape::IcmpImmFlags if a < 10 && b <= 3 => {
            let signed = (2..6).contains(&a);
            if b < 2 || variant & IN_RAX == 0 {
                if b < 2 && signed {
                    emit_load_signed_mem(code, use_rsp, RAX, b, disps[0]);
                } else {
                    emit_load_plain_mem(code, use_rsp, RAX, b, disps[0]);
                }
            }
            if b == 3 {
                code.extend_from_slice(&[0x48, 0x3d]);
            } else {
                code.push(0x3d);
            }
            code.extend_from_slice(&(imm as i32).to_le_bytes());
            if shape == Shape::IcmpImm {
                code.extend_from_slice(&[0x0f, 0x90 | COND_CODES[a], 0xc0]);
                if variant & KEEP == 0 {
                    emit_store64_mem(code, use_rsp, RAX, disps[2]);
                }
            }
            true
        }
        Shape::RspStore => {
            emit_store64_mem(code, true, RAX, disps[2]);
            true
        }
        Shape::RspStoreImm => {
            code.extend_from_slice(&[0x48, 0xc7]);
            push_base_disp(code, true, 0, disps[2]);
            code.extend_from_slice(&(imm as i32).to_le_bytes());
            true
        }
        Shape::Trap => {
            code.extend_from_slice(&[0x0f, 0x0b]);
            true
        }
        _ => false,
    }
}
