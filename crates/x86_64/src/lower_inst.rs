use crate::inst::{AluOp, BitCountOp, ShiftOp, UnaryOp as XUnary};
use crate::lower::{
    ArgLoc, Lower, Lowered, Vals, call_clobbers, classify_params_into, classify_returns, int_cond, int_width, op_width, precision,
    swap_int_cond, unsupported,
};
use crate::minst::{Amode, Extend, LANDING_PAD_NONE, MInst, gpr_preg, gpr_reg, xmm_preg, xmm_reg};
use crate::regs::{Cond, Gpr, Precision, Width};

pub const JUMP_TABLE_CASES_MIN: u64 = 4;
#[derive(Clone, Copy)]
enum DirectArg {
    Imm(i64),
    StackAddr { slot: u32, offset: i32 },
    Symbol { target: SymbolRef, offset: i32 },
}

pub const INLINE_COPY_BYTES_MAX: u64 = 192;
pub const INLINE_FILL_BYTES_MAX: u64 = 256;
pub(crate) const INLINE_UNROLL_BYTES_MAX: u64 = 192;
const _: () = assert!(INLINE_UNROLL_BYTES_MAX <= INLINE_COPY_BYTES_MAX && INLINE_UNROLL_BYTES_MAX <= INLINE_FILL_BYTES_MAX);
pub const JUMP_TABLE_DENSITY: u128 = 4;
pub const JUMP_TABLE_ENTRIES_MAX: u32 = 4096;
pub const BLOCK_LABEL_TABLE_BASE: u32 = 1 << 28;
pub const VECTOR_CONSTANT_LABEL_BASE: u32 = 1 << 29;
pub const VECTOR_CONSTANT256_LABEL_BASE: u32 = 1 << 30;
pub const BYTE_LUT_LABEL_BASE: u32 = 3 << 30;
use crate::{RelocTarget, SymbolAccess};
use nanorust_codegen::{PRegSet, Reg, RegClass, VReg};
use nanorust_ir::{AtomicOrdering, Inst, InstData, IntCC, ParamKind, RmwOp, SymbolRef, Type, UnaryOp, Value};

fn virt(reg: VReg) -> Reg {
    Reg::Virtual(reg)
}

impl Lower<'_> {
    pub fn result(&mut self, inst: Inst, index: usize) -> Vals {
        let value = self.body.inst_results(inst)[index];
        self.result_vals(value)
    }

    pub fn lower_inst(&mut self, inst: Inst) -> Lowered<()> {
        if self.is_absorbed(inst) {
            return Ok(());
        }
        if self.try_lower_avx2_inst(inst)? {
            return Ok(());
        }
        if self.try_lower_muladd_row(inst)? {
            return Ok(());
        }
        if self.try_lower_ifma_batch(inst)? {
            return Ok(());
        }
        let data = self.body.insts[inst];
        match data {
            InstData::Iconst { .. }
            | InstData::Fconst { .. }
            | InstData::StackAddr { .. }
            | InstData::FuncAddr { .. }
            | InstData::DataAddr { .. } => {
                let value = self.body.inst_results(inst)[0];
                if !self.is_remat(value) {
                    let vals = self.result_vals(value);
                    self.materialize(&data, vals)?;
                }
                Ok(())
            }
            InstData::Unary { op, arg } => self.lower_unary(inst, op, arg),
            InstData::Binary { op, args } => self.lower_binary(inst, op, args),
            InstData::Overflow { op, args } => self.lower_overflow(inst, op, args),
            InstData::Icmp { cond, args } => {
                if self.icmp_fuses(inst) {
                    return Ok(());
                }
                let flag = self.emit_icmp(cond, args)?;
                let dst = self.result(inst, 0).one();
                self.push(MInst::Setcc {
                    cond: flag,
                    dst: virt(dst),
                });
                Ok(())
            }
            InstData::Fcmp { cond, args } => self.lower_fcmp(inst, cond, args),
            InstData::Select { args } => {
                if self.s.dual_select_skip == Some(inst) {
                    self.s.dual_select_skip = None;
                    return Ok(());
                }
                if self.try_lower_dual_select(inst, args)? {
                    return Ok(());
                }
                self.lower_select(inst, args)
            }
            InstData::Cast { op, to, arg } => self.lower_cast(inst, op, to, arg),
            InstData::Load { ty, offset, addr, flags }
                if !flags.volatile
                    && !self.is_xmm64(self.body.inst_results(inst)[0])
                    && self.try_forward_load(inst, ty, offset, addr)? =>
            {
                Ok(())
            }
            InstData::Load { .. } if !self.is_xmm64(self.body.inst_results(inst)[0]) && self.load_folds(inst) => {
                self.mark_folded_load(inst);
                Ok(())
            }
            InstData::Load { ty, offset, addr, flags } => {
                if flags.volatile {
                    self.has_volatile = true;
                }
                self.lower_load(inst, ty, offset, addr)
            }
            InstData::Store { offset, args, flags } => {
                if let Some((op, rhs)) = self.rmw_store_of(inst) {
                    self.lower_rmw_store(op, self.value_type(args[0]), rhs, args[1], offset)?;
                    self.s.recent_stores.clear();
                    return Ok(());
                }
                if let Some(zf) = self.coalesced_zero_fill_of(inst) {
                    let dst_base = self.amode(zf.dst_addr, zf.dst_off)?;
                    let dst_reg = self.int();
                    self.push(MInst::Lea {
                        dst: virt(dst_reg),
                        src: dst_base,
                    });
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: gpr_reg(Gpr::Rdi),
                        src: virt(dst_reg),
                    });
                    self.push(MInst::MovImm {
                        width: Width::W32,
                        dst: gpr_reg(Gpr::Rax),
                        imm: 0,
                    });
                    self.push(MInst::MovImm {
                        width: Width::W32,
                        dst: gpr_reg(Gpr::Rcx),
                        imm: i64::from(zf.len),
                    });
                    self.push(MInst::RepStosb);
                    self.s.recent_stores.clear();
                    return Ok(());
                }
                if let Some(copy) = self.coalesced_copy_of(inst) {
                    self.lower_coalesced_copy(copy)?;
                    self.s.recent_stores.clear();
                    return Ok(());
                }
                if let Some((min_off, new_size, imm)) = self.coalesced_store_of(inst) {
                    let dst = self.amode(args[1], min_off)?;
                    match new_size {
                        16 => {
                            let zero = self.float();
                            self.push(MInst::FloatZero { dst: virt(zero) });
                            self.push(MInst::VectorStore { src: virt(zero), dst });
                        }
                        8 => self.push(MInst::StoreImm {
                            width: Width::W64,
                            imm,
                            dst,
                        }),
                        4 => self.push(MInst::StoreImm {
                            width: Width::W32,
                            imm,
                            dst,
                        }),
                        2 => self.push(MInst::StoreImm {
                            width: Width::W16,
                            imm,
                            dst,
                        }),
                        _ => unreachable!(),
                    }
                    self.s.recent_stores.clear();
                    return Ok(());
                }
                self.lower_store(args[0], args[1], offset)?;
                if flags.volatile {
                    self.has_volatile = true;
                    self.s.recent_stores.clear();
                } else {
                    self.record_store(args[1], offset, args[0]);
                }
                Ok(())
            }
            InstData::TlsAddr { data } => self.lower_tls_addr(inst, data),
            InstData::Call { callee, args } => {
                self.s.recent_stores.clear();
                let body = self.body;
                let args = body.list(args);
                self.lower_call(inst, callee, args, LANDING_PAD_NONE)
            }
            InstData::TailCall { callee, args } => {
                self.s.recent_stores.clear();
                let body = self.body;
                let args = body.list(args);
                self.lower_tail_call(callee, args)
            }
            InstData::Memcpy { args } => {
                self.s.recent_stores.clear();
                self.lower_memcpy(args)
            }
            InstData::Memmove { args } => {
                self.s.recent_stores.clear();
                self.lower_memmove(args)
            }
            InstData::Memset { args } => {
                self.s.recent_stores.clear();
                self.lower_memset(args)
            }
            InstData::AtomicLoad {
                ty: Type::I128,
                order,
                addr,
            } => self.atomic_load_wide(inst, order, addr),
            InstData::AtomicLoad { ty, addr, .. } => self.lower_load(inst, ty, 0, addr),
            InstData::AtomicStore { order, args } => {
                self.s.recent_stores.clear();
                self.lower_atomic_store(order, args)
            }
            InstData::AtomicRmw { ty, op, order, args } => {
                self.s.recent_stores.clear();
                self.lower_atomic_rmw(inst, ty, op, order, args)
            }
            InstData::AtomicCas {
                ty,
                success,
                failure,
                args,
            } => {
                self.s.recent_stores.clear();
                self.lower_atomic_cas(inst, ty, success, failure, args)
            }
            InstData::Fence { order } => {
                self.s.recent_stores.clear();
                if order == AtomicOrdering::SeqCst {
                    self.push(MInst::Mfence);
                }
                Ok(())
            }
            InstData::Jump { dest } => {
                let target = self.block_target(dest, true)?;
                self.push(MInst::Jmp { target });
                self.end();
                Ok(())
            }
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => self.lower_brif(cond, then_dest, else_dest),
            InstData::Switch { arg, table } => self.lower_switch(arg, table),
            InstData::Return { args } => {
                let body = self.body;
                let args = body.list(args);
                self.lower_return(args)
            }
            InstData::Trap => {
                self.push(MInst::Trap);
                self.end();
                Ok(())
            }
            InstData::Unreachable => {
                self.push(MInst::Unreachable);
                self.end();
                Ok(())
            }
            InstData::Vector { op, lanes, args } => self.lower_vector(inst, op, lanes, args),
            InstData::VectorShift { op, lanes, args } => self.lower_vector_shift(inst, op, lanes, args),
            InstData::Splat { lanes, arg } => self.lower_splat(inst, lanes, arg),
            InstData::ExtractLane { lanes, lane, arg } => self.lower_extract_lane(inst, lanes, lane, arg),
            InstData::InsertLane { lanes, lane, args } => self.lower_insert_lane(inst, lanes, lane, args),
            InstData::Shuffle { args, mask } => self.lower_shuffle(inst, args, mask),
            InstData::Movemask { lanes, arg } => self.lower_movemask(inst, lanes, arg),
            InstData::VectorReduce { op, lanes, arg } => self.lower_vector_reduce(inst, op, lanes, arg),
            InstData::X86 { op, imm, args } => self.lower_x86(inst, op, imm, args),
            InstData::Arm { op, args } => self.lower_arm_vec(inst, op, args),
            InstData::Kernel { kernel, .. } => unsupported(format!("kernel {kernel} on x86-64")),
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => {
                self.s.recent_stores.clear();
                let body = self.body;
                let args = body.list(args);
                let pad = self.defer_landing_pad(cleanup);
                self.lower_call(inst, callee, args, pad)?;
                let target = self.block_target(normal, false)?;
                self.s.func.edge(pad, &[]);
                self.push(MInst::Jmp { target });
                self.end();
                Ok(())
            }
        }
    }

    fn icmp_fuses(&self, inst: Inst) -> bool {
        let idx = self.current_inst_index();
        self.icmp_user(inst, idx).is_some() || self.icmp_dual_select(inst, idx).is_some()
    }

    fn icmp_dual_select(&self, inst: Inst, start_index: usize) -> Option<(Inst, Inst)> {
        if self.fast || !crate::lower::has_avx512(self.features) {
            return None;
        }
        let insts = self.block_insts();
        if insts.get(start_index).copied() != Some(inst) {
            return None;
        }
        let &terminator = insts.last()?;
        if self.is_sunk_to_terminator(inst, terminator)
            || self.is_absorbed(inst)
            || (!self.s.sunk_to_block.is_empty() && self.s.sunk_to_block[inst.index()] != crate::lower::BLOCK_NONE)
        {
            return None;
        }
        let InstData::Icmp { args: cmp_args, .. } = self.body.insts[inst] else {
            return None;
        };
        if self.value_type(cmp_args[0]) == Type::I128 {
            return None;
        }
        let result = self.body.inst_results(inst)[0];
        if self.use_count(result) != 2 {
            return None;
        }
        let limit = insts.len().min(start_index + 48);
        for pos in (start_index + 1)..limit {
            let other = insts[pos];
            if let InstData::Select { args: a0 } = self.body.insts[other]
                && self.body.resolve(a0[0]) == result
            {
                if pos + 1 >= insts.len() {
                    return None;
                }
                let next = insts[pos + 1];
                if self.is_sunk_to_terminator(other, terminator)
                    || self.is_sunk_to_terminator(next, terminator)
                    || self.is_absorbed(other)
                    || self.is_absorbed(next)
                    || (!self.s.sunk_to_block.is_empty()
                        && (self.s.sunk_to_block[other.index()] != crate::lower::BLOCK_NONE
                            || self.s.sunk_to_block[next.index()] != crate::lower::BLOCK_NONE))
                {
                    return None;
                }
                let InstData::Select { args: a1 } = self.body.insts[next] else {
                    return None;
                };
                if self.body.resolve(a1[0]) != result {
                    return None;
                }
                if self.body.resolve(a0[1]) == result
                    || self.body.resolve(a0[2]) == result
                    || self.body.resolve(a1[1]) == result
                    || self.body.resolve(a1[2]) == result
                {
                    return None;
                }
                let ty0 = self.value_type(a0[1]);
                let ty1 = self.value_type(a1[1]);
                let ok_ty = |t: Type| matches!(t, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr);
                if !ok_ty(ty0) || !ok_ty(ty1) {
                    return None;
                }
                let r0 = self.body.inst_results(other)[0];
                if self.body.resolve(a1[1]) == r0 || self.body.resolve(a1[2]) == r0 {
                    return None;
                }
                return Some((other, next));
            }
            if self.is_sunk_to_terminator(other, terminator) || self.is_absorbed(other) {
                continue;
            }
            let pure = match self.body.insts[other] {
                InstData::Binary { op, .. } => !matches!(
                    op,
                    nanorust_ir::BinaryOp::Udiv | nanorust_ir::BinaryOp::Sdiv | nanorust_ir::BinaryOp::Urem | nanorust_ir::BinaryOp::Srem
                ),
                InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::Unary { .. }
                | InstData::Icmp { .. }
                | InstData::Fcmp { .. }
                | InstData::Select { .. }
                | InstData::Cast { .. }
                | InstData::Load {
                    flags: nanorust_ir::MemFlags { volatile: false, .. },
                    ..
                }
                | InstData::StackAddr { .. }
                | InstData::FuncAddr { .. }
                | InstData::DataAddr { .. } => true,
                _ => false,
            };
            if !pure {
                return None;
            }
        }
        None
    }

    fn try_lower_dual_select(&mut self, inst: Inst, args0: [Value; 3]) -> Lowered<bool> {
        if self.fast || !crate::lower::has_avx512(self.features) {
            return Ok(false);
        }
        let cond = self.body.resolve(args0[0]);
        if self.use_count(cond) != 2 {
            return Ok(false);
        }
        let nanorust_ir::ValueDef::Result(def, _) = self.body.values[cond].def else {
            return Ok(false);
        };
        let InstData::Icmp { cond: icc, args: compared } = self.body.insts[def] else {
            return Ok(false);
        };
        let cur = self.current_inst_index();
        let insts = self.block_insts();
        let start = cur.saturating_sub(48);
        let Some(rel) = insts[start..cur].iter().rposition(|&i| i == def) else {
            return Ok(false);
        };
        let Some((s0, s1)) = self.icmp_dual_select(def, start + rel) else {
            return Ok(false);
        };
        if s0 != inst {
            return Ok(false);
        }
        let InstData::Select { args: args1 } = self.body.insts[s1] else {
            return Ok(false);
        };
        let ty0 = self.value_type(args0[1]);
        let ty1 = self.value_type(args1[1]);
        let inv0 = matches!(
            self.body.values[self.body.resolve(args0[1])].def,
            nanorust_ir::ValueDef::Param(_, _)
        ) && !matches!(
            self.body.values[self.body.resolve(args0[2])].def,
            nanorust_ir::ValueDef::Param(_, _)
        );
        let inv1 = matches!(
            self.body.values[self.body.resolve(args1[1])].def,
            nanorust_ir::ValueDef::Param(_, _)
        ) && !matches!(
            self.body.values[self.body.resolve(args1[2])].def,
            nanorust_ir::ValueDef::Param(_, _)
        );
        let (base0_v, src0_v) = if inv0 { (args0[1], args0[2]) } else { (args0[2], args0[1]) };
        let (base1_v, src1_v) = if inv1 { (args1[1], args1[2]) } else { (args1[2], args1[1]) };
        let w0 = if matches!(ty0, Type::I64 | Type::Ptr) {
            Width::W64
        } else {
            Width::W32
        };
        let w1 = if matches!(ty1, Type::I64 | Type::Ptr) {
            Width::W64
        } else {
            Width::W32
        };
        let load_or_get = |this: &mut Self, v: Value, w: Width| -> Lowered<VReg> {
            if let Some((offset, addr)) = this.folded_load_of(v) {
                let src = this.amode(addr, offset)?;
                let reg = this.int();
                this.push(MInst::Load {
                    width: w,
                    extend: Extend::None,
                    dst: virt(reg),
                    src,
                });
                Ok(reg)
            } else {
                this.get_one(v)
            }
        };
        let base0 = load_or_get(self, base0_v, w0)?;
        let src0 = load_or_get(self, src0_v, w0)?;
        let base1 = load_or_get(self, base1_v, w1)?;
        let src1 = load_or_get(self, src1_v, w1)?;
        let dst0 = self.result(inst, 0).one();
        let dst1 = self.result(s1, 0).one();
        self.copy(RegClass::Int, dst0, base0);
        self.copy(RegClass::Int, dst1, base1);
        let flag = self.emit_icmp(icc, compared)?;
        self.push(MInst::Cmov {
            cond: if inv0 { flag.invert() } else { flag },
            width: w0,
            dst: virt(dst0),
            src: virt(src0),
        });
        self.push(MInst::Cmov {
            cond: if inv1 { flag.invert() } else { flag },
            width: w1,
            dst: virt(dst1),
            src: virt(src1),
        });
        self.s.dual_select_skip = Some(s1);
        Ok(true)
    }

    fn icmp_user(&self, inst: Inst, start_index: usize) -> Option<Inst> {
        let result = self.body.inst_results(inst)[0];
        if self.use_count(result) != 1 {
            return None;
        }
        let insts = self.block_insts();
        let &terminator = insts.last()?;
        let limit = insts.len().min(start_index + 48);
        for &other in &insts[start_index + 1..limit] {
            match self.body.insts[other] {
                InstData::Brif { cond, .. } if self.body.resolve(cond) == result => return Some(other),
                InstData::Select { args } if self.body.resolve(args[0]) == result => {
                    let sty = self.value_type(args[1]);
                    return (sty.is_int() || sty == Type::Ptr).then_some(other);
                }
                _ => {}
            }
            if self.is_sunk_to_terminator(other, terminator) || self.is_absorbed(other) {
                continue;
            }
            let pure = match self.body.insts[other] {
                InstData::Binary { op, .. } => !matches!(
                    op,
                    nanorust_ir::BinaryOp::Udiv | nanorust_ir::BinaryOp::Sdiv | nanorust_ir::BinaryOp::Urem | nanorust_ir::BinaryOp::Srem
                ),
                InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::Unary { .. }
                | InstData::Icmp { .. }
                | InstData::Fcmp { .. }
                | InstData::Select { .. }
                | InstData::Cast { .. }
                | InstData::Load {
                    flags: nanorust_ir::MemFlags { volatile: false, .. },
                    ..
                }
                | InstData::StackAddr { .. }
                | InstData::FuncAddr { .. }
                | InstData::DataAddr { .. } => true,
                _ => false,
            };
            if !pure {
                return None;
            }
        }
        None
    }

    pub fn emit_icmp(&mut self, cond: IntCC, args: [Value; 2]) -> Lowered<Cond> {
        let ty = self.value_type(args[0]);
        if ty == Type::I128 {
            return self.emit_icmp_wide(cond, args);
        }
        let (cond, args) = if self.const_of(args[1]).is_none() && self.const_of(args[0]).is_some() {
            (swap_int_cond(cond), [args[1], args[0]])
        } else {
            (cond, args)
        };
        if let Some(raw) = self.const_of(args[1]) {
            let bits = ty.bits();
            let mask = ty.mask();
            let c = raw & mask;
            let sign_bit = 1u128 << (bits - 1);
            let smax = sign_bit - 1;
            let zero_cond = match cond {
                IntCC::Ugt if c == smax => Some(Cond::S),
                IntCC::Uge if c == sign_bit => Some(Cond::S),
                IntCC::Sle if c == mask => Some(Cond::S),
                IntCC::Ule if c == smax => Some(Cond::Ns),
                IntCC::Ult if c == sign_bit => Some(Cond::Ns),
                IntCC::Sgt if c == mask => Some(Cond::Ns),
                IntCC::Ult if c == 1 => Some(Cond::E),
                IntCC::Ule if c == 0 => Some(Cond::E),
                IntCC::Uge if c == 1 => Some(Cond::Ne),
                IntCC::Ugt if c == 0 => Some(Cond::Ne),
                IntCC::Slt if c == 1 => Some(Cond::Le),
                IntCC::Sge if c == 1 => Some(Cond::G),
                _ => None,
            };
            if let Some(cc) = zero_cond {
                let width = int_width(ty);
                if let Some((offset, addr)) = self.folded_load_of(args[0]) {
                    let src = self.amode(addr, offset)?;
                    self.push(MInst::CmpMemImm { width, dst: src, imm: 0 });
                    return Ok(cc);
                }
                let left = self.get_one(args[0])?;
                self.push(MInst::Test {
                    width,
                    left: virt(left),
                    right: virt(left),
                });
                return Ok(cc);
            }
            if bits == 64 {
                let c64 = c as u64;
                let shift_cond = match cond {
                    IntCC::Ule if c64 != u64::MAX && (c64 + 1).is_power_of_two() => Some(((c64 + 1).trailing_zeros() as u8, Cond::E)),
                    IntCC::Ult if c64 != 0 && c64.is_power_of_two() => Some((c64.trailing_zeros() as u8, Cond::E)),
                    IntCC::Ugt if c64 != u64::MAX && (c64 + 1).is_power_of_two() => Some(((c64 + 1).trailing_zeros() as u8, Cond::Ne)),
                    IntCC::Uge if c64 != 0 && c64.is_power_of_two() => Some((c64.trailing_zeros() as u8, Cond::Ne)),
                    _ => None,
                };
                if let Some((shift, cc)) = shift_cond
                    && (31..63).contains(&shift)
                {
                    let tmp = self.int();
                    if let Some((offset, addr)) = self.folded_load_of(args[0]) {
                        let src = self.amode(addr, offset)?;
                        self.push(MInst::Load {
                            width: Width::W64,
                            extend: Extend::None,
                            dst: virt(tmp),
                            src,
                        });
                    } else {
                        let left = self.get_one(args[0])?;
                        self.copy(RegClass::Int, tmp, left);
                    }
                    self.push(MInst::Shift {
                        op: crate::inst::ShiftOp::Shr,
                        width: Width::W64,
                        dst: virt(tmp),
                        amount: shift,
                    });
                    return Ok(cc);
                }
            }
        }
        let width = int_width(ty);
        let folded_left = self.folded_load_of(args[0]).is_some();
        if folded_left || self.folded_load_of(args[1]).is_some() {
            let (memory, other, mem_on_left) = if folded_left {
                (args[0], args[1], true)
            } else {
                (args[1], args[0], false)
            };
            let (offset, addr) = self.folded_load_of(memory).expect("the folded operand is a load");
            let src = self.amode(addr, offset)?;
            if let Some(imm) = self.imm32_of(other) {
                let cond = if mem_on_left { cond } else { swap_int_cond(cond) };
                self.push(MInst::CmpMemImm { width, dst: src, imm });
                return Ok(int_cond(cond));
            }
            let cond = if mem_on_left { swap_int_cond(cond) } else { cond };
            let reg = self.get_one(other)?;
            self.push(MInst::AluMem {
                op: AluOp::Cmp,
                width,
                dst: virt(reg),
                src,
            });
            return Ok(int_cond(cond));
        }
        if matches!(cond, IntCC::Eq | IntCC::Ne) {
            let band_candidate = self
                .const_of(args[1])
                .map(|c| (args[0], c))
                .or_else(|| self.const_of(args[0]).map(|c| (args[1], c)));
            if let Some((candidate, cmp_c)) = band_candidate {
                let resolved = self.body.resolve(candidate);
                if cmp_c == 1
                    && let nanorust_ir::ValueDef::Result(first_inst, 0) = self.body.values[resolved].def
                    && self.is_absorbed(first_inst)
                {
                    let pop_arg = match self.body.insts[first_inst] {
                        InstData::Unary {
                            op: nanorust_ir::UnaryOp::Popcnt,
                            arg,
                        } => Some(arg),
                        InstData::Cast {
                            op: nanorust_ir::CastOp::Trunc | nanorust_ir::CastOp::Zext,
                            arg,
                            ..
                        } => {
                            let inner = self.body.resolve(arg);
                            if let nanorust_ir::ValueDef::Result(p_inst, 0) = self.body.values[inner].def
                                && self.is_absorbed(p_inst)
                                && let InstData::Unary {
                                    op: nanorust_ir::UnaryOp::Popcnt,
                                    arg: pop_arg,
                                } = self.body.insts[p_inst]
                            {
                                Some(pop_arg)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(pop_arg) = pop_arg {
                        let x_ty = self.value_type(pop_arg);
                        if x_ty == Type::I128 {
                            let (lo, hi) = self.get_two(pop_arg)?;
                            let m_lo = self.int();
                            let m_hi = self.int();
                            self.copy(RegClass::Int, m_lo, lo);
                            self.copy(RegClass::Int, m_hi, hi);
                            self.push(MInst::AluImm {
                                op: AluOp::Sub,
                                width: Width::W64,
                                dst: virt(m_lo),
                                imm: 1,
                            });
                            self.push(MInst::AluImm {
                                op: AluOp::Sbb,
                                width: Width::W64,
                                dst: virt(m_hi),
                                imm: 0,
                            });
                            let d_lo = self.int();
                            let d_hi = self.int();
                            self.copy(RegClass::Int, d_lo, m_lo);
                            self.copy(RegClass::Int, d_hi, m_hi);
                            self.push(MInst::Alu {
                                op: AluOp::Xor,
                                width: Width::W64,
                                dst: virt(d_lo),
                                src: virt(lo),
                            });
                            self.push(MInst::Alu {
                                op: AluOp::Xor,
                                width: Width::W64,
                                dst: virt(d_hi),
                                src: virt(hi),
                            });
                            self.push(MInst::Alu {
                                op: AluOp::Cmp,
                                width: Width::W64,
                                dst: virt(m_lo),
                                src: virt(d_lo),
                            });
                            self.push(MInst::Alu {
                                op: AluOp::Sbb,
                                width: Width::W64,
                                dst: virt(m_hi),
                                src: virt(d_hi),
                            });
                            return Ok(if cond == IntCC::Eq { Cond::B } else { Cond::Ae });
                        }
                        let x_width = int_width(x_ty);
                        let x = self.get_one(pop_arg)?;
                        let minus_one = self.int();
                        self.copy(RegClass::Int, minus_one, x);
                        self.push(MInst::AluImm {
                            op: AluOp::Sub,
                            width: x_width,
                            dst: virt(minus_one),
                            imm: 1,
                        });
                        let diff = self.int();
                        self.copy(RegClass::Int, diff, minus_one);
                        self.push(MInst::Alu {
                            op: AluOp::Xor,
                            width: x_width,
                            dst: virt(diff),
                            src: virt(x),
                        });
                        self.push(MInst::Alu {
                            op: AluOp::Cmp,
                            width: x_width,
                            dst: virt(minus_one),
                            src: virt(diff),
                        });
                        return Ok(if cond == IntCC::Eq { Cond::B } else { Cond::Ae });
                    }
                }
                if let Some((band_val, band_args)) = self.absorbed_band_of(resolved) {
                    let eff_cond = if cmp_c == 0 {
                        cond
                    } else if cond == IntCC::Eq {
                        IntCC::Ne
                    } else {
                        IntCC::Eq
                    };
                    let band_ty = self.value_type(band_val);
                    if band_ty == Type::I128 {
                        let (src_val, mask) = if let Some(c) = self.const_of(band_args[1]) {
                            (band_args[0], c)
                        } else {
                            (
                                band_args[1],
                                self.const_of(band_args[0]).expect("absorbed wide band has const mask"),
                            )
                        };
                        let (src_lo, src_hi) = self.get_two(src_val)?;
                        let mask_lo = mask as u64;
                        let mask_hi = (mask >> 64) as u64;
                        let (reg, imm) = if mask_hi == 0 {
                            (src_lo, mask_lo as i32)
                        } else {
                            (src_hi, mask_hi as i32)
                        };
                        self.push(MInst::TestImm {
                            width: Width::W64,
                            left: virt(reg),
                            imm,
                        });
                        return Ok(int_cond(eff_cond));
                    }
                    let band_width = int_width(band_ty);
                    if (cmp_c == 0 || cmp_c == 1)
                        && let Some((x, bit)) = self.try_absorbed_var_bt(band_args)
                    {
                        self.emit_var_bt(x, bit)?;
                        return Ok(if eff_cond == IntCC::Ne { Cond::B } else { Cond::Ae });
                    }
                    let (lhs, rhs) = if self.const_of(band_args[1]).is_none() && self.const_of(band_args[0]).is_some() {
                        (band_args[1], band_args[0])
                    } else {
                        (band_args[0], band_args[1])
                    };
                    if let Some(imm) = self.imm32_of(rhs) {
                        if let Some((offset, addr)) = self.folded_load_of(lhs) {
                            let dst = self.amode(addr, offset)?;
                            let (twidth, timm) = if band_width != Width::W8 && (0..=0xff).contains(&imm) {
                                (Width::W8, imm)
                            } else {
                                (band_width, imm)
                            };
                            self.push(MInst::TestMemImm {
                                width: twidth,
                                dst,
                                imm: timm,
                            });
                            return Ok(int_cond(eff_cond));
                        }
                        let left = self.get_one(lhs)?;
                        self.push(MInst::TestImm {
                            width: band_width,
                            left: virt(left),
                            imm,
                        });
                        return Ok(int_cond(eff_cond));
                    }
                    if band_width == Width::W64
                        && let Some(c) = self.const_of(rhs)
                        && (c as u64).is_power_of_two()
                    {
                        let left = self.get_one(lhs)?;
                        self.push(MInst::BtImm {
                            width: Width::W64,
                            left: virt(left),
                            bit: (c as u64).trailing_zeros() as u8,
                        });
                        return Ok(if eff_cond == IntCC::Ne { Cond::B } else { Cond::Ae });
                    }
                    let left = self.get_one(lhs)?;
                    let right = self.get_one(rhs)?;
                    self.push(MInst::Test {
                        width: band_width,
                        left: virt(left),
                        right: virt(right),
                    });
                    return Ok(int_cond(eff_cond));
                }
            }
        }
        let left = self.get_one(args[0])?;
        if self.imm32_of(args[1]) == Some(0) {
            self.push(MInst::Test {
                width,
                left: virt(left),
                right: virt(left),
            });
        } else if let Some(imm) = self.imm32_of(args[1]) {
            self.push(MInst::AluImm {
                op: AluOp::Cmp,
                width,
                dst: virt(left),
                imm,
            });
        } else {
            let right = self.get_one(args[1])?;
            self.push(MInst::Alu {
                op: AluOp::Cmp,
                width,
                dst: virt(left),
                src: virt(right),
            });
        }
        Ok(int_cond(cond))
    }

    pub fn absorbed_band_of(&self, resolved: Value) -> Option<(Value, [Value; 2])> {
        let nanorust_ir::ValueDef::Result(first_inst, 0) = self.body.values[resolved].def else {
            return None;
        };
        if !self.is_absorbed(first_inst) {
            return None;
        }
        match self.body.insts[first_inst] {
            InstData::Binary {
                op: nanorust_ir::BinaryOp::Band,
                args: band_args,
            } => Some((resolved, band_args)),
            InstData::Cast {
                op: nanorust_ir::CastOp::Trunc,
                arg,
                ..
            } => {
                let inner = self.body.resolve(arg);
                let nanorust_ir::ValueDef::Result(b_inst, 0) = self.body.values[inner].def else {
                    return None;
                };
                if !self.is_absorbed(b_inst) {
                    return None;
                }
                if let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Band,
                    args: band_args,
                } = self.body.insts[b_inst]
                {
                    Some((inner, band_args))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub fn try_absorbed_var_bt(&self, band_args: [Value; 2]) -> Option<(Value, Value)> {
        for (a, b) in [(band_args[0], band_args[1]), (band_args[1], band_args[0])] {
            if self.const_of(b) == Some(1) {
                let ar = self.body.resolve(a);
                if let nanorust_ir::ValueDef::Result(sh_or_trunc, 0) = self.body.values[ar].def
                    && self.is_absorbed(sh_or_trunc)
                {
                    match self.body.insts[sh_or_trunc] {
                        InstData::Binary {
                            op: nanorust_ir::BinaryOp::Ushr | nanorust_ir::BinaryOp::Sshr,
                            args: sh_args,
                        } => return Some((sh_args[0], sh_args[1])),
                        InstData::Cast {
                            op: nanorust_ir::CastOp::Trunc,
                            arg: inner_sh,
                            ..
                        } => {
                            let sr = self.body.resolve(inner_sh);
                            if let nanorust_ir::ValueDef::Result(sh_inst, 0) = self.body.values[sr].def
                                && self.is_absorbed(sh_inst)
                                && let InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Ushr | nanorust_ir::BinaryOp::Sshr,
                                    args: sh_args,
                                } = self.body.insts[sh_inst]
                            {
                                return Some((sh_args[0], sh_args[1]));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        for (other, maybe_shl) in [(band_args[0], band_args[1]), (band_args[1], band_args[0])] {
            let sr = self.body.resolve(maybe_shl);
            if let nanorust_ir::ValueDef::Result(sh_inst, 0) = self.body.values[sr].def
                && self.is_absorbed(sh_inst)
                && let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Ishl,
                    args: sh_args,
                } = self.body.insts[sh_inst]
                && self.const_of(sh_args[0]) == Some(1)
            {
                return Some((other, sh_args[1]));
            }
        }
        None
    }

    pub fn emit_var_bt(&mut self, x: Value, bit: Value) -> Lowered<()> {
        let x_ty = self.value_type(x);
        let (bt_width, mask_limit) = match x_ty {
            Type::I64 | Type::Ptr => (Width::W64, None),
            Type::I32 => (Width::W32, None),
            Type::I16 => (Width::W32, Some(15u64)),
            Type::I8 => (Width::W32, Some(7u64)),
            _ => unreachable!("variable bit test on non-integer"),
        };
        let left = self.get_one(x)?;
        let bit_reg = if let Some(lim) = mask_limit {
            let already_masked = self.const_of(bit).is_some_and(|c| (c as u64) <= lim)
                || match self.defining(bit) {
                    Some(InstData::Binary {
                        op: nanorust_ir::BinaryOp::Band,
                        args: margs,
                    }) => self
                        .const_of(margs[1])
                        .or_else(|| self.const_of(margs[0]))
                        .is_some_and(|m| ((m as u64) & !lim) == 0),
                    _ => false,
                };
            let raw = self.get_one(bit)?;
            if already_masked {
                raw
            } else {
                let masked = self.int();
                self.copy(RegClass::Int, masked, raw);
                self.push(MInst::AluImm {
                    op: AluOp::And,
                    width: Width::W32,
                    dst: virt(masked),
                    imm: lim as i32,
                });
                masked
            }
        } else {
            let br = self.body.resolve(bit);
            let peeled = if let nanorust_ir::ValueDef::Result(cast_inst, 0) = self.body.values[br].def
                && self.is_absorbed(cast_inst)
                && let InstData::Cast {
                    op: nanorust_ir::CastOp::Zext | nanorust_ir::CastOp::Sext | nanorust_ir::CastOp::Trunc,
                    arg,
                    ..
                } = self.body.insts[cast_inst]
            {
                self.body.resolve(arg)
            } else {
                br
            };
            let unwrapped = if let nanorust_ir::ValueDef::Result(mask_inst, 0) = self.body.values[peeled].def
                && self.is_absorbed(mask_inst)
                && let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Band,
                    args: margs,
                } = self.body.insts[mask_inst]
            {
                if self.const_of(margs[1]).is_some() { margs[0] } else { margs[1] }
            } else {
                bit
            };
            self.get_one(unwrapped)?
        };
        self.push(MInst::Bt {
            width: bt_width,
            left: virt(left),
            bit: virt(bit_reg),
        });
        Ok(())
    }

    pub fn emit_cond_flag(&mut self, cond: Value) -> Lowered<Cond> {
        let ty = self.value_type(cond);
        let resolved = self.body.resolve(cond);
        if ty != Type::I128
            && let Some((band_val, band_args)) = self.absorbed_band_of(resolved)
        {
            let band_ty = self.value_type(band_val);
            if band_ty == Type::I128 {
                let (src_val, mask) = if let Some(c) = self.const_of(band_args[1]) {
                    (band_args[0], c)
                } else {
                    (
                        band_args[1],
                        self.const_of(band_args[0]).expect("absorbed wide band has const mask"),
                    )
                };
                let (src_lo, src_hi) = self.get_two(src_val)?;
                let mask_lo = mask as u64;
                let mask_hi = (mask >> 64) as u64;
                let (reg, imm) = if mask_hi == 0 {
                    (src_lo, mask_lo as i32)
                } else {
                    (src_hi, mask_hi as i32)
                };
                self.push(MInst::TestImm {
                    width: Width::W64,
                    left: virt(reg),
                    imm,
                });
                return Ok(Cond::Ne);
            }
            if let Some((x, bit)) = self.try_absorbed_var_bt(band_args) {
                self.emit_var_bt(x, bit)?;
                return Ok(Cond::B);
            }
            let (lhs, rhs) = if self.const_of(band_args[1]).is_none() && self.const_of(band_args[0]).is_some() {
                (band_args[1], band_args[0])
            } else {
                (band_args[0], band_args[1])
            };
            let width = int_width(band_ty);
            if let Some(imm) = self.imm32_of(rhs) {
                if let Some((offset, addr)) = self.folded_load_of(lhs) {
                    let dst = self.amode(addr, offset)?;
                    let (twidth, timm) = if width != Width::W8 && (0..=0xff).contains(&imm) {
                        (Width::W8, imm)
                    } else {
                        (width, imm)
                    };
                    self.push(MInst::TestMemImm {
                        width: twidth,
                        dst,
                        imm: timm,
                    });
                } else {
                    let left = self.get_one(lhs)?;
                    self.push(MInst::TestImm {
                        width,
                        left: virt(left),
                        imm,
                    });
                }
                Ok(Cond::Ne)
            } else if width == Width::W64
                && let Some(c) = self.const_of(rhs)
                && (c as u64).is_power_of_two()
            {
                let left = self.get_one(lhs)?;
                self.push(MInst::BtImm {
                    width: Width::W64,
                    left: virt(left),
                    bit: (c as u64).trailing_zeros() as u8,
                });
                Ok(Cond::B)
            } else {
                let left = self.get_one(lhs)?;
                let right = self.get_one(rhs)?;
                self.push(MInst::Test {
                    width,
                    left: virt(left),
                    right: virt(right),
                });
                Ok(Cond::Ne)
            }
        } else if ty != Type::I128
            && let Some((offset, addr)) = self.folded_load_of(cond)
        {
            let dst = self.amode(addr, offset)?;
            self.push(MInst::CmpMemImm {
                width: int_width(ty),
                dst,
                imm: 0,
            });
            Ok(Cond::Ne)
        } else {
            let reg = if ty == Type::I128 {
                let (lo, hi) = self.get_two(cond)?;
                let merged = self.int();
                self.copy(RegClass::Int, merged, lo);
                self.push(MInst::Alu {
                    op: AluOp::Or,
                    width: Width::W64,
                    dst: virt(merged),
                    src: virt(hi),
                });
                merged
            } else {
                self.get_one(cond)?
            };
            let width = if ty == Type::I128 { Width::W64 } else { int_width(ty) };
            self.push(MInst::Test {
                width,
                left: virt(reg),
                right: virt(reg),
            });
            Ok(Cond::Ne)
        }
    }

    fn emit_brif_flag(&mut self, cond: Value) -> Lowered<Cond> {
        let fused = match self.defining(cond) {
            Some(InstData::Icmp { cond: code, args }) if self.use_count(cond) == 1 && self.fused_here(cond) => Some((*code, *args)),
            _ => None,
        };
        match fused {
            Some((code, args)) => self.emit_icmp(code, args),
            None => self.emit_cond_flag(cond),
        }
    }

    fn try_lower_brif_select(
        &mut self,
        cond: Value,
        then_dest: nanorust_ir::BlockCall,
        else_dest: nanorust_ir::BlockCall,
    ) -> Lowered<bool> {
        let tc = self.body.block_call(then_dest);
        let ec = self.body.block_call(else_dest);
        if tc.block != ec.block {
            return Ok(false);
        }
        let target = tc.block;
        let target_id = self.s.block_ids[target];
        if !self.uses_machine_params(target) {
            self.s.func.edge(target_id, &[]);
            self.push(MInst::Jmp { target: target_id });
            self.end();
            return Ok(true);
        }
        let params = self.body.block_params(target);
        let t_args = self.body.list(tc.args);
        let e_args = self.body.list(ec.args);
        if t_args.len() != e_args.len() || t_args.len() != params.len() {
            return Ok(false);
        }
        let mut diffs = [(0usize, Type::I64, Value(0), Value(0)); 2];
        let mut diff_count = 0usize;
        for i in 0..t_args.len() {
            let ta = self.body.resolve(t_args[i]);
            let ea = self.body.resolve(e_args[i]);
            if ta == ea {
                continue;
            }
            let ty = self.value_type(params[i]);
            if !matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr) || diff_count >= 2 {
                return Ok(false);
            }
            diffs[diff_count] = (i, ty, ta, ea);
            diff_count += 1;
        }
        if diff_count == 0 {
            let target_id = self.block_target(then_dest, true)?;
            self.push(MInst::Jmp { target: target_id });
            self.end();
            return Ok(true);
        }
        #[derive(Clone, Copy)]
        enum Mode {
            Setcc(bool),
            Cmov(VReg, VReg, Width),
        }
        let mut modes = [Mode::Setcc(false); 2];
        for k in 0..diff_count {
            let (_, ty, ta, ea) = diffs[k];
            let tc_val = self.const_of(ta).map(|v| v & ty.mask());
            let ec_val = self.const_of(ea).map(|v| v & ty.mask());
            modes[k] = match (tc_val, ec_val) {
                (Some(1), Some(0)) => Mode::Setcc(false),
                (Some(0), Some(1)) => Mode::Setcc(true),
                _ => {
                    let t_reg = self.get_one(ta)?;
                    let e_reg = self.get_one(ea)?;
                    let cw = if matches!(ty, Type::I64 | Type::Ptr) {
                        Width::W64
                    } else {
                        Width::W32
                    };
                    Mode::Cmov(t_reg, e_reg, cw)
                }
            };
        }
        let flag = self.emit_brif_flag(cond)?;
        let mut outs = [VReg(0); 2];
        for k in 0..diff_count {
            let out = self.int();
            match modes[k] {
                Mode::Setcc(inv) => {
                    let cc = if inv { flag.invert() } else { flag };
                    self.push(MInst::Setcc { cond: cc, dst: virt(out) });
                    self.push(MInst::Extend {
                        signed: false,
                        from: Width::W8,
                        to: Width::W32,
                        dst: virt(out),
                        src: virt(out),
                    });
                }
                Mode::Cmov(t_reg, e_reg, cw) => {
                    self.copy(RegClass::Int, out, e_reg);
                    self.push(MInst::Cmov {
                        cond: flag,
                        width: cw,
                        dst: virt(out),
                        src: virt(t_reg),
                    });
                }
            }
            outs[k] = out;
        }
        let mut arg_regs = std::mem::take(&mut self.s.regs);
        arg_regs.clear();
        for (i, &ta) in t_args.iter().enumerate() {
            if let Some(k) = (0..diff_count).find(|&k| diffs[k].0 == i) {
                arg_regs.push(outs[k]);
            } else {
                let vals = self.get(ta)?;
                vals.push_into(&mut arg_regs);
            }
        }
        self.s.func.edge(target_id, &arg_regs);
        self.s.regs = arg_regs;
        self.push(MInst::Jmp { target: target_id });
        self.end();
        Ok(true)
    }

    fn lower_brif(&mut self, cond: Value, then_dest: nanorust_ir::BlockCall, else_dest: nanorust_ir::BlockCall) -> Lowered<()> {
        if self.pending_flag.is_none() && self.s.deferred_sunk.is_empty() && self.try_lower_brif_select(cond, then_dest, else_dest)? {
            return Ok(());
        }
        let taken = self.block_target(then_dest, false)?;
        let not_taken = self.block_target(else_dest, false)?;
        let deferred = std::mem::take(&mut self.s.deferred_sunk);
        if let Some((value, flag)) = self.pending_flag.take() {
            assert!(value == self.body.resolve(cond), "a deferred flag feeds the next branch");
            for &inst in &deferred {
                self.lower_sunk_add(inst)?;
            }
            self.s.deferred_sunk = deferred;
            self.s.deferred_sunk.clear();
            self.push(MInst::Jcc {
                cond: flag,
                taken,
                not_taken,
            });
            self.end();
            return Ok(());
        }
        let flag = self.emit_brif_flag(cond)?;
        for &inst in &deferred {
            self.lower_sunk_add(inst)?;
        }
        self.s.deferred_sunk = deferred;
        self.s.deferred_sunk.clear();
        self.push(MInst::Jcc {
            cond: flag,
            taken,
            not_taken,
        });
        self.end();
        Ok(())
    }

    pub fn fused_icmp_before(&self, cond: Value) -> bool {
        self.fused_here(cond)
    }

    fn fused_here(&self, cond: Value) -> bool {
        let cond = self.body.resolve(cond);
        let nanorust_ir::ValueDef::Result(def, _) = self.body.values[cond].def else {
            return false;
        };
        let cur = self.current_inst_index();
        let insts = self.block_insts();
        let start = cur.saturating_sub(48);
        let Some(rel) = insts[start..cur].iter().rposition(|&inst| inst == def) else {
            return false;
        };
        self.icmp_user(def, start + rel) == Some(insts[cur])
    }

    fn lower_switch(&mut self, arg: Value, table: nanorust_ir::JumpTable) -> Lowered<()> {
        let ty = self.value_type(arg);
        let data = &self.body.jump_tables[table];
        if ty == Type::I128 {
            return self.lower_switch_wide(arg, data);
        }
        let width = int_width(ty);
        let reg = self.get_one(arg)?;
        let count = data.cases.len() as u64;
        let default_unreachable = self.unreachable_block(data.default);
        let mut single_target = false;
        if count >= 3 && !default_unreachable {
            let first = data.cases[0].1;
            if !same_block_call(self.body, first, data.default)
                && data.cases.iter().all(|(_, call)| same_block_call(self.body, *call, first))
            {
                single_target = true;
                let ulow = data.cases[0].0;
                let uhigh = data.cases[data.cases.len() - 1].0;
                let uspan = uhigh - ulow + 1;
                if uspan <= 64 && i32::try_from(ulow as i64).is_ok() && ulow <= i32::MAX as u128 {
                    let (low, span) = if uhigh < 32 {
                        (0i32, (uhigh + 1) as u32)
                    } else {
                        (ulow as i32, uspan as u32)
                    };
                    return self.lower_switch_bitmask(ty, reg, low, span, first, data);
                }
                if uspan <= 128 && count >= 4 && i32::try_from(ulow as i64).is_ok() && ulow <= i32::MAX as u128 {
                    let cases: Vec<u128> = data.cases.iter().map(|&(c, _)| c).collect();
                    return self.lower_switch_multi_bitmask(ty, reg, &[(first, cases)], data.default);
                }
            }
        }
        if ty == Type::I8 && count >= 4 && !default_unreachable && self.try_lower_switch_byte_lut(reg, data)? {
            return Ok(());
        }
        if count >= 3 && !default_unreachable && !single_target {
            {
                let mut groups: Vec<(nanorust_ir::BlockCall, Vec<u128>)> = Vec::new();
                for &(c, call) in &data.cases {
                    if same_block_call(self.body, call, data.default) {
                        continue;
                    }
                    if let Some((_, list)) = groups.iter_mut().find(|(gc, _)| same_block_call(self.body, *gc, call)) {
                        list.push(c);
                    } else {
                        groups.push((call, vec![c]));
                    }
                }
                let has_bm = groups
                    .iter()
                    .any(|(_, l)| l.len() >= 3 && l[l.len() - 1] - l[0] < 128 && l[0] <= i32::MAX as u128);
                let all_ok = groups.len() >= 2
                    && groups.len() <= 4
                    && has_bm
                    && groups
                        .iter()
                        .all(|(_, l)| l.len() <= 2 || (l[l.len() - 1] - l[0] < 128 && l[0] <= i32::MAX as u128));
                if all_ok {
                    return self.lower_switch_multi_bitmask(ty, reg, &groups, data.default);
                }
            }
        }
        if count >= JUMP_TABLE_CASES_MIN {
            let ulow = data.cases[0].0;
            let uhigh = data.cases[data.cases.len() - 1].0;
            let uspan = if uhigh >= ulow {
                (uhigh - ulow).saturating_add(1)
            } else {
                u128::MAX
            };
            if uspan <= u128::from(count) * JUMP_TABLE_DENSITY && uspan <= u128::from(JUMP_TABLE_ENTRIES_MAX) && ulow <= i32::MAX as u128 {
                return self.lower_jump_table(
                    ty,
                    reg,
                    false,
                    ulow as i32,
                    uspan as u32,
                    &data.cases,
                    data.default,
                    default_unreachable,
                );
            }
            let mut slow = i128::MAX;
            let mut shigh = i128::MIN;
            for &(case, _) in &data.cases {
                let s = ty.sign_extend(case);
                if s < slow {
                    slow = s;
                }
                if s > shigh {
                    shigh = s;
                }
            }
            let sspan = if shigh >= slow { (shigh - slow) as u128 + 1 } else { u128::MAX };
            if sspan <= u128::from(count) * JUMP_TABLE_DENSITY && sspan <= u128::from(JUMP_TABLE_ENTRIES_MAX) && i32::try_from(slow).is_ok()
            {
                let mut sorted = data.cases.clone();
                sorted.sort_unstable_by_key(|&(case, _)| ty.sign_extend(case));
                return self.lower_jump_table(ty, reg, true, slow as i32, sspan as u32, &sorted, data.default, default_unreachable);
            }
        }
        if count >= 8 {
            let wide = self.widen(false, ty, reg);
            return self.lower_switch_bsearch(wide, &data.cases, data.default, default_unreachable);
        }
        self.lower_switch_linear(ty, width, reg, &data.cases, data.default, default_unreachable)
    }

    fn lower_switch_bitmask(
        &mut self,
        ty: Type,
        reg: VReg,
        low: i32,
        span: u32,
        hit: nanorust_ir::BlockCall,
        data: &nanorust_ir::JumpTableData,
    ) -> Lowered<()> {
        let mut mask = 0u64;
        for &(case, _) in &data.cases {
            let bit = (case - low as u128) as u32;
            mask |= 1u64 << bit;
        }
        let wide = self.widen(false, ty, reg);
        let idx = if low != 0 {
            let idx = self.int();
            self.copy(RegClass::Int, idx, wide);
            self.push(MInst::AluImm {
                op: AluOp::Sub,
                width: Width::W64,
                dst: virt(idx),
                imm: low,
            });
            idx
        } else {
            wide
        };
        let default = self.block_target(data.default, false)?;
        let test = self.new_block_id();
        self.s.func.edge(test, &[]);
        self.push(MInst::AluImm {
            op: AluOp::Cmp,
            width: Width::W64,
            dst: virt(idx),
            imm: span as i32 - 1,
        });
        self.push(MInst::Jcc {
            cond: Cond::A,
            taken: default,
            not_taken: test,
        });
        self.end();
        self.begin(test, &[]);
        let bits = self.imm_reg(mask as i64);
        let bt_width = if span <= 32 { Width::W32 } else { Width::W64 };
        self.push(MInst::Bt {
            width: bt_width,
            left: virt(bits),
            bit: virt(idx),
        });
        let taken = self.block_target(hit, false)?;
        let miss = self.block_target(data.default, false)?;
        self.push(MInst::Jcc {
            cond: Cond::B,
            taken,
            not_taken: miss,
        });
        self.end();
        Ok(())
    }

    fn byte_lut_label(&mut self, lut: [u8; 256]) -> crate::inst::Label {
        if let Some(pos) = self.s.byte_luts.iter().position(|existing| *existing == lut) {
            return crate::inst::Label(BYTE_LUT_LABEL_BASE + pos as u32);
        }
        let idx = self.s.byte_luts.len() as u32;
        self.s.byte_luts.push(lut);
        crate::inst::Label(BYTE_LUT_LABEL_BASE + idx)
    }

    fn try_lower_switch_byte_lut(&mut self, reg: VReg, data: &nanorust_ir::JumpTableData) -> Lowered<bool> {
        let body = self.body;
        let mut groups: Vec<(nanorust_ir::BlockCall, Vec<u8>)> = Vec::new();
        for &(c, call) in &data.cases {
            if c >= 256 || same_block_call(body, call, data.default) {
                continue;
            }
            if let Some((_, list)) = groups.iter_mut().find(|(gc, _)| same_block_call(body, *gc, call)) {
                list.push(c as u8);
            } else {
                groups.push((call, vec![c as u8]));
            }
        }
        if groups.is_empty() || groups.len() > 8 {
            return Ok(false);
        }

        enum ArmEnd {
            Jump {
                dest: nanorust_ir::Block,
                args: Vec<Value>,
            },
            Brif {
                cond: Value,
                then_blk: nanorust_ir::Block,
                then_args: Vec<Value>,
                else_blk: nanorust_ir::Block,
                else_args: Vec<Value>,
            },
        }

        let parse_arm = |call: nanorust_ir::BlockCall| -> Option<(ArmEnd, Option<nanorust_ir::Block>)> {
            let bc = body.block_call(call);
            let tb = bc.block;
            let cargs = body.list(bc.args);
            if !cargs.is_empty() || !body.blocks[tb].params.is_empty() || body.blocks[tb].cold || body.blocks[tb].catch {
                return Some((
                    ArmEnd::Jump {
                        dest: tb,
                        args: cargs.to_vec(),
                    },
                    None,
                ));
            }
            let insts = &body.blocks[tb].insts;
            if insts.is_empty() || insts.len() - 1 > 4 {
                return Some((
                    ArmEnd::Jump {
                        dest: tb,
                        args: Vec::new(),
                    },
                    None,
                ));
            }
            for &inst in &insts[..insts.len() - 1] {
                let ok = matches!(
                    body.insts[inst],
                    InstData::Iconst { .. }
                        | InstData::Binary {
                            op: nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Isub,
                            ..
                        }
                );
                if !ok {
                    return None;
                }
            }
            match body.insts[insts[insts.len() - 1]] {
                InstData::Jump { dest } => {
                    let mc = body.block_call(dest);
                    Some((
                        ArmEnd::Jump {
                            dest: mc.block,
                            args: body.list(mc.args).to_vec(),
                        },
                        Some(tb),
                    ))
                }
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    let tc = body.block_call(then_dest);
                    let ec = body.block_call(else_dest);
                    Some((
                        ArmEnd::Brif {
                            cond: body.resolve(cond),
                            then_blk: tc.block,
                            then_args: body.list(tc.args).to_vec(),
                            else_blk: ec.block,
                            else_args: body.list(ec.args).to_vec(),
                        },
                        Some(tb),
                    ))
                }
                _ => None,
            }
        };

        let Some((def_end, def_arm)) = parse_arm(data.default) else {
            return Ok(false);
        };
        let mut arm_ends: Vec<(Vec<u8>, ArmEnd, Option<nanorust_ir::Block>)> = Vec::with_capacity(groups.len());
        for (gcall, bytes) in &groups {
            let Some((end, arm)) = parse_arm(*gcall) else {
                return Ok(false);
            };
            arm_ends.push((bytes.clone(), end, arm));
        }

        let (shared_cond, primary_blk, def_primary, secondary_blk, def_secondary) = match &def_end {
            ArmEnd::Jump { dest, args } => {
                for (_, end, _) in &arm_ends {
                    match end {
                        ArmEnd::Jump { dest: gd, args: ga } if gd == dest && ga.len() == args.len() => {}
                        _ => return Ok(false),
                    }
                }
                (None, *dest, args.as_slice(), None, None)
            }
            ArmEnd::Brif {
                cond,
                then_blk,
                then_args,
                else_blk,
                else_args,
            } => {
                for (_, end, _) in &arm_ends {
                    match end {
                        ArmEnd::Brif {
                            cond: gc,
                            then_blk: gt,
                            then_args: gta,
                            else_blk: ge,
                            else_args: gea,
                        } if gc == cond
                            && gt == then_blk
                            && ge == else_blk
                            && gta.len() == then_args.len()
                            && gea.len() == else_args.len() => {}
                        _ => return Ok(false),
                    }
                }
                (
                    Some(*cond),
                    *then_blk,
                    then_args.as_slice(),
                    Some(*else_blk),
                    Some(else_args.as_slice()),
                )
            }
        };

        if !self.uses_machine_params(primary_blk) {
            return Ok(false);
        }
        if let Some(sb) = secondary_blk
            && !self.uses_machine_params(sb)
        {
            return Ok(false);
        }
        if self.s.avx2.active {
            return Ok(false);
        }
        if def_primary.is_empty() {
            return Ok(false);
        }

        let mut switch_in: std::collections::BTreeMap<nanorust_ir::Block, u32> = std::collections::BTreeMap::new();
        *switch_in.entry(body.block_call(data.default).block).or_insert(0) += 1;
        for (gcall, bytes) in &groups {
            *switch_in.entry(body.block_call(*gcall).block).or_insert(0) += bytes.len() as u32;
        }
        let mut arm_blocks: Vec<nanorust_ir::Block> = Vec::new();
        if let Some(ab) = def_arm {
            arm_blocks.push(ab);
        }
        for (_, _, ab) in &arm_ends {
            if let Some(ab) = *ab
                && !arm_blocks.contains(&ab)
            {
                arm_blocks.push(ab);
            }
        }
        for &ab in &arm_blocks {
            if self.s.block_lowered[ab.index()] || switch_in.get(&ab).copied().unwrap_or(0) != self.s.incoming[ab] {
                return Ok(false);
            }
        }
        let in_arm = |v: Value| -> bool {
            let v = body.resolve(v);
            match body.values[v].def {
                nanorust_ir::ValueDef::Result(inst, _) => arm_blocks.iter().any(|&ab| body.blocks[ab].insts.contains(&inst)),
                nanorust_ir::ValueDef::Param(b, _) => arm_blocks.contains(&b),
                _ => false,
            }
        };
        if let Some(c) = shared_cond
            && in_arm(c)
        {
            return Ok(false);
        }

        let is_inc1 = |v: Value, base: Value| -> bool {
            let v = body.resolve(v);
            let base = body.resolve(base);
            match self.defining(v) {
                Some(InstData::Binary {
                    op: nanorust_ir::BinaryOp::Iadd,
                    args: [a, b],
                }) => {
                    let a = body.resolve(*a);
                    let b = body.resolve(*b);
                    (a == base && self.const_of(b) == Some(1)) || (b == base && self.const_of(a) == Some(1))
                }
                _ => false,
            }
        };

        enum LutParam {
            Same(Value),
            IncBits {
                base: Value,
                bit_mask: u8,
                width: Width,
            },
            BitFlag {
                bit_mask: u8,
            },
            ConstSelect {
                default_v: Value,
                updates: Vec<(usize, Value)>,
                ty: Type,
            },
        }

        let analyze_args = |def_args: &[Value], get_gargs: &dyn Fn(&ArmEnd) -> &[Value]| -> Option<Vec<LutParam>> {
            let mut plans = Vec::with_capacity(def_args.len());
            let mut diffs_total = 0usize;
            for (pi, &dv_raw) in def_args.iter().enumerate() {
                let dv = body.resolve(dv_raw);
                let ty = body.value_type(dv);
                let mut diffs: Vec<(usize, Value)> = Vec::new();
                for (gi, (_, end, _)) in arm_ends.iter().enumerate() {
                    let gv = body.resolve(get_gargs(end)[pi]);
                    if gv != dv {
                        diffs.push((gi, gv));
                    }
                }
                if diffs.is_empty() {
                    if in_arm(dv) {
                        return None;
                    }
                    plans.push(LutParam::Same(dv));
                    continue;
                }
                diffs_total += 1;
                if diffs_total > 6 || !(ty.is_int() || ty == Type::Ptr) || ty == Type::I128 {
                    return None;
                }
                if !in_arm(dv) && diffs.iter().all(|&(_, gv)| is_inc1(gv, dv)) {
                    let mut bit_mask = 0u8;
                    for &(gi, _) in &diffs {
                        bit_mask |= 1u8 << gi;
                    }
                    plans.push(LutParam::IncBits {
                        base: dv,
                        bit_mask,
                        width: op_width(ty),
                    });
                    continue;
                }
                if self.const_of(dv) == Some(0) && diffs.iter().all(|&(_, gv)| self.const_of(gv) == Some(1)) {
                    let mut bit_mask = 0u8;
                    for &(gi, _) in &diffs {
                        bit_mask |= 1u8 << gi;
                    }
                    plans.push(LutParam::BitFlag { bit_mask });
                    continue;
                }
                let dv_ok = !in_arm(dv) || self.const_of(dv).is_some();
                let all_ok = dv_ok && diffs.iter().all(|&(_, gv)| !in_arm(gv) || self.const_of(gv).is_some());
                if !all_ok {
                    return None;
                }
                plans.push(LutParam::ConstSelect {
                    default_v: dv,
                    updates: diffs,
                    ty,
                });
            }
            Some(plans)
        };

        let Some(primary_plans) = analyze_args(def_primary, &|end| match end {
            ArmEnd::Jump { args, .. } => args,
            ArmEnd::Brif { then_args, .. } => then_args,
        }) else {
            return Ok(false);
        };
        let secondary_plans = if let Some(ds) = def_secondary {
            let Some(sp) = analyze_args(ds, &|end| match end {
                ArmEnd::Brif { else_args, .. } => else_args,
                ArmEnd::Jump { .. } => unreachable!(),
            }) else {
                return Ok(false);
            };
            Some(sp)
        } else {
            None
        };

        let mut lut = [0u8; 256];
        for (gi, (bytes, _, _)) in arm_ends.iter().enumerate() {
            let bit = 1u8 << gi;
            for &b in bytes {
                lut[b as usize] |= bit;
            }
        }
        let lut_label = self.byte_lut_label(lut);
        let wide_b = self.widen(false, Type::I8, reg);
        let lut_ptr = self.int();
        self.push(MInst::Lea {
            dst: virt(lut_ptr),
            src: Amode::Label {
                label: lut_label,
                addend: 0,
            },
        });
        let cls = self.int();
        self.push(MInst::Load {
            width: Width::W8,
            extend: Extend::Zero,
            dst: virt(cls),
            src: Amode::Base {
                base: virt(lut_ptr),
                index: Some((virt(wide_b), crate::inst::Scale::S1)),
                disp: 0,
            },
        });

        let mut inc_cache: Vec<(Value, u8, Width, VReg)> = Vec::new();
        let mut flag_cache: Vec<(u8, VReg)> = Vec::new();
        let mut eval_plans = |this: &mut Self, plans: &[LutParam]| -> Lowered<Vec<VReg>> {
            let mut out = Vec::with_capacity(plans.len());
            for plan in plans {
                match plan {
                    LutParam::Same(v) => match this.get(*v)? {
                        Vals::One(r) => out.push(r),
                        Vals::Two(lo, hi) => {
                            out.push(lo);
                            out.push(hi);
                        }
                    },
                    LutParam::IncBits { base, bit_mask, width } => {
                        if let Some(&(_, _, _, cached)) =
                            inc_cache.iter().find(|&&(b, m, w, _)| b == *base && m == *bit_mask && w == *width)
                        {
                            out.push(cached);
                            continue;
                        }
                        let base_r = this.get_one(*base)?;
                        let dst = this.int();
                        this.copy(RegClass::Int, dst, base_r);
                        if bit_mask.count_ones() == 1 {
                            let bit = bit_mask.trailing_zeros() as u8;
                            this.push(MInst::BtImm {
                                width: Width::W32,
                                left: virt(cls),
                                bit,
                            });
                            this.push(MInst::AluImm {
                                op: AluOp::Adc,
                                width: *width,
                                dst: virt(dst),
                                imm: 0,
                            });
                        } else {
                            let tmp = this.int();
                            this.push(MInst::TestImm {
                                width: Width::W32,
                                left: virt(cls),
                                imm: i32::from(*bit_mask),
                            });
                            this.push(MInst::Setcc {
                                cond: Cond::Ne,
                                dst: virt(tmp),
                            });
                            let z = this.int();
                            this.push(MInst::Extend {
                                signed: false,
                                from: Width::W8,
                                to: Width::W32,
                                dst: virt(z),
                                src: virt(tmp),
                            });
                            this.push(MInst::Alu {
                                op: AluOp::Add,
                                width: *width,
                                dst: virt(dst),
                                src: virt(z),
                            });
                        }
                        inc_cache.push((*base, *bit_mask, *width, dst));
                        out.push(dst);
                    }
                    LutParam::BitFlag { bit_mask, .. } => {
                        if let Some(&(_, cached)) = flag_cache.iter().find(|&&(m, _)| m == *bit_mask) {
                            out.push(cached);
                            continue;
                        }
                        let dst = this.int();
                        if bit_mask.count_ones() == 1 {
                            let bit = bit_mask.trailing_zeros() as u8;
                            this.copy(RegClass::Int, dst, cls);
                            if bit > 0 {
                                this.push(MInst::Shift {
                                    op: ShiftOp::Shr,
                                    width: Width::W32,
                                    dst: virt(dst),
                                    amount: bit,
                                });
                            }
                            if (*bit_mask as usize) < (1usize << (groups.len() - 1)) {
                                this.push(MInst::AluImm {
                                    op: AluOp::And,
                                    width: Width::W32,
                                    dst: virt(dst),
                                    imm: 1,
                                });
                            }
                        } else {
                            let b = this.int();
                            this.push(MInst::TestImm {
                                width: Width::W32,
                                left: virt(cls),
                                imm: i32::from(*bit_mask),
                            });
                            this.push(MInst::Setcc {
                                cond: Cond::Ne,
                                dst: virt(b),
                            });
                            this.push(MInst::Extend {
                                signed: false,
                                from: Width::W8,
                                to: Width::W32,
                                dst: virt(dst),
                                src: virt(b),
                            });
                        }
                        flag_cache.push((*bit_mask, dst));
                        out.push(dst);
                    }
                    LutParam::ConstSelect { default_v, updates, ty } => {
                        let width = op_width(*ty);
                        let mut cur = if let Some(k) = this.const_of(*default_v) {
                            this.imm_reg(ty.sign_extend(k) as i64)
                        } else {
                            this.get_one(*default_v)?
                        };
                        for &(gi, gv) in updates {
                            let val = if let Some(k) = this.const_of(gv) {
                                this.imm_reg(ty.sign_extend(k) as i64)
                            } else {
                                this.get_one(gv)?
                            };
                            let next = this.int();
                            this.copy(RegClass::Int, next, cur);
                            this.push(MInst::BtImm {
                                width: Width::W32,
                                left: virt(cls),
                                bit: gi as u8,
                            });
                            this.push(MInst::Cmov {
                                cond: Cond::B,
                                width,
                                dst: virt(next),
                                src: virt(val),
                            });
                            cur = next;
                        }
                        out.push(cur);
                    }
                }
            }
            Ok(out)
        };

        let p_regs = eval_plans(self, &primary_plans)?;
        let p_id = self.s.block_ids[primary_blk];
        if let (Some(cond_val), Some(sb), Some(splans)) = (shared_cond, secondary_blk, secondary_plans) {
            let s_regs = eval_plans(self, &splans)?;
            let s_id = self.s.block_ids[sb];
            let flag = self.emit_cond_flag(cond_val)?;
            let t_target = if p_regs.is_empty() {
                self.s.func.edge(p_id, &[]);
                p_id
            } else {
                let eid = self.new_block_id();
                self.s.func.edge(eid, &[]);
                eid
            };
            let e_target = if s_regs.is_empty() {
                self.s.func.edge(s_id, &[]);
                s_id
            } else {
                let eid = self.new_block_id();
                self.s.func.edge(eid, &[]);
                eid
            };
            self.push(MInst::Jcc {
                cond: flag,
                taken: t_target,
                not_taken: e_target,
            });
            self.end();
            if !p_regs.is_empty() {
                self.begin(t_target, &[]);
                self.s.func.edge(p_id, &p_regs);
                self.push(MInst::Jmp { target: p_id });
                self.end();
            }
            if !s_regs.is_empty() {
                self.begin(e_target, &[]);
                self.s.func.edge(s_id, &s_regs);
                self.push(MInst::Jmp { target: s_id });
                self.end();
            }
        } else {
            self.s.func.edge(p_id, &p_regs);
            self.push(MInst::Jmp { target: p_id });
            self.end();
        }
        for ab in arm_blocks {
            self.s.lut_skipped[ab.index()] = true;
        }
        Ok(true)
    }

    fn lower_switch_multi_bitmask(
        &mut self,
        ty: Type,
        reg: VReg,
        groups: &[(nanorust_ir::BlockCall, Vec<u128>)],
        default_call: nanorust_ir::BlockCall,
    ) -> Lowered<()> {
        let wide = self.widen(false, ty, reg);
        for (gi, (target_call, cases)) in groups.iter().enumerate() {
            let is_last = gi + 1 == groups.len();
            let next_group_blk = if is_last { 0 } else { self.new_block_id() };
            if cases.len() <= 2 {
                for (ci, &case) in cases.iter().enumerate() {
                    let is_last_case = ci + 1 == cases.len();
                    let miss = if is_last_case {
                        if is_last {
                            self.block_target(default_call, false)?
                        } else {
                            self.s.func.edge(next_group_blk, &[]);
                            next_group_blk
                        }
                    } else {
                        let mb = self.new_block_id();
                        self.s.func.edge(mb, &[]);
                        mb
                    };
                    let taken = self.block_target(*target_call, false)?;
                    let imm = case as i64;
                    match i32::try_from(imm) {
                        Ok(imm) => self.push(MInst::AluImm {
                            op: AluOp::Cmp,
                            width: Width::W64,
                            dst: virt(wide),
                            imm,
                        }),
                        Err(_) => {
                            let c = self.imm_reg(imm);
                            self.push(MInst::Alu {
                                op: AluOp::Cmp,
                                width: Width::W64,
                                dst: virt(wide),
                                src: virt(c),
                            });
                        }
                    }
                    self.push(MInst::Jcc {
                        cond: Cond::E,
                        taken,
                        not_taken: miss,
                    });
                    self.end();
                    if !is_last_case {
                        self.begin(miss, &[]);
                    }
                }
            } else {
                let ulow = cases[0];
                let uhigh = cases[cases.len() - 1];
                let (low, span) = if uhigh < 64 {
                    (0i32, (uhigh + 1) as u32)
                } else {
                    (ulow as i32, (uhigh - ulow + 1) as u32)
                };
                let idx = if low != 0 {
                    let idx = self.int();
                    self.copy(RegClass::Int, idx, wide);
                    self.push(MInst::AluImm {
                        op: AluOp::Sub,
                        width: Width::W64,
                        dst: virt(idx),
                        imm: low,
                    });
                    idx
                } else {
                    wide
                };
                let test = self.new_block_id();
                self.s.func.edge(test, &[]);
                self.push(MInst::AluImm {
                    op: AluOp::Cmp,
                    width: Width::W64,
                    dst: virt(idx),
                    imm: span as i32 - 1,
                });
                let range_miss = if is_last {
                    self.block_target(default_call, false)?
                } else {
                    self.s.func.edge(next_group_blk, &[]);
                    next_group_blk
                };
                self.push(MInst::Jcc {
                    cond: Cond::A,
                    taken: range_miss,
                    not_taken: test,
                });
                self.end();
                self.begin(test, &[]);
                if span <= 64 {
                    let mut mask = 0u64;
                    for &c in cases {
                        mask |= 1u64 << ((c - low as u128) as u32);
                    }
                    let bits = self.imm_reg(mask as i64);
                    let bt_width = if span <= 32 { Width::W32 } else { Width::W64 };
                    self.push(MInst::Bt {
                        width: bt_width,
                        left: virt(bits),
                        bit: virt(idx),
                    });
                } else {
                    let mut mask_lo = 0u64;
                    let mut mask_hi = 0u64;
                    for &c in cases {
                        let bit = (c - low as u128) as u32;
                        if bit < 64 {
                            mask_lo |= 1u64 << bit;
                        } else {
                            mask_hi |= 1u64 << (bit - 64);
                        }
                    }
                    let lo_reg = self.imm_reg(mask_lo as i64);
                    let hi_reg = self.imm_reg(mask_hi as i64);
                    let word = self.int();
                    self.copy(RegClass::Int, word, lo_reg);
                    self.push(MInst::AluImm {
                        op: AluOp::Cmp,
                        width: Width::W64,
                        dst: virt(idx),
                        imm: 64,
                    });
                    self.push(MInst::Cmov {
                        cond: Cond::Ae,
                        width: Width::W64,
                        dst: virt(word),
                        src: virt(hi_reg),
                    });
                    self.push(MInst::Bt {
                        width: Width::W64,
                        left: virt(word),
                        bit: virt(idx),
                    });
                }
                let taken = self.block_target(*target_call, false)?;
                let bt_miss = if is_last {
                    self.block_target(default_call, false)?
                } else {
                    self.s.func.edge(next_group_blk, &[]);
                    next_group_blk
                };
                self.push(MInst::Jcc {
                    cond: Cond::B,
                    taken,
                    not_taken: bt_miss,
                });
                self.end();
            }
            if !is_last {
                self.begin(next_group_blk, &[]);
            }
        }
        Ok(())
    }

    fn lower_switch_bsearch(
        &mut self,
        wide: VReg,
        cases: &[(u128, nanorust_ir::BlockCall)],
        default: nanorust_ir::BlockCall,
        default_unreachable: bool,
    ) -> Lowered<()> {
        if cases.len() <= 4 {
            for (index, (case, call)) in cases.iter().enumerate() {
                if default_unreachable && index + 1 == cases.len() {
                    let target = self.block_target(*call, true)?;
                    self.push(MInst::Jmp { target });
                    self.end();
                    return Ok(());
                }
                let taken = self.block_target(*call, false)?;
                let next = self.new_block_id();
                self.s.func.edge(next, &[]);
                let imm = *case as i64;
                match i32::try_from(imm) {
                    Ok(imm) => self.push(MInst::AluImm {
                        op: AluOp::Cmp,
                        width: Width::W64,
                        dst: virt(wide),
                        imm,
                    }),
                    Err(_) => {
                        let c = self.imm_reg(imm);
                        self.push(MInst::Alu {
                            op: AluOp::Cmp,
                            width: Width::W64,
                            dst: virt(wide),
                            src: virt(c),
                        });
                    }
                }
                self.push(MInst::Jcc {
                    cond: Cond::E,
                    taken,
                    not_taken: next,
                });
                self.end();
                self.begin(next, &[]);
            }
            let target = self.block_target(default, true)?;
            self.push(MInst::Jmp { target });
            self.end();
            return Ok(());
        }
        let mid = cases.len() / 2;
        let pivot = cases[mid].0 as i64;
        let left_block = self.new_block_id();
        let right_block = self.new_block_id();
        self.s.func.edge(left_block, &[]);
        self.s.func.edge(right_block, &[]);
        match i32::try_from(pivot) {
            Ok(imm) => self.push(MInst::AluImm {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: virt(wide),
                imm,
            }),
            Err(_) => {
                let c = self.imm_reg(pivot);
                self.push(MInst::Alu {
                    op: AluOp::Cmp,
                    width: Width::W64,
                    dst: virt(wide),
                    src: virt(c),
                });
            }
        }
        self.push(MInst::Jcc {
            cond: Cond::B,
            taken: left_block,
            not_taken: right_block,
        });
        self.end();
        self.begin(left_block, &[]);
        self.lower_switch_bsearch(wide, &cases[..mid], default, default_unreachable)?;
        self.begin(right_block, &[]);
        self.lower_switch_bsearch(wide, &cases[mid..], default, default_unreachable)
    }

    fn lower_switch_linear(
        &mut self,
        ty: Type,
        width: Width,
        reg: VReg,
        cases: &[(u128, nanorust_ir::BlockCall)],
        default: nanorust_ir::BlockCall,
        default_unreachable: bool,
    ) -> Lowered<()> {
        for (index, (case, call)) in cases.iter().enumerate() {
            if default_unreachable && index + 1 == cases.len() {
                let target = self.block_target(*call, true)?;
                self.push(MInst::Jmp { target });
                self.end();
                return Ok(());
            }
            let taken = self.block_target(*call, false)?;
            let next = self.new_block_id();
            self.s.func.edge(next, &[]);
            let imm = ty.sign_extend(*case);
            match i32::try_from(imm) {
                Ok(imm) => self.push(MInst::AluImm {
                    op: AluOp::Cmp,
                    width,
                    dst: virt(reg),
                    imm,
                }),
                Err(_) => {
                    let wide = self.imm_reg(imm as i64);
                    self.push(MInst::Alu {
                        op: AluOp::Cmp,
                        width,
                        dst: virt(reg),
                        src: virt(wide),
                    });
                }
            }
            self.push(MInst::Jcc {
                cond: Cond::E,
                taken,
                not_taken: next,
            });
            self.end();
            self.begin(next, &[]);
        }
        let target = self.block_target(default, true)?;
        self.push(MInst::Jmp { target });
        self.end();
        Ok(())
    }

    fn unreachable_block(&self, call: nanorust_ir::BlockCall) -> bool {
        let block = self.body.block_call(call).block;
        let data = &self.body.blocks[block];
        data.params.is_empty() && matches!(data.insts.first().map(|inst| &self.body.insts[*inst]), Some(InstData::Unreachable))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_jump_table(
        &mut self,
        ty: Type,
        reg: VReg,
        signed: bool,
        low: i32,
        span: u32,
        cases_slice: &[(u128, nanorust_ir::BlockCall)],
        default_call: nanorust_ir::BlockCall,
        default_unreachable: bool,
    ) -> Lowered<()> {
        let index = self.int();
        let wide = self.widen(signed, ty, reg);
        self.copy(RegClass::Int, index, wide);
        let cmp_width = if !signed && matches!(ty, Type::I8 | Type::I16 | Type::I32) {
            Width::W32
        } else {
            Width::W64
        };
        if low != 0 {
            self.push(MInst::AluImm {
                op: AluOp::Sub,
                width: cmp_width,
                dst: virt(index),
                imm: low,
            });
        }
        let omit_bounds = default_unreachable || (!signed && ty == Type::I8 && low == 0 && span == 256);
        if !omit_bounds {
            let default = self.block_target(default_call, false)?;
            let dispatch = self.new_block_id();
            self.s.func.edge(dispatch, &[]);
            self.push(MInst::AluImm {
                op: AluOp::Cmp,
                width: cmp_width,
                dst: virt(index),
                imm: span as i32 - 1,
            });
            self.push(MInst::Jcc {
                cond: Cond::A,
                taken: default,
                not_taken: dispatch,
            });
            self.end();
            self.begin(dispatch, &[]);
        }
        let mut entries = self.s.table_pool.pop().unwrap_or_default();
        entries.clear();
        entries.reserve(span as usize);
        let mut targets = std::mem::take(&mut self.s.switch_targets);
        targets.clear();
        let mut cases = cases_slice.iter().peekable();
        let has_holes = span as usize > cases_slice.len();
        let default_direct = if has_holes {
            match self.block_target(default_call, false) {
                Ok(target) => target,
                Err(err) => {
                    self.s.switch_targets = targets;
                    self.s.table_pool.push(entries);
                    return Err(err);
                }
            }
        } else {
            0
        };
        for offset in 0..span {
            let value = (i128::from(low) + i128::from(offset)) as u128 & ty.mask();
            let target = match cases.peek() {
                Some((case, call)) if *case == value => {
                    let call = *call;
                    cases.next();
                    if let Some(&(_, target)) = targets.iter().find(|&&(k, _)| k == call.0) {
                        target
                    } else {
                        let target = match self.block_target(call, false) {
                            Ok(target) => target,
                            Err(err) => {
                                self.s.switch_targets = targets;
                                self.s.table_pool.push(entries);
                                return Err(err);
                            }
                        };
                        targets.push((call.0, target));
                        target
                    }
                }
                _ => default_direct,
            };
            entries.push(target);
        }
        self.s.switch_targets = targets;
        assert!(cases.next().is_none(), "every case lands in the table");
        let table = self.s.tables.len() as u32;
        self.s.tables.push(entries);
        let label = crate::inst::Label(BLOCK_LABEL_TABLE_BASE + table);
        let base = self.int();
        let entry = self.int();
        self.push(MInst::Lea {
            dst: virt(base),
            src: Amode::Label { label, addend: 0 },
        });
        self.push(MInst::Load {
            width: Width::W32,
            extend: Extend::Sign,
            dst: virt(entry),
            src: Amode::Base {
                base: virt(base),
                index: Some((virt(index), crate::inst::Scale::S4)),
                disp: 0,
            },
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W64,
            dst: virt(entry),
            src: virt(base),
        });
        self.push(MInst::JumpTable {
            target: virt(entry),
            table,
        });
        self.end();
        Ok(())
    }

    fn lower_switch_wide(&mut self, arg: Value, data: &nanorust_ir::JumpTableData) -> Lowered<()> {
        let (lo, hi) = self.get_two(arg)?;
        for (case, call) in &data.cases {
            let low = self.imm_reg(*case as u64 as i64);
            let high = self.imm_reg((*case >> 64) as u64 as i64);
            let taken = self.block_target(*call, false)?;
            let next = self.new_block_id();
            self.s.func.edge(next, &[]);
            self.push(MInst::Alu {
                op: AluOp::Xor,
                width: Width::W64,
                dst: virt(low),
                src: virt(lo),
            });
            self.push(MInst::Alu {
                op: AluOp::Xor,
                width: Width::W64,
                dst: virt(high),
                src: virt(hi),
            });
            self.push(MInst::Alu {
                op: AluOp::Or,
                width: Width::W64,
                dst: virt(low),
                src: virt(high),
            });
            self.push(MInst::Jcc {
                cond: Cond::E,
                taken,
                not_taken: next,
            });
            self.end();
            self.begin(next, &[]);
        }
        let target = self.block_target(data.default, true)?;
        self.push(MInst::Jmp { target });
        self.end();
        Ok(())
    }

    fn extend_for_abi(&mut self, kind: ParamKind, ty: Type, reg: VReg) -> VReg {
        let signed = match kind {
            ParamKind::Zext => false,
            ParamKind::Sext => true,
            _ => return reg,
        };
        if !matches!(ty, Type::I8 | Type::I16) {
            return reg;
        }
        let dst = self.int();
        self.push(MInst::Extend {
            signed,
            from: int_width(ty),
            to: Width::W32,
            dst: virt(dst),
            src: virt(reg),
        });
        dst
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn emit_vex_fma_fused(
        &mut self,
        base_kind: crate::inst::VexFmaKind,
        precision: Precision,
        scalar: bool,
        prefer_231: bool,
        dst: VReg,
        a_val: Value,
        b_val: Value,
        c_val: Value,
    ) -> Lowered<()> {
        let unwrap_fneg = |v: Value| -> Option<Value> {
            match self.defining(v) {
                Some(InstData::Unary {
                    op: nanorust_ir::UnaryOp::Fneg,
                    arg,
                }) if scalar => Some(*arg),
                _ => None,
            }
        };
        let mut a = a_val;
        let mut b = b_val;
        let mut c = c_val;
        let mut neg_prod = matches!(
            base_kind,
            crate::inst::VexFmaKind::Fnmadd213
                | crate::inst::VexFmaKind::Fnmsub213
                | crate::inst::VexFmaKind::Fnmadd231
                | crate::inst::VexFmaKind::Fnmsub231
        );
        let mut neg_c = matches!(
            base_kind,
            crate::inst::VexFmaKind::Fmsub213
                | crate::inst::VexFmaKind::Fnmsub213
                | crate::inst::VexFmaKind::Fmsub231
                | crate::inst::VexFmaKind::Fnmsub231
        );
        if let Some(a0) = unwrap_fneg(a) {
            a = a0;
            neg_prod = !neg_prod;
        } else if let Some(b0) = unwrap_fneg(b) {
            b = b0;
            neg_prod = !neg_prod;
        }
        if let Some(c0) = unwrap_fneg(c) {
            c = c0;
            neg_c = !neg_c;
        }
        let folded_b = if prefer_231 { self.folded_load_of(b) } else { None };
        let folded_a = if prefer_231 && folded_b.is_none() {
            self.folded_load_of(a)
        } else {
            None
        };
        let c_is_acc = matches!(self.body.values[self.body.resolve(c)].def, nanorust_ir::ValueDef::Param { .. })
            || matches!(
                self.defining(c),
                Some(InstData::X86 {
                    op: nanorust_ir::X86Op::Fmadd32 | nanorust_ir::X86Op::Fmadd64,
                    ..
                }) | Some(InstData::Arm {
                    op: nanorust_ir::ArmOp::Fmla32 | nanorust_ir::ArmOp::Fmla64,
                    ..
                }) | Some(InstData::Call { .. })
            );
        if prefer_231 && (folded_b.is_some() || folded_a.is_some() || c_is_acc) {
            let kind = match (neg_prod, neg_c) {
                (false, false) => crate::inst::VexFmaKind::Fmadd231,
                (false, true) => crate::inst::VexFmaKind::Fmsub231,
                (true, false) => crate::inst::VexFmaKind::Fnmadd231,
                (true, true) => crate::inst::VexFmaKind::Fnmsub231,
            };
            if let Some((offset, addr)) = folded_b {
                let a_reg = self.get_one(a)?;
                let c_reg = self.get_one(c)?;
                let src2 = self.amode(addr, offset)?;
                self.copy(RegClass::Float, dst, c_reg);
                self.push(MInst::VexFmaMem {
                    kind,
                    wide: false,
                    precision,
                    scalar,
                    dst: virt(dst),
                    src1: virt(a_reg),
                    src2,
                });
                return Ok(());
            }
            if let Some((offset, addr)) = folded_a {
                let b_reg = self.get_one(b)?;
                let c_reg = self.get_one(c)?;
                let src2 = self.amode(addr, offset)?;
                self.copy(RegClass::Float, dst, c_reg);
                self.push(MInst::VexFmaMem {
                    kind,
                    wide: false,
                    precision,
                    scalar,
                    dst: virt(dst),
                    src1: virt(b_reg),
                    src2,
                });
                return Ok(());
            }
            let a_reg = self.get_one(a)?;
            let b_reg = self.get_one(b)?;
            let c_reg = self.get_one(c)?;
            self.copy(RegClass::Float, dst, c_reg);
            self.push(MInst::VexFma {
                kind,
                wide: false,
                precision,
                scalar,
                dst: virt(dst),
                src1: virt(a_reg),
                src2: virt(b_reg),
            });
            return Ok(());
        }
        let kind = match (neg_prod, neg_c) {
            (false, false) => crate::inst::VexFmaKind::Fmadd213,
            (false, true) => crate::inst::VexFmaKind::Fmsub213,
            (true, false) => crate::inst::VexFmaKind::Fnmadd213,
            (true, true) => crate::inst::VexFmaKind::Fnmsub213,
        };
        let a_reg = self.get_one(a)?;
        let b_reg = self.get_one(b)?;
        let c_reg = self.get_one(c)?;
        self.copy(RegClass::Float, dst, a_reg);
        self.push(MInst::VexFma {
            kind,
            wide: false,
            precision,
            scalar,
            dst: virt(dst),
            src1: virt(b_reg),
            src2: virt(c_reg),
        });
        Ok(())
    }

    fn try_lower_x86_intrinsic(&mut self, inst: Inst, callee: nanorust_ir::Callee, args: &[Value]) -> Lowered<bool> {
        let nanorust_ir::Callee::Direct(func) = callee else {
            return Ok(false);
        };
        let f = self.module.func(func);
        if self.features & nanorust_ir::features::FMA != 0
            && f.body.is_none()
            && args.len() == 3
            && matches!(f.name.as_str(), "fma" | "fmaf")
        {
            let precision = if f.name == "fma" { Precision::F64 } else { Precision::F32 };
            let dst = self.result(inst, 0).one();
            self.emit_vex_fma_fused(
                crate::inst::VexFmaKind::Fmadd231,
                precision,
                true,
                true,
                dst,
                args[0],
                args[1],
                args[2],
            )?;
            return Ok(true);
        }
        let Some(rest) = f.name.strip_prefix("__nanorust_x86_") else {
            return Ok(false);
        };
        match rest {
            "vfmadd213pd_256" | "vfmadd213ps_256" | "vfmsub213pd_256" | "vfmsub213ps_256" | "vfnmadd213pd_256" | "vfnmadd213ps_256"
            | "vfnmsub213pd_256" | "vfnmsub213ps_256" => {
                let kind = if rest.starts_with("vfmadd") {
                    crate::inst::VexFmaKind::Fmadd213
                } else if rest.starts_with("vfmsub") {
                    crate::inst::VexFmaKind::Fmsub213
                } else if rest.starts_with("vfnmadd") {
                    crate::inst::VexFmaKind::Fnmadd213
                } else {
                    crate::inst::VexFmaKind::Fnmsub213
                };
                let precision = if rest.contains("pd") { Precision::F64 } else { Precision::F32 };
                let dst_ptr = self.get_one(args[0])?;
                let a_ptr = self.get_one(args[1])?;
                let b_ptr = self.get_one(args[2])?;
                let c_ptr = self.get_one(args[3])?;
                self.push(MInst::Vex256FmaMem {
                    kind,
                    precision,
                    dst_ptr: virt(dst_ptr),
                    a_ptr: virt(a_ptr),
                    b_ptr: virt(b_ptr),
                    c_ptr: virt(c_ptr),
                });
                return Ok(true);
            }
            "vpsllvd_256" | "vpsrlvd_256" | "vpsravd_256" | "vpsllvq_256" | "vpsrlvq_256" => {
                let op = match rest {
                    "vpsllvd_256" => crate::inst::VexVarShiftOp::SllD,
                    "vpsrlvd_256" => crate::inst::VexVarShiftOp::SrlD,
                    "vpsravd_256" => crate::inst::VexVarShiftOp::SraD,
                    "vpsllvq_256" => crate::inst::VexVarShiftOp::SllQ,
                    _ => crate::inst::VexVarShiftOp::SrlQ,
                };
                let dst_ptr = self.get_one(args[0])?;
                let a_ptr = self.get_one(args[1])?;
                let b_ptr = self.get_one(args[2])?;
                self.push(MInst::Vex256VarShiftMem {
                    op,
                    dst_ptr: virt(dst_ptr),
                    a_ptr: virt(a_ptr),
                    b_ptr: virt(b_ptr),
                });
                return Ok(true);
            }
            _ => {}
        }
        let dst = self.result(inst, 0).one();
        match rest {
            "cvtsd2si" => {
                let src = self.get_one(args[0])?;
                self.push(MInst::CvtFloatToIntRound {
                    width: Width::W32,
                    precision: Precision::F64,
                    dst: virt(dst),
                    src: virt(src),
                });
                return Ok(true);
            }
            "cvtsd2si64" => {
                let src = self.get_one(args[0])?;
                self.push(MInst::CvtFloatToIntRound {
                    width: Width::W64,
                    precision: Precision::F64,
                    dst: virt(dst),
                    src: virt(src),
                });
                return Ok(true);
            }
            "cvtss2si" => {
                let src = self.get_one(args[0])?;
                self.push(MInst::CvtFloatToIntRound {
                    width: Width::W32,
                    precision: Precision::F32,
                    dst: virt(dst),
                    src: virt(src),
                });
                return Ok(true);
            }
            "cvtss2si64" => {
                let src = self.get_one(args[0])?;
                self.push(MInst::CvtFloatToIntRound {
                    width: Width::W64,
                    precision: Precision::F32,
                    dst: virt(dst),
                    src: virt(src),
                });
                return Ok(true);
            }
            "cvttsd2si" => {
                let src = self.get_one(args[0])?;
                self.push(MInst::CvtFloatToInt {
                    width: Width::W32,
                    precision: Precision::F64,
                    dst: virt(dst),
                    src: virt(src),
                });
                return Ok(true);
            }
            "cvttsd2si64" => {
                let src = self.get_one(args[0])?;
                self.push(MInst::CvtFloatToInt {
                    width: Width::W64,
                    precision: Precision::F64,
                    dst: virt(dst),
                    src: virt(src),
                });
                return Ok(true);
            }
            "cvttss2si" => {
                let src = self.get_one(args[0])?;
                self.push(MInst::CvtFloatToInt {
                    width: Width::W32,
                    precision: Precision::F32,
                    dst: virt(dst),
                    src: virt(src),
                });
                return Ok(true);
            }
            "cvttss2si64" => {
                let src = self.get_one(args[0])?;
                self.push(MInst::CvtFloatToInt {
                    width: Width::W64,
                    precision: Precision::F32,
                    dst: virt(dst),
                    src: virt(src),
                });
                return Ok(true);
            }
            "cvtps2dq" | "cvttps2dq" | "cvtpd2dq" | "cvttpd2dq" => {
                let src = self.get_one(args[0])?;
                let precision = if rest.contains("pd") { Precision::F64 } else { Precision::F32 };
                let truncate = rest.starts_with("cvtt");
                self.push(MInst::CvtPackedFloatToInt {
                    precision,
                    truncate,
                    dst: virt(dst),
                    src: virt(src),
                });
                return Ok(true);
            }
            "pmaddubsw" => {
                let a = self.get_one(args[0])?;
                let b = self.get_one(args[1])?;
                self.push(MInst::VexPackedRR {
                    op: crate::inst::VexPackedOp::Vpmaddubsw,
                    wide: false,
                    dst: virt(dst),
                    src1: virt(a),
                    src2: virt(b),
                });
                return Ok(true);
            }
            "vptestz256" | "vptestc256" | "vptestnzc256" => {
                if (self.features & nanorust_ir::features::AVX2) == nanorust_ir::features::AVX2 {
                    let a = self.get_ymm_pair(args[0], args[1])?;
                    let b = self.get_ymm_pair(args[2], args[3])?;
                    let cond = match rest {
                        "vptestz256" => Cond::E,
                        "vptestc256" => Cond::B,
                        _ => Cond::A,
                    };
                    self.push(MInst::VexPtest {
                        wide: true,
                        a: virt(a),
                        b: virt(b),
                    });
                    let byte = self.int();
                    self.push(MInst::Setcc { cond, dst: virt(byte) });
                    self.push(MInst::Extend {
                        signed: false,
                        from: Width::W8,
                        to: Width::W32,
                        dst: virt(dst),
                        src: virt(byte),
                    });
                } else {
                    let a0 = self.get_one(args[0])?;
                    let a1 = self.get_one(args[1])?;
                    let b0 = self.get_one(args[2])?;
                    let b1 = self.get_one(args[3])?;
                    let check_vec_zero = |this: &mut Self, v: VReg| -> VReg {
                        let tmp = this.float();
                        this.push(MInst::PackedImm {
                            op: crate::packed::PackedImmOp::Pshufd,
                            dst: virt(tmp),
                            src: virt(v),
                            imm: 0x4e,
                        });
                        this.push(MInst::Packed {
                            op: crate::packed::PackedOp::Por,
                            dst: virt(tmp),
                            src: virt(v),
                        });
                        let g = this.int();
                        this.push(MInst::MovFromXmm {
                            width: Width::W64,
                            dst: virt(g),
                            src: virt(tmp),
                        });
                        this.push(MInst::Test {
                            width: Width::W64,
                            left: virt(g),
                            right: virt(g),
                        });
                        let byte = this.int();
                        this.push(MInst::Setcc {
                            cond: Cond::E,
                            dst: virt(byte),
                        });
                        byte
                    };
                    let fold_op = |this: &mut Self, op: crate::packed::PackedOp| -> VReg {
                        let t0 = this.float();
                        this.push(MInst::Copy {
                            class: RegClass::Float,
                            dst: virt(t0),
                            src: virt(a0),
                        });
                        this.push(MInst::Packed {
                            op,
                            dst: virt(t0),
                            src: virt(b0),
                        });
                        let t1 = this.float();
                        this.push(MInst::Copy {
                            class: RegClass::Float,
                            dst: virt(t1),
                            src: virt(a1),
                        });
                        this.push(MInst::Packed {
                            op,
                            dst: virt(t1),
                            src: virt(b1),
                        });
                        this.push(MInst::Packed {
                            op: crate::packed::PackedOp::Por,
                            dst: virt(t0),
                            src: virt(t1),
                        });
                        t0
                    };
                    let flag_byte = match rest {
                        "vptestz256" => {
                            let v = fold_op(self, crate::packed::PackedOp::Pand);
                            check_vec_zero(self, v)
                        }
                        "vptestc256" => {
                            let v = fold_op(self, crate::packed::PackedOp::Pandn);
                            check_vec_zero(self, v)
                        }
                        _ => {
                            let v_and = fold_op(self, crate::packed::PackedOp::Pand);
                            let z = check_vec_zero(self, v_and);
                            let v_andn = fold_op(self, crate::packed::PackedOp::Pandn);
                            let c = check_vec_zero(self, v_andn);
                            let z32 = self.int();
                            self.push(MInst::Extend {
                                signed: false,
                                from: Width::W8,
                                to: Width::W32,
                                dst: virt(z32),
                                src: virt(z),
                            });
                            let c32 = self.int();
                            self.push(MInst::Extend {
                                signed: false,
                                from: Width::W8,
                                to: Width::W32,
                                dst: virt(c32),
                                src: virt(c),
                            });
                            self.push(MInst::Alu {
                                op: AluOp::Or,
                                width: Width::W32,
                                dst: virt(z32),
                                src: virt(c32),
                            });
                            let byte = self.int();
                            self.push(MInst::Setcc {
                                cond: Cond::E,
                                dst: virt(byte),
                            });
                            byte
                        }
                    };
                    self.push(MInst::Extend {
                        signed: false,
                        from: Width::W8,
                        to: Width::W32,
                        dst: virt(dst),
                        src: virt(flag_byte),
                    });
                }
                return Ok(true);
            }
            "vpsllvd" | "vpsrlvd" | "vpsravd" | "vpsllvq" | "vpsrlvq" => {
                let op = match rest {
                    "vpsllvd" => crate::inst::VexVarShiftOp::SllD,
                    "vpsrlvd" => crate::inst::VexVarShiftOp::SrlD,
                    "vpsravd" => crate::inst::VexVarShiftOp::SraD,
                    "vpsllvq" => crate::inst::VexVarShiftOp::SllQ,
                    _ => crate::inst::VexVarShiftOp::SrlQ,
                };
                let a = self.get_one(args[0])?;
                let b = self.get_one(args[1])?;
                self.push(MInst::VexVarShift {
                    op,
                    dst: virt(dst),
                    src: virt(a),
                    count: virt(b),
                });
                return Ok(true);
            }
            "vfmadd213pd" | "vfmadd213ps" | "vfmadd213sd" | "vfmadd213ss" | "vfmsub213pd" | "vfmsub213ps" | "vfmsub213sd"
            | "vfmsub213ss" | "vfnmadd213pd" | "vfnmadd213ps" | "vfnmadd213sd" | "vfnmadd213ss" | "vfnmsub213pd" | "vfnmsub213ps"
            | "vfnmsub213sd" | "vfnmsub213ss" => {
                let kind = if rest.starts_with("vfmadd") {
                    crate::inst::VexFmaKind::Fmadd213
                } else if rest.starts_with("vfmsub") {
                    crate::inst::VexFmaKind::Fmsub213
                } else if rest.starts_with("vfnmadd") {
                    crate::inst::VexFmaKind::Fnmadd213
                } else {
                    crate::inst::VexFmaKind::Fnmsub213
                };
                let precision = if rest.ends_with("pd") || rest.ends_with("sd") {
                    Precision::F64
                } else {
                    Precision::F32
                };
                let scalar = rest.ends_with("sd") || rest.ends_with("ss");
                self.emit_vex_fma_fused(kind, precision, scalar, false, dst, args[0], args[1], args[2])?;
                return Ok(true);
            }
            _ => {}
        }
        if let Some(hex) = rest.strip_prefix("roundss_").or_else(|| rest.strip_prefix("roundsd_"))
            && let Ok(mode) = u8::from_str_radix(hex, 16)
        {
            let precision = if rest.starts_with("roundsd_") {
                Precision::F64
            } else {
                Precision::F32
            };
            let a = self.get_one(args[0])?;
            let b = self.get_one(args[1])?;
            self.copy(RegClass::Float, dst, a);
            self.push(MInst::RoundScalarVec {
                precision,
                dst: virt(dst),
                src: virt(b),
                mode,
            });
            return Ok(true);
        }
        if let Some(hex) = rest.strip_prefix("roundps_").or_else(|| rest.strip_prefix("roundpd_"))
            && let Ok(mode) = u8::from_str_radix(hex, 16)
        {
            let precision = if rest.starts_with("roundpd_") {
                Precision::F64
            } else {
                Precision::F32
            };
            let src = self.get_one(args[0])?;
            self.push(MInst::RoundPacked {
                precision,
                dst: virt(dst),
                src: virt(src),
                mode,
            });
            return Ok(true);
        }
        Ok(false)
    }

    fn lower_call(&mut self, inst: Inst, callee: nanorust_ir::Callee, args: &[Value], landing_pad: u32) -> Lowered<()> {
        if self.try_lower_x86_intrinsic(inst, callee, args)? {
            return Ok(());
        }
        let sig = self.callee_signature(callee);
        if sig.call_conv == nanorust_ir::CallConv::PreserveNone && sig.variadic.is_some() {
            return unsupported("variadic preserve_none call");
        }
        let mut arg_locs = std::mem::take(&mut self.s.arg_locs);
        let stack_bytes = match classify_params_into(sig.call_conv, &sig.params, &mut arg_locs) {
            Ok(bytes) => bytes,
            Err(err) => {
                self.s.arg_locs = arg_locs;
                return Err(err);
            }
        };
        let returns = match classify_returns(&sig.returns) {
            Ok(returns) => returns,
            Err(err) => {
                self.s.arg_locs = arg_locs;
                return Err(err);
            }
        };
        let (target, skip) = match self.call_target(callee, args) {
            Ok(pair) => pair,
            Err(err) => {
                self.s.arg_locs = arg_locs;
                return Err(err);
            }
        };
        let args = &args[skip..];
        assert!(args.len() == arg_locs.len());
        let mut moves = std::mem::take(&mut self.s.call_moves);
        moves.clear();
        let mut direct: [(Gpr, DirectArg); 12] = [(Gpr::Rdi, DirectArg::Imm(0)); 12];
        let mut direct_len = 0usize;
        let mut uses = PRegSet::EMPTY;
        for (index, (arg, loc)) in args.iter().zip(arg_locs.iter()).enumerate() {
            let ty = self.value_type(*arg);
            let kind = sig.params[index].kind;
            if let ArgLoc::Int(gpr) = *loc
                && let Some(item) = self.try_direct_arg(*arg, ty, kind)
            {
                direct[direct_len] = (gpr, item);
                direct_len += 1;
                uses.insert(gpr_preg(gpr));
                continue;
            }
            if let ArgLoc::Stack { offset } = *loc
                && !ty.is_float()
                && ty != Type::I128
                && let Some(raw) = self.const_of(*arg)
            {
                let imm64 = self.abi_const(kind, ty, raw);
                if let Ok(imm32) = i32::try_from(imm64) {
                    self.push(MInst::StoreImm {
                        width: Width::W64,
                        imm: imm32,
                        dst: Amode::Outgoing { offset: offset as i32 },
                    });
                    continue;
                }
            }
            let vals = match self.get(*arg) {
                Ok(vals) => vals,
                Err(err) => {
                    self.s.arg_locs = arg_locs;
                    self.s.call_moves = moves;
                    return Err(err);
                }
            };
            match (*loc, vals) {
                (ArgLoc::Int(gpr), Vals::One(reg)) => {
                    let reg = self.extend_for_abi(kind, ty, reg);
                    moves.push((gpr_reg(gpr), reg, RegClass::Int));
                    uses.insert(gpr_preg(gpr));
                }
                (ArgLoc::IntPair(lo_gpr, hi_gpr), Vals::Two(lo, hi)) => {
                    moves.push((gpr_reg(lo_gpr), lo, RegClass::Int));
                    moves.push((gpr_reg(hi_gpr), hi, RegClass::Int));
                    uses.insert(gpr_preg(lo_gpr));
                    uses.insert(gpr_preg(hi_gpr));
                }
                (ArgLoc::Vector(number), vals) => {
                    let packed = self.pack_vector(vals);
                    moves.push((xmm_reg(number), packed, RegClass::Float));
                    uses.insert(xmm_preg(number));
                }
                (ArgLoc::StackVector { offset }, Vals::One(reg)) => {
                    self.push(MInst::VectorStore {
                        src: virt(reg),
                        dst: Amode::Outgoing { offset: offset as i32 },
                    });
                }
                (ArgLoc::Float(number), Vals::One(reg)) => {
                    moves.push((xmm_reg(number), reg, RegClass::Float));
                    uses.insert(xmm_preg(number));
                }
                (ArgLoc::Stack { offset }, Vals::One(reg)) => {
                    let dst = Amode::Outgoing { offset: offset as i32 };
                    if ty.is_float() {
                        self.push(MInst::FloatStore {
                            precision: precision(ty),
                            src: virt(reg),
                            dst,
                        });
                    } else {
                        let reg = self.extend_for_abi(kind, ty, reg);
                        self.push(MInst::Store {
                            width: Width::W64,
                            src: virt(reg),
                            dst,
                        });
                    }
                }
                (ArgLoc::ByVal { offset, size }, Vals::One(pointer)) => {
                    if let nanorust_ir::ParamKind::ByVal { align, .. } = sig.params[index].kind {
                        self.outgoing_align = self.outgoing_align.max(align);
                    }
                    self.push(MInst::Lea {
                        dst: gpr_reg(Gpr::Rdi),
                        src: Amode::Outgoing { offset: offset as i32 },
                    });
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: gpr_reg(Gpr::Rsi),
                        src: virt(pointer),
                    });
                    self.push(MInst::MovImm {
                        width: Width::W32,
                        dst: gpr_reg(Gpr::Rcx),
                        imm: i64::from(size),
                    });
                    self.push(MInst::RepMovsb);
                }
                (ArgLoc::StackPair { offset }, Vals::Two(lo, hi)) => {
                    let offset = offset as i32;
                    self.push(MInst::Store {
                        width: Width::W64,
                        src: virt(lo),
                        dst: Amode::Outgoing { offset },
                    });
                    self.push(MInst::Store {
                        width: Width::W64,
                        src: virt(hi),
                        dst: Amode::Outgoing { offset: offset + 8 },
                    });
                }
                _ => unreachable!("argument shape matches its location"),
            }
        }
        self.note_outgoing(stack_bytes);
        for &(dst, src, class) in &moves {
            self.push(MInst::Copy {
                class,
                dst,
                src: virt(src),
            });
        }
        for &(gpr, item) in &direct[..direct_len] {
            self.emit_direct_arg(gpr_reg(gpr), item);
        }
        self.s.call_moves = moves;
        if sig.variadic.is_some() {
            let vector_registers = arg_locs.iter().filter(|loc| matches!(loc, ArgLoc::Float(_))).count();
            self.push(MInst::MovImm {
                width: Width::W32,
                dst: gpr_reg(Gpr::Rax),
                imm: vector_registers as i64,
            });
            uses.insert(gpr_preg(Gpr::Rax));
        }
        self.s.arg_locs = arg_locs;
        let mut defs = PRegSet::EMPTY;
        for loc in &returns {
            match *loc {
                ArgLoc::Int(gpr) => defs.insert(gpr_preg(gpr)),
                ArgLoc::IntPair(lo, hi) => {
                    defs.insert(gpr_preg(lo));
                    defs.insert(gpr_preg(hi));
                }
                ArgLoc::Float(number) => defs.insert(xmm_preg(number)),
                ArgLoc::Vector(number) => defs.insert(xmm_preg(number)),
                _ => unreachable!("returns live in registers"),
            }
        }
        self.push(MInst::Call {
            target,
            uses,
            defs,
            landing_pad,
            clobbers: call_clobbers(sig.call_conv),
        });
        for (index, loc) in returns.iter().enumerate() {
            let vals = self.result(inst, index);
            match (*loc, vals) {
                (ArgLoc::Int(gpr), Vals::One(dst)) => self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: virt(dst),
                    src: gpr_reg(gpr),
                }),
                (ArgLoc::IntPair(lo_gpr, hi_gpr), Vals::Two(lo, hi)) => {
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: virt(lo),
                        src: gpr_reg(lo_gpr),
                    });
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: virt(hi),
                        src: gpr_reg(hi_gpr),
                    });
                }
                (ArgLoc::Vector(number), vals) => {
                    let packed = self.float();
                    self.push(MInst::Copy {
                        class: RegClass::Float,
                        dst: virt(packed),
                        src: xmm_reg(number),
                    });
                    self.unpack_vector(packed, vals);
                }
                (ArgLoc::Float(number), Vals::One(dst)) => self.push(MInst::Copy {
                    class: RegClass::Float,
                    dst: virt(dst),
                    src: xmm_reg(number),
                }),
                _ => unreachable!("return shape matches its location"),
            }
        }
        Ok(())
    }

    pub(crate) fn try_lower_tail_call(
        &mut self,
        call_inst: Inst,
        callee: nanorust_ir::Callee,
        args: &[Value],
        ret_args: &[Value],
    ) -> Lowered<bool> {
        let caller_sret = self.sig.params.first().is_some_and(|param| param.kind == ParamKind::Sret);
        if self.stack_addr_escapes
            || self.sig.call_conv == nanorust_ir::CallConv::PreserveMost
            || self.sig.variadic.is_some()
            || self.sig.params.iter().any(|param| matches!(param.kind, ParamKind::ByVal { .. }))
        {
            return Ok(false);
        }
        let (target_val, call_args) = match callee {
            nanorust_ir::Callee::Direct(_) => (None, args),
            nanorust_ir::Callee::Indirect(_) => {
                if args.is_empty() {
                    return Ok(false);
                }
                (Some(args[0]), &args[1..])
            }
        };
        let callee_sig = self.callee_signature(callee);
        let callee_sret = callee_sig.params.first().is_some_and(|param| param.kind == ParamKind::Sret);
        if caller_sret != callee_sret {
            return Ok(false);
        }
        if caller_sret {
            let entry_params = self.body.block_params(self.body.entry());
            if entry_params.is_empty()
                || call_args.is_empty()
                || !callee_sig.returns.is_empty()
                || self.body.resolve(call_args[0]) != self.body.resolve(entry_params[0])
            {
                return Ok(false);
            }
        }
        if callee_sig.call_conv != self.sig.call_conv
            || callee_sig.variadic.is_some()
            || callee_sig.params.iter().any(|param| matches!(param.kind, ParamKind::ByVal { .. }))
        {
            return Ok(false);
        }
        let returns_match = if ret_args.is_empty() && self.sig.returns.is_empty() {
            true
        } else {
            let call_results = self.body.inst_results(call_inst);
            ret_args.len() == call_results.len()
                && self.sig.returns == callee_sig.returns
                && ret_args
                    .iter()
                    .zip(call_results)
                    .all(|(&r, &c)| self.body.resolve(r) == self.body.resolve(c))
        };
        if !returns_match {
            return Ok(false);
        }
        let mut arg_locs = std::mem::take(&mut self.s.arg_locs);
        let stack_bytes = match classify_params_into(callee_sig.call_conv, &callee_sig.params, &mut arg_locs) {
            Ok(bytes) => bytes,
            Err(err) => {
                self.s.arg_locs = arg_locs;
                return Err(err);
            }
        };
        if stack_bytes != 0 {
            self.s.arg_locs = arg_locs;
            return Ok(false);
        }
        assert!(call_args.len() == arg_locs.len());
        let fn_vreg = match target_val {
            Some(ptr_val) => match self.get_one(ptr_val) {
                Ok(v) => Some(v),
                Err(err) => {
                    self.s.arg_locs = arg_locs;
                    return Err(err);
                }
            },
            None => None,
        };
        let mut moves = std::mem::take(&mut self.s.call_moves);
        moves.clear();
        let mut direct: [(Gpr, DirectArg); 12] = [(Gpr::Rdi, DirectArg::Imm(0)); 12];
        let mut direct_len = 0usize;
        let mut uses = PRegSet::EMPTY;
        for (index, (arg, loc)) in call_args.iter().zip(arg_locs.iter()).enumerate() {
            let ty = self.value_type(*arg);
            let kind = callee_sig.params[index].kind;
            if let ArgLoc::Int(gpr) = *loc
                && let Some(item) = self.try_direct_arg(*arg, ty, kind)
            {
                direct[direct_len] = (gpr, item);
                direct_len += 1;
                uses.insert(gpr_preg(gpr));
                continue;
            }
            let vals = match self.get(*arg) {
                Ok(vals) => vals,
                Err(err) => {
                    self.s.arg_locs = arg_locs;
                    self.s.call_moves = moves;
                    return Err(err);
                }
            };
            match (*loc, vals) {
                (ArgLoc::Int(gpr), Vals::One(reg)) => {
                    let reg = self.extend_for_abi(kind, ty, reg);
                    moves.push((gpr_reg(gpr), reg, RegClass::Int));
                    uses.insert(gpr_preg(gpr));
                }
                (ArgLoc::IntPair(lo_gpr, hi_gpr), Vals::Two(lo, hi)) => {
                    moves.push((gpr_reg(lo_gpr), lo, RegClass::Int));
                    moves.push((gpr_reg(hi_gpr), hi, RegClass::Int));
                    uses.insert(gpr_preg(lo_gpr));
                    uses.insert(gpr_preg(hi_gpr));
                }
                (ArgLoc::Vector(number), vals) => {
                    let packed = self.pack_vector(vals);
                    moves.push((xmm_reg(number), packed, RegClass::Float));
                    uses.insert(xmm_preg(number));
                }
                (ArgLoc::Float(number), Vals::One(reg)) => {
                    moves.push((xmm_reg(number), reg, RegClass::Float));
                    uses.insert(xmm_preg(number));
                }
                _ => unreachable!("register tail-call argument matches its location"),
            }
        }
        let target = if let Some(fn_vreg) = fn_vreg {
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: gpr_reg(Gpr::R10),
                src: virt(fn_vreg),
            });
            crate::minst::CallTarget::Reg(gpr_reg(Gpr::R10))
        } else if let nanorust_ir::Callee::Direct(callee_id) = callee {
            self.direct_call_target(callee_id)
        } else {
            unreachable!("direct tail call has a function id");
        };
        for &(dst, src, class) in &moves {
            self.push(MInst::Copy {
                class,
                dst,
                src: virt(src),
            });
        }
        for &(gpr, item) in &direct[..direct_len] {
            self.emit_direct_arg(gpr_reg(gpr), item);
        }
        self.s.call_moves = moves;
        self.s.arg_locs = arg_locs;
        self.push(MInst::TailCall { target, uses });
        self.end();
        Ok(true)
    }

    pub(crate) fn lower_tail_call(&mut self, callee: nanorust_ir::Callee, args: &[Value]) -> Lowered<()> {
        if !self.s.allow_tail_calls {
            return unsupported("tail call in stencil");
        }
        let callee_sig = self.callee_signature(callee);
        if callee_sig.variadic.is_some() || self.sig.variadic.is_some() {
            return unsupported("variadic tail call");
        }
        if callee_sig.call_conv != self.sig.call_conv {
            return unsupported("tail call across calling conventions");
        }
        let caller_sret = self.sig.params.first().is_some_and(|p| matches!(p.kind, ParamKind::Sret));
        let callee_sret = callee_sig.params.first().is_some_and(|p| matches!(p.kind, ParamKind::Sret));
        if caller_sret != callee_sret {
            return unsupported("tail call with mismatched sret");
        }
        if !self.sig.returns.is_empty() && callee_sig.returns != self.sig.returns {
            return unsupported("tail call with mismatched return signature");
        }
        let mut arg_locs = std::mem::take(&mut self.s.arg_locs);
        let callee_stack_bytes = match classify_params_into(callee_sig.call_conv, &callee_sig.params, &mut arg_locs) {
            Ok(bytes) => bytes,
            Err(err) => {
                self.s.arg_locs = arg_locs;
                return Err(err);
            }
        };
        if callee_stack_bytes > 0 {
            let mut caller_locs = std::mem::take(&mut self.s.caller_locs);
            let caller_stack_bytes = match classify_params_into(self.sig.call_conv, &self.sig.params, &mut caller_locs) {
                Ok(bytes) => bytes,
                Err(err) => {
                    self.s.caller_locs = caller_locs;
                    self.s.arg_locs = arg_locs;
                    return Err(err);
                }
            };
            if callee_stack_bytes > caller_stack_bytes {
                self.s.caller_locs = caller_locs;
                self.s.arg_locs = arg_locs;
                return unsupported("tail call with more stack arguments than caller");
            }
            let has_byval = arg_locs.iter().any(|loc| matches!(loc, ArgLoc::ByVal { .. }))
                || caller_locs.iter().any(|loc| matches!(loc, ArgLoc::ByVal { .. }));
            self.s.caller_locs = caller_locs;
            if has_byval {
                self.s.arg_locs = arg_locs;
                return unsupported("tail call with byval stack arguments");
            }
        }
        let (fn_vreg, arg_values) = match callee {
            nanorust_ir::Callee::Direct(_) => (None, args),
            nanorust_ir::Callee::Indirect(_) => {
                let Some((first, rest)) = args.split_first() else {
                    self.s.arg_locs = arg_locs;
                    return unsupported("indirect tail call without target");
                };
                match self.get_one(*first) {
                    Ok(vreg) => (Some(vreg), rest),
                    Err(err) => {
                        self.s.arg_locs = arg_locs;
                        return Err(err);
                    }
                }
            }
        };
        let mut moves = std::mem::take(&mut self.s.call_moves);
        moves.clear();
        let mut direct: [(Gpr, DirectArg); 12] = [(Gpr::Rax, DirectArg::Imm(0)); 12];
        let mut direct_len = 0usize;
        let mut uses = PRegSet::EMPTY;
        for (index, (arg, loc)) in arg_values.iter().zip(&arg_locs).enumerate() {
            let ty = self.value_type(*arg);
            let kind = callee_sig.params[index].kind;
            if let ArgLoc::Int(gpr) = *loc
                && let Some(item) = self.try_direct_arg(*arg, ty, kind)
            {
                direct[direct_len] = (gpr, item);
                direct_len += 1;
                uses.insert(gpr_preg(gpr));
                continue;
            }
            if let ArgLoc::Stack { offset } = *loc
                && !ty.is_float()
                && ty != Type::I128
                && let Some(raw) = self.const_of(*arg)
            {
                let imm64 = self.abi_const(kind, ty, raw);
                if let Ok(imm32) = i32::try_from(imm64) {
                    self.push(MInst::StoreImm {
                        width: Width::W64,
                        imm: imm32,
                        dst: Amode::Incoming { offset: offset as i32 },
                    });
                    continue;
                }
            }
            let vals = match self.get(*arg) {
                Ok(vals) => vals,
                Err(err) => {
                    self.s.arg_locs = arg_locs;
                    self.s.call_moves = moves;
                    return Err(err);
                }
            };
            match (*loc, vals) {
                (ArgLoc::Int(gpr), Vals::One(reg)) => {
                    let reg = self.extend_for_abi(kind, ty, reg);
                    moves.push((gpr_reg(gpr), reg, RegClass::Int));
                    uses.insert(gpr_preg(gpr));
                }
                (ArgLoc::IntPair(lo_gpr, hi_gpr), Vals::Two(lo, hi)) => {
                    moves.push((gpr_reg(lo_gpr), lo, RegClass::Int));
                    moves.push((gpr_reg(hi_gpr), hi, RegClass::Int));
                    uses.insert(gpr_preg(lo_gpr));
                    uses.insert(gpr_preg(hi_gpr));
                }
                (ArgLoc::Vector(number), vals) => {
                    let packed = self.pack_vector(vals);
                    moves.push((xmm_reg(number), packed, RegClass::Float));
                    uses.insert(xmm_preg(number));
                }
                (ArgLoc::Float(number), Vals::One(reg)) => {
                    moves.push((xmm_reg(number), reg, RegClass::Float));
                    uses.insert(xmm_preg(number));
                }
                (ArgLoc::Stack { offset }, Vals::One(reg)) => {
                    let dst = Amode::Incoming { offset: offset as i32 };
                    if ty.is_float() {
                        self.push(MInst::FloatStore {
                            precision: precision(ty),
                            src: virt(reg),
                            dst,
                        });
                    } else {
                        let reg = self.extend_for_abi(kind, ty, reg);
                        self.push(MInst::Store {
                            width: Width::W64,
                            src: virt(reg),
                            dst,
                        });
                    }
                }
                (ArgLoc::StackPair { offset }, Vals::Two(lo, hi)) => {
                    let offset = offset as i32;
                    self.push(MInst::Store {
                        width: Width::W64,
                        src: virt(lo),
                        dst: Amode::Incoming { offset },
                    });
                    self.push(MInst::Store {
                        width: Width::W64,
                        src: virt(hi),
                        dst: Amode::Incoming { offset: offset + 8 },
                    });
                }
                (ArgLoc::StackVector { offset }, Vals::One(reg)) => {
                    self.push(MInst::VectorStore {
                        src: virt(reg),
                        dst: Amode::Incoming { offset: offset as i32 },
                    });
                }
                _ => unreachable!("argument shape matches its location"),
            }
        }
        let target = if let Some(fn_vreg) = fn_vreg {
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: gpr_reg(Gpr::R10),
                src: virt(fn_vreg),
            });
            crate::minst::CallTarget::Reg(gpr_reg(Gpr::R10))
        } else {
            let nanorust_ir::Callee::Direct(func) = callee else {
                unreachable!("checked");
            };
            self.direct_call_target(func)
        };
        for &(dst, src, class) in &moves {
            self.push(MInst::Copy {
                class,
                dst,
                src: virt(src),
            });
        }
        for &(gpr, item) in &direct[..direct_len] {
            self.emit_direct_arg(gpr_reg(gpr), item);
        }
        self.s.arg_locs = arg_locs;
        self.s.call_moves = moves;
        self.push(MInst::TailCall { target, uses });
        self.end();
        Ok(())
    }

    fn abi_const(&self, kind: ParamKind, ty: Type, raw: u128) -> i64 {
        if matches!(kind, ParamKind::Zext | ParamKind::Sext) && matches!(ty, Type::I8 | Type::I16) {
            if kind == ParamKind::Sext {
                ty.sign_extend(raw) as i64
            } else {
                (raw & ty.mask()) as i64
            }
        } else {
            let value = ty.sign_extend(raw) as i64;
            if ty == Type::I32 { value as u32 as i64 } else { value }
        }
    }

    fn try_direct_arg(&self, arg: Value, ty: Type, kind: ParamKind) -> Option<DirectArg> {
        if ty.is_float() || ty == Type::I128 || ty.is_vector() {
            return None;
        }
        let resolved = self.body.resolve(arg);
        if (self.s.val_flags[resolved] & crate::lower::VAL_HOISTED) != 0 {
            return None;
        }
        let data = *self.defining(resolved)?;
        match data {
            InstData::Iconst { imm, .. } => Some(DirectArg::Imm(self.abi_const(kind, ty, imm))),
            InstData::StackAddr { slot, offset } => Some(DirectArg::StackAddr { slot: slot.0, offset }),
            InstData::FuncAddr { func } => Some(DirectArg::Symbol {
                target: SymbolRef::Func(func),
                offset: 0,
            }),
            InstData::DataAddr { data, offset } => Some(DirectArg::Symbol {
                target: SymbolRef::Data(data),
                offset,
            }),
            _ => None,
        }
    }

    fn emit_direct_arg(&mut self, dst: Reg, item: DirectArg) {
        match item {
            DirectArg::Imm(imm) => {
                self.push(MInst::MovImm {
                    width: Width::W64,
                    dst,
                    imm,
                });
            }
            DirectArg::StackAddr { slot, offset } => {
                self.push(MInst::Lea {
                    dst,
                    src: Amode::Slot { slot, offset },
                });
            }
            DirectArg::Symbol { target, offset } => {
                let symbol = self.symbol(RelocTarget::Symbol(target));
                if self.symbol_is_local(target) {
                    self.push(MInst::Lea {
                        dst,
                        src: Amode::Symbol {
                            symbol,
                            addend: offset,
                            access: SymbolAccess::Direct,
                        },
                    });
                } else {
                    self.push(MInst::Load {
                        width: Width::W64,
                        extend: Extend::None,
                        dst,
                        src: Amode::Symbol {
                            symbol,
                            addend: 0,
                            access: SymbolAccess::Got,
                        },
                    });
                    if offset != 0 {
                        self.push(MInst::AluImm {
                            op: AluOp::Add,
                            width: Width::W64,
                            dst,
                            imm: offset,
                        });
                    }
                }
            }
        }
    }

    fn lower_return(&mut self, args: &[Value]) -> Lowered<()> {
        let returns = classify_returns(&self.sig.returns)?;
        let mut moves = std::mem::take(&mut self.s.call_moves);
        moves.clear();
        let mut direct: [(Gpr, DirectArg); 2] = [(Gpr::Rax, DirectArg::Imm(0)); 2];
        let mut direct_len = 0usize;
        let mut uses = PRegSet::EMPTY;
        for (index, (arg, loc)) in args.iter().zip(returns.iter()).enumerate() {
            let ty = self.value_type(*arg);
            let kind = self.sig.returns[index].kind;
            if let ArgLoc::Int(gpr) = *loc
                && let Some(item) = self.try_direct_arg(*arg, ty, kind)
            {
                direct[direct_len] = (gpr, item);
                direct_len += 1;
                uses.insert(gpr_preg(gpr));
                continue;
            }
            let vals = match self.get(*arg) {
                Ok(vals) => vals,
                Err(err) => {
                    self.s.call_moves = moves;
                    return Err(err);
                }
            };
            match (*loc, vals) {
                (ArgLoc::Int(gpr), Vals::One(reg)) => {
                    let reg = self.extend_for_abi(kind, ty, reg);
                    moves.push((gpr_reg(gpr), reg, RegClass::Int));
                    uses.insert(gpr_preg(gpr));
                }
                (ArgLoc::IntPair(lo_gpr, hi_gpr), Vals::Two(lo, hi)) => {
                    moves.push((gpr_reg(lo_gpr), lo, RegClass::Int));
                    moves.push((gpr_reg(hi_gpr), hi, RegClass::Int));
                    uses.insert(gpr_preg(lo_gpr));
                    uses.insert(gpr_preg(hi_gpr));
                }
                (ArgLoc::Vector(number), vals) => {
                    let packed = self.pack_vector(vals);
                    moves.push((xmm_reg(number), packed, RegClass::Float));
                    uses.insert(xmm_preg(number));
                }
                (ArgLoc::Float(number), Vals::One(reg)) => {
                    moves.push((xmm_reg(number), reg, RegClass::Float));
                    uses.insert(xmm_preg(number));
                }
                _ => unreachable!("return shape matches its location"),
            }
        }
        if returns.is_empty() && self.sig.params.first().is_some_and(|param| param.kind == ParamKind::Sret) {
            let entry = self.body.entry();
            let pointer = self.body.block_params(entry)[0];
            let reg = match self.get_one(pointer) {
                Ok(reg) => reg,
                Err(err) => {
                    self.s.call_moves = moves;
                    return Err(err);
                }
            };
            moves.push((gpr_reg(Gpr::Rax), reg, RegClass::Int));
            uses.insert(gpr_preg(Gpr::Rax));
        }
        for &(dst, src, class) in &moves {
            self.push(MInst::Copy {
                class,
                dst,
                src: virt(src),
            });
        }
        for &(gpr, item) in &direct[..direct_len] {
            self.emit_direct_arg(gpr_reg(gpr), item);
        }
        self.s.call_moves = moves;
        self.push(MInst::Ret { uses });
        self.end();
        Ok(())
    }

    fn offset_amode(amode: Amode, delta: i32) -> Amode {
        match amode {
            Amode::Base { base, index, disp } => Amode::Base {
                base,
                index,
                disp: disp + delta,
            },
            Amode::Slot { slot, offset } => Amode::Slot {
                slot,
                offset: offset + delta,
            },
            Amode::SlotIndexed {
                slot,
                offset,
                index,
                scale,
            } => Amode::SlotIndexed {
                slot,
                offset: offset + delta,
                index,
                scale,
            },
            Amode::Incoming { offset } => Amode::Incoming { offset: offset + delta },
            Amode::Outgoing { offset } => Amode::Outgoing { offset: offset + delta },
            Amode::Symbol { symbol, addend, access } => Amode::Symbol {
                symbol,
                addend: addend + delta,
                access,
            },
            Amode::Label { label, addend } => Amode::Label {
                label,
                addend: addend + delta,
            },
        }
    }

    fn store_key(&self, addr: Value, offset: i32) -> Option<(crate::lower::StoreBase, i32)> {
        let mut current = self.body.resolve(addr);
        let mut disp = i64::from(offset);
        for _ in 0..crate::lower::ADDRESS_FOLD_DEPTH_MAX {
            let Some(InstData::Binary {
                op: nanorust_ir::BinaryOp::Iadd,
                args,
            }) = self.defining(current)
            else {
                break;
            };
            if let Some(imm) = self.imm32_of(args[1]) {
                disp += i64::from(imm);
                current = self.body.resolve(args[0]);
            } else if let Some(imm) = self.imm32_of(args[0]) {
                disp += i64::from(imm);
                current = self.body.resolve(args[1]);
            } else {
                break;
            }
        }
        if let Some(InstData::StackAddr { slot, offset: base_off }) = self.defining(current) {
            Some((
                crate::lower::StoreBase::Slot(slot.0),
                i32::try_from(disp + i64::from(*base_off)).ok()?,
            ))
        } else {
            Some((crate::lower::StoreBase::Val(current), i32::try_from(disp).ok()?))
        }
    }

    fn type_bytes(ty: Type) -> i32 {
        match ty {
            Type::I8 => 1,
            Type::I16 => 2,
            Type::I32 | Type::F32 => 4,
            Type::I64 | Type::Ptr | Type::F64 => 8,
            Type::I128 | Type::V128 => 16,
        }
    }

    fn record_store(&mut self, addr: Value, offset: i32, value: Value) {
        let Some((base, offset)) = self.store_key(addr, offset) else {
            self.s.recent_stores.clear();
            return;
        };
        let ty = self.value_type(value);
        let size = Self::type_bytes(ty);
        let start = i64::from(offset);
        let end = start + i64::from(size);
        match base {
            crate::lower::StoreBase::Slot(_) => {
                self.s.recent_stores.retain(|&(b, off, s_ty, _)| {
                    if matches!(b, crate::lower::StoreBase::Val(_)) {
                        return false;
                    }
                    if b != base {
                        return true;
                    }
                    let s_start = i64::from(off);
                    let s_end = s_start + i64::from(Self::type_bytes(s_ty));
                    end <= s_start || s_end <= start
                });
            }
            crate::lower::StoreBase::Val(_) => {
                self.s.recent_stores.retain(|&(b, off, s_ty, _)| {
                    if b != base {
                        return false;
                    }
                    let s_start = i64::from(off);
                    let s_end = s_start + i64::from(Self::type_bytes(s_ty));
                    end <= s_start || s_end <= start
                });
            }
        }
        if self.is_xmm64(value) {
            return;
        }
        if self.s.recent_stores.len() >= 16 {
            self.s.recent_stores.remove(0);
        }
        self.s.recent_stores.push((base, offset, ty, self.body.resolve(value)));
    }

    fn try_forward_load(&mut self, inst: Inst, ty: Type, offset: i32, addr: Value) -> Lowered<bool> {
        let Some((base, offset)) = self.store_key(addr, offset) else {
            return Ok(false);
        };
        let Some(&(_, _, _, stored)) = self.s.recent_stores.iter().rev().find(|&&(b, off, s_ty, _)| {
            b == base && off == offset && (s_ty == ty || matches!((s_ty, ty), (Type::I64, Type::Ptr) | (Type::Ptr, Type::I64)))
        }) else {
            return Ok(false);
        };
        if matches!(ty, Type::I8 | Type::I16 | Type::I32) {
            let dst = self.result(inst, 0).one();
            if let Some(imm) = self.const_of(stored) {
                let masked = match ty {
                    Type::I8 => imm as u8 as i64,
                    Type::I16 => imm as u16 as i64,
                    _ => imm as u32 as i64,
                };
                self.mov_imm(dst, masked);
            } else {
                let src = self.get_one(stored)?;
                self.push(MInst::Extend {
                    signed: false,
                    from: int_width(ty),
                    to: Width::W64,
                    dst: virt(dst),
                    src: virt(src),
                });
            }
            return Ok(true);
        }
        let vals = self.get(stored)?;
        if self.alias_result(inst, vals) {
            return Ok(true);
        }
        match (self.result(inst, 0), vals) {
            (Vals::One(dst), Vals::One(src)) => {
                let class = if ty.is_float() || ty == Type::V128 {
                    RegClass::Float
                } else {
                    RegClass::Int
                };
                self.copy(class, dst, src);
            }
            (Vals::Two(dst_lo, dst_hi), Vals::Two(src_lo, src_hi)) => {
                self.copy(RegClass::Int, dst_lo, src_lo);
                self.copy(RegClass::Int, dst_hi, src_hi);
            }
            _ => unreachable!("forwarded store matches load shape"),
        }
        Ok(true)
    }

    fn lower_load(&mut self, inst: Inst, ty: Type, offset: i32, addr: Value) -> Lowered<()> {
        if offset.checked_add(8).is_none() {
            return unsupported("load offset near the i32 limit");
        }
        let amode = self.amode(addr, offset)?;
        let vals = self.result(inst, 0);
        match vals {
            Vals::Two(lo, hi) => {
                self.push(MInst::Load {
                    width: Width::W64,
                    extend: Extend::None,
                    dst: virt(lo),
                    src: amode,
                });
                self.push(MInst::Load {
                    width: Width::W64,
                    extend: Extend::None,
                    dst: virt(hi),
                    src: Self::offset_amode(amode, 8),
                });
            }
            Vals::One(dst) if ty == Type::V128 => self.push(MInst::VectorLoad {
                dst: virt(dst),
                src: amode,
            }),
            Vals::One(dst) if self.is_xmm64(self.body.inst_results(inst)[0]) => self.push(MInst::EvexMovqLoad {
                dst: virt(dst),
                src: amode,
            }),
            Vals::One(dst) if ty.is_float() => self.push(MInst::FloatLoad {
                precision: precision(ty),
                dst: virt(dst),
                src: amode,
            }),
            Vals::One(dst) => self.push(MInst::Load {
                width: int_width(ty),
                extend: Extend::None,
                dst: virt(dst),
                src: amode,
            }),
        }
        Ok(())
    }

    fn lower_rmw_store(&mut self, op: AluOp, ty: Type, rhs: Value, addr: Value, offset: i32) -> Lowered<()> {
        let width = int_width(ty);
        if let Some(imm) = self.imm32_of(rhs) {
            let dst = self.amode(addr, offset)?;
            self.push(MInst::AluMemImm { op, width, dst, imm });
            return Ok(());
        }
        let src = self.get_one(rhs)?;
        let dst = self.amode(addr, offset)?;
        self.push(MInst::AluMemReg {
            op,
            width,
            dst,
            src: virt(src),
        });
        Ok(())
    }

    fn lower_store(&mut self, value: Value, addr: Value, offset: i32) -> Lowered<()> {
        if offset.checked_add(8).is_none() {
            return unsupported("store offset near the i32 limit");
        }
        let ty = self.value_type(value);
        if ty != Type::I128
            && !ty.is_float()
            && let Some(imm) = self.imm32_of(value)
        {
            let amode = self.amode(addr, offset)?;
            self.push(MInst::StoreImm {
                width: int_width(ty),
                imm,
                dst: amode,
            });
            return Ok(());
        }
        let vals = self.get(value)?;
        let amode = self.amode(addr, offset)?;
        match vals {
            Vals::Two(lo, hi) => {
                self.push(MInst::Store {
                    width: Width::W64,
                    src: virt(lo),
                    dst: amode,
                });
                self.push(MInst::Store {
                    width: Width::W64,
                    src: virt(hi),
                    dst: Self::offset_amode(amode, 8),
                });
            }
            Vals::One(reg) if ty == Type::V128 => self.push(MInst::VectorStore {
                src: virt(reg),
                dst: amode,
            }),
            Vals::One(reg) if self.is_xmm64(value) => self.push(MInst::EvexMovqStore {
                src: virt(reg),
                dst: amode,
            }),
            Vals::One(reg) if ty.is_float() => self.push(MInst::FloatStore {
                precision: precision(ty),
                src: virt(reg),
                dst: amode,
            }),
            Vals::One(reg) => self.push(MInst::Store {
                width: int_width(ty),
                src: virt(reg),
                dst: amode,
            }),
        }
        Ok(())
    }

    fn length_reg(&mut self, len: Value) -> Lowered<VReg> {
        let ty = self.value_type(len);
        let reg = match ty {
            Type::I128 => self.get_two(len)?.0,
            _ => self.get_one(len)?,
        };
        if matches!(ty, Type::I64 | Type::Ptr | Type::I128) {
            return Ok(reg);
        }
        let dst = self.int();
        self.push(MInst::Extend {
            signed: false,
            from: int_width(ty),
            to: Width::W64,
            dst: virt(dst),
            src: virt(reg),
        });
        Ok(dst)
    }

    fn inline_length(&self, len: Value, limit: u64) -> Option<u32> {
        let value = self.const_of(len)?;
        if value > u128::from(limit) {
            return None;
        }
        Some(value as u32)
    }

    fn inline_copy(&mut self, dst: Value, src: Value, len: u32, may_overlap: bool) -> Lowered<()> {
        if len == 0 {
            return Ok(());
        }
        let unroll_limit = if self
            .s
            .cold_blocks
            .domain_size()
            .checked_sub(1)
            .is_some_and(|last| self.s.cold_blocks.contains(last))
        {
            16
        } else {
            INLINE_UNROLL_BYTES_MAX
        };
        if !may_overlap && u64::from(len) > unroll_limit {
            if u64::from(len) <= INLINE_UNROLL_BYTES_MAX {
                let dst_addr = self.amode(dst, 0)?;
                let src_addr = self.amode(src, 0)?;
                self.push(MInst::Lea {
                    dst: gpr_reg(Gpr::Rdi),
                    src: dst_addr,
                });
                self.push(MInst::Lea {
                    dst: gpr_reg(Gpr::Rsi),
                    src: src_addr,
                });
            } else {
                let dst_reg = self.get_one(dst)?;
                let src_reg = self.get_one(src)?;
                self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: gpr_reg(Gpr::Rdi),
                    src: virt(dst_reg),
                });
                self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: gpr_reg(Gpr::Rsi),
                    src: virt(src_reg),
                });
            }
            self.push(MInst::MovImm {
                width: Width::W32,
                dst: gpr_reg(Gpr::Rcx),
                imm: i64::from(len),
            });
            self.push(MInst::RepMovsb);
            return Ok(());
        }
        let dst = self.amode(dst, 0)?;
        let src = self.amode(src, 0)?;
        if !may_overlap && len > 32 {
            let mut offset = 0u32;
            while len - offset >= 32 {
                let a = self.float();
                let b = self.float();
                self.push(MInst::VectorLoad {
                    dst: virt(a),
                    src: Self::offset_amode(src, offset as i32),
                });
                self.push(MInst::VectorLoad {
                    dst: virt(b),
                    src: Self::offset_amode(src, (offset + 16) as i32),
                });
                self.push(MInst::VectorStore {
                    src: virt(a),
                    dst: Self::offset_amode(dst, offset as i32),
                });
                self.push(MInst::VectorStore {
                    src: virt(b),
                    dst: Self::offset_amode(dst, (offset + 16) as i32),
                });
                offset += 32;
            }
            if len - offset >= 16 {
                let a = self.float();
                self.push(MInst::VectorLoad {
                    dst: virt(a),
                    src: Self::offset_amode(src, offset as i32),
                });
                self.push(MInst::VectorStore {
                    src: virt(a),
                    dst: Self::offset_amode(dst, offset as i32),
                });
                offset += 16;
            }
            if offset < len {
                let rem = len - offset;
                if rem.is_power_of_two() {
                    let w = match rem {
                        8 => Width::W64,
                        4 => Width::W32,
                        2 => Width::W16,
                        _ => Width::W8,
                    };
                    let r = self.int();
                    self.push(MInst::Load {
                        width: w,
                        extend: Extend::None,
                        dst: virt(r),
                        src: Self::offset_amode(src, offset as i32),
                    });
                    self.push(MInst::Store {
                        width: w,
                        src: virt(r),
                        dst: Self::offset_amode(dst, offset as i32),
                    });
                } else {
                    let tail = len - 16;
                    let a = self.float();
                    self.push(MInst::VectorLoad {
                        dst: virt(a),
                        src: Self::offset_amode(src, tail as i32),
                    });
                    self.push(MInst::VectorStore {
                        src: virt(a),
                        dst: Self::offset_amode(dst, tail as i32),
                    });
                }
            }
            return Ok(());
        }
        let mut chunks = std::mem::take(&mut self.s.chunks);
        chunks.clear();
        let mut offset = 0u32;
        while offset < len {
            let rest = len - offset;
            let (chunk_offset, size) = if rest >= 16 {
                (offset, 16)
            } else if len > 16 && !rest.is_power_of_two() {
                (len - 16, 16)
            } else if rest >= 8 {
                (offset, 8)
            } else if len > 8 && !rest.is_power_of_two() {
                (len - 8, 8)
            } else if rest >= 4 {
                (offset, 4)
            } else if len > 4 && !rest.is_power_of_two() {
                (len - 4, 4)
            } else if rest >= 2 {
                (offset, 2)
            } else {
                (offset, 1)
            };
            let from = Self::offset_amode(src, chunk_offset as i32);
            let reg = if size == 16 {
                let reg = self.float();
                self.push(MInst::VectorLoad { dst: virt(reg), src: from });
                reg
            } else {
                let reg = self.int();
                let width = match size {
                    8 => Width::W64,
                    4 => Width::W32,
                    2 => Width::W16,
                    _ => Width::W8,
                };
                self.push(MInst::Load {
                    width,
                    extend: Extend::None,
                    dst: virt(reg),
                    src: from,
                });
                reg
            };
            chunks.push((chunk_offset, size, reg));
            offset = chunk_offset + size;
        }
        for &(offset, size, reg) in &chunks {
            let to = Self::offset_amode(dst, offset as i32);
            if size == 16 {
                self.push(MInst::VectorStore { src: virt(reg), dst: to });
            } else {
                let width = match size {
                    8 => Width::W64,
                    4 => Width::W32,
                    2 => Width::W16,
                    _ => Width::W8,
                };
                self.push(MInst::Store {
                    width,
                    src: virt(reg),
                    dst: to,
                });
            }
        }
        self.s.chunks = chunks;
        Ok(())
    }

    fn inline_fill(&mut self, dst: Value, byte: Value, len: u32) -> Lowered<()> {
        let const_byte = self.const_of(byte).map(|value| value as u8);
        let is_cold = self
            .s
            .cold_blocks
            .domain_size()
            .checked_sub(1)
            .is_some_and(|last| self.s.cold_blocks.contains(last));
        if !self.fast && crate::lower::has_avx512(self.features) && !is_cold && const_byte == Some(0) && (64..=1024).contains(&len) {
            let dst = self.amode(dst, 0)?;
            let z = self.float();
            self.push(MInst::FloatZero { dst: virt(z) });
            let mut offset = 0u32;
            while len - offset >= 64 {
                self.push(MInst::EvexStoreZmm {
                    src: virt(z),
                    dst: Self::offset_amode(dst, offset as i32),
                    fp: false,
                });
                offset += 64;
            }
            if offset < len {
                self.push(MInst::EvexStoreZmm {
                    src: virt(z),
                    dst: Self::offset_amode(dst, (len - 64) as i32),
                    fp: false,
                });
            }
            return Ok(());
        }
        let fill_unroll_limit = if is_cold { 24 } else { 128 };
        if len > fill_unroll_limit {
            if u64::from(len) <= INLINE_UNROLL_BYTES_MAX {
                let dst_addr = self.amode(dst, 0)?;
                self.push(MInst::Lea {
                    dst: gpr_reg(Gpr::Rdi),
                    src: dst_addr,
                });
            } else {
                let dst_reg = self.get_one(dst)?;
                self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: gpr_reg(Gpr::Rdi),
                    src: virt(dst_reg),
                });
            }
            if let Some(c) = const_byte {
                self.push(MInst::MovImm {
                    width: Width::W32,
                    dst: gpr_reg(Gpr::Rax),
                    imm: i64::from(c),
                });
            } else {
                let byte_reg = self.get_one(byte)?;
                self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: gpr_reg(Gpr::Rax),
                    src: virt(byte_reg),
                });
            }
            self.push(MInst::MovImm {
                width: Width::W32,
                dst: gpr_reg(Gpr::Rcx),
                imm: i64::from(len),
            });
            self.push(MInst::RepStosb);
            return Ok(());
        }
        let dst = self.amode(dst, 0)?;
        let mut offset = 0u32;
        if let Some(byte_val) = const_byte
            && ((byte_val == 0 && len >= 16) || (byte_val != 0 && len >= 32))
        {
            let vec = self.float();
            if byte_val == 0 {
                self.push(MInst::FloatZero { dst: virt(vec) });
            } else {
                let pat = u128::from(byte_val).wrapping_mul(0x0101_0101_0101_0101_0101_0101_0101_0101);
                self.load_vector_const(vec, pat);
            }
            while len - offset >= 16 {
                self.push(MInst::VectorStore {
                    src: virt(vec),
                    dst: Self::offset_amode(dst, offset as i32),
                });
                offset += 16;
            }
            if offset < len && len > 16 {
                self.push(MInst::VectorStore {
                    src: virt(vec),
                    dst: Self::offset_amode(dst, (len - 16) as i32),
                });
                return Ok(());
            }
            if offset == len {
                return Ok(());
            }
        }
        let pattern = self.int();
        match const_byte {
            Some(value) => self.mov_imm(pattern, u64::from(value).wrapping_mul(0x0101_0101_0101_0101) as i64),
            None => {
                let raw = self.get_one(byte)?;
                let ones = self.imm_reg(0x0101_0101_0101_0101);
                self.push(MInst::Extend {
                    signed: false,
                    from: Width::W8,
                    to: Width::W32,
                    dst: virt(pattern),
                    src: virt(raw),
                });
                self.push(MInst::Imul {
                    width: Width::W64,
                    dst: virt(pattern),
                    src: virt(ones),
                });
                if len >= 32 {
                    let vec = self.float();
                    self.push(MInst::MovToXmm {
                        width: Width::W64,
                        dst: virt(vec),
                        src: virt(pattern),
                    });
                    self.push(MInst::Punpcklqdq {
                        dst: virt(vec),
                        src: virt(vec),
                    });
                    while len - offset >= 16 {
                        self.push(MInst::VectorStore {
                            src: virt(vec),
                            dst: Self::offset_amode(dst, offset as i32),
                        });
                        offset += 16;
                    }
                    if offset < len {
                        self.push(MInst::VectorStore {
                            src: virt(vec),
                            dst: Self::offset_amode(dst, (len - 16) as i32),
                        });
                    }
                    return Ok(());
                }
            }
        }
        while offset < len {
            let rest = len - offset;
            let (chunk_offset, size, width) = if rest >= 8 {
                (offset, 8, Width::W64)
            } else if len > 8 && !rest.is_power_of_two() {
                (len - 8, 8, Width::W64)
            } else if rest >= 4 {
                (offset, 4, Width::W32)
            } else if len > 4 && !rest.is_power_of_two() {
                (len - 4, 4, Width::W32)
            } else if rest >= 2 {
                (offset, 2, Width::W16)
            } else {
                (offset, 1, Width::W8)
            };
            self.push(MInst::Store {
                width,
                src: virt(pattern),
                dst: Self::offset_amode(dst, chunk_offset as i32),
            });
            offset = chunk_offset + size;
        }
        Ok(())
    }

    fn lower_coalesced_copy(&mut self, copy: crate::lower::CoalescedCopy) -> Lowered<()> {
        let src_base = self.amode(copy.src_addr, copy.src_off)?;
        let dst_base = self.amode(copy.dst_addr, copy.dst_off)?;
        let rep_threshold = if self.in_cold_block() { 48 } else { 128 };
        if copy.disjoint && copy.len > rep_threshold {
            let dst_reg = self.int();
            self.push(MInst::Lea {
                dst: virt(dst_reg),
                src: dst_base,
            });
            let src_reg = self.int();
            self.push(MInst::Lea {
                dst: virt(src_reg),
                src: src_base,
            });
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: gpr_reg(Gpr::Rdi),
                src: virt(dst_reg),
            });
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: gpr_reg(Gpr::Rsi),
                src: virt(src_reg),
            });
            self.push(MInst::MovImm {
                width: Width::W32,
                dst: gpr_reg(Gpr::Rcx),
                imm: i64::from(copy.len),
            });
            self.push(MInst::RepMovsb);
            return Ok(());
        }
        if !copy.disjoint {
            let memmove_threshold = if self.in_cold_block() { 64 } else { 128 };
            if copy.len > memmove_threshold {
                let dst_reg = self.int();
                self.push(MInst::Lea {
                    dst: virt(dst_reg),
                    src: dst_base,
                });
                let src_reg = self.int();
                self.push(MInst::Lea {
                    dst: virt(src_reg),
                    src: src_base,
                });
                let len_reg = self.int();
                self.push(MInst::MovImm {
                    width: Width::W32,
                    dst: virt(len_reg),
                    imm: i64::from(copy.len),
                });
                self.call_extern("memmove", &[dst_reg, src_reg, len_reg], &[], &[], &[]);
                return Ok(());
            }
            let mut chunks = std::mem::take(&mut self.s.chunks);
            chunks.clear();
            let mut off: u32 = 0;
            while off < copy.len {
                let rem = copy.len - off;
                let (chunk_off, size) = if rem >= 16 {
                    (off, 16)
                } else if copy.len >= 16 && !rem.is_power_of_two() {
                    (copy.len - 16, 16)
                } else if rem >= 8 {
                    (off, 8)
                } else if rem >= 4 {
                    (off, 4)
                } else if rem >= 2 {
                    (off, 2)
                } else {
                    (off, 1)
                };
                let src = Self::offset_amode(src_base, chunk_off as i32);
                let reg = if size == 16 {
                    let r = self.float();
                    self.push(MInst::VectorLoad { dst: virt(r), src });
                    r
                } else {
                    let r = self.int();
                    let w = match size {
                        8 => Width::W64,
                        4 => Width::W32,
                        2 => Width::W16,
                        _ => Width::W8,
                    };
                    self.push(MInst::Load {
                        width: w,
                        extend: Extend::None,
                        dst: virt(r),
                        src,
                    });
                    r
                };
                chunks.push((chunk_off, size, reg));
                off = chunk_off + size;
            }
            for &(chunk_off, size, reg) in &chunks {
                let dst = Self::offset_amode(dst_base, chunk_off as i32);
                if size == 16 {
                    self.push(MInst::VectorStore { src: virt(reg), dst });
                } else {
                    let w = match size {
                        8 => Width::W64,
                        4 => Width::W32,
                        2 => Width::W16,
                        _ => Width::W8,
                    };
                    self.push(MInst::Store {
                        width: w,
                        src: virt(reg),
                        dst,
                    });
                }
            }
            self.s.chunks = chunks;
            return Ok(());
        }
        let mut off: u32 = 0;
        while off + 16 <= copy.len {
            let src = Self::offset_amode(src_base, off as i32);
            let dst = Self::offset_amode(dst_base, off as i32);
            let tmp = self.float();
            self.push(MInst::VectorLoad { dst: virt(tmp), src });
            self.push(MInst::VectorStore { src: virt(tmp), dst });
            off += 16;
        }
        if off < copy.len {
            let rem = copy.len - off;
            if rem.is_power_of_two() {
                let w = match rem {
                    8 => Width::W64,
                    4 => Width::W32,
                    2 => Width::W16,
                    _ => Width::W8,
                };
                let r = self.int();
                self.push(MInst::Load {
                    width: w,
                    extend: Extend::None,
                    dst: virt(r),
                    src: Self::offset_amode(src_base, off as i32),
                });
                self.push(MInst::Store {
                    width: w,
                    src: virt(r),
                    dst: Self::offset_amode(dst_base, off as i32),
                });
            } else {
                let tail_off = (copy.len - 16) as i32;
                let src = Self::offset_amode(src_base, tail_off);
                let dst = Self::offset_amode(dst_base, tail_off);
                let tmp = self.float();
                self.push(MInst::VectorLoad { dst: virt(tmp), src });
                self.push(MInst::VectorStore { src: virt(tmp), dst });
            }
        }
        Ok(())
    }

    fn lower_memcpy(&mut self, args: [Value; 3]) -> Lowered<()> {
        if let Some(len) = self.inline_length(args[2], INLINE_COPY_BYTES_MAX) {
            return self.inline_copy(args[0], args[1], len, false);
        }
        let dst = self.get_one(args[0])?;
        let src = self.get_one(args[1])?;
        let len = self.length_reg(args[2])?;
        self.call_extern("memcpy", &[dst, src, len], &[], &[], &[]);
        Ok(())
    }

    fn lower_memset(&mut self, args: [Value; 3]) -> Lowered<()> {
        let zmm_fill_max = if !self.fast
            && crate::lower::has_avx512(self.features)
            && !self
                .s
                .cold_blocks
                .domain_size()
                .checked_sub(1)
                .is_some_and(|last| self.s.cold_blocks.contains(last))
            && self.const_of(args[1]) == Some(0)
        {
            1024
        } else {
            INLINE_FILL_BYTES_MAX
        };
        if let Some(len) = self.inline_length(args[2], zmm_fill_max) {
            return self.inline_fill(args[0], args[1], len);
        }
        let dst = self.get_one(args[0])?;
        let byte = self.get_one(args[1])?;
        let len = self.length_reg(args[2])?;
        let fill = self.int();
        self.push(MInst::Extend {
            signed: false,
            from: Width::W8,
            to: Width::W32,
            dst: virt(fill),
            src: virt(byte),
        });
        self.call_extern("memset", &[dst, fill, len], &[], &[], &[]);
        Ok(())
    }

    fn lower_memmove(&mut self, args: [Value; 3]) -> Lowered<()> {
        if let Some(len) = self.inline_length(args[2], INLINE_UNROLL_BYTES_MAX) {
            return self.inline_copy(args[0], args[1], len, true);
        }
        let dst = self.get_one(args[0])?;
        let src = self.get_one(args[1])?;
        let len = self.length_reg(args[2])?;
        self.call_extern("memmove", &[dst, src, len], &[], &[], &[]);
        Ok(())
    }

    fn lower_atomic_store(&mut self, order: AtomicOrdering, args: [Value; 2]) -> Lowered<()> {
        let ty = self.value_type(args[0]);
        if ty == Type::I128 {
            return self.atomic_store_wide(order, args);
        }
        if order != AtomicOrdering::SeqCst {
            return self.lower_store(args[0], args[1], 0);
        }
        let value = self.get_one(args[0])?;
        let amode = self.amode(args[1], 0)?;
        let tmp = self.int();
        self.copy(RegClass::Int, tmp, value);
        self.push(MInst::Xchg {
            width: int_width(ty),
            src: virt(tmp),
            dst: amode,
        });
        Ok(())
    }

    fn lower_atomic_rmw(&mut self, inst: Inst, ty: Type, op: RmwOp, order: AtomicOrdering, args: [Value; 2]) -> Lowered<()> {
        if ty == Type::I128 {
            return self.atomic_rmw_wide(inst, op, order, args);
        }
        let width = int_width(ty);
        let amode = self.amode(args[0], 0)?;
        let dst = self.result(inst, 0).one();
        if op == RmwOp::Sub
            && let Some(imm) = self.const_of(args[1])
        {
            self.mov_imm(dst, (imm as i64).wrapping_neg());
            self.push(MInst::LockXadd {
                width,
                src: virt(dst),
                dst: amode,
            });
            return Ok(());
        }
        let value = self.get_one(args[1])?;
        match op {
            RmwOp::Xchg | RmwOp::Add | RmwOp::Sub => {
                self.copy(RegClass::Int, dst, value);
                if op == RmwOp::Sub {
                    self.unary(XUnary::Neg, Width::W64, dst);
                }
                if op == RmwOp::Xchg {
                    self.push(MInst::Xchg {
                        width,
                        src: virt(dst),
                        dst: amode,
                    });
                } else {
                    self.push(MInst::LockXadd {
                        width,
                        src: virt(dst),
                        dst: amode,
                    });
                }
                return Ok(());
            }
            _ => {}
        }
        let old = self.int();
        self.push(MInst::Load {
            width,
            extend: Extend::None,
            dst: virt(old),
            src: amode,
        });
        let head = self.new_block_id();
        let done = self.new_block_id();
        self.s.func.edge(head, &[]);
        self.push(MInst::Jmp { target: head });
        self.end();
        self.begin(head, &[]);
        let new = self.int();
        self.copy(RegClass::Int, new, old);
        match op {
            RmwOp::And | RmwOp::Nand => {
                self.push(MInst::Alu {
                    op: AluOp::And,
                    width: Width::W64,
                    dst: virt(new),
                    src: virt(value),
                });
                if op == RmwOp::Nand {
                    self.unary(XUnary::Not, Width::W64, new);
                }
            }
            RmwOp::Or => self.push(MInst::Alu {
                op: AluOp::Or,
                width: Width::W64,
                dst: virt(new),
                src: virt(value),
            }),
            RmwOp::Xor => self.push(MInst::Alu {
                op: AluOp::Xor,
                width: Width::W64,
                dst: virt(new),
                src: virt(value),
            }),
            RmwOp::Smax | RmwOp::Smin | RmwOp::Umax | RmwOp::Umin => {
                self.push(MInst::Alu {
                    op: AluOp::Cmp,
                    width,
                    dst: virt(new),
                    src: virt(value),
                });
                let cond = match op {
                    RmwOp::Smax => Cond::L,
                    RmwOp::Smin => Cond::G,
                    RmwOp::Umax => Cond::B,
                    _ => Cond::A,
                };
                self.push(MInst::Cmov {
                    cond,
                    width: Width::W64,
                    dst: virt(new),
                    src: virt(value),
                });
            }
            _ => unreachable!("handled above"),
        }
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rax),
            src: virt(old),
        });
        self.push(MInst::LockCmpxchg {
            width,
            src: virt(new),
            dst: amode,
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: virt(old),
            src: gpr_reg(Gpr::Rax),
        });
        self.s.func.edge(head, &[]);
        self.s.func.edge(done, &[]);
        self.push(MInst::Jcc {
            cond: Cond::Ne,
            taken: head,
            not_taken: done,
        });
        self.end();
        self.begin(done, &[]);
        self.copy(RegClass::Int, dst, old);
        Ok(())
    }

    fn lower_atomic_cas(
        &mut self,
        inst: Inst,
        ty: Type,
        success: AtomicOrdering,
        failure: AtomicOrdering,
        args: [Value; 3],
    ) -> Lowered<()> {
        if ty == Type::I128 {
            return self.atomic_cas_wide(inst, success, failure, args);
        }
        let width = int_width(ty);
        let expected = self.get_one(args[1])?;
        let replacement = self.get_one(args[2])?;
        let amode = self.amode(args[0], 0)?;
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rax),
            src: virt(expected),
        });
        self.push(MInst::LockCmpxchg {
            width,
            src: virt(replacement),
            dst: amode,
        });
        let old = self.result(inst, 0).one();
        let flag = self.result(inst, 1).one();
        self.push(MInst::Setcc {
            cond: Cond::E,
            dst: virt(flag),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: virt(old),
            src: gpr_reg(Gpr::Rax),
        });
        Ok(())
    }

    pub fn shift_amount_to_rcx(&mut self, amount: Value, bits: u32) -> Lowered<()> {
        let ty = self.value_type(amount);
        let reg = if ty == Type::I128 {
            self.get_two(amount)?.0
        } else {
            self.get_one(amount)?
        };
        if bits >= 32 {
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: gpr_reg(Gpr::Rcx),
                src: virt(reg),
            });
            return Ok(());
        }
        let masked = self.int();
        self.copy(RegClass::Int, masked, reg);
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(masked),
            imm: bits as i32 - 1,
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rcx),
            src: virt(masked),
        });
        Ok(())
    }

    pub fn widen(&mut self, signed: bool, ty: Type, reg: VReg) -> VReg {
        let from = int_width(ty);
        if from == Width::W64 {
            return reg;
        }
        let dst = self.int();
        self.push(MInst::Extend {
            signed,
            from,
            to: Width::W64,
            dst: virt(dst),
            src: virt(reg),
        });
        dst
    }

    pub fn widen32(&mut self, signed: bool, ty: Type, reg: VReg) -> VReg {
        let from = int_width(ty);
        if from >= Width::W32 {
            return reg;
        }
        let dst = self.int();
        self.push(MInst::Extend {
            signed,
            from,
            to: Width::W32,
            dst: virt(dst),
            src: virt(reg),
        });
        dst
    }

    pub fn lower_unary_int(&mut self, inst: Inst, op: UnaryOp, arg: Value) -> Lowered<()> {
        let ty = self.value_type(arg);
        if ty == Type::I128 {
            return self.lower_unary_wide(inst, op, arg);
        }
        let src = self.get_one(arg)?;
        let dst = self.result(inst, 0).one();
        let bits = ty.bits();
        match op {
            UnaryOp::Bnot if self.is_xmm64(self.body.inst_results(inst)[0]) => {
                self.copy(RegClass::Float, dst, src);
                self.push(MInst::EvexTernlog {
                    qword: true,
                    width: crate::inst::EvexWidth::W128,
                    dst: virt(dst),
                    src1: virt(dst),
                    src2: virt(dst),
                    imm: 0x0f,
                });
            }
            UnaryOp::Ineg | UnaryOp::Bnot => {
                self.copy(RegClass::Int, dst, src);
                let op = if op == UnaryOp::Ineg { XUnary::Neg } else { XUnary::Not };
                self.unary(op, op_width(ty), dst);
            }
            UnaryOp::Clz => {
                let wide = self.widen32(false, ty, src);
                let width = op_width(ty);
                if self.features & nanorust_ir::features::LZCNT != 0 {
                    self.push(MInst::BitScan {
                        op: BitCountOp::Lzcnt,
                        width,
                        dst: virt(dst),
                        src: virt(wide),
                    });
                    if bits < 32 {
                        self.push(MInst::AluImm {
                            op: AluOp::Sub,
                            width: Width::W32,
                            dst: virt(dst),
                            imm: 32 - bits as i32,
                        });
                    }
                    return Ok(());
                }
                let scan = self.int();
                let nonzero = self.arg_proven_nonzero(inst, arg);
                self.push(MInst::BitScan {
                    op: BitCountOp::Bsr,
                    width,
                    dst: virt(scan),
                    src: virt(wide),
                });
                if !nonzero {
                    let fallback = self.imm_reg(if width == Width::W64 { 127 } else { 63 });
                    self.push(MInst::Cmov {
                        cond: Cond::E,
                        width,
                        dst: virt(scan),
                        src: virt(fallback),
                    });
                }
                let top = if width == Width::W64 { 63 } else { 31 };
                self.push(MInst::AluImm {
                    op: AluOp::Xor,
                    width,
                    dst: virt(scan),
                    imm: top,
                });
                if bits < 32 {
                    self.push(MInst::AluImm {
                        op: AluOp::Sub,
                        width: Width::W32,
                        dst: virt(scan),
                        imm: 32 - bits as i32,
                    });
                }
                self.copy(RegClass::Int, dst, scan);
            }
            UnaryOp::Ctz => {
                let width = op_width(ty);
                let nonzero = self.arg_proven_nonzero(inst, arg);
                if bits < 32 {
                    let wide = if nonzero {
                        self.widen32(false, ty, src)
                    } else {
                        let w = self.int();
                        self.copy(RegClass::Int, w, src);
                        self.push(MInst::AluImm {
                            op: AluOp::Or,
                            width: Width::W32,
                            dst: virt(w),
                            imm: 1 << bits,
                        });
                        w
                    };
                    self.push(MInst::BitScan {
                        op: if nonzero || (self.features & nanorust_ir::features::BMI1 != 0) {
                            BitCountOp::Tzcnt
                        } else {
                            BitCountOp::Bsf
                        },
                        width: Width::W32,
                        dst: virt(dst),
                        src: virt(wide),
                    });
                } else {
                    if nonzero || (self.features & nanorust_ir::features::BMI1 != 0) {
                        self.push(MInst::BitScan {
                            op: BitCountOp::Tzcnt,
                            width,
                            dst: virt(dst),
                            src: virt(src),
                        });
                        return Ok(());
                    }
                    self.push(MInst::BitScan {
                        op: BitCountOp::Bsf,
                        width,
                        dst: virt(dst),
                        src: virt(src),
                    });
                    if !nonzero {
                        let fallback = self.imm_reg(bits as i64);
                        self.push(MInst::Cmov {
                            cond: Cond::E,
                            width,
                            dst: virt(dst),
                            src: virt(fallback),
                        });
                    }
                }
            }
            UnaryOp::Popcnt => {
                if self.features & nanorust_ir::features::POPCNT != 0 {
                    let width = op_width(ty);
                    let wide = self.widen32(false, ty, src);
                    self.push(MInst::BitScan {
                        op: BitCountOp::Popcnt,
                        width,
                        dst: virt(dst),
                        src: virt(wide),
                    });
                    return Ok(());
                }
                match ty {
                    Type::I8 => {
                        let wide = self.widen32(false, ty, src);
                        self.popcount8(dst, wide);
                    }
                    Type::I16 => {
                        let wide = self.widen32(false, ty, src);
                        self.popcount16(dst, wide);
                    }
                    Type::I32 => self.popcount32(dst, src),
                    _ => {
                        let wide = self.widen(false, ty, src);
                        self.popcount64(dst, wide);
                    }
                }
            }
            UnaryOp::Bswap => match bits {
                8 => self.copy(RegClass::Int, dst, src),
                16 => {
                    self.copy(RegClass::Int, dst, src);
                    self.push(MInst::Shift {
                        op: ShiftOp::Rol,
                        width: Width::W16,
                        dst: virt(dst),
                        amount: 8,
                    });
                }
                _ => {
                    self.copy(RegClass::Int, dst, src);
                    self.push(MInst::Bswap {
                        width: op_width(ty),
                        dst: virt(dst),
                    });
                }
            },
            UnaryOp::Bitrev => {
                if bits <= 32 {
                    let wide = self.widen32(false, ty, src);
                    self.bit_reverse32(dst, wide, bits);
                } else {
                    self.bit_reverse64(dst, src);
                }
            }
            _ => unreachable!("float unary operations are lowered elsewhere"),
        }
        Ok(())
    }

    fn popcount8(&mut self, dst: VReg, src: VReg) {
        let x = self.int();
        let t = self.int();
        self.copy(RegClass::Int, x, src);
        self.copy(RegClass::Int, t, src);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(t),
            amount: 1,
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(t),
            imm: 0x55,
        });
        self.push(MInst::Alu {
            op: AluOp::Sub,
            width: Width::W32,
            dst: virt(x),
            src: virt(t),
        });
        let u = self.int();
        self.copy(RegClass::Int, u, x);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(u),
            amount: 2,
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(x),
            imm: 0x33,
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(u),
            imm: 0x33,
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W32,
            dst: virt(x),
            src: virt(u),
        });
        let v = self.int();
        self.copy(RegClass::Int, v, x);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(v),
            amount: 4,
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W32,
            dst: virt(x),
            src: virt(v),
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(x),
            imm: 0x0f,
        });
        self.copy(RegClass::Int, dst, x);
    }

    fn popcount16(&mut self, dst: VReg, src: VReg) {
        let x = self.int();
        let t = self.int();
        self.copy(RegClass::Int, x, src);
        self.copy(RegClass::Int, t, src);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(t),
            amount: 1,
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(t),
            imm: 0x5555,
        });
        self.push(MInst::Alu {
            op: AluOp::Sub,
            width: Width::W32,
            dst: virt(x),
            src: virt(t),
        });
        let u = self.int();
        self.copy(RegClass::Int, u, x);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(u),
            amount: 2,
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(x),
            imm: 0x3333,
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(u),
            imm: 0x3333,
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W32,
            dst: virt(x),
            src: virt(u),
        });
        let v = self.int();
        self.copy(RegClass::Int, v, x);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(v),
            amount: 4,
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W32,
            dst: virt(x),
            src: virt(v),
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(x),
            imm: 0x0f0f,
        });
        let w = self.int();
        self.copy(RegClass::Int, w, x);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(w),
            amount: 8,
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W32,
            dst: virt(x),
            src: virt(w),
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(x),
            imm: 0x1f,
        });
        self.copy(RegClass::Int, dst, x);
    }

    fn popcount32(&mut self, dst: VReg, src: VReg) {
        let x = self.int();
        let t = self.int();
        self.copy(RegClass::Int, x, src);
        self.copy(RegClass::Int, t, src);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(t),
            amount: 1,
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(t),
            imm: 0x5555_5555,
        });
        self.push(MInst::Alu {
            op: AluOp::Sub,
            width: Width::W32,
            dst: virt(x),
            src: virt(t),
        });
        let u = self.int();
        self.copy(RegClass::Int, u, x);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(u),
            amount: 2,
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(x),
            imm: 0x3333_3333,
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(u),
            imm: 0x3333_3333,
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W32,
            dst: virt(x),
            src: virt(u),
        });
        let v = self.int();
        self.copy(RegClass::Int, v, x);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(v),
            amount: 4,
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W32,
            dst: virt(x),
            src: virt(v),
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(x),
            imm: 0x0f0f_0f0f,
        });
        let prod = self.int();
        self.push(MInst::ImulImm {
            width: Width::W32,
            dst: virt(prod),
            src: virt(x),
            imm: 0x0101_0101,
        });
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W32,
            dst: virt(prod),
            amount: 24,
        });
        self.copy(RegClass::Int, dst, prod);
    }

    pub fn popcount64(&mut self, dst: VReg, src: VReg) {
        let x = self.int();
        let t = self.int();
        self.copy(RegClass::Int, x, src);
        self.copy(RegClass::Int, t, src);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W64,
            dst: virt(t),
            amount: 1,
        });
        let m1 = self.imm_reg(0x5555_5555_5555_5555);
        self.push(MInst::Alu {
            op: AluOp::And,
            width: Width::W64,
            dst: virt(t),
            src: virt(m1),
        });
        self.push(MInst::Alu {
            op: AluOp::Sub,
            width: Width::W64,
            dst: virt(x),
            src: virt(t),
        });
        let m2 = self.imm_reg(0x3333_3333_3333_3333);
        let u = self.int();
        self.copy(RegClass::Int, u, x);
        self.push(MInst::Alu {
            op: AluOp::And,
            width: Width::W64,
            dst: virt(u),
            src: virt(m2),
        });
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W64,
            dst: virt(x),
            amount: 2,
        });
        self.push(MInst::Alu {
            op: AluOp::And,
            width: Width::W64,
            dst: virt(x),
            src: virt(m2),
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W64,
            dst: virt(x),
            src: virt(u),
        });
        let v = self.int();
        self.copy(RegClass::Int, v, x);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W64,
            dst: virt(v),
            amount: 4,
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W64,
            dst: virt(x),
            src: virt(v),
        });
        let m4 = self.imm_reg(0x0f0f_0f0f_0f0f_0f0f);
        self.push(MInst::Alu {
            op: AluOp::And,
            width: Width::W64,
            dst: virt(x),
            src: virt(m4),
        });
        let h01 = self.imm_reg(0x0101_0101_0101_0101);
        self.push(MInst::Imul {
            width: Width::W64,
            dst: virt(x),
            src: virt(h01),
        });
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W64,
            dst: virt(x),
            amount: 56,
        });
        self.copy(RegClass::Int, dst, x);
    }

    pub(crate) fn arg_proven_nonzero(&self, inst: Inst, arg: Value) -> bool {
        let Some(&cur_b) = self.body.layout.iter().find(|&&b| self.body.blocks[b].insts.contains(&inst)) else {
            return false;
        };
        let mut pred: Option<nanorust_ir::Block> = None;
        for &b in &self.body.layout {
            let Some(term) = self.body.terminator(b) else {
                continue;
            };
            let mut reaches = false;
            match self.body.insts[term] {
                InstData::Jump { dest } => {
                    reaches = self.body.block_call(dest).block == cur_b;
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    reaches = self.body.block_call(then_dest).block == cur_b || self.body.block_call(else_dest).block == cur_b;
                }
                InstData::Switch { table, .. } => {
                    let sw = &self.body.jump_tables[table];
                    reaches = self.body.block_call(sw.default).block == cur_b
                        || sw.cases.iter().any(|&(_, d)| self.body.block_call(d).block == cur_b);
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    reaches = self.body.block_call(normal).block == cur_b || self.body.block_call(cleanup).block == cur_b;
                }
                _ => {}
            }
            if reaches {
                if pred.is_some() {
                    return false;
                }
                pred = Some(b);
            }
        }
        let Some(pred_b) = pred else {
            return false;
        };
        if pred_b == cur_b {
            return false;
        }
        let Some(term) = self.body.terminator(pred_b) else {
            return false;
        };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = self.body.insts[term]
        else {
            return false;
        };
        let tb = self.body.block_call(then_dest).block;
        let eb = self.body.block_call(else_dest).block;
        if tb == eb {
            return false;
        }
        let target = self.body.resolve(arg);
        let cval = self.body.resolve(cond);
        if tb == cur_b {
            if cval == target {
                return true;
            }
            if let nanorust_ir::ValueDef::Result(ci, 0) = self.body.values[cval].def
                && let InstData::Icmp { cond: cc, args: [a, b] } = self.body.insts[ci]
            {
                return self.icmp_proves_nonzero(cc, a, b, target, true);
            }
        } else if eb == cur_b
            && let nanorust_ir::ValueDef::Result(ci, 0) = self.body.values[cval].def
            && let InstData::Icmp { cond: cc, args: [a, b] } = self.body.insts[ci]
        {
            return self.icmp_proves_nonzero(cc, a, b, target, false);
        }
        false
    }

    fn icmp_proves_nonzero(&self, cc: IntCC, a: Value, b: Value, target: Value, is_then: bool) -> bool {
        let ra = self.body.resolve(a);
        let rb = self.body.resolve(b);
        let (norm_cc, other) = if ra == target {
            (cc, rb)
        } else if rb == target {
            (swap_int_cc(cc), ra)
        } else {
            return false;
        };
        let Some(k) = self.const_of(other) else {
            return false;
        };
        let eff_cc = if is_then { norm_cc } else { invert_int_cc(norm_cc) };
        let ty = self.body.value_type(target);
        let sign_bit = 1u128 << (ty.bits() - 1);
        let k_masked = k & ty.mask();
        let k_neg = (k_masked & sign_bit) != 0;
        match eff_cc {
            IntCC::Ne => k_masked == 0,
            IntCC::Eq => k_masked != 0,
            IntCC::Ugt => true,
            IntCC::Uge => k_masked != 0,
            IntCC::Sgt => !k_neg,
            IntCC::Sge => !k_neg && k_masked != 0,
            IntCC::Slt => k_neg || k_masked == 0,
            IntCC::Sle => k_neg,
            _ => false,
        }
    }

    pub fn bit_reverse32(&mut self, dst: VReg, src: VReg, bits: u32) {
        let mut x = self.int();
        self.copy(RegClass::Int, x, src);
        let steps: [(u8, i32); 3] = match bits {
            8 => [(1, 0x55), (2, 0x33), (4, 0x0f)],
            16 => [(1, 0x5555), (2, 0x3333), (4, 0x0f0f)],
            _ => [(1, 0x5555_5555), (2, 0x3333_3333), (4, 0x0f0f_0f0f)],
        };
        for (shift, mask) in steps {
            let high = self.int();
            self.copy(RegClass::Int, high, x);
            self.push(MInst::Shift {
                op: ShiftOp::Shr,
                width: Width::W32,
                dst: virt(high),
                amount: shift,
            });
            self.push(MInst::AluImm {
                op: AluOp::And,
                width: Width::W32,
                dst: virt(high),
                imm: mask,
            });
            self.push(MInst::AluImm {
                op: AluOp::And,
                width: Width::W32,
                dst: virt(x),
                imm: mask,
            });
            if shift == 1 || shift == 2 {
                let next = self.int();
                self.push(MInst::Lea32 {
                    dst: virt(next),
                    src: Amode::Base {
                        base: virt(high),
                        index: Some((
                            virt(x),
                            if shift == 1 {
                                crate::inst::Scale::S2
                            } else {
                                crate::inst::Scale::S4
                            },
                        )),
                        disp: 0,
                    },
                });
                x = next;
            } else {
                self.push(MInst::Shift {
                    op: ShiftOp::Shl,
                    width: Width::W32,
                    dst: virt(x),
                    amount: shift,
                });
                self.push(MInst::Alu {
                    op: AluOp::Or,
                    width: Width::W32,
                    dst: virt(x),
                    src: virt(high),
                });
            }
        }
        match bits {
            8 => {}
            16 => self.push(MInst::Shift {
                op: ShiftOp::Rol,
                width: Width::W16,
                dst: virt(x),
                amount: 8,
            }),
            _ => self.push(MInst::Bswap {
                width: Width::W32,
                dst: virt(x),
            }),
        }
        self.copy(RegClass::Int, dst, x);
    }

    pub fn bit_reverse64(&mut self, dst: VReg, src: VReg) {
        let x = self.int();
        self.copy(RegClass::Int, x, src);
        let steps: [(u8, i64); 3] = [(1, 0x5555_5555_5555_5555), (2, 0x3333_3333_3333_3333), (4, 0x0f0f_0f0f_0f0f_0f0f)];
        for (shift, mask) in steps {
            let mask = self.imm_reg(mask);
            let high = self.int();
            self.copy(RegClass::Int, high, x);
            self.push(MInst::Shift {
                op: ShiftOp::Shr,
                width: Width::W64,
                dst: virt(high),
                amount: shift,
            });
            self.push(MInst::Alu {
                op: AluOp::And,
                width: Width::W64,
                dst: virt(high),
                src: virt(mask),
            });
            self.push(MInst::Alu {
                op: AluOp::And,
                width: Width::W64,
                dst: virt(x),
                src: virt(mask),
            });
            self.push(MInst::Shift {
                op: ShiftOp::Shl,
                width: Width::W64,
                dst: virt(x),
                amount: shift,
            });
            self.push(MInst::Alu {
                op: AluOp::Or,
                width: Width::W64,
                dst: virt(x),
                src: virt(high),
            });
        }
        self.push(MInst::Bswap {
            width: Width::W64,
            dst: virt(x),
        });
        self.copy(RegClass::Int, dst, x);
    }
}

fn swap_int_cc(cc: IntCC) -> IntCC {
    match cc {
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

fn invert_int_cc(cc: IntCC) -> IntCC {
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

fn same_block_call(body: &nanorust_ir::Body, a: nanorust_ir::BlockCall, b: nanorust_ir::BlockCall) -> bool {
    let ca = body.block_call(a);
    let cb = body.block_call(b);
    ca.block == cb.block && body.list(ca.args) == body.list(cb.args)
}
