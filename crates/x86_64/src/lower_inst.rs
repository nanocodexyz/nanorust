use crate::inst::{AluOp, BitCountOp, ShiftOp, UnaryOp as XUnary};
use crate::lower::{
    ArgLoc, Lower, Lowered, Vals, call_clobbers, classify_params_into, classify_returns, int_arg_regs_for, int_cond, int_width, op_width,
    precision, swap_int_cond, unsupported,
};
use crate::minst::{Amode, Extend, LANDING_PAD_NONE, MInst, gpr_preg, gpr_reg, xmm_preg, xmm_reg};
use crate::regs::{Cond, Gpr, Width};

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
        let data = self.body.insts[inst.index()];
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
            InstData::Select { args } => self.lower_select(inst, args),
            InstData::Cast { op, to, arg } => self.lower_cast(inst, op, to, arg),
            InstData::Load { ty, offset, addr, flags } if !flags.volatile && self.try_forward_load(inst, ty, offset, addr)? => Ok(()),
            InstData::Load { .. } if self.load_folds(inst) => {
                self.mark_folded_load(inst);
                Ok(())
            }
            InstData::Load { ty, offset, addr, .. } => self.lower_load(inst, ty, offset, addr),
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
            InstData::AtomicLoad { ty: Type::I128, addr, .. } => self.atomic_load_wide(inst, addr),
            InstData::AtomicLoad { ty, addr, .. } => self.lower_load(inst, ty, 0, addr),
            InstData::AtomicStore { order, args } => {
                self.s.recent_stores.clear();
                self.lower_atomic_store(order, args)
            }
            InstData::AtomicRmw { ty, op, args, .. } => {
                self.s.recent_stores.clear();
                self.lower_atomic_rmw(inst, ty, op, args)
            }
            InstData::AtomicCas { ty, args, .. } => {
                self.s.recent_stores.clear();
                self.lower_atomic_cas(inst, ty, args)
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
            InstData::X86 { op, imm, args } => self.lower_x86(inst, op, imm, args),
            InstData::Arm { op, .. } => unsupported(format!("arm operation {op} on x86-64")),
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
        self.icmp_user(inst, self.current_inst_index()).is_some()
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
            match self.body.insts[other.index()] {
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
            let pure = match self.body.insts[other.index()] {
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
                if let nanorust_ir::ValueDef::Result(band_inst, 0) = self.body.values[resolved.index()].def
                    && self.is_absorbed(band_inst)
                    && let InstData::Binary {
                        op: nanorust_ir::BinaryOp::Band,
                        args: band_args,
                    } = self.body.insts[band_inst.index()]
                {
                    let eff_cond = if cmp_c == 0 {
                        cond
                    } else if cond == IntCC::Eq {
                        IntCC::Ne
                    } else {
                        IntCC::Eq
                    };
                    let (lhs, rhs) = if self.const_of(band_args[1]).is_none() && self.const_of(band_args[0]).is_some() {
                        (band_args[1], band_args[0])
                    } else {
                        (band_args[0], band_args[1])
                    };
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
                            return Ok(int_cond(eff_cond));
                        }
                        let left = self.get_one(lhs)?;
                        self.push(MInst::TestImm {
                            width,
                            left: virt(left),
                            imm,
                        });
                        return Ok(int_cond(eff_cond));
                    }
                    if width == Width::W64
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
                        width,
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

    fn emit_brif_flag(&mut self, cond: Value) -> Lowered<Cond> {
        let fused = match self.defining(cond) {
            Some(InstData::Icmp { cond: code, args }) if self.use_count(cond) == 1 && self.fused_here(cond) => Some((*code, *args)),
            _ => None,
        };
        let flag = match fused {
            Some((code, args)) => self.emit_icmp(code, args)?,
            None => {
                let ty = self.value_type(cond);
                let resolved = self.body.resolve(cond);
                if ty != Type::I128
                    && let nanorust_ir::ValueDef::Result(band_inst, 0) = self.body.values[resolved.index()].def
                    && self.is_absorbed(band_inst)
                    && let InstData::Binary {
                        op: nanorust_ir::BinaryOp::Band,
                        args: band_args,
                    } = self.body.insts[band_inst.index()]
                {
                    let (lhs, rhs) = if self.const_of(band_args[1]).is_none() && self.const_of(band_args[0]).is_some() {
                        (band_args[1], band_args[0])
                    } else {
                        (band_args[0], band_args[1])
                    };
                    let width = int_width(ty);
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
                        Cond::Ne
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
                        Cond::B
                    } else {
                        let left = self.get_one(lhs)?;
                        let right = self.get_one(rhs)?;
                        self.push(MInst::Test {
                            width,
                            left: virt(left),
                            right: virt(right),
                        });
                        Cond::Ne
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
                    Cond::Ne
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
                    Cond::Ne
                }
            }
        };
        Ok(flag)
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
        let target_id = self.s.block_ids[target.index()];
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
        let nanorust_ir::ValueDef::Result(def, _) = self.body.values[cond.index()].def else {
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
        let data = &self.body.jump_tables[table.index()];
        if ty == Type::I128 {
            return self.lower_switch_wide(arg, data);
        }
        let width = int_width(ty);
        let reg = self.get_one(arg)?;
        let count = data.cases.len() as u64;
        let default_unreachable = self.unreachable_block(data.default);
        if count >= 3 && !default_unreachable {
            let first = data.cases[0].1;
            if !same_block_call(self.body, first, data.default)
                && data.cases.iter().all(|(_, call)| same_block_call(self.body, *call, first))
            {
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
            }
        }
        if count >= JUMP_TABLE_CASES_MIN {
            let low = ty.sign_extend(data.cases[0].0);
            let high = ty.sign_extend(data.cases[data.cases.len() - 1].0);
            let span = if high >= low { (high - low) as u128 + 1 } else { u128::MAX };
            if span <= u128::from(count) * JUMP_TABLE_DENSITY && span <= u128::from(JUMP_TABLE_ENTRIES_MAX) && i32::try_from(low).is_ok() {
                return self.lower_jump_table(ty, reg, low as i32, span as u32, data);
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
        let data = &self.body.blocks[block.index()];
        data.params.is_empty()
            && matches!(
                data.insts.first().map(|inst| &self.body.insts[inst.index()]),
                Some(InstData::Unreachable)
            )
    }

    fn lower_jump_table(&mut self, ty: Type, reg: VReg, low: i32, span: u32, data: &nanorust_ir::JumpTableData) -> Lowered<()> {
        let index = self.int();
        let signed = ty.sign_extend(data.cases[0].0) < 0;
        let wide = self.widen(signed, ty, reg);
        self.copy(RegClass::Int, index, wide);
        if low != 0 {
            self.push(MInst::AluImm {
                op: AluOp::Sub,
                width: Width::W64,
                dst: virt(index),
                imm: low,
            });
        }
        let default = self.block_target(data.default, false)?;
        let dispatch = self.new_block_id();
        self.s.func.edge(dispatch, &[]);
        self.push(MInst::AluImm {
            op: AluOp::Cmp,
            width: Width::W64,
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
        let mut entries = self.s.table_pool.pop().unwrap_or_default();
        entries.clear();
        entries.reserve(span as usize);
        let mut targets = std::mem::take(&mut self.s.switch_targets);
        targets.clear();
        let mut cases = data.cases.iter().peekable();
        let default_direct = match self.block_target(data.default, false) {
            Ok(target) => target,
            Err(err) => {
                self.s.switch_targets = targets;
                self.s.table_pool.push(entries);
                return Err(err);
            }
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

    fn lower_call(&mut self, inst: Inst, callee: nanorust_ir::Callee, args: &[Value], landing_pad: u32) -> Lowered<()> {
        let sig = self.callee_signature(callee);
        if sig.call_conv == nanorust_ir::CallConv::PreserveNone && sig.variadic.is_some() {
            return unsupported("variadic preserve_none call");
        }
        let mut arg_locs = std::mem::take(&mut self.s.arg_locs);
        let stack_bytes = match classify_params_into(int_arg_regs_for(sig.call_conv), &sig.params, &mut arg_locs) {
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
        let stack_bytes = match classify_params_into(int_arg_regs_for(callee_sig.call_conv), &callee_sig.params, &mut arg_locs) {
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
            crate::minst::CallTarget::Symbol(self.func_symbol(callee_id))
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
        let callee_stack_bytes = match classify_params_into(int_arg_regs_for(callee_sig.call_conv), &callee_sig.params, &mut arg_locs) {
            Ok(bytes) => bytes,
            Err(err) => {
                self.s.arg_locs = arg_locs;
                return Err(err);
            }
        };
        if callee_stack_bytes > 0 {
            let mut caller_locs = Vec::new();
            let caller_stack_bytes = classify_params_into(int_arg_regs_for(self.sig.call_conv), &self.sig.params, &mut caller_locs)?;
            if callee_stack_bytes > caller_stack_bytes {
                self.s.arg_locs = arg_locs;
                return unsupported("tail call with more stack arguments than caller");
            }
            if arg_locs.iter().any(|loc| matches!(loc, ArgLoc::ByVal { .. }))
                || caller_locs.iter().any(|loc| matches!(loc, ArgLoc::ByVal { .. }))
            {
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
            let symbol = self.func_symbol(func);
            crate::minst::CallTarget::Symbol(symbol)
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
        if (self.s.val_flags[resolved.index()] & crate::lower::VAL_HOISTED) != 0 {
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
        let unroll_limit = if self.s.cold_blocks.last().copied().unwrap_or(false) {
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
        let fill_unroll_limit = if self.s.cold_blocks.last().copied().unwrap_or(false) {
            24
        } else {
            128
        };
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
        if let Some(len) = self.inline_length(args[2], INLINE_FILL_BYTES_MAX) {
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
            return self.atomic_store_wide(args);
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

    fn lower_atomic_rmw(&mut self, inst: Inst, ty: Type, op: RmwOp, args: [Value; 2]) -> Lowered<()> {
        if ty == Type::I128 {
            return self.atomic_rmw_wide(inst, op, args);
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

    fn lower_atomic_cas(&mut self, inst: Inst, ty: Type, args: [Value; 3]) -> Lowered<()> {
        if ty == Type::I128 {
            return self.atomic_cas_wide(inst, args);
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
                        op: BitCountOp::Bsf,
                        width: Width::W32,
                        dst: virt(dst),
                        src: virt(wide),
                    });
                } else {
                    if self.features & nanorust_ir::features::BMI1 != 0 {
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
                let wide = self.widen(false, ty, src);
                self.popcount64(dst, wide);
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
        let Some(&cur_b) = self
            .body
            .layout
            .iter()
            .find(|&&b| self.body.blocks[b.index()].insts.contains(&inst))
        else {
            return false;
        };
        let mut pred: Option<nanorust_ir::Block> = None;
        for &b in &self.body.layout {
            let Some(term) = self.body.terminator(b) else {
                continue;
            };
            let mut reaches = false;
            match self.body.insts[term.index()] {
                InstData::Jump { dest } => {
                    reaches = self.body.block_call(dest).block == cur_b;
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    reaches = self.body.block_call(then_dest).block == cur_b || self.body.block_call(else_dest).block == cur_b;
                }
                InstData::Switch { table, .. } => {
                    let sw = &self.body.jump_tables[table.index()];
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
        } = self.body.insts[term.index()]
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
            if let nanorust_ir::ValueDef::Result(ci, 0) = self.body.values[cval.index()].def
                && let InstData::Icmp { cond: cc, args: [a, b] } = self.body.insts[ci.index()]
            {
                return self.icmp_proves_nonzero(cc, a, b, target, true);
            }
        } else if eb == cur_b
            && let nanorust_ir::ValueDef::Result(ci, 0) = self.body.values[cval.index()].def
            && let InstData::Icmp { cond: cc, args: [a, b] } = self.body.insts[ci.index()]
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
