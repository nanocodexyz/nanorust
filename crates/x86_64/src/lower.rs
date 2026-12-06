use crate::inst::{AluOp, Scale, ShiftOp, Symbol, SymbolAccess, UnaryOp as XUnary};
use crate::minst::{Amode, CallTarget, Extend, MInst, gpr_preg, gpr_reg, xmm_preg, xmm_reg};
use crate::regs::{Cond, Gpr, Precision, Width};
use nanorust_codegen::{MachFunction, PRegSet, Reg, RegClass, VReg};
use nanorust_ir::{
    AbiParam, Block, Body, Callee, DataId, FuncId, Inst, InstData, IntCC, Linkage, Module, ParamKind, Signature, SymbolRef, Type, Value,
    ValueDef, Visibility,
};
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeMap;

pub const INT_ARG_REGS: [Gpr; 6] = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx, Gpr::R8, Gpr::R9];
pub const FLOAT_ARG_REGS: u8 = 8;
pub const INT_RET_REGS: [Gpr; 2] = [Gpr::Rax, Gpr::Rdx];
pub const FLOAT_RET_REGS: u8 = 2;
pub const CALLER_SAVED_GPRS: [Gpr; 9] = [
    Gpr::Rax,
    Gpr::Rcx,
    Gpr::Rdx,
    Gpr::Rsi,
    Gpr::Rdi,
    Gpr::R8,
    Gpr::R9,
    Gpr::R10,
    Gpr::R11,
];
pub const XMM_COUNT: u8 = 16;
pub const BLOCK_NONE: u32 = u32::MAX;
pub const FRAME_ALIGN_BYTES_MAX: u32 = 1 << 12;
pub const ADDRESS_FOLD_DEPTH_MAX: u32 = 4;
pub const LOAD_FOLD_DISTANCE_MAX: usize = 16;

pub struct AddressPlan {
    pub base: Value,
    pub index: Option<(Value, Scale)>,
    pub disp: i32,
    pub absorbed: Vec<Inst>,
    pub overflowed: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Unsupported {
    pub what: String,
}

pub type Lowered<T> = Result<T, Unsupported>;

pub fn unsupported<T>(what: impl Into<String>) -> Lowered<T> {
    Err(Unsupported { what: what.into() })
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum RelocTarget {
    Symbol(SymbolRef),
    Extern(&'static str),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Vals {
    One(VReg),
    Two(VReg, VReg),
}

impl Vals {
    pub fn one(self) -> VReg {
        match self {
            Vals::One(reg) => reg,
            Vals::Two(..) => panic!("a 128-bit value used as one register"),
        }
    }

    pub fn two(self) -> (VReg, VReg) {
        match self {
            Vals::Two(lo, hi) => (lo, hi),
            Vals::One(_) => panic!("a scalar used as a register pair"),
        }
    }

    pub fn push_into(self, out: &mut Vec<VReg>) {
        match self {
            Vals::One(reg) => out.push(reg),
            Vals::Two(lo, hi) => {
                out.push(lo);
                out.push(hi);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArgLoc {
    Int(Gpr),
    IntPair(Gpr, Gpr),
    Float(u8),
    Stack { offset: u32 },
    StackPair { offset: u32 },
    ByVal { offset: u32, size: u32 },
    Vector(u8),
    StackVector { offset: u32 },
}

pub struct AbiLayout {
    pub locs: Vec<ArgLoc>,
    pub stack_bytes: u32,
}

pub fn classify_params(params: &[AbiParam]) -> Lowered<AbiLayout> {
    let mut next_int = 0usize;
    let mut next_float = 0u8;
    let mut stack: u32 = 0;
    let mut locs = Vec::with_capacity(params.len());
    for param in params {
        if let ParamKind::ByVal { size, align } = param.kind {
            if align > FRAME_ALIGN_BYTES_MAX {
                return unsupported(format!("byval parameter aligned to {align} bytes"));
            }
            stack = stack.next_multiple_of(align.max(8));
            locs.push(ArgLoc::ByVal { offset: stack, size });
            stack += size.next_multiple_of(8);
            continue;
        }
        if param.ty == Type::V128 && next_float >= FLOAT_ARG_REGS {
            stack = stack.next_multiple_of(16);
            locs.push(ArgLoc::StackVector { offset: stack });
            stack += 16;
            continue;
        }
        if (param.kind == ParamKind::Vector || param.ty == Type::V128) && next_float < FLOAT_ARG_REGS {
            next_float += 1;
            locs.push(ArgLoc::Vector(next_float - 1));
            continue;
        }
        let loc = match param.ty {
            Type::F32 | Type::F64 => {
                if next_float < FLOAT_ARG_REGS {
                    next_float += 1;
                    ArgLoc::Float(next_float - 1)
                } else {
                    stack += 8;
                    ArgLoc::Stack { offset: stack - 8 }
                }
            }
            Type::I128 => {
                if next_int + 2 <= INT_ARG_REGS.len() {
                    next_int += 2;
                    ArgLoc::IntPair(INT_ARG_REGS[next_int - 2], INT_ARG_REGS[next_int - 1])
                } else {
                    stack = stack.next_multiple_of(16) + 16;
                    ArgLoc::StackPair { offset: stack - 16 }
                }
            }
            _ => {
                if next_int < INT_ARG_REGS.len() {
                    next_int += 1;
                    ArgLoc::Int(INT_ARG_REGS[next_int - 1])
                } else {
                    stack += 8;
                    ArgLoc::Stack { offset: stack - 8 }
                }
            }
        };
        locs.push(loc);
    }
    Ok(AbiLayout {
        locs,
        stack_bytes: stack.next_multiple_of(16),
    })
}

pub fn classify_returns(returns: &[AbiParam]) -> Lowered<Vec<ArgLoc>> {
    let mut next_int = 0usize;
    let mut next_float = 0u8;
    let mut locs = Vec::with_capacity(returns.len());
    for ret in returns {
        if ret.kind == ParamKind::Vector || ret.ty == Type::V128 {
            if next_float >= FLOAT_RET_REGS {
                return unsupported("more than two vector or float return values");
            }
            next_float += 1;
            locs.push(ArgLoc::Vector(next_float - 1));
            continue;
        }
        let loc = match ret.ty {
            Type::F32 | Type::F64 => {
                if next_float >= FLOAT_RET_REGS {
                    return unsupported("more than two float return values");
                }
                next_float += 1;
                ArgLoc::Float(next_float - 1)
            }
            Type::I128 => {
                if next_int != 0 {
                    return unsupported("128-bit return after other integer returns");
                }
                next_int = 2;
                ArgLoc::IntPair(Gpr::Rax, Gpr::Rdx)
            }
            _ => {
                if next_int >= INT_RET_REGS.len() {
                    return unsupported("more than two integer return values");
                }
                next_int += 1;
                ArgLoc::Int(INT_RET_REGS[next_int - 1])
            }
        };
        locs.push(loc);
    }
    Ok(locs)
}

pub fn int_width(ty: Type) -> Width {
    match ty {
        Type::I8 => Width::W8,
        Type::I16 => Width::W16,
        Type::I32 | Type::F32 => Width::W32,
        Type::I64 | Type::Ptr | Type::F64 => Width::W64,
        Type::I128 | Type::V128 => panic!("128-bit values are split before selecting a width"),
    }
}

pub fn op_width(ty: Type) -> Width {
    match ty {
        Type::I64 | Type::Ptr => Width::W64,
        _ => Width::W32,
    }
}

pub fn precision(ty: Type) -> Precision {
    match ty {
        Type::F32 => Precision::F32,
        Type::F64 => Precision::F64,
        other => panic!("{other} is not a float type"),
    }
}

pub fn int_cond(cond: IntCC) -> Cond {
    match cond {
        IntCC::Eq => Cond::E,
        IntCC::Ne => Cond::Ne,
        IntCC::Slt => Cond::L,
        IntCC::Sle => Cond::Le,
        IntCC::Sgt => Cond::G,
        IntCC::Sge => Cond::Ge,
        IntCC::Ult => Cond::B,
        IntCC::Ule => Cond::Be,
        IntCC::Ugt => Cond::A,
        IntCC::Uge => Cond::Ae,
    }
}

pub fn swap_int_cond(cond: IntCC) -> IntCC {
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

pub fn caller_saved() -> PRegSet {
    let mut set = PRegSet::EMPTY;
    for gpr in CALLER_SAVED_GPRS {
        set.insert(gpr_preg(gpr));
    }
    for number in 0..XMM_COUNT {
        set.insert(xmm_preg(number));
    }
    set
}

pub struct Lower<'a> {
    pub module: &'a Module,
    pub body: &'a Body,
    pub sig: &'a Signature,
    pub func: MachFunction<MInst>,
    pub symbols: Vec<RelocTarget>,
    symbol_ids: BTreeMap<RelocTarget, u32>,
    pub slots: Vec<(u32, u32)>,
    pub outgoing_bytes: u32,
    pub outgoing_align: u32,
    pub tables: Vec<Vec<u32>>,
    vals: Vec<Option<Vals>>,
    use_counts: Vec<u32>,
    incoming: Vec<u32>,
    block_ids: Vec<u32>,
    pub block_positions: Vec<u32>,
    pending_edges: Vec<(u32, u32, Vec<Value>)>,
    pending_pads: Vec<(u32, nanorust_ir::BlockCall)>,
    cleanup_targets: Vec<bool>,
    pub has_landing_pads: bool,
    pub features: u64,
    catch_pads: Vec<u32>,
    incoming_call: Vec<Option<nanorust_ir::BlockCall>>,
    absorbed: Vec<bool>,
    folded_loads: Vec<bool>,
    plan_operands: Vec<bool>,
    scaled_adds: Vec<Option<(Value, Value, Scale)>>,
    block_insts: Vec<Inst>,
    inst_index: usize,
    address_uses: Vec<u32>,
    address_overflow: Vec<bool>,
    current_block: u32,
    next_inst: Option<Inst>,
    prev_inst: Option<Inst>,
    pub pending_flag: Option<(Value, Cond)>,
}

impl<'a> Lower<'a> {
    pub fn new(module: &'a Module, func: FuncId) -> Lowered<Lower<'a>> {
        let function = module.func(func);
        let Some(body) = function.body.as_ref() else {
            return unsupported("function without a body");
        };
        let mut lower = Lower {
            module,
            body,
            sig: &function.sig,
            func: MachFunction::new(),
            symbols: Vec::new(),
            symbol_ids: BTreeMap::new(),
            slots: body.slots.iter().map(|slot| (slot.size, slot.align)).collect(),
            outgoing_bytes: 0,
            outgoing_align: 16,
            tables: Vec::new(),
            vals: vec![None; body.values.len()],
            use_counts: vec![0; body.values.len()],
            incoming: vec![0; body.blocks.len()],
            block_ids: vec![BLOCK_NONE; body.blocks.len()],
            block_positions: Vec::new(),
            pending_edges: Vec::new(),
            pending_pads: Vec::new(),
            cleanup_targets: vec![false; body.blocks.len()],
            has_landing_pads: false,
            features: function.target_features,
            catch_pads: Vec::new(),
            incoming_call: vec![None; body.blocks.len()],
            absorbed: vec![false; body.insts.len()],
            folded_loads: vec![false; body.insts.len()],
            plan_operands: vec![false; body.values.len()],
            scaled_adds: vec![None; body.insts.len()],
            block_insts: Vec::new(),
            inst_index: 0,
            address_uses: vec![0; body.values.len()],
            address_overflow: vec![false; body.values.len()],
            current_block: BLOCK_NONE,
            next_inst: None,
            prev_inst: None,
            pending_flag: None,
        };
        for slot in &body.slots {
            if slot.align > FRAME_ALIGN_BYTES_MAX {
                return unsupported(format!("stack slot aligned to {} bytes", slot.align));
            }
        }
        for (index, block) in body.layout.iter().enumerate() {
            lower.block_ids[block.index()] = index as u32;
        }
        lower.block_positions = vec![BLOCK_NONE; body.layout.len()];
        for block in &body.layout {
            for inst in &body.blocks[block.index()].insts {
                body.for_each_arg(*inst, |value| {
                    let value = body.resolve(value);
                    lower.use_counts[value.index()] += 1;
                });
            }
            if let Some(terminator) = body.terminator(*block) {
                for call in body.successors(terminator) {
                    let target = body.block_call(call).block;
                    lower.incoming[target.index()] += 1;
                    lower.incoming_call[target.index()] = Some(call);
                }
                if let InstData::Invoke { cleanup, .. } = body.insts[terminator.index()] {
                    let target = body.block_call(cleanup).block;
                    lower.cleanup_targets[target.index()] = true;
                }
            }
        }
        let mut addresses: Vec<(Value, i32)> = Vec::new();
        for block in &body.layout {
            for inst in &body.blocks[block.index()].insts {
                match body.insts[inst.index()] {
                    InstData::Load { offset, addr, .. } => addresses.push((addr, offset)),
                    InstData::Store { offset, args, .. } => addresses.push((args[1], offset)),
                    InstData::AtomicLoad { addr, .. } => addresses.push((addr, 0)),
                    InstData::AtomicStore { args, .. } => addresses.push((args[1], 0)),
                    InstData::AtomicRmw { args, .. } => addresses.push((args[0], 0)),
                    InstData::AtomicCas { args, .. } => addresses.push((args[0], 0)),
                    _ => {}
                }
            }
        }
        for &(addr, offset) in &addresses {
            if lower.fold_plan(addr, offset).overflowed {
                lower.address_overflow[body.resolve(addr).index()] = true;
            }
        }
        for &(addr, _) in &addresses {
            lower.address_uses[body.resolve(addr).index()] += 1;
        }
        for (addr, offset) in addresses {
            let plan = lower.fold_plan(addr, offset);
            lower.plan_operands[body.resolve(plan.base).index()] = true;
            if let Some((index, _)) = plan.index {
                lower.plan_operands[body.resolve(index).index()] = true;
            }
            for inst in plan.absorbed {
                lower.absorbed[inst.index()] = true;
            }
        }
        for block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                if let Some((base, index, scale, shift)) = lower.scaled_add_of(inst) {
                    lower.scaled_adds[inst.index()] = Some((base, index, scale));
                    lower.absorbed[shift.index()] = true;
                }
            }
        }
        Ok(lower)
    }

    pub fn new_block_id(&mut self) -> u32 {
        self.block_positions.push(BLOCK_NONE);
        self.block_positions.len() as u32 - 1
    }

    pub fn begin(&mut self, id: u32, params: &[VReg]) {
        assert!(self.block_positions[id as usize] == BLOCK_NONE, "a block is started once");
        let position = self.func.begin_block(params);
        self.block_positions[id as usize] = position;
        self.current_block = id;
    }

    pub fn end(&mut self) {
        self.func.end_block();
        self.current_block = BLOCK_NONE;
    }

    pub fn push(&mut self, inst: MInst) {
        self.func.push(inst);
    }

    pub fn vreg(&mut self, class: RegClass) -> VReg {
        self.func.vreg(class)
    }

    pub fn int(&mut self) -> VReg {
        self.func.vreg(RegClass::Int)
    }

    pub fn float(&mut self) -> VReg {
        self.func.vreg(RegClass::Float)
    }

    pub fn symbol(&mut self, target: RelocTarget) -> Symbol {
        if let Some(id) = self.symbol_ids.get(&target) {
            return Symbol(*id);
        }
        let id = self.symbols.len() as u32;
        self.symbols.push(target);
        self.symbol_ids.insert(target, id);
        Symbol(id)
    }

    pub fn value_type(&self, value: Value) -> Type {
        self.body.value_type(self.body.resolve(value))
    }

    fn fresh_vals(&mut self, ty: Type) -> Vals {
        match ty {
            Type::F32 | Type::F64 | Type::V128 => Vals::One(self.float()),
            Type::I128 => {
                let lo = self.int();
                let hi = self.int();
                Vals::Two(lo, hi)
            }
            _ => Vals::One(self.int()),
        }
    }

    pub fn alias_result(&mut self, inst: Inst, vals: Vals) -> bool {
        let result = self.body.resolve(self.body.inst_results(inst)[0]);
        if self.vals[result.index()].is_some() {
            return false;
        }
        self.vals[result.index()] = Some(vals);
        true
    }

    pub fn result_vals(&mut self, value: Value) -> Vals {
        let value = self.body.resolve(value);
        if let Some(vals) = self.vals[value.index()] {
            return vals;
        }
        let vals = self.fresh_vals(self.body.value_type(value));
        self.vals[value.index()] = Some(vals);
        vals
    }

    pub fn defining(&self, value: Value) -> Option<&'a InstData> {
        let value = self.body.resolve(value);
        match self.body.values[value.index()].def {
            ValueDef::Result(inst, _) => Some(&self.body.insts[inst.index()]),
            _ => None,
        }
    }

    pub fn const_of(&self, value: Value) -> Option<u128> {
        match self.defining(value) {
            Some(InstData::Iconst { imm, .. }) => Some(*imm),
            _ => None,
        }
    }

    pub fn imm32_of(&self, value: Value) -> Option<i32> {
        let ty = self.value_type(value);
        if ty == Type::I128 || ty == Type::V128 {
            return None;
        }
        let imm = self.const_of(value)?;
        let signed = ty.sign_extend(imm);
        i32::try_from(signed).ok()
    }

    pub fn is_remat(&self, value: Value) -> bool {
        matches!(
            self.defining(value),
            Some(
                InstData::Iconst { .. }
                    | InstData::Fconst { .. }
                    | InstData::StackAddr { .. }
                    | InstData::FuncAddr { .. }
                    | InstData::DataAddr { .. }
            )
        )
    }

    pub fn get(&mut self, value: Value) -> Lowered<Vals> {
        let value = self.body.resolve(value);
        if self.is_remat(value) {
            let data = *self.defining(value).expect("remat values have a definition");
            let ty = self.body.value_type(value);
            let vals = self.fresh_vals(ty);
            self.materialize(&data, vals)?;
            return Ok(vals);
        }
        Ok(self.result_vals(value))
    }

    pub fn get_one(&mut self, value: Value) -> Lowered<VReg> {
        Ok(self.get(value)?.one())
    }

    pub fn get_two(&mut self, value: Value) -> Lowered<(VReg, VReg)> {
        Ok(self.get(value)?.two())
    }

    pub fn mov_imm(&mut self, dst: VReg, imm: i64) {
        self.push(MInst::MovImm {
            width: Width::W64,
            dst: Reg::Virtual(dst),
            imm,
        });
    }

    pub fn imm_reg(&mut self, imm: i64) -> VReg {
        let dst = self.int();
        self.mov_imm(dst, imm);
        dst
    }

    pub fn materialize(&mut self, data: &InstData, vals: Vals) -> Lowered<()> {
        match *data {
            InstData::Iconst { ty: Type::V128, imm } => {
                let dst = vals.one();
                if imm == 0 {
                    self.push(MInst::FloatZero { dst: Reg::Virtual(dst) });
                } else {
                    let lo = self.imm_reg(imm as u64 as i64);
                    let hi = self.imm_reg((imm >> 64) as u64 as i64);
                    let packed = self.pack_vector(Vals::Two(lo, hi));
                    self.copy(RegClass::Float, dst, packed);
                }
            }
            InstData::Iconst { ty, imm } => match vals {
                Vals::Two(lo, hi) => {
                    self.mov_imm(lo, imm as u64 as i64);
                    self.mov_imm(hi, (imm >> 64) as u64 as i64);
                }
                Vals::One(dst) => {
                    let value = ty.sign_extend(imm) as i64;
                    let value = if ty == Type::I32 { value as u32 as i64 } else { value };
                    self.mov_imm(dst, value);
                }
            },
            InstData::Fconst { ty, bits } => {
                let dst = vals.one();
                if bits == 0 {
                    self.push(MInst::FloatZero { dst: Reg::Virtual(dst) });
                } else {
                    let tmp = self.imm_reg(bits as i64);
                    self.push(MInst::MovToXmm {
                        width: int_width(ty),
                        dst: Reg::Virtual(dst),
                        src: Reg::Virtual(tmp),
                    });
                }
            }
            InstData::StackAddr { slot, offset } => {
                self.push(MInst::Lea {
                    dst: Reg::Virtual(vals.one()),
                    src: Amode::Slot { slot: slot.0, offset },
                });
            }
            InstData::FuncAddr { func } => self.symbol_address(SymbolRef::Func(func), 0, vals.one()),
            InstData::DataAddr { data, offset } => self.symbol_address(SymbolRef::Data(data), offset, vals.one()),
            _ => unreachable!("only constants and addresses are rematerialized"),
        }
        Ok(())
    }

    pub fn symbol_is_local(&self, target: SymbolRef) -> bool {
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

    pub fn symbol_address(&mut self, target: SymbolRef, offset: i32, dst: VReg) {
        let symbol = self.symbol(RelocTarget::Symbol(target));
        if self.symbol_is_local(target) {
            self.push(MInst::Lea {
                dst: Reg::Virtual(dst),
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
                dst: Reg::Virtual(dst),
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
                    dst: Reg::Virtual(dst),
                    imm: offset,
                });
            }
        }
    }

    fn def_of(&self, value: Value) -> Option<(Inst, InstData, bool)> {
        let value = self.body.resolve(value);
        match self.body.values[value.index()].def {
            ValueDef::Result(inst, 0) => {
                let uses = self.use_counts[value.index()];
                let only_addresses = uses == self.address_uses[value.index()] && !self.address_overflow[value.index()];
                Some((inst, self.body.insts[inst.index()], uses == 1 || only_addresses))
            }
            _ => None,
        }
    }

    pub fn fold_plan(&self, addr: Value, offset: i32) -> AddressPlan {
        let mut current = self.body.resolve(addr);
        let mut disp = i64::from(offset);
        let mut absorbed: Vec<Inst> = Vec::new();
        let mut chain = true;
        for _ in 0..ADDRESS_FOLD_DEPTH_MAX {
            let Some((
                inst,
                InstData::Binary {
                    op: nanorust_ir::BinaryOp::Iadd,
                    args,
                },
                single,
            )) = self.def_of(current)
            else {
                break;
            };
            let Some(imm) = self.imm32_of(args[1]) else {
                break;
            };
            if self.folded_load_of(args[0]).is_some() {
                break;
            }
            chain &= single;
            if chain {
                absorbed.push(inst);
            }
            disp += i64::from(imm);
            current = self.body.resolve(args[0]);
        }
        let mut base = current;
        let mut index: Option<(Value, Scale)> = None;
        if let Some((
            inst,
            InstData::Binary {
                op: nanorust_ir::BinaryOp::Iadd,
                args,
            },
            single,
        )) = self.def_of(current)
            && self.const_of(args[0]).is_none()
            && self.const_of(args[1]).is_none()
            && self.folded_load_of(args[0]).is_none()
            && self.folded_load_of(args[1]).is_none()
        {
            chain &= single;
            if chain {
                absorbed.push(inst);
            }
            let stack_first = matches!(self.defining(args[1]), Some(InstData::StackAddr { .. }));
            let mut chosen = if stack_first {
                (args[1], args[0], Scale::S1)
            } else {
                (args[0], args[1], Scale::S1)
            };
            for (left, right) in [(args[0], args[1]), (args[1], args[0])] {
                if let Some((
                    shift,
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Ishl,
                        args: shifted,
                    },
                    single,
                )) = self.def_of(right)
                    && let Some(amount) = self.const_of(shifted[1])
                    && (1..=3).contains(&amount)
                    && self.const_of(shifted[0]).is_none()
                {
                    if chain && single {
                        absorbed.push(shift);
                    }
                    let scale = [Scale::S1, Scale::S2, Scale::S4, Scale::S8][amount as usize];
                    chosen = (left, shifted[0], scale);
                    break;
                }
            }
            base = self.body.resolve(chosen.0);
            index = Some((self.body.resolve(chosen.1), chosen.2));
        }
        match i32::try_from(disp) {
            Ok(disp) => AddressPlan {
                base,
                index,
                disp,
                absorbed,
                overflowed: false,
            },
            Err(_) => AddressPlan {
                base: self.body.resolve(addr),
                index: None,
                disp: offset,
                absorbed: Vec::new(),
                overflowed: true,
            },
        }
    }

    pub fn amode(&mut self, addr: Value, offset: i32) -> Lowered<Amode> {
        let plan = self.fold_plan(addr, offset);
        let index = match plan.index {
            Some((value, scale)) => Some((Reg::Virtual(self.get_one(value)?), scale)),
            None => None,
        };
        if let Some(InstData::StackAddr { slot, offset: base }) = self.defining(plan.base).copied()
            && let Some(total) = base.checked_add(plan.disp)
        {
            return Ok(match index {
                Some((index, scale)) => Amode::SlotIndexed {
                    slot: slot.0,
                    offset: total,
                    index,
                    scale,
                },
                None => Amode::Slot {
                    slot: slot.0,
                    offset: total,
                },
            });
        }
        if index.is_none()
            && let Some(InstData::DataAddr { data, offset: base }) = self.defining(plan.base).copied()
            && self.symbol_is_local(SymbolRef::Data(data))
            && let Some(total) = base.checked_add(plan.disp)
        {
            let symbol = self.symbol(RelocTarget::Symbol(SymbolRef::Data(data)));
            return Ok(Amode::Symbol {
                symbol,
                addend: total,
                access: SymbolAccess::Direct,
            });
        }
        let base = self.get_one(plan.base)?;
        Ok(Amode::Base {
            base: Reg::Virtual(base),
            index,
            disp: plan.disp,
        })
    }

    pub fn copy(&mut self, class: RegClass, dst: VReg, src: VReg) {
        self.push(MInst::Copy {
            class,
            dst: Reg::Virtual(dst),
            src: Reg::Virtual(src),
        });
    }

    pub fn copy_vals(&mut self, dst: Vals, src: Vals) {
        match (dst, src) {
            (Vals::One(dst), Vals::One(src)) => {
                let class = self.func.vreg_class(dst);
                self.copy(class, dst, src);
            }
            (Vals::Two(dst_lo, dst_hi), Vals::Two(src_lo, src_hi)) => {
                self.copy(RegClass::Int, dst_lo, src_lo);
                self.copy(RegClass::Int, dst_hi, src_hi);
            }
            _ => panic!("copy between values of different shapes"),
        }
    }

    pub fn lower_function(mut self) -> Lowered<LoweredFunction> {
        let layout = self.body.layout.clone();
        for (index, block) in layout.iter().enumerate() {
            self.lower_block(index as u32, *block)?;
            let pads = std::mem::take(&mut self.pending_pads);
            for (pad, cleanup) in pads {
                self.lower_landing_pad(pad, cleanup)?;
            }
            let pending = std::mem::take(&mut self.pending_edges);
            for (id, target, args) in pending {
                self.begin(id, &[]);
                let mut arg_regs: Vec<VReg> = Vec::with_capacity(args.len());
                for arg in &args {
                    let vals = self.get(*arg)?;
                    vals.push_into(&mut arg_regs);
                }
                self.func.edge(target, &arg_regs);
                self.push(MInst::Jmp { target });
                self.end();
            }
        }
        self.patch_blocks();
        let mut catch_pads: Vec<u32> = self.catch_pads.iter().map(|pad| self.block_positions[*pad as usize]).collect();
        catch_pads.sort_unstable();
        Ok(LoweredFunction {
            has_landing_pads: self.has_landing_pads,
            catch_pads,
            func: self.func,
            symbols: self.symbols,
            slots: self.slots,
            outgoing_bytes: self.outgoing_bytes,
            outgoing_align: self.outgoing_align,
            tables: std::mem::take(&mut self.tables),
        })
    }

    fn patch_blocks(&mut self) {
        let positions = &self.block_positions;
        for position in positions {
            assert!(*position != BLOCK_NONE, "every block id was started");
        }
        for inst in &mut self.func.insts {
            match inst {
                MInst::Jmp { target } => *target = positions[*target as usize],
                MInst::Jcc { taken, not_taken, .. } => {
                    *taken = positions[*taken as usize];
                    *not_taken = positions[*not_taken as usize];
                }
                MInst::Call { landing_pad, .. } if *landing_pad != crate::minst::LANDING_PAD_NONE => {
                    *landing_pad = positions[*landing_pad as usize];
                }
                _ => {}
            }
        }
        for edge in &mut self.func.edges {
            edge.block = positions[edge.block as usize];
        }
        for table in &mut self.tables {
            for target in table.iter_mut() {
                *target = positions[*target as usize];
            }
        }
    }

    fn uses_machine_params(&self, block: Block) -> bool {
        self.incoming[block.index()] > 1
    }

    fn lower_block(&mut self, id: u32, block: Block) -> Lowered<()> {
        let mut params: Vec<VReg> = Vec::new();
        let is_entry = id == 0;
        if !is_entry && self.uses_machine_params(block) {
            for param in self.body.block_params(block).to_vec() {
                let vals = self.result_vals(param);
                vals.push_into(&mut params);
            }
        }
        self.begin(id, &params);
        if is_entry {
            self.lower_entry_params(block)?;
        } else if !self.uses_machine_params(block)
            && !self.cleanup_targets[block.index()]
            && let Some(call) = self.incoming_call[block.index()]
        {
            self.copy_params_in(call)?;
        }
        let insts = self.body.blocks[block.index()].insts.clone();
        self.block_insts.clone_from(&insts);
        let mut sunk: Vec<Inst> = Vec::new();
        for (index, inst) in insts.iter().enumerate() {
            self.inst_index = index;
            self.next_inst = insts.get(index + 1).copied();
            self.prev_inst = if index > 0 { Some(insts[index - 1]) } else { None };
            if index + 1 == insts.len() {
                for deferred in self.sunk_order(std::mem::take(&mut sunk)) {
                    self.lower_sunk_add(deferred)?;
                }
            } else if self.sinks_to_terminator(*inst, insts[insts.len() - 1]) {
                sunk.push(*inst);
                continue;
            }
            self.lower_inst(*inst)?;
        }
        assert!(sunk.is_empty(), "sunk instructions are lowered before the terminator");
        Ok(())
    }

    pub fn folded_load_of(&self, value: Value) -> Option<(i32, Value)> {
        let value = self.body.resolve(value);
        let ValueDef::Result(inst, 0) = self.body.values[value.index()].def else {
            return None;
        };
        if !self.folded_loads[inst.index()] {
            return None;
        }
        let InstData::Load { offset, addr, .. } = self.body.insts[inst.index()] else {
            unreachable!("only loads fold");
        };
        Some((offset, addr))
    }

    pub fn mark_folded_load(&mut self, inst: Inst) {
        self.folded_loads[inst.index()] = true;
    }

    pub fn load_folds(&self, inst: Inst) -> bool {
        let InstData::Load { ty, flags, .. } = self.body.insts[inst.index()] else {
            return false;
        };
        if flags.volatile || !matches!(ty, Type::I32 | Type::I64 | Type::Ptr) {
            return false;
        }
        let result = self.body.inst_results(inst)[0];
        if self.use_count(result) != 1 || self.plan_operands[self.body.resolve(result).index()] {
            return false;
        }
        let last = self
            .block_insts
            .len()
            .saturating_sub(1)
            .min(self.inst_index + LOAD_FOLD_DISTANCE_MAX);
        for position in self.inst_index + 1..last {
            let other = self.block_insts[position];
            let mut uses = false;
            self.body.for_each_arg(other, |arg| uses |= self.body.resolve(arg) == result);
            if uses {
                return self.folds_into(other, result, ty);
            }
            let pure = match self.body.insts[other.index()] {
                InstData::Binary { op, .. } => !matches!(
                    op,
                    nanorust_ir::BinaryOp::Udiv | nanorust_ir::BinaryOp::Sdiv | nanorust_ir::BinaryOp::Urem | nanorust_ir::BinaryOp::Srem
                ),
                InstData::Store { .. } => armed(Canary::X86LoadFoldPastStore),
                InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::Unary { .. }
                | InstData::Icmp { .. }
                | InstData::Fcmp { .. }
                | InstData::Select { .. }
                | InstData::Cast { .. }
                | InstData::Load { .. }
                | InstData::StackAddr { .. } => true,
                _ => false,
            };
            if !pure {
                return false;
            }
        }
        false
    }

    fn folds_into(&self, user: Inst, loaded: Value, ty: Type) -> bool {
        let InstData::Binary { op, args } = self.body.insts[user.index()] else {
            return false;
        };
        if self.is_absorbed(user) {
            return false;
        }
        let commutative = match op {
            nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Band | nanorust_ir::BinaryOp::Bor | nanorust_ir::BinaryOp::Bxor => true,
            nanorust_ir::BinaryOp::Isub => false,
            _ => return false,
        };
        let left = self.body.resolve(args[0]);
        let right = self.body.resolve(args[1]);
        if self.value_type(left) != ty || left == right {
            return false;
        }
        let other = if right == loaded {
            left
        } else if commutative && left == loaded {
            right
        } else {
            return false;
        };
        self.folded_load_of(other).is_none() && self.imm32_of(other).is_none()
    }

    fn scaled_add_of(&self, inst: Inst) -> Option<(Value, Value, Scale, Inst)> {
        let InstData::Binary {
            op: nanorust_ir::BinaryOp::Iadd,
            args,
        } = self.body.insts[inst.index()]
        else {
            return None;
        };
        let ty = self.value_type(args[0]);
        if !ty.is_int() || ty == Type::I128 || self.absorbed[inst.index()] {
            return None;
        }
        let loaded = |value: Value| matches!(self.defining(value), Some(InstData::Load { .. }));
        for (shifted, other) in [(args[1], args[0]), (args[0], args[1])] {
            let shifted = self.body.resolve(shifted);
            let other = self.body.resolve(other);
            let Some((
                shift,
                InstData::Binary {
                    op: nanorust_ir::BinaryOp::Ishl,
                    args: operands,
                },
                _,
            )) = self.def_of(shifted)
            else {
                continue;
            };
            let Some(amount) = self.const_of(operands[1]) else {
                continue;
            };
            if !(1..=3).contains(&amount)
                || self.use_count(shifted) != 1
                || self.absorbed[shift.index()]
                || self.plan_operands[shifted.index()]
                || self.const_of(operands[0]).is_some()
                || self.const_of(other).is_some()
                || shifted == other
                || loaded(other)
                || loaded(operands[0])
            {
                continue;
            }
            let scale = [Scale::S1, Scale::S2, Scale::S4, Scale::S8][amount as usize];
            return Some((other, self.body.resolve(operands[0]), scale, shift));
        }
        None
    }

    pub fn scaled_add(&self, inst: Inst) -> Option<(Value, Value, Scale)> {
        self.scaled_adds[inst.index()]
    }

    fn operand_vregs(&self, inst: Inst) -> [Option<VReg>; 2] {
        let InstData::Binary { args, .. } = self.body.insts[inst.index()] else {
            unreachable!("only adds sink to the terminator");
        };
        args.map(|arg| {
            let arg = self.body.resolve(arg);
            match self.vals[arg.index()] {
                Some(Vals::One(vreg)) if !self.is_remat(arg) => Some(vreg),
                _ => None,
            }
        })
    }

    fn sunk_order(&self, mut pending: Vec<Inst>) -> Vec<Inst> {
        let mut order: Vec<Inst> = Vec::with_capacity(pending.len());
        while !pending.is_empty() {
            let shared = |position: usize| {
                let mine = self.operand_vregs(pending[position]);
                pending.iter().enumerate().any(|(other, inst)| {
                    other != position && self.operand_vregs(*inst).iter().flatten().any(|vreg| mine.contains(&Some(*vreg)))
                })
            };
            let increment = |position: usize| {
                let InstData::Binary { args, .. } = self.body.insts[pending[position].index()] else {
                    unreachable!("only adds sink to the terminator");
                };
                self.imm32_of(args[0]).is_some() || self.imm32_of(args[1]).is_some()
            };
            let pick = (0..pending.len())
                .find(|position| !shared(*position))
                .or_else(|| (0..pending.len()).find(|position| !increment(*position)))
                .unwrap_or(0);
            order.push(pending.remove(pick));
        }
        order
    }

    fn sinks_to_terminator(&self, inst: Inst, terminator: Inst) -> bool {
        let InstData::Binary {
            op: nanorust_ir::BinaryOp::Iadd,
            args,
        } = self.body.insts[inst.index()]
        else {
            return false;
        };
        let ty = self.value_type(args[0]);
        if !ty.is_int() || ty == Type::I128 || (self.imm32_of(args[0]).is_some() && self.imm32_of(args[1]).is_some()) {
            return false;
        }
        if self.folded_load_of(args[0]).is_some() || self.folded_load_of(args[1]).is_some() {
            return false;
        }
        let result = self.body.inst_results(inst)[0];
        if self.use_count(result) != 1 {
            return false;
        }
        let calls: [nanorust_ir::BlockCall; 2] = match self.body.insts[terminator.index()] {
            InstData::Jump { dest } => [dest, dest],
            InstData::Brif { then_dest, else_dest, .. } => [then_dest, else_dest],
            _ => return false,
        };
        calls.iter().any(|call| {
            let data = self.body.block_call(*call);
            self.body.list(data.args).iter().any(|arg| self.body.resolve(*arg) == result)
        })
    }

    fn lower_entry_params(&mut self, block: Block) -> Lowered<()> {
        let layout = classify_params(&self.sig.params)?;
        let params = self.body.block_params(block).to_vec();
        assert!(params.len() == layout.locs.len());
        for (param, loc) in params.iter().zip(layout.locs.iter()) {
            let vals = self.result_vals(*param);
            match (*loc, vals) {
                (ArgLoc::Int(gpr), Vals::One(dst)) => self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: Reg::Virtual(dst),
                    src: gpr_reg(gpr),
                }),
                (ArgLoc::IntPair(lo_gpr, hi_gpr), Vals::Two(lo, hi)) => {
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: Reg::Virtual(lo),
                        src: gpr_reg(lo_gpr),
                    });
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: Reg::Virtual(hi),
                        src: gpr_reg(hi_gpr),
                    });
                }
                (ArgLoc::StackVector { offset }, Vals::One(dst)) => self.push(MInst::VectorLoad {
                    dst: Reg::Virtual(dst),
                    src: Amode::Incoming { offset: offset as i32 },
                }),
                (ArgLoc::Vector(number), vals) => {
                    let packed = self.float();
                    self.push(MInst::Copy {
                        class: RegClass::Float,
                        dst: Reg::Virtual(packed),
                        src: xmm_reg(number),
                    });
                    self.unpack_vector(packed, vals);
                }
                (ArgLoc::Float(number), Vals::One(dst)) => self.push(MInst::Copy {
                    class: RegClass::Float,
                    dst: Reg::Virtual(dst),
                    src: xmm_reg(number),
                }),
                (ArgLoc::Stack { offset }, Vals::One(dst)) => {
                    let ty = self.value_type(*param);
                    let src = Amode::Incoming { offset: offset as i32 };
                    if ty.is_float() {
                        self.push(MInst::FloatLoad {
                            precision: precision(ty),
                            dst: Reg::Virtual(dst),
                            src,
                        });
                    } else {
                        self.push(MInst::Load {
                            width: Width::W64,
                            extend: Extend::None,
                            dst: Reg::Virtual(dst),
                            src,
                        });
                    }
                }
                (ArgLoc::ByVal { offset, .. }, Vals::One(dst)) => self.push(MInst::Lea {
                    dst: Reg::Virtual(dst),
                    src: Amode::Incoming { offset: offset as i32 },
                }),
                (ArgLoc::StackPair { offset }, Vals::Two(lo, hi)) => {
                    let offset = offset as i32;
                    self.push(MInst::Load {
                        width: Width::W64,
                        extend: Extend::None,
                        dst: Reg::Virtual(lo),
                        src: Amode::Incoming { offset },
                    });
                    self.push(MInst::Load {
                        width: Width::W64,
                        extend: Extend::None,
                        dst: Reg::Virtual(hi),
                        src: Amode::Incoming { offset: offset + 8 },
                    });
                }
                _ => unreachable!("parameter shape matches its location"),
            }
        }
        Ok(())
    }

    pub fn block_target(&mut self, call: nanorust_ir::BlockCall, single_successor: bool) -> Lowered<u32> {
        let data = self.body.block_call(call);
        let target_id = self.block_ids[data.block.index()];
        let args = self.body.list(data.args).to_vec();
        if !self.uses_machine_params(data.block) {
            self.func.edge(target_id, &[]);
            return Ok(target_id);
        }
        if single_successor {
            let mut arg_regs: Vec<VReg> = Vec::with_capacity(args.len());
            for arg in &args {
                let vals = self.get(*arg)?;
                vals.push_into(&mut arg_regs);
            }
            self.func.edge(target_id, &arg_regs);
            return Ok(target_id);
        }
        let edge_id = self.new_block_id();
        self.func.edge(edge_id, &[]);
        self.pending_edges.push((edge_id, target_id, args));
        Ok(edge_id)
    }

    pub fn copy_params_in(&mut self, call: nanorust_ir::BlockCall) -> Lowered<()> {
        let data = self.body.block_call(call);
        if self.uses_machine_params(data.block) {
            return Ok(());
        }
        let params = self.body.block_params(data.block).to_vec();
        let args = self.body.list(data.args).to_vec();
        for (param, arg) in params.iter().zip(args.iter()) {
            let dst = self.result_vals(*param);
            let src = self.get(*arg)?;
            self.copy_vals(dst, src);
        }
        Ok(())
    }

    pub fn defer_landing_pad(&mut self, pad: u32, cleanup: nanorust_ir::BlockCall) {
        self.has_landing_pads = true;
        self.pending_pads.push((pad, cleanup));
    }

    fn lower_landing_pad(&mut self, pad: u32, cleanup: nanorust_ir::BlockCall) -> Lowered<()> {
        self.begin(pad, &[]);
        if self.body.blocks[self.body.block_call(cleanup).block.index()].catch {
            self.catch_pads.push(pad);
        }
        let exception = self.int();
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: Reg::Virtual(exception),
            src: gpr_reg(Gpr::Rax),
        });
        let data = self.body.block_call(cleanup);
        let target = self.block_ids[data.block.index()];
        let params = self.body.block_params(data.block).to_vec();
        let args = self.body.list(data.args).to_vec();
        assert!(params.len() == args.len() + 1, "the cleanup block takes the exception first");
        if self.uses_machine_params(data.block) {
            let mut arg_regs: Vec<VReg> = vec![exception];
            for arg in &args {
                let vals = self.get(*arg)?;
                vals.push_into(&mut arg_regs);
            }
            self.func.edge(target, &arg_regs);
        } else {
            let first = self.result_vals(params[0]).one();
            self.copy(RegClass::Int, first, exception);
            for (param, arg) in params[1..].iter().zip(args.iter()) {
                let dst = self.result_vals(*param);
                let src = self.get(*arg)?;
                self.copy_vals(dst, src);
            }
            self.func.edge(target, &[]);
        }
        self.push(MInst::Jmp { target });
        self.end();
        Ok(())
    }

    pub fn is_absorbed(&self, inst: Inst) -> bool {
        self.absorbed[inst.index()]
    }

    pub fn next_inst(&self) -> Option<Inst> {
        self.next_inst
    }

    pub fn prev_inst(&self) -> Option<Inst> {
        self.prev_inst
    }

    pub fn emit_flag(&mut self, inst: Inst, index: usize, cond: Cond) {
        let value = self.body.inst_results(inst)[index];
        let fuses = self.use_count(value) == 1
            && self.next_inst.is_some_and(
                |next| matches!(self.body.insts[next.index()], InstData::Brif { cond: tested, .. } if self.body.resolve(tested) == value),
            );
        if fuses {
            self.pending_flag = Some((value, cond));
            return;
        }
        let dst = self.result_vals(value).one();
        self.push(MInst::Setcc {
            cond,
            dst: Reg::Virtual(dst),
        });
    }

    pub fn use_count(&self, value: Value) -> u32 {
        self.use_counts[self.body.resolve(value).index()]
    }

    pub fn block_id_of(&self, block: Block) -> u32 {
        self.block_ids[block.index()]
    }

    pub fn temp_slot(&mut self, size: u32, align: u32) -> u32 {
        self.slots.push((size, align));
        self.slots.len() as u32 - 1
    }

    pub fn note_outgoing(&mut self, bytes: u32) {
        self.outgoing_bytes = self.outgoing_bytes.max(bytes);
    }

    pub fn extern_symbol(&mut self, name: &'static str) -> Symbol {
        self.symbol(RelocTarget::Extern(name))
    }

    pub fn func_symbol(&mut self, func: FuncId) -> Symbol {
        self.symbol(RelocTarget::Symbol(SymbolRef::Func(func)))
    }

    pub fn data_symbol(&mut self, data: DataId) -> Symbol {
        self.symbol(RelocTarget::Symbol(SymbolRef::Data(data)))
    }

    pub fn callee_signature(&self, callee: Callee) -> &'a Signature {
        match callee {
            Callee::Direct(func) => &self.module.func(func).sig,
            Callee::Indirect(sig) => self.module.sig(sig),
        }
    }

    pub fn shift_op(op: nanorust_ir::BinaryOp) -> ShiftOp {
        match op {
            nanorust_ir::BinaryOp::Ishl => ShiftOp::Shl,
            nanorust_ir::BinaryOp::Ushr => ShiftOp::Shr,
            nanorust_ir::BinaryOp::Sshr => ShiftOp::Sar,
            nanorust_ir::BinaryOp::Rotl => ShiftOp::Rol,
            nanorust_ir::BinaryOp::Rotr => ShiftOp::Ror,
            other => panic!("{other} is not a shift"),
        }
    }

    pub fn scale_of(bytes: u32) -> Option<Scale> {
        match bytes {
            1 => Some(Scale::S1),
            2 => Some(Scale::S2),
            4 => Some(Scale::S4),
            8 => Some(Scale::S8),
            _ => None,
        }
    }

    pub fn unary(&mut self, op: XUnary, width: Width, dst: VReg) {
        self.push(MInst::Unary {
            op,
            width,
            dst: Reg::Virtual(dst),
        });
    }

    pub fn call_target(&mut self, callee: Callee, args: &[Value]) -> Lowered<(CallTarget, usize)> {
        match callee {
            Callee::Direct(func) => {
                let symbol = self.func_symbol(func);
                Ok((CallTarget::Symbol(symbol), 0))
            }
            Callee::Indirect(_) => {
                let target = self.get_one(args[0])?;
                Ok((CallTarget::Reg(Reg::Virtual(target)), 1))
            }
        }
    }
}

pub struct LoweredFunction {
    pub has_landing_pads: bool,
    pub catch_pads: Vec<u32>,
    pub func: MachFunction<MInst>,
    pub symbols: Vec<RelocTarget>,
    pub slots: Vec<(u32, u32)>,
    pub outgoing_bytes: u32,
    pub outgoing_align: u32,
    pub tables: Vec<Vec<u32>>,
}
