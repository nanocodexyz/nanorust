use crate::abi::{Abi, CALLEE_SAVED_FLOAT_LOW_HALVES};
use crate::emit::{EMIT_SCRATCH, Emitted, Frame, WIDE_SCRATCH, emit_function};
use crate::encode::{Encoder, LOOP_ALIGN_BYTES};
use crate::inst::{Inst, LogicImmOp, LogicOp, MovOp};
use crate::lower::{Lower, Lowered, LoweredFunction, RelocTarget, Scratch, unsupported};
use crate::minst::{CallTarget, LANDING_PAD_NONE, MInst, PAIR_LOOP_WRITTEN, float_preg, int_preg, pack_reg, unpack_reg};
use crate::neon::Neon;
use nanorust_codegen::{
    Allocation, Allocator, LocalAllocator, Location, MachFunction, MachInst, MachineEnv, Operand, OperandKind, PRegSet, Reg, VReg,
};
use nanorust_ir::{FuncId, Module};
use nanorust_object::RelocKind;
use nanorust_object::unwind::{Action, CallSite, Cfi};

pub const ALLOCATABLE_INTS: [u8; 26] = [
    9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
];
pub const ALLOCATABLE_FLOATS: [u8; 32] = [
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
];
pub const SCRATCH_INT: u8 = 17;
pub const SCRATCH_FLOAT: u8 = 31;
pub const FUNCTION_ALIGN_BYTES: u64 = 4;
pub const PERSONALITY: &str = "rust_eh_personality";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CodeReloc {
    pub offset: u32,
    pub kind: RelocKind,
    pub target: RelocTarget,
    pub addend: i64,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct CompiledCode {
    pub code: Vec<u8>,
    pub align: u64,
    pub relocs: Vec<CodeReloc>,
    pub cfi: Vec<(u32, Cfi)>,
    pub call_sites: Vec<CallSite>,
    pub personality: Option<RelocTarget>,
}

const fn contains_reg(regs: &[u8], target: u8) -> bool {
    let mut index = 0;
    while index < regs.len() {
        if regs[index] == target {
            return true;
        }
        index += 1;
    }
    false
}

pub fn machine_env() -> MachineEnv {
    const {
        assert!(SCRATCH_INT != EMIT_SCRATCH);
        assert!(!contains_reg(&ALLOCATABLE_INTS, SCRATCH_INT));
        assert!(!contains_reg(&ALLOCATABLE_INTS, EMIT_SCRATCH));
    };
    MachineEnv {
        order: [
            ALLOCATABLE_INTS.iter().map(|n| int_preg(*n)).collect(),
            ALLOCATABLE_FLOATS.iter().map(|n| float_preg(*n)).collect(),
        ],
        scratch: [Some(int_preg(SCRATCH_INT)), None],
    }
}

pub fn local_machine_env() -> MachineEnv {
    MachineEnv {
        order: [
            ALLOCATABLE_INTS.iter().map(|n| int_preg(*n)).collect(),
            ALLOCATABLE_FLOATS
                .iter()
                .copied()
                .filter(|&n| n != SCRATCH_FLOAT)
                .map(float_preg)
                .collect(),
        ],
        scratch: [Some(int_preg(SCRATCH_INT)), Some(float_preg(SCRATCH_FLOAT))],
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Phase {
    Lowered,
    Allocated,
}

pub struct Compiler {
    abi: Abi,
    env: MachineEnv,
    narrow_env: MachineEnv,
    local_env: MachineEnv,
    local_narrow_env: MachineEnv,
    allocator: Allocator,
    allocation: Allocation,
    encoder: Encoder,
    scratch: Scratch,
    frame: Frame,
    emitted: Emitted,
    local_allocator: LocalAllocator,
    pub local: bool,
}

impl Compiler {
    pub fn new(abi: Abi) -> Compiler {
        let env = machine_env();
        let mut narrow_env = machine_env();
        narrow_env.order[0].retain(|preg| preg.hardware() != WIDE_SCRATCH);
        let local_env = local_machine_env();
        let mut local_narrow_env = local_machine_env();
        local_narrow_env.order[0].retain(|preg| preg.hardware() != WIDE_SCRATCH);
        Compiler {
            abi,
            env,
            narrow_env,
            local_env,
            local_narrow_env,
            allocator: Allocator::new(),
            allocation: Allocation::default(),
            encoder: Encoder::new(),
            scratch: Scratch::default(),
            frame: Frame::default(),
            emitted: Emitted::default(),
            local_allocator: LocalAllocator::new(),
            local: false,
        }
    }

    pub fn lower(&mut self, module: &Module, func: FuncId) -> Lowered<LoweredFunction> {
        let mut lowered = Lower::new(module, func, self.abi, &mut self.scratch)?.lower_function()?;
        optimize_mach(&mut lowered.scratch.func);
        Ok(lowered)
    }

    pub fn recycle(&mut self, lowered: LoweredFunction) {
        self.scratch = lowered.scratch;
    }

    pub fn compile_function(&mut self, module: &Module, func: FuncId) -> Lowered<CompiledCode> {
        self.compile_function_observed(module, func, &mut |_| {})
    }

    pub fn compile_function_observed(&mut self, module: &Module, func: FuncId, observe: &mut dyn FnMut(Phase)) -> Lowered<CompiledCode> {
        let lowered = self.lower(module, func)?;
        observe(Phase::Lowered);
        let result = self.generate(&lowered, observe);
        self.recycle(lowered);
        result
    }

    fn generate(&mut self, lowered: &LoweredFunction, observe: &mut dyn FnMut(Phase)) -> Lowered<CompiledCode> {
        if self.local {
            self.local_allocator
                .allocate(&lowered.scratch.func, &self.local_env, &mut self.allocation);
        } else {
            self.allocator.allocate(&lowered.scratch.func, &self.env, &mut self.allocation);
        }
        let mut laid_out = self.frame.layout(
            &lowered.scratch.slots,
            self.allocation.spill_slots,
            lowered.outgoing_bytes,
            lowered.outgoing_align,
            frame_used(&lowered.scratch.func, &self.allocation, lowered.vector),
            lowered.has_calls,
            false,
            lowered.vector,
            lowered.call_conv,
        );
        if !laid_out {
            if self.local {
                self.local_allocator
                    .allocate(&lowered.scratch.func, &self.local_narrow_env, &mut self.allocation);
            } else {
                self.allocator
                    .allocate(&lowered.scratch.func, &self.narrow_env, &mut self.allocation);
            }
            laid_out = self.frame.layout(
                &lowered.scratch.slots,
                self.allocation.spill_slots,
                lowered.outgoing_bytes,
                lowered.outgoing_align,
                frame_used(&lowered.scratch.func, &self.allocation, lowered.vector),
                lowered.has_calls,
                true,
                lowered.vector,
                lowered.call_conv,
            );
        }
        observe(Phase::Allocated);
        if !laid_out {
            return unsupported("stack frame larger than the AArch64 frame limits");
        }
        self.encoder.reset();
        if let Err(error) = emit_function(
            &lowered.scratch.func,
            &self.allocation,
            &self.frame,
            lowered.has_landing_pads,
            &mut self.encoder,
            &mut self.emitted,
        ) {
            return unsupported(format!("encoding: {error}"));
        }
        if let Err(error) = self.encoder.finish_remap(&mut self.emitted.cfi, &mut self.emitted.calls) {
            return unsupported(format!("encoding: {error}"));
        }
        let emitted = &self.emitted;
        let mut call_sites = if lowered.has_landing_pads {
            Vec::with_capacity(emitted.calls.len())
        } else {
            Vec::new()
        };
        if lowered.has_landing_pads {
            for &(start, end, pad) in &emitted.calls {
                let landing_pad = if pad == LANDING_PAD_NONE {
                    None
                } else {
                    self.encoder.label_offset(emitted.labels[pad as usize])
                };
                let action = if lowered.scratch.catch_pads.binary_search(&pad).is_ok() {
                    Action::CatchAll
                } else {
                    Action::Cleanup
                };
                call_sites.push(CallSite {
                    start,
                    length: end - start,
                    landing_pad,
                    action,
                });
            }
        }
        let relocs = self
            .encoder
            .relocs
            .iter()
            .map(|reloc| CodeReloc {
                offset: reloc.offset,
                kind: reloc.kind,
                target: lowered.scratch.symbols[reloc.symbol],
                addend: reloc.addend,
            })
            .collect();
        Ok(CompiledCode {
            code: self.encoder.bytes.clone(),
            align: if self.encoder.loop_aligned() {
                u64::from(LOOP_ALIGN_BYTES)
            } else {
                FUNCTION_ALIGN_BYTES
            },
            relocs,
            cfi: emitted.cfi.clone(),
            call_sites,
            personality: if lowered.has_landing_pads {
                Some(RelocTarget::Extern(PERSONALITY))
            } else {
                None
            },
        })
    }
}

fn frame_used(func: &MachFunction<MInst>, allocation: &Allocation, vector: bool) -> PRegSet {
    let used = allocation.used;
    if !vector {
        return used;
    }
    if func.insts.iter().any(|inst| inst.clobbers().contains(int_preg(19))) {
        return used;
    }
    let mut written = PRegSet::EMPTY;
    for &preg in &allocation.operand_pregs {
        written.insert(preg);
    }
    for edit in &allocation.edits {
        if let Location::Reg(preg) = edit.from {
            written.insert(preg);
        }
        if let Location::Reg(preg) = edit.to {
            written.insert(preg);
        }
    }
    let mut saved = used;
    for number in CALLEE_SAVED_FLOAT_LOW_HALVES {
        let preg = float_preg(number);
        if !written.contains(preg) {
            saved.0 &= !(1u64 << preg.index());
        }
    }
    saved
}

pub fn compile_function(module: &Module, func: FuncId, abi: Abi) -> Lowered<CompiledCode> {
    Compiler::new(abi).compile_function(module, func)
}

fn is_dce_pure(inst: &Inst) -> bool {
    match inst {
        Inst::MovWide { op, .. } => matches!(op, MovOp::Movz | MovOp::Movn),
        Inst::LogicalImm { op, .. } => matches!(op, LogicImmOp::And | LogicImmOp::Orr | LogicImmOp::Eor),
        Inst::Logical { op, .. } => matches!(
            op,
            LogicOp::And | LogicOp::Bic | LogicOp::Orr | LogicOp::Orn | LogicOp::Eor | LogicOp::Eon
        ),
        Inst::AddImm { flags, .. } | Inst::AddShifted { flags, .. } | Inst::AddExtended { flags, .. } => !flags,
        Inst::Bitfield { .. }
        | Inst::Extr { .. }
        | Inst::DataProc1 { .. }
        | Inst::DataProc2 { .. }
        | Inst::MulAdd { .. }
        | Inst::CondSel { .. }
        | Inst::FpBinary { .. }
        | Inst::FpUnary { .. }
        | Inst::FpConvert { .. }
        | Inst::FpCondSel { .. }
        | Inst::FpMulAdd { .. }
        | Inst::FpToInt { .. }
        | Inst::IntToFp { .. }
        | Inst::FmovToGpr { .. }
        | Inst::FmovFromGpr { .. }
        | Inst::FmovImm { .. }
        | Inst::VecMov { .. }
        | Inst::Cnt8 { .. }
        | Inst::Uaddlv8 { .. } => true,
        Inst::Neon(neon) => !matches!(neon, Neon::Ld1r { .. }),
        _ => false,
    }
}

fn is_movk_inst(inst: &MInst) -> Option<VReg> {
    if let MInst::Op {
        inst: Inst::MovWide { op: MovOp::Movk, .. },
        ops,
    } = inst
        && ops.len == 1
        && ops.kinds[0] == OperandKind::Mod
        && let Reg::Virtual(v) = unpack_reg(ops.regs[0])
    {
        return Some(v);
    }
    None
}

fn rewrite_use_reg(reg: &mut Reg, alias: &[Option<VReg>]) {
    if let Reg::Virtual(v) = *reg
        && let Some(src) = alias[v.index()]
    {
        *reg = Reg::Virtual(src);
    }
}

fn rewrite_use_vreg(v: &mut VReg, alias: &[Option<VReg>]) {
    if let Some(src) = alias[v.index()] {
        *v = src;
    }
}

fn rewrite_inst_uses(inst: &mut MInst, alias: &[Option<VReg>]) {
    match inst {
        MInst::Op { ops, .. } => {
            for i in 0..ops.len as usize {
                if ops.kinds[i] == OperandKind::Use {
                    let mut r = unpack_reg(ops.regs[i]);
                    rewrite_use_reg(&mut r, alias);
                    ops.regs[i] = pack_reg(r);
                }
            }
        }
        MInst::Copy { src, .. } => rewrite_use_reg(src, alias),
        MInst::SlotMem { op, rt, .. } | MInst::ArgMem { op, rt, .. } | MInst::SymMem { op, rt, .. } => {
            if !op.info().load {
                rewrite_use_reg(rt, alias);
            }
        }
        MInst::RmwLoop { addr, value, .. } => {
            rewrite_use_vreg(addr, alias);
            rewrite_use_vreg(value, alias);
        }
        MInst::CasLoop { addr, expected, new, .. } => {
            rewrite_use_vreg(addr, alias);
            rewrite_use_vreg(expected, alias);
            rewrite_use_vreg(new, alias);
        }
        MInst::PairLoop { regs, .. } => {
            for reg in &mut regs[PAIR_LOOP_WRITTEN..] {
                rewrite_use_vreg(reg, alias);
            }
        }
        MInst::Call {
            target: CallTarget::Reg(reg),
            ..
        }
        | MInst::TailCall {
            target: CallTarget::Reg(reg),
            ..
        } => rewrite_use_reg(reg, alias),
        MInst::CbzJump { rt, .. } | MInst::TbzJump { rt, .. } => rewrite_use_reg(rt, alias),
        MInst::Table { index, .. } => rewrite_use_reg(index, alias),
        MInst::SlotAddr { .. }
        | MInst::SlotZero { .. }
        | MInst::ArgAddr { .. }
        | MInst::SymAddr { .. }
        | MInst::SymZero { .. }
        | MInst::TlsAddr { .. }
        | MInst::Call {
            target: CallTarget::Symbol(_),
            ..
        }
        | MInst::TailCall {
            target: CallTarget::Symbol(_),
            ..
        }
        | MInst::Jump { .. }
        | MInst::CondJump { .. }
        | MInst::Ret { .. }
        | MInst::Trap => {}
    }
}

fn dce_pure_def(inst: &MInst) -> Option<VReg> {
    match inst {
        MInst::Copy { dst: Reg::Virtual(v), .. }
        | MInst::SlotAddr { dst: Reg::Virtual(v), .. }
        | MInst::ArgAddr { dst: Reg::Virtual(v), .. }
        | MInst::SymAddr { dst: Reg::Virtual(v), .. }
        | MInst::Table {
            tbx: false,
            dst: Reg::Virtual(v),
            ..
        } => Some(*v),
        MInst::Op { inst, ops } => {
            if !is_dce_pure(inst) {
                return None;
            }
            let mut single_def = None;
            for i in 0..ops.len as usize {
                match ops.kinds[i] {
                    OperandKind::Def => match unpack_reg(ops.regs[i]) {
                        Reg::Virtual(v) if single_def.is_none() => single_def = Some(v),
                        _ => return None,
                    },
                    OperandKind::Mod => return None,
                    OperandKind::Use => {}
                }
            }
            single_def
        }
        _ => None,
    }
}

fn optimize_mach(func: &mut MachFunction<MInst>) {
    let vreg_count = func.vreg_classes.len();
    if vreg_count == 0 || func.insts.is_empty() {
        return;
    }

    let mut alias: Vec<Option<VReg>> = vec![None; vreg_count];
    let mut dirty: Vec<VReg> = Vec::new();
    let mut ops_buf: Vec<Operand> = Vec::with_capacity(16);

    for block_idx in 0..func.blocks.len() {
        let block = func.blocks[block_idx];
        let start = block.insts_start as usize;
        let end = block.insts_end as usize;
        for &v in &dirty {
            alias[v.index()] = None;
        }
        dirty.clear();

        for idx in start..end {
            if !dirty.is_empty() {
                rewrite_inst_uses(&mut func.insts[idx], &alias);
            }
            ops_buf.clear();
            func.insts[idx].collect_operands(&mut ops_buf);
            if !dirty.is_empty() {
                for op in &ops_buf {
                    if matches!(op.kind, OperandKind::Def | OperandKind::Mod)
                        && let Reg::Virtual(written) = op.reg
                    {
                        if alias[written.index()].is_some() {
                            alias[written.index()] = None;
                        }
                        let mut k = 0;
                        while k < dirty.len() {
                            let d = dirty[k];
                            match alias[d.index()] {
                                None => {
                                    dirty.swap_remove(k);
                                }
                                Some(src) if src == written => {
                                    alias[d.index()] = None;
                                    dirty.swap_remove(k);
                                }
                                _ => {
                                    k += 1;
                                }
                            }
                        }
                    }
                }
            }
            if let MInst::Copy {
                dst: Reg::Virtual(d),
                src: Reg::Virtual(s),
                ..
            } = func.insts[idx]
                && d != s
                && func.vreg_classes[d] == func.vreg_classes[s]
            {
                if alias[d.index()].is_none() {
                    dirty.push(d);
                }
                alias[d.index()] = Some(s);
            }
        }

        if !dirty.is_empty() {
            for edge_idx in block.edges_start as usize..block.edges_end as usize {
                let edge = func.edges[edge_idx];
                for arg in &mut func.edge_args[edge.args_start as usize..edge.args_end as usize] {
                    rewrite_use_vreg(arg, &alias);
                }
            }
        }
    }

    let inst_count = func.insts.len();
    let mut external_uses = vec![0u32; vreg_count];
    for &arg in &func.edge_args {
        external_uses[arg.index()] = external_uses[arg.index()].saturating_add(1);
    }
    for inst in &func.insts {
        if is_movk_inst(inst).is_some() {
            continue;
        }
        ops_buf.clear();
        inst.collect_operands(&mut ops_buf);
        for op in &ops_buf {
            if matches!(op.kind, OperandKind::Use | OperandKind::Mod)
                && let Reg::Virtual(v) = op.reg
            {
                external_uses[v.index()] = external_uses[v.index()].saturating_add(1);
            }
        }
    }

    let mut dead = vec![false; inst_count];
    let mut any_dead = false;
    loop {
        let mut changed = false;
        for idx in (0..inst_count).rev() {
            if dead[idx] {
                continue;
            }
            let target = is_movk_inst(&func.insts[idx]).or_else(|| dce_pure_def(&func.insts[idx]));
            if let Some(v) = target
                && external_uses[v.index()] == 0
            {
                dead[idx] = true;
                any_dead = true;
                changed = true;
                if is_movk_inst(&func.insts[idx]).is_none() {
                    ops_buf.clear();
                    func.insts[idx].collect_operands(&mut ops_buf);
                    for op in &ops_buf {
                        if op.kind == OperandKind::Use
                            && let Reg::Virtual(u) = op.reg
                        {
                            external_uses[u.index()] = external_uses[u.index()].saturating_sub(1);
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    if !any_dead {
        return;
    }

    let mut write = 0usize;
    for block_idx in 0..func.blocks.len() {
        let old_start = func.blocks[block_idx].insts_start as usize;
        let old_end = func.blocks[block_idx].insts_end as usize;
        let new_start = write as u32;
        for (read, &is_dead) in dead.iter().enumerate().take(old_end).skip(old_start) {
            if !is_dead {
                if write != read {
                    func.insts.swap(write, read);
                }
                write += 1;
            }
        }
        func.blocks[block_idx].insts_start = new_start;
        func.blocks[block_idx].insts_end = write as u32;
    }
    func.insts.truncate(write);
}
