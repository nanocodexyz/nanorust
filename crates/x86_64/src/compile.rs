use crate::emit::{EmitScratch, Frame, STACK_ALIGN_BYTES, compute_leaf_xmm_spills, emit_function};
use crate::encode::{Encoder, RelocKind};
use crate::inst::{AluOp, Label, ShiftOp};
use crate::lower::{
    ArgLoc, Lower, LowerScratch, Lowered, LoweredFunction, RelocTarget, XMM_COUNT, callee_saved_for, classify_params, classify_returns,
    unsupported,
};
use crate::minst::{Amode, Extend, LANDING_PAD_NONE, MInst};
use crate::minst::{gpr_preg, xmm_preg};
use crate::regs::Gpr;
use crate::regs::{Cond, Width};
use nanorust_abi::x86_64::CALLEE_SAVED_GPRS;
use nanorust_codegen::{
    Allocation, Allocator, LocalAllocator, MachFunction, MachInst, MachineEnv, Operand, OperandKind, PReg, PRegSet, Reg, RegClass, VReg,
};
use nanorust_index::{DenseBitSet, Idx};
use nanorust_ir::{CallConv, FuncId, Module};
use nanorust_object::unwind::{Action, CallSite, Cfi};

pub const ALLOCATABLE_GPRS: [Gpr; 14] = [
    Gpr::Rax,
    Gpr::Rcx,
    Gpr::Rdx,
    Gpr::Rsi,
    Gpr::Rdi,
    Gpr::R8,
    Gpr::R9,
    Gpr::R10,
    Gpr::R11,
    Gpr::Rbx,
    Gpr::R12,
    Gpr::R13,
    Gpr::R14,
    Gpr::R15,
];
pub const STENCIL_REGISTERS_MIN: usize = 4;
pub const STENCIL_FLOAT_REGISTERS_MIN: usize = 2;
pub const FUNCTION_ALIGN_BYTES: u64 = 16;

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

pub const PERSONALITY: &str = "rust_eh_personality";

pub fn frameless_env() -> MachineEnv {
    let mut env = machine_env();
    env.order[RegClass::Int.index()].push(gpr_preg(Gpr::Rbp));
    env
}

pub fn machine_env() -> MachineEnv {
    let ints = ALLOCATABLE_GPRS.iter().map(|gpr| gpr_preg(*gpr)).collect();
    let floats = (0..XMM_COUNT).map(xmm_preg).collect();
    let _ = RegClass::Int;
    MachineEnv {
        order: [ints, floats],
        scratch: [None, None],
    }
}

pub fn machine_env_zmm32() -> MachineEnv {
    let ints = ALLOCATABLE_GPRS.iter().map(|gpr| gpr_preg(*gpr)).collect();
    let floats = (0..crate::regs::ZMM_COUNT as u8).map(xmm_preg).collect();
    MachineEnv {
        order: [ints, floats],
        scratch: [None, None],
    }
}

pub fn frameless_env_zmm32() -> MachineEnv {
    let mut env = machine_env_zmm32();
    env.order[RegClass::Int.index()].push(gpr_preg(Gpr::Rbp));
    env
}

fn inst_is_evex_float_safe(inst: &MInst, vreg_classes: &nanorust_index::IndexVec<VReg, RegClass>, ops: &mut Vec<Operand>) -> bool {
    match inst {
        MInst::EvexLoadZmm { .. }
        | MInst::EvexStoreZmm { .. }
        | MInst::EvexMovZmm { .. }
        | MInst::EvexMovXmm { .. }
        | MInst::EvexMovqLoad { .. }
        | MInst::EvexMovqStore { .. }
        | MInst::EvexMovqToXmm { .. }
        | MInst::EvexMovqFromXmm { .. }
        | MInst::EvexBroadcastI32x4 { .. }
        | MInst::EvexBroadcastQFromGpr { .. }
        | MInst::EvexExtractI64x4 { .. }
        | MInst::EvexInsertI64x4 { .. }
        | MInst::EvexPackedRR { .. }
        | MInst::EvexPackedRM { .. }
        | MInst::EvexRotateImm { .. }
        | MInst::EvexShiftImm { .. }
        | MInst::EvexShuffleImm { .. }
        | MInst::EvexAlignD { .. }
        | MInst::EvexShufpd { .. }
        | MInst::EvexFma { .. }
        | MInst::EvexFmaMem { .. }
        | MInst::EvexTernlog { .. }
        | MInst::EvexTernlogMem { .. }
        | MInst::EvexCmpMaskToGpr { .. }
        | MInst::EvexCmpMaskMemToGpr { .. }
        | MInst::EvexCmpImmToGpr { .. }
        | MInst::EvexCmpImmMemToGpr { .. }
        | MInst::EvexIfma { .. }
        | MInst::EvexIfmaMem { .. }
        | MInst::EvexTestMask { .. }
        | MInst::FloatZero { .. }
        | MInst::Copy {
            class: RegClass::Float, ..
        } => true,
        _ => {
            ops.clear();
            inst.collect_operands(ops);
            !ops.iter().any(|op| match op.reg {
                Reg::Virtual(v) => vreg_classes.get(v).copied() == Some(RegClass::Float),
                Reg::Physical(p) => p.class() == RegClass::Float,
            })
        }
    }
}

fn can_use_32_zmm(func: &MachFunction<MInst>, features: u64) -> bool {
    if !crate::lower::has_avx512(features) || !func.insts.iter().any(|i| i.uses_zmm() || i.uses_evex_xmm()) {
        return false;
    }
    let mut ops = Vec::with_capacity(8);
    func.insts
        .iter()
        .all(|inst| inst_is_evex_float_safe(inst, &func.vreg_classes, &mut ops))
}

pub fn local_machine_env() -> MachineEnv {
    let ints = ALLOCATABLE_GPRS
        .iter()
        .copied()
        .filter(|&gpr| gpr != Gpr::R11)
        .map(gpr_preg)
        .collect();
    let floats = (0..XMM_COUNT - 1).map(xmm_preg).collect();
    MachineEnv {
        order: [ints, floats],
        scratch: [Some(gpr_preg(Gpr::R11)), Some(xmm_preg(XMM_COUNT - 1))],
    }
}

pub fn local_frameless_env() -> MachineEnv {
    let mut env = local_machine_env();
    env.order[RegClass::Int.index()].push(gpr_preg(Gpr::Rbp));
    env
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Phase {
    Lowered,
    Allocated,
}

pub struct StencilRewire {
    pub inputs: Vec<PReg>,
    pub outputs: Vec<PReg>,
    pub scratch: Option<PRegSet>,
}

fn rewire_stencil(func: &mut MachFunction<MInst>, module: &Module, id: FuncId, rewire: &StencilRewire) -> Lowered<()> {
    let sig = &module.func(id).sig;
    let params = classify_params(sig.call_conv, &sig.params)?;
    let mut map: Vec<(PReg, PReg)> = Vec::new();
    for (loc, pin) in params.locs.iter().zip(&rewire.inputs) {
        match *loc {
            ArgLoc::Int(gpr) => map.push((gpr_preg(gpr), *pin)),
            ArgLoc::Float(number) => map.push((xmm_preg(number), *pin)),
            _ => return unsupported("stencil input in an unsupported ABI location"),
        }
    }
    if params.locs.len() != rewire.inputs.len() {
        return unsupported("stencil inputs and parameters differ");
    }
    let returns = classify_returns(&sig.returns)?;
    let mut back: Vec<(PReg, PReg)> = Vec::new();
    if !rewire.outputs.is_empty() && returns.len() != rewire.outputs.len() {
        return unsupported("stencil outputs and returns differ");
    }
    for (loc, pin) in returns.iter().zip(&rewire.outputs) {
        match *loc {
            ArgLoc::Int(gpr) => back.push((gpr_preg(gpr), *pin)),
            ArgLoc::Float(number) => back.push((xmm_preg(number), *pin)),
            _ => return unsupported("stencil output in an unsupported ABI location"),
        }
    }
    let entry = func.blocks[0];
    for index in entry.insts_start..entry.insts_end {
        let MInst::Copy { src, .. } = &mut func.insts[index as usize] else {
            break;
        };
        let Reg::Physical(preg) = *src else {
            break;
        };
        if let Some(&(_, pin)) = map.iter().find(|(from, _)| *from == preg) {
            *src = Reg::Physical(pin);
        }
    }
    if !back.is_empty() {
        for block in &func.blocks {
            let start = block.insts_start as usize;
            let end = block.insts_end as usize;
            for index in start..end {
                if let MInst::Ret { uses } = &mut func.insts[index] {
                    let orig_uses = *uses;
                    let mut renamed = PRegSet::EMPTY;
                    for preg in orig_uses.iter() {
                        let target = back.iter().find(|(from, _)| *from == preg).map_or(preg, |(_, pin)| *pin);
                        renamed.insert(target);
                    }
                    *uses = renamed;
                    let mut at = index;
                    while at > start {
                        at -= 1;
                        let dst = match &mut func.insts[at] {
                            MInst::Copy { dst, .. }
                            | MInst::MovImm { dst, .. }
                            | MInst::Lea {
                                dst,
                                src: Amode::Slot { .. } | Amode::Symbol { .. },
                            }
                            | MInst::Load {
                                dst,
                                src: Amode::Symbol { .. },
                                ..
                            }
                            | MInst::AluImm { op: AluOp::Add, dst, .. } => dst,
                            _ => break,
                        };
                        let Reg::Physical(preg) = *dst else {
                            break;
                        };
                        if !orig_uses.contains(preg) {
                            break;
                        }
                        if let Some(&(_, pin)) = back.iter().find(|(from, _)| *from == preg) {
                            *dst = Reg::Physical(pin);
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn reads_flags_minst(inst: &MInst) -> bool {
    matches!(
        inst,
        MInst::Jcc { .. }
            | MInst::Cmov { .. }
            | MInst::CmovMem { .. }
            | MInst::Setcc { .. }
            | MInst::Adcx { .. }
            | MInst::AdcxMem { .. }
            | MInst::Adox { .. }
            | MInst::AdoxMem { .. }
            | MInst::Alu {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            }
            | MInst::AluImm {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            }
            | MInst::AluMem {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            }
            | MInst::AluMemReg {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            }
    )
}

fn flags_dead_from(insts: &[MInst], from: usize, end: usize) -> bool {
    for inst in &insts[from..end] {
        if reads_flags_minst(inst) {
            return false;
        }
        if !inst.preserves_flags() {
            return true;
        }
    }
    true
}

fn inst_touches_vreg(inst: &MInst, vreg: nanorust_codegen::VReg, ops: &mut Vec<Operand>) -> bool {
    ops.clear();
    inst.collect_operands(ops);
    ops.iter().any(|op| op.reg == Reg::Virtual(vreg))
}

#[derive(Default)]
struct PeepholeScratch {
    def_count: Vec<u32>,
    use_count: Vec<u32>,
    vreg_stamp: Vec<u32>,
    vreg_epoch: u32,
    dead_stamp: Vec<u32>,
    dead_epoch: u32,
    ops: Vec<Operand>,
    seen_use: Vec<u32>,
    chain: Vec<usize>,
    succs_start: Vec<u32>,
    succs: Vec<u32>,
    preds_start: Vec<u32>,
    preds: Vec<u32>,
    visited: Vec<u8>,
    dfs_stack: Vec<(u32, u32)>,
    rpo: Vec<u32>,
    rpo_pos: Vec<u32>,
    idom: Vec<u32>,
    def_block: Vec<u32>,
    in_loop: Vec<u32>,
    loop_epoch: u32,
    bfs: Vec<u32>,
    live_in: Vec<u16>,
    live_out: Vec<u16>,
    hoist_dst: Vec<u32>,
    hoist_count: Vec<u32>,
    hoist_start: Vec<u32>,
    hoist_insts: Vec<MInst>,
    new_insts: Vec<MInst>,
    first_use_blk: Vec<u32>,
    multi_blk: Vec<u8>,
    local_def_pos: Vec<u32>,
    local_last_use: Vec<u32>,
    local_seen: Vec<u32>,
    block_loop_hdr: Vec<u32>,
    zext_bits: Vec<u8>,
    zext_copies: Vec<(u32, u32)>,
    zext_in_edges: Vec<u32>,
    ssa_def_blk: Vec<u32>,
    ssa_def_pos: Vec<u32>,
    ssa_def_cnt: Vec<u8>,
    ssa_subst: Vec<u32>,
    ssa_used_before: Vec<u32>,
}

impl PeepholeScratch {
    fn reset(&mut self, vreg_count: usize, inst_count: usize) {
        if self.def_count.len() < vreg_count {
            self.def_count.resize(vreg_count, 0);
            self.use_count.resize(vreg_count, 0);
            self.vreg_stamp.resize(vreg_count, 0);
        }
        self.vreg_epoch = self.vreg_epoch.wrapping_add(1);
        if self.vreg_epoch == 0 {
            self.vreg_stamp.fill(0);
            self.vreg_epoch = 1;
        }
        if self.dead_stamp.len() < inst_count {
            self.dead_stamp.resize(inst_count, 0);
        }
        self.dead_epoch = self.dead_epoch.wrapping_add(1);
        if self.dead_epoch == 0 {
            self.dead_stamp.fill(0);
            self.dead_epoch = 1;
        }
    }

    #[inline]
    fn touch(&mut self, vi: usize) {
        if self.vreg_stamp[vi] != self.vreg_epoch {
            self.vreg_stamp[vi] = self.vreg_epoch;
            self.def_count[vi] = 0;
            self.use_count[vi] = 0;
        }
    }

    #[inline]
    fn defs(&self, vi: usize) -> u32 {
        if self.vreg_stamp[vi] == self.vreg_epoch {
            self.def_count[vi]
        } else {
            0
        }
    }

    #[inline]
    fn uses(&self, vi: usize) -> u32 {
        if self.vreg_stamp[vi] == self.vreg_epoch {
            self.use_count[vi]
        } else {
            0
        }
    }

    #[inline]
    fn is_dead(&self, idx: usize) -> bool {
        self.dead_stamp[idx] == self.dead_epoch
    }

    #[inline]
    fn mark_dead(&mut self, idx: usize) {
        self.dead_stamp[idx] = self.dead_epoch;
    }
}

fn peephole_minst(func: &mut MachFunction<MInst>, ps: &mut PeepholeScratch) {
    let vreg_count = func.vreg_classes.len();
    if vreg_count == 0 || func.insts.is_empty() {
        return;
    }
    ps.reset(vreg_count, func.insts.len());
    for &p in &func.params {
        let vi = p.index();
        ps.touch(vi);
        ps.def_count[vi] = ps.def_count[vi].saturating_add(1);
    }
    for &a in &func.edge_args {
        let vi = a.index();
        ps.touch(vi);
        ps.use_count[vi] = ps.use_count[vi].saturating_add(1);
    }
    for inst in &func.insts {
        ps.ops.clear();
        inst.collect_operands(&mut ps.ops);
        ps.seen_use.clear();
        for k in 0..ps.ops.len() {
            let op = ps.ops[k];
            if let Reg::Virtual(v) = op.reg {
                let vi = v.index();
                ps.touch(vi);
                if op.kind != OperandKind::Use {
                    ps.def_count[vi] = ps.def_count[vi].saturating_add(1);
                }
                if op.kind != OperandKind::Def && !ps.seen_use.contains(&v.0) {
                    ps.seen_use.push(v.0);
                    ps.use_count[vi] = ps.use_count[vi].saturating_add(1);
                }
            }
        }
    }
    let mut any_dead = false;
    for block_idx in 0..func.blocks.len() {
        let start = func.blocks[block_idx].insts_start as usize;
        let end = func.blocks[block_idx].insts_end as usize;
        for i in start..end {
            if ps.is_dead(i) {
                continue;
            }
            match func.insts[i] {
                MInst::Copy { dst, src, .. } if dst == src => {
                    ps.mark_dead(i);
                    any_dead = true;
                }
                MInst::Copy { dst: Reg::Virtual(v), .. }
                | MInst::MovImm { dst: Reg::Virtual(v), .. }
                | MInst::Lea { dst: Reg::Virtual(v), .. }
                | MInst::Lea32 { dst: Reg::Virtual(v), .. }
                | MInst::Extend { dst: Reg::Virtual(v), .. }
                | MInst::FloatZero { dst: Reg::Virtual(v) }
                | MInst::VexOnesYmm { dst: Reg::Virtual(v) }
                | MInst::VectorLoad {
                    dst: Reg::Virtual(v),
                    src: crate::minst::Amode::Label { .. },
                }
                | MInst::VexBroadcastI128 {
                    dst: Reg::Virtual(v),
                    src: crate::minst::Amode::Label { .. },
                }
                | MInst::EvexBroadcastI32x4 {
                    dst: Reg::Virtual(v),
                    src: crate::minst::Amode::Label { .. },
                } if ps.uses(v.index()) == 0 => {
                    ps.mark_dead(i);
                    any_dead = true;
                    continue;
                }
                MInst::Copy {
                    class,
                    dst: Reg::Virtual(v1),
                    src: Reg::Virtual(v0),
                } if ps.defs(v1.index()) == 1 && ps.uses(v1.index()) == 1 && i + 1 < end => {
                    if let MInst::Copy {
                        class: c2,
                        src: Reg::Virtual(s2),
                        ..
                    } = func.insts[i + 1]
                        && c2 == class
                        && s2 == v1
                    {
                        if let MInst::Copy { src, .. } = &mut func.insts[i + 1] {
                            *src = Reg::Virtual(v0);
                        }
                        ps.mark_dead(i);
                        any_dead = true;
                    }
                }
                MInst::Setcc {
                    cond,
                    dst: Reg::Virtual(v),
                } => {
                    let vi = v.index();
                    if ps.uses(vi) == 0 {
                        ps.mark_dead(i);
                        any_dead = true;
                        continue;
                    }
                    ps.chain.clear();
                    ps.chain.push(i);
                    let mut cur_v = v;
                    let mut cur_w = Width::W8;
                    let mut cur_cond = cond;
                    let mut seen_defs: u32 = 1;
                    let mut seen_uses: u32 = 0;
                    let mut clobbered_flags = false;
                    let mut j = i + 1;
                    while j < end {
                        if ps.is_dead(j) {
                            j += 1;
                            continue;
                        }
                        let cur_idx = cur_v.index();
                        let cur_final_use = ps.defs(cur_idx) == seen_defs && ps.uses(cur_idx) == seen_uses + 1;
                        let mut invert_cmp = false;
                        match func.insts[j] {
                            MInst::Copy {
                                class: RegClass::Int,
                                dst: Reg::Virtual(d),
                                src: Reg::Virtual(s),
                            } if s == cur_v && cur_final_use => {
                                cur_v = d;
                                seen_defs = 1;
                                seen_uses = 0;
                                ps.chain.push(j);
                                j += 1;
                                continue;
                            }
                            MInst::Extend {
                                signed: false,
                                from: Width::W8,
                                to,
                                dst: Reg::Virtual(d),
                                src: Reg::Virtual(s),
                            } if s == cur_v && cur_final_use => {
                                cur_v = d;
                                cur_w = to;
                                seen_defs = 1;
                                seen_uses = 0;
                                ps.chain.push(j);
                                j += 1;
                                continue;
                            }
                            MInst::AluImm {
                                op: op @ (AluOp::Xor | AluOp::And),
                                width,
                                dst: Reg::Virtual(d),
                                imm: 1,
                            } if d == cur_v
                                && (width == Width::W8 || width == cur_w)
                                && ps.defs(cur_idx) > seen_defs
                                && ps.uses(cur_idx) > seen_uses + 1 =>
                            {
                                seen_defs += 1;
                                seen_uses += 1;
                                if op == AluOp::Xor {
                                    cur_cond = cur_cond.invert();
                                }
                                clobbered_flags = true;
                                ps.chain.push(j);
                                j += 1;
                                continue;
                            }
                            MInst::Test {
                                width,
                                left: Reg::Virtual(l),
                                right: Reg::Virtual(r),
                            } if l == cur_v && r == cur_v && cur_final_use && (width == Width::W8 || width == cur_w) => {}
                            MInst::TestImm {
                                width,
                                left: Reg::Virtual(l),
                                imm: 1,
                            } if l == cur_v && cur_final_use && (width == Width::W8 || width == cur_w) => {}
                            MInst::AluImm {
                                op: AluOp::Cmp,
                                width,
                                dst: Reg::Virtual(d),
                                imm,
                            } if d == cur_v && cur_final_use && (imm == 0 || imm == 1) && (width == Width::W8 || width == cur_w) => {
                                invert_cmp = imm == 1;
                            }
                            _ => {
                                let reads_flags = matches!(
                                    func.insts[j],
                                    MInst::Jcc { .. } | MInst::Cmov { .. } | MInst::CmovMem { .. } | MInst::Setcc { .. }
                                );
                                if func.insts[j].preserves_flags()
                                    && !(clobbered_flags && reads_flags)
                                    && !inst_touches_vreg(&func.insts[j], cur_v, &mut ps.ops)
                                {
                                    j += 1;
                                    continue;
                                }
                                break;
                            }
                        }
                        if j + 1 < end {
                            let eff_cond = if invert_cmp { cur_cond.invert() } else { cur_cond };
                            let flags_ok = flags_dead_from(&func.insts, j + 2, end);
                            let fused = match &mut func.insts[j + 1] {
                                MInst::Jcc { cond: jc, .. } if matches!(*jc, Cond::E | Cond::Ne) => {
                                    *jc = if *jc == Cond::Ne { eff_cond } else { eff_cond.invert() };
                                    true
                                }
                                MInst::Cmov { cond: cc, .. } | MInst::CmovMem { cond: cc, .. }
                                    if matches!(*cc, Cond::E | Cond::Ne) && flags_ok =>
                                {
                                    *cc = if *cc == Cond::Ne { eff_cond } else { eff_cond.invert() };
                                    true
                                }
                                MInst::Setcc { cond: sc, .. } if matches!(*sc, Cond::E | Cond::Ne) && flags_ok => {
                                    *sc = if *sc == Cond::Ne { eff_cond } else { eff_cond.invert() };
                                    true
                                }
                                _ => false,
                            };
                            if fused {
                                for k in 0..ps.chain.len() {
                                    let idx = ps.chain[k];
                                    ps.mark_dead(idx);
                                }
                                ps.mark_dead(j);
                                any_dead = true;
                            }
                        }
                        break;
                    }
                }
                MInst::Extend {
                    from: f1,
                    dst: Reg::Virtual(v1),
                    src: Reg::Virtual(sv),
                    ..
                } if sv != v1 && i + 1 < end && ps.defs(v1.index()) == 1 && ps.uses(v1.index()) == 1 => {
                    if let MInst::Extend {
                        from: f2,
                        src: src2 @ Reg::Virtual(_),
                        ..
                    } = &mut func.insts[i + 1]
                        && *src2 == Reg::Virtual(v1)
                        && width_bits(*f2) <= width_bits(f1)
                    {
                        *src2 = Reg::Virtual(sv);
                        ps.mark_dead(i);
                        any_dead = true;
                    }
                }
                _ => {}
            }
        }
    }
    if !any_dead {
        return;
    }
    let mut write = 0usize;
    for block in &mut func.blocks {
        let old_start = block.insts_start as usize;
        let old_end = block.insts_end as usize;
        block.insts_start = write as u32;
        for read in old_start..old_end {
            if !ps.is_dead(read) {
                if write != read {
                    func.insts[write] = func.insts[read];
                }
                write += 1;
            }
        }
        block.insts_end = write as u32;
    }
    func.insts.truncate(write);
}

const BLK_NONE: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq)]
enum MemWriteKind {
    None,
    SafeLocal,
    ParamBase(nanorust_codegen::VReg),
    Unknown,
}

fn width_bits(width: Width) -> u8 {
    match width {
        Width::W8 => 8,
        Width::W16 => 16,
        Width::W32 => 32,
        Width::W64 => 64,
    }
}

fn eliminate_redundant_zext(func: &mut MachFunction<MInst>, ps: &mut PeepholeScratch) {
    let vreg_count = func.vreg_classes.len();
    if vreg_count == 0 || func.insts.is_empty() {
        return;
    }
    let has_zext = func.insts.iter().any(|inst| {
        matches!(
            inst,
            MInst::Extend {
                signed: false,
                from: Width::W8 | Width::W16 | Width::W32,
                src: Reg::Virtual(_),
                ..
            }
        )
    });
    if !has_zext {
        return;
    }
    ps.zext_bits.clear();
    ps.zext_bits.resize(vreg_count, 0);
    ps.zext_copies.clear();
    let block_count = func.blocks.len();
    ps.zext_in_edges.clear();
    ps.zext_in_edges.resize(block_count, 0);
    for b in 0..block_count as u32 {
        for edge in func.block_edges(b) {
            ps.zext_in_edges[edge.block as usize] = ps.zext_in_edges[edge.block as usize].saturating_add(1);
        }
    }
    for &p in func.block_params(0) {
        ps.zext_bits[p.index()] = 64;
    }
    for b in 1..block_count {
        if ps.zext_in_edges[b] == 0 {
            for &p in func.block_params(b as u32) {
                ps.zext_bits[p.index()] = 64;
            }
        }
    }
    for inst in &func.insts {
        match *inst {
            MInst::Load {
                width,
                extend,
                dst: Reg::Virtual(d),
                ..
            } => {
                let bits = if extend != Extend::Sign { width_bits(width) } else { 64 };
                let slot = &mut ps.zext_bits[d.index()];
                if bits > *slot {
                    *slot = bits;
                }
            }
            MInst::Extend {
                signed: false,
                from,
                dst: Reg::Virtual(d),
                ..
            } => {
                let bits = width_bits(from);
                let slot = &mut ps.zext_bits[d.index()];
                if bits > *slot {
                    *slot = bits;
                }
            }
            MInst::MovImm {
                width,
                dst: Reg::Virtual(d),
                imm,
            } => {
                let v = if width == Width::W32 { u64::from(imm as u32) } else { imm as u64 };
                let bits = if v <= 0xff {
                    8
                } else if v <= 0xffff {
                    16
                } else if v <= 0xffff_ffff {
                    32
                } else {
                    64
                };
                let slot = &mut ps.zext_bits[d.index()];
                if bits > *slot {
                    *slot = bits;
                }
            }
            MInst::Lea32 { dst: Reg::Virtual(d), .. } => {
                let slot = &mut ps.zext_bits[d.index()];
                if 32 > *slot {
                    *slot = 32;
                }
            }
            MInst::AluImm { op: AluOp::Cmp, .. } | MInst::Alu { op: AluOp::Cmp, .. } | MInst::AluMem { op: AluOp::Cmp, .. } => {}
            MInst::AluImm {
                op: AluOp::And,
                width: width @ (Width::W32 | Width::W64),
                dst: Reg::Virtual(d),
                imm,
            } => {
                let bits = if imm >= 0 {
                    if imm <= 0xff {
                        8
                    } else if imm <= 0xffff {
                        16
                    } else {
                        32
                    }
                } else if width == Width::W32 {
                    32
                } else {
                    64
                };
                let slot = &mut ps.zext_bits[d.index()];
                if bits > *slot {
                    *slot = bits;
                }
            }
            MInst::Alu {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::AluImm {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::AluMem {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::ShiftCl {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::BitScan {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::Andn {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::AndnMem {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::Rorx {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::RorxMem {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::Imul {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::ImulImm {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::ImulMem {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::ImulMemImm {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::Unary {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::Bswap {
                width: Width::W32,
                dst: Reg::Virtual(d),
            }
            | MInst::DoubleShift {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            }
            | MInst::DoubleShiftCl {
                width: Width::W32,
                dst: Reg::Virtual(d),
                ..
            } => {
                let slot = &mut ps.zext_bits[d.index()];
                if 32 > *slot {
                    *slot = 32;
                }
            }
            MInst::Shift {
                op,
                width,
                dst: Reg::Virtual(d),
                amount,
            } => {
                let bits = match (op, width) {
                    (ShiftOp::Shr, Width::W32) if (amount & 31) != 0 => {
                        let rem = 32u8.saturating_sub(amount & 31);
                        if rem <= 8 {
                            8
                        } else if rem <= 16 {
                            16
                        } else {
                            32
                        }
                    }
                    (ShiftOp::Shr, Width::W64) if (amount & 63) != 0 => {
                        let rem = 64u8.saturating_sub(amount & 63);
                        if rem <= 8 {
                            8
                        } else if rem <= 16 {
                            16
                        } else if rem <= 32 {
                            32
                        } else {
                            64
                        }
                    }
                    (_, Width::W32) => 32,
                    _ => 64,
                };
                let slot = &mut ps.zext_bits[d.index()];
                if bits > *slot {
                    *slot = bits;
                }
            }
            MInst::Copy {
                class: RegClass::Int,
                dst: Reg::Virtual(d),
                src: Reg::Virtual(s),
            } => {
                ps.zext_copies.push((d.0, s.0));
            }
            _ => {
                ps.ops.clear();
                inst.collect_operands(&mut ps.ops);
                for k in 0..ps.ops.len() {
                    let op = ps.ops[k];
                    if op.kind != OperandKind::Use
                        && let Reg::Virtual(v) = op.reg
                    {
                        ps.zext_bits[v.index()] = 64;
                    }
                }
            }
        }
    }
    let has_edges = block_count > 1 && !func.edge_args.is_empty();
    let mut converged = false;
    for _ in 0..32 {
        let mut changed = false;
        for &(d, s) in &ps.zext_copies {
            let sb = ps.zext_bits[s as usize];
            let db = &mut ps.zext_bits[d as usize];
            if sb > *db {
                *db = sb;
                changed = true;
            }
        }
        if has_edges {
            for b in 0..block_count as u32 {
                for edge in func.block_edges(b) {
                    let params = func.block_params(edge.block);
                    if params.is_empty() {
                        continue;
                    }
                    for (param, arg) in params.iter().zip(func.edge_args_of(edge)) {
                        let ab = ps.zext_bits[arg.index()];
                        let pb = &mut ps.zext_bits[param.index()];
                        if ab > *pb {
                            *pb = ab;
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        return;
    }
    for b in &mut ps.zext_bits {
        if *b == 0 {
            *b = 64;
        }
    }
    for inst in &mut func.insts {
        if let MInst::Extend {
            signed: false,
            from: from @ (Width::W8 | Width::W16 | Width::W32),
            dst,
            src: Reg::Virtual(sv),
            ..
        } = *inst
            && ps.zext_bits[sv.index()] <= width_bits(from)
        {
            *inst = MInst::Copy {
                class: RegClass::Int,
                dst,
                src: Reg::Virtual(sv),
            };
        }
    }
}

fn propagate_ssa_copies(func: &mut MachFunction<MInst>, ps: &mut PeepholeScratch) {
    let vreg_count = func.vreg_classes.len();
    let block_count = func.blocks.len();
    if vreg_count == 0 || block_count == 0 || func.insts.is_empty() {
        return;
    }
    let has_vcopy = func.insts.iter().any(|inst| {
        matches!(
            inst,
            MInst::Copy {
                dst: Reg::Virtual(d),
                src: Reg::Virtual(s),
                ..
            } if d != s
        )
    });
    if !has_vcopy {
        return;
    }
    const NO_BLK: u32 = u32::MAX;
    ps.ssa_def_blk.clear();
    ps.ssa_def_blk.resize(vreg_count, NO_BLK);
    ps.ssa_def_pos.clear();
    ps.ssa_def_pos.resize(vreg_count, 0);
    ps.ssa_def_cnt.clear();
    ps.ssa_def_cnt.resize(vreg_count, 0);
    ps.ssa_used_before.clear();
    ps.ssa_used_before.resize(vreg_count, u32::MAX);
    let mut entry_has_in_edge = false;
    for b in 0..block_count as u32 {
        for edge in func.block_edges(b) {
            if edge.block == 0 {
                entry_has_in_edge = true;
            }
        }
        for &p in func.block_params(b) {
            let vi = p.index();
            ps.ssa_def_cnt[vi] = ps.ssa_def_cnt[vi].saturating_add(1);
            ps.ssa_def_blk[vi] = b;
            ps.ssa_def_pos[vi] = 0;
        }
    }
    for b in 0..block_count {
        let start = func.blocks[b].insts_start as usize;
        let end = func.blocks[b].insts_end as usize;
        for (off, inst) in func.insts[start..end].iter().enumerate() {
            ps.ops.clear();
            inst.collect_operands(&mut ps.ops);
            let rel_pos = off as u32 + 1;
            for k in 0..ps.ops.len() {
                let op = ps.ops[k];
                if let Reg::Virtual(v) = op.reg {
                    let vi = v.index();
                    match op.kind {
                        OperandKind::Use => {
                            if ps.ssa_def_blk[vi] == b as u32 && rel_pos < ps.ssa_used_before[vi] {
                                ps.ssa_used_before[vi] = rel_pos;
                            } else if ps.ssa_def_blk[vi] == NO_BLK {
                                ps.ssa_used_before[vi] = 0;
                            }
                        }
                        OperandKind::Def => {
                            ps.ssa_def_cnt[vi] = ps.ssa_def_cnt[vi].saturating_add(1);
                            ps.ssa_def_blk[vi] = b as u32;
                            ps.ssa_def_pos[vi] = rel_pos;
                        }
                        OperandKind::Mod => {
                            ps.ssa_def_cnt[vi] = ps.ssa_def_cnt[vi].saturating_add(2);
                            ps.ssa_def_blk[vi] = b as u32;
                            ps.ssa_def_pos[vi] = rel_pos;
                        }
                    }
                }
            }
        }
    }
    ps.ssa_subst.clear();
    ps.ssa_subst.reserve(vreg_count);
    for i in 0..vreg_count {
        ps.ssa_subst.push(i as u32);
    }
    let mut any_subst = false;
    for b in 0..block_count {
        let start = func.blocks[b].insts_start as usize;
        let end = func.blocks[b].insts_end as usize;
        let mut last_unwind_pos = 0u32;
        for (off, inst) in func.insts[start..end].iter().enumerate() {
            let rel_pos = off as u32 + 1;
            if let MInst::Call { landing_pad, .. } = *inst
                && landing_pad != LANDING_PAD_NONE
            {
                last_unwind_pos = rel_pos;
                continue;
            }
            if let MInst::Copy {
                class,
                dst: Reg::Virtual(d),
                src: Reg::Virtual(s),
            } = *inst
                && d != s
            {
                let di = d.index();
                let si = s.index();
                if ps.ssa_def_cnt[di] == 1
                    && ps.ssa_def_cnt[si] == 1
                    && func.vreg_classes.raw[di] == class
                    && func.vreg_classes.raw[si] == class
                    && ps.ssa_used_before[di] >= rel_pos
                {
                    let same_block =
                        ps.ssa_def_blk[si] == b as u32 && ps.ssa_def_pos[si] < rel_pos && last_unwind_pos <= ps.ssa_def_pos[si];
                    let entry_def = !entry_has_in_edge && ps.ssa_def_blk[si] == 0;
                    if same_block || entry_def {
                        let mut root = s.0;
                        let mut steps = 0u32;
                        while ps.ssa_subst[root as usize] != root && steps < 32 {
                            root = ps.ssa_subst[root as usize];
                            steps += 1;
                        }
                        if root != d.0 {
                            ps.ssa_subst[di] = root;
                            any_subst = true;
                        }
                    }
                }
            }
        }
    }
    if !any_subst {
        return;
    }
    for i in 0..vreg_count {
        let mut cur = ps.ssa_subst[i];
        let mut steps = 0u32;
        while ps.ssa_subst[cur as usize] != cur && steps < 32 {
            cur = ps.ssa_subst[cur as usize];
            steps += 1;
        }
        ps.ssa_subst[i] = cur;
    }
    let mut any_dead = false;
    ps.reset(vreg_count, func.insts.len());
    for (idx, inst) in func.insts.iter_mut().enumerate() {
        if let MInst::Copy { dst: Reg::Virtual(d), .. } = *inst
            && ps.ssa_subst[d.index()] != d.0
        {
            ps.mark_dead(idx);
            any_dead = true;
            continue;
        }
        inst.visit(&mut |reg, kind| {
            if kind == OperandKind::Use
                && let Reg::Virtual(v) = *reg
            {
                let repl = ps.ssa_subst[v.index()];
                if repl != v.0 {
                    *reg = Reg::Virtual(nanorust_codegen::VReg(repl));
                }
            }
        });
    }
    for arg in &mut func.edge_args {
        let repl = ps.ssa_subst[arg.index()];
        if repl != arg.0 {
            *arg = nanorust_codegen::VReg(repl);
        }
    }
    if !any_dead {
        return;
    }
    let mut write = 0usize;
    for block in &mut func.blocks {
        let old_start = block.insts_start as usize;
        let old_end = block.insts_end as usize;
        block.insts_start = write as u32;
        for read in old_start..old_end {
            if !ps.is_dead(read) {
                if write != read {
                    func.insts[write] = func.insts[read];
                }
                write += 1;
            }
        }
        block.insts_end = write as u32;
    }
    func.insts.truncate(write);
}

fn classify_mem_write(
    inst: &MInst,
    param_sret: Option<nanorust_codegen::VReg>,
    param_noalias: &[(nanorust_codegen::VReg, u32)],
) -> MemWriteKind {
    let classify_amode = |dst: &crate::minst::Amode| -> MemWriteKind {
        match *dst {
            crate::minst::Amode::Slot { .. } | crate::minst::Amode::SlotIndexed { .. } => MemWriteKind::SafeLocal,
            crate::minst::Amode::Base { base: Reg::Virtual(b), .. }
                if param_sret == Some(b) || param_noalias.iter().any(|&(p, _)| p == b) =>
            {
                MemWriteKind::ParamBase(b)
            }
            _ => MemWriteKind::Unknown,
        }
    };
    match inst {
        MInst::Alu { .. }
        | MInst::AluImm { .. }
        | MInst::AluMem { .. }
        | MInst::CmpMemImm { .. }
        | MInst::Lea32 { .. }
        | MInst::ImulMem { .. }
        | MInst::Test { .. }
        | MInst::TestImm { .. }
        | MInst::TestMemImm { .. }
        | MInst::BtImm { .. }
        | MInst::Bt { .. }
        | MInst::BitImm { .. }
        | MInst::Copy { .. }
        | MInst::MovImm { .. }
        | MInst::Load { .. }
        | MInst::Extend { .. }
        | MInst::Lea { .. }
        | MInst::Shift { .. }
        | MInst::ShiftCl { .. }
        | MInst::DoubleShift { .. }
        | MInst::DoubleShiftCl { .. }
        | MInst::Unary { .. }
        | MInst::MulDiv { .. }
        | MInst::Imul { .. }
        | MInst::ImulImm { .. }
        | MInst::ImulMemImm { .. }
        | MInst::SignExtendAccumulator { .. }
        | MInst::Setcc { .. }
        | MInst::Cmov { .. }
        | MInst::CmovMem { .. }
        | MInst::BitScan { .. }
        | MInst::Andn { .. }
        | MInst::AndnMem { .. }
        | MInst::Rorx { .. }
        | MInst::RorxMem { .. }
        | MInst::Mulx { .. }
        | MInst::MulxMem { .. }
        | MInst::Adcx { .. }
        | MInst::AdcxMem { .. }
        | MInst::Adox { .. }
        | MInst::AdoxMem { .. }
        | MInst::Bswap { .. }
        | MInst::Jmp { .. }
        | MInst::Jcc { .. }
        | MInst::Ret { .. }
        | MInst::Trap
        | MInst::Unreachable
        | MInst::Sse { .. }
        | MInst::SseMem { .. }
        | MInst::FloatLoad { .. }
        | MInst::MovToXmm { .. }
        | MInst::MovFromXmm { .. }
        | MInst::Ucomi { .. }
        | MInst::UcomiMem { .. }
        | MInst::CvtIntToFloat { .. }
        | MInst::CvtFloatToInt { .. }
        | MInst::CvtFloatToFloat { .. }
        | MInst::FloatRound { .. }
        | MInst::RoundScalarVec { .. }
        | MInst::RoundPacked { .. }
        | MInst::CvtFloatToIntRound { .. }
        | MInst::CvtPackedFloatToInt { .. }
        | MInst::VexVarShift { .. }
        | MInst::VexFma { .. }
        | MInst::VexFmaMem { .. }
        | MInst::VexLoadDquYmm { .. }
        | MInst::VexMovYmm { .. }
        | MInst::VexMovToXmm { .. }
        | MInst::VexMovFromXmm { .. }
        | MInst::VexBroadcast { .. }
        | MInst::VexBroadcastI128 { .. }
        | MInst::VexInsertI128 { .. }
        | MInst::VexExtractI128 { .. }
        | MInst::VexPackedRR { .. }
        | MInst::VexPackedRM { .. }
        | MInst::VexPackedImmRR { .. }
        | MInst::VexPackedImmRM { .. }
        | MInst::VexShuffleImm { .. }
        | MInst::VexShuffleImmRM { .. }
        | MInst::VexShiftImm { .. }
        | MInst::VexPblendvb { .. }
        | MInst::VexMovmsk { .. }
        | MInst::VexPtest { .. }
        | MInst::VexOnesYmm { .. }
        | MInst::EvexLoadZmm { .. }
        | MInst::EvexMovZmm { .. }
        | MInst::EvexMovXmm { .. }
        | MInst::EvexMovqLoad { .. }
        | MInst::EvexMovqToXmm { .. }
        | MInst::EvexMovqFromXmm { .. }
        | MInst::EvexBroadcastI32x4 { .. }
        | MInst::EvexBroadcastQFromGpr { .. }
        | MInst::EvexExtractI64x4 { .. }
        | MInst::EvexInsertI64x4 { .. }
        | MInst::EvexPackedRR { .. }
        | MInst::EvexPackedRM { .. }
        | MInst::EvexRotateImm { .. }
        | MInst::EvexShiftImm { .. }
        | MInst::EvexShuffleImm { .. }
        | MInst::EvexAlignD { .. }
        | MInst::EvexShufpd { .. }
        | MInst::EvexFma { .. }
        | MInst::EvexFmaMem { .. }
        | MInst::EvexTernlog { .. }
        | MInst::EvexTernlogMem { .. }
        | MInst::EvexCmpMaskToGpr { .. }
        | MInst::EvexCmpMaskMemToGpr { .. }
        | MInst::EvexCmpImmToGpr { .. }
        | MInst::EvexCmpImmMemToGpr { .. }
        | MInst::EvexIfma { .. }
        | MInst::EvexIfmaMem { .. }
        | MInst::EvexTestMask { .. }
        | MInst::Logic { .. }
        | MInst::CmpScalar { .. }
        | MInst::FloatZero { .. }
        | MInst::Punpcklqdq { .. }
        | MInst::Movhlps { .. }
        | MInst::Packed { .. }
        | MInst::PackedImm { .. }
        | MInst::PackedShiftImm { .. }
        | MInst::Pextrw { .. }
        | MInst::Pinsrw { .. }
        | MInst::Pextr { .. }
        | MInst::Pinsr { .. }
        | MInst::Movmsk { .. }
        | MInst::Crc32 { .. }
        | MInst::VectorLoad { .. }
        | MInst::JumpTable { .. }
        | MInst::PrefetchT0 { .. } => MemWriteKind::None,
        MInst::Store { dst, .. }
        | MInst::StoreImm { dst, .. }
        | MInst::FloatStore { dst, .. }
        | MInst::VectorStore { dst, .. }
        | MInst::VexStoreDquYmm { dst, .. }
        | MInst::EvexStoreZmm { dst, .. }
        | MInst::EvexMovqStore { dst, .. } => classify_amode(dst),
        MInst::AluMemImm { .. }
        | MInst::AluMemReg { .. }
        | MInst::Xchg { .. }
        | MInst::LockXadd { .. }
        | MInst::LockCmpxchg { .. }
        | MInst::LockAlu { .. }
        | MInst::LockCmpxchg16b { .. }
        | MInst::Mfence
        | MInst::Call { .. }
        | MInst::TailCall { .. }
        | MInst::TlsGetAddr { .. }
        | MInst::Vex256FmaMem { .. }
        | MInst::Vex256VarShiftMem { .. }
        | MInst::RepMovsb
        | MInst::RepStosb
        | MInst::Std
        | MInst::Cld => MemWriteKind::Unknown,
    }
}

fn build_mach_cfg_and_dom(func: &MachFunction<MInst>, tables: &[Vec<u32>], ps: &mut PeepholeScratch) {
    let block_count = func.blocks.len();
    ps.succs_start.clear();
    ps.succs_start.resize(block_count + 1, 0);
    ps.succs.clear();
    for b in 0..block_count {
        ps.succs_start[b] = ps.succs.len() as u32;
        let blk = func.blocks[b];
        for e in &func.edges[blk.edges_start as usize..blk.edges_end as usize] {
            ps.succs.push(e.block);
        }
        if blk.insts_end > blk.insts_start
            && let MInst::JumpTable { table, .. } = func.insts[(blk.insts_end - 1) as usize]
            && let Some(t) = tables.get(table as usize)
        {
            for &tgt in t {
                if !ps.succs[ps.succs_start[b] as usize..].contains(&tgt) {
                    ps.succs.push(tgt);
                }
            }
        }
    }
    ps.succs_start[block_count] = ps.succs.len() as u32;

    ps.preds_start.clear();
    ps.preds_start.resize(block_count + 1, 0);
    for &t in &ps.succs {
        ps.preds_start[t as usize + 1] += 1;
    }
    for b in 0..block_count {
        ps.preds_start[b + 1] += ps.preds_start[b];
    }
    ps.preds.clear();
    ps.preds.resize(ps.succs.len(), 0);
    for b in 0..block_count {
        let s0 = ps.succs_start[b] as usize;
        let s1 = ps.succs_start[b + 1] as usize;
        for k in s0..s1 {
            let t = ps.succs[k] as usize;
            let slot = ps.preds_start[t] as usize;
            ps.preds[slot] = b as u32;
            ps.preds_start[t] += 1;
        }
    }
    for b in (1..=block_count).rev() {
        ps.preds_start[b] = ps.preds_start[b - 1];
    }
    ps.preds_start[0] = 0;

    ps.visited.clear();
    ps.visited.resize(block_count, 0);
    ps.dfs_stack.clear();
    ps.rpo.clear();
    ps.visited[0] = 1;
    ps.dfs_stack.push((0, ps.succs_start[0]));
    while let Some((b, idx)) = ps.dfs_stack.last_mut() {
        let bi = *b as usize;
        let end = ps.succs_start[bi + 1];
        if *idx < end {
            let next = ps.succs[*idx as usize];
            *idx += 1;
            if ps.visited[next as usize] == 0 {
                ps.visited[next as usize] = 1;
                ps.dfs_stack.push((next, ps.succs_start[next as usize]));
            }
        } else {
            ps.rpo.push(*b);
            ps.dfs_stack.pop();
        }
    }
    ps.rpo.reverse();
    ps.rpo_pos.clear();
    ps.rpo_pos.resize(block_count, BLK_NONE);
    for (pos, &b) in ps.rpo.iter().enumerate() {
        ps.rpo_pos[b as usize] = pos as u32;
    }

    ps.idom.clear();
    ps.idom.resize(block_count, BLK_NONE);
    ps.idom[0] = 0;
    let mut changed = true;
    while changed {
        changed = false;
        for idx in 1..ps.rpo.len() {
            let b = ps.rpo[idx];
            let p0 = ps.preds_start[b as usize] as usize;
            let p1 = ps.preds_start[b as usize + 1] as usize;
            let mut new_idom = BLK_NONE;
            for k in p0..p1 {
                let p = ps.preds[k];
                if ps.idom[p as usize] == BLK_NONE {
                    continue;
                }
                if new_idom == BLK_NONE {
                    new_idom = p;
                } else {
                    let mut f1 = p;
                    let mut f2 = new_idom;
                    while f1 != f2 {
                        while ps.rpo_pos[f1 as usize] > ps.rpo_pos[f2 as usize] {
                            f1 = ps.idom[f1 as usize];
                        }
                        while ps.rpo_pos[f2 as usize] > ps.rpo_pos[f1 as usize] {
                            f2 = ps.idom[f2 as usize];
                        }
                    }
                    new_idom = f1;
                }
            }
            if new_idom != BLK_NONE && ps.idom[b as usize] != new_idom {
                ps.idom[b as usize] = new_idom;
                changed = true;
            }
        }
    }
}

fn mach_dominates(rpo_pos: &[u32], idom: &[u32], a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    let pa = rpo_pos[a as usize];
    let pb = rpo_pos[b as usize];
    if pa == BLK_NONE || pb == BLK_NONE || pa > pb {
        return false;
    }
    let mut cur = b;
    while cur != a && cur != 0 && cur != BLK_NONE {
        let next = idom[cur as usize];
        if next == cur || next == BLK_NONE {
            return false;
        }
        cur = next;
    }
    cur == a
}

fn eliminate_dead_sret_stores(
    func: &mut MachFunction<MInst>,
    tables: &[Vec<u32>],
    param_sret: Option<nanorust_codegen::VReg>,
    has_landing_pads: bool,
    ps: &mut PeepholeScratch,
) {
    let Some(sret) = param_sret else {
        return;
    };
    if has_landing_pads || func.blocks.len() <= 1 || func.blocks.len() > 4096 || func.insts.is_empty() {
        return;
    }
    if func.edge_args.contains(&sret) {
        return;
    }
    let mut sret_store_count = 0u32;
    for inst in &func.insts {
        match *inst {
            MInst::Call { .. }
            | MInst::TailCall { .. }
            | MInst::TlsGetAddr { .. }
            | MInst::RepMovsb
            | MInst::RepStosb
            | MInst::Xchg { .. }
            | MInst::LockXadd { .. }
            | MInst::LockCmpxchg { .. }
            | MInst::LockAlu { .. }
            | MInst::LockCmpxchg16b { .. } => return,
            MInst::Copy {
                dst: Reg::Virtual(d),
                src: Reg::Physical(_),
                ..
            } if d == sret => continue,
            MInst::Copy {
                dst: Reg::Physical(_),
                src: Reg::Virtual(s),
                ..
            } if s == sret => continue,
            MInst::Store {
                width: Width::W64,
                src,
                dst:
                    crate::minst::Amode::Base {
                        base: Reg::Virtual(b),
                        index: None,
                        disp,
                    },
            } if b == sret && src != Reg::Virtual(sret) && (0..128).contains(&disp) && (disp & 7) == 0 => {
                sret_store_count += 1;
                continue;
            }
            MInst::StoreImm {
                width: Width::W64,
                dst:
                    crate::minst::Amode::Base {
                        base: Reg::Virtual(b),
                        index: None,
                        disp,
                    },
                ..
            } if b == sret && (0..128).contains(&disp) && (disp & 7) == 0 => {
                sret_store_count += 1;
                continue;
            }
            _ => {}
        }
        ps.ops.clear();
        inst.collect_operands(&mut ps.ops);
        for op in &ps.ops {
            if op.reg == Reg::Virtual(sret) {
                return;
            }
        }
    }
    if sret_store_count < 2 {
        return;
    }
    let block_count = func.blocks.len();
    ps.live_in.clear();
    ps.live_in.resize(block_count, 0);
    ps.live_out.clear();
    ps.live_out.resize(block_count, 0);
    let sret_slot = |inst: &MInst| -> Option<u32> {
        match *inst {
            MInst::Store {
                width: Width::W64,
                dst:
                    crate::minst::Amode::Base {
                        base: Reg::Virtual(b),
                        index: None,
                        disp,
                    },
                ..
            }
            | MInst::StoreImm {
                width: Width::W64,
                dst:
                    crate::minst::Amode::Base {
                        base: Reg::Virtual(b),
                        index: None,
                        disp,
                    },
                ..
            } if b == sret && (0..128).contains(&disp) && (disp & 7) == 0 => Some((disp / 8) as u32),
            _ => None,
        }
    };

    let mut changed = true;
    while changed {
        changed = false;
        for b in (0..block_count).rev() {
            let blk = func.blocks[b];
            let out = if blk.insts_end > blk.insts_start {
                match func.insts[(blk.insts_end - 1) as usize] {
                    MInst::Ret { .. } => u16::MAX,
                    MInst::Trap | MInst::Unreachable => 0,
                    MInst::JumpTable { table, .. } => {
                        let mut m = 0u16;
                        for e in &func.edges[blk.edges_start as usize..blk.edges_end as usize] {
                            m |= ps.live_in[e.block as usize];
                        }
                        if let Some(t) = tables.get(table as usize) {
                            for &tgt in t {
                                m |= ps.live_in[tgt as usize];
                            }
                        }
                        m
                    }
                    _ => {
                        let mut m = 0u16;
                        for e in &func.edges[blk.edges_start as usize..blk.edges_end as usize] {
                            m |= ps.live_in[e.block as usize];
                        }
                        m
                    }
                }
            } else {
                let mut m = 0u16;
                for e in &func.edges[blk.edges_start as usize..blk.edges_end as usize] {
                    m |= ps.live_in[e.block as usize];
                }
                m
            };
            let mut cur = out;
            for i in (blk.insts_start as usize..blk.insts_end as usize).rev() {
                if let Some(slot) = sret_slot(&func.insts[i]) {
                    cur &= !(1u16 << slot);
                }
            }
            if ps.live_out[b] != out || ps.live_in[b] != cur {
                ps.live_out[b] = out;
                ps.live_in[b] = cur;
                changed = true;
            }
        }
    }

    ps.reset(func.vreg_classes.len(), func.insts.len());
    let mut any_dead = false;
    for b in 0..block_count {
        let blk = func.blocks[b];
        let mut live = ps.live_out[b];
        for i in (blk.insts_start as usize..blk.insts_end as usize).rev() {
            if let Some(slot) = sret_slot(&func.insts[i]) {
                let bit = 1u16 << slot;
                if (live & bit) == 0 {
                    ps.mark_dead(i);
                    any_dead = true;
                } else {
                    live &= !bit;
                }
            }
        }
    }
    if !any_dead {
        return;
    }
    let mut write = 0usize;
    for block in &mut func.blocks {
        let old_start = block.insts_start as usize;
        let old_end = block.insts_end as usize;
        block.insts_start = write as u32;
        for read in old_start..old_end {
            if !ps.is_dead(read) {
                if write != read {
                    func.insts[write] = func.insts[read];
                }
                write += 1;
            }
        }
        block.insts_end = write as u32;
    }
    func.insts.truncate(write);
}

fn hoist_loop_invariants(
    func: &mut MachFunction<MInst>,
    tables: &[Vec<u32>],
    param_noalias: &[(nanorust_codegen::VReg, u32)],
    param_sret: Option<nanorust_codegen::VReg>,
    has_volatile: bool,
    ps: &mut PeepholeScratch,
) -> bool {
    let block_count = func.blocks.len();
    let vreg_count = func.vreg_classes.len();
    ps.block_loop_hdr.clear();
    ps.block_loop_hdr.resize(block_count, BLK_NONE);
    if block_count <= 2 || block_count > 4096 || vreg_count == 0 || func.insts.is_empty() {
        return false;
    }
    build_mach_cfg_and_dom(func, tables, ps);

    let mut headers: Vec<(u32, Vec<u32>)> = Vec::new();
    for b in 0..block_count {
        let s0 = ps.succs_start[b] as usize;
        let s1 = ps.succs_start[b + 1] as usize;
        for k in s0..s1 {
            let h = ps.succs[k];
            if mach_dominates(&ps.rpo_pos, &ps.idom, h, b as u32) {
                if let Some((_, latches)) = headers.iter_mut().find(|(hdr, _)| *hdr == h) {
                    if !latches.contains(&(b as u32)) {
                        latches.push(b as u32);
                    }
                } else {
                    headers.push((h, vec![b as u32]));
                }
            }
        }
    }
    if headers.is_empty() {
        return false;
    }

    ps.reset(vreg_count, func.insts.len());
    ps.def_block.clear();
    ps.def_block.resize(vreg_count, BLK_NONE);
    for (b_idx, blk) in func.blocks.iter().enumerate() {
        for &p in &func.params[blk.params_start as usize..blk.params_end as usize] {
            let vi = p.index();
            ps.touch(vi);
            ps.def_count[vi] = ps.def_count[vi].saturating_add(1);
            ps.def_block[vi] = b_idx as u32;
        }
        for inst in &func.insts[blk.insts_start as usize..blk.insts_end as usize] {
            ps.ops.clear();
            inst.collect_operands(&mut ps.ops);
            for k in 0..ps.ops.len() {
                let op = ps.ops[k];
                if let Reg::Virtual(v) = op.reg
                    && op.kind != OperandKind::Use
                {
                    let vi = v.index();
                    ps.touch(vi);
                    ps.def_count[vi] = ps.def_count[vi].saturating_add(1);
                    ps.def_block[vi] = b_idx as u32;
                }
            }
        }
    }

    ps.in_loop.clear();
    ps.in_loop.resize(block_count, 0);
    let mut loops: Vec<(u32, u32, Vec<u32>, Vec<u32>)> = Vec::new();
    for (header, latches) in headers {
        ps.loop_epoch = ps.loop_epoch.wrapping_add(1);
        if ps.loop_epoch == 0 {
            ps.in_loop.fill(0);
            ps.loop_epoch = 1;
        }
        let ep = ps.loop_epoch;
        ps.in_loop[header as usize] = ep;
        ps.bfs.clear();
        let mut body = vec![header];
        for &l in &latches {
            if ps.in_loop[l as usize] != ep {
                ps.in_loop[l as usize] = ep;
                ps.bfs.push(l);
                body.push(l);
            }
        }
        while let Some(cur) = ps.bfs.pop() {
            let p0 = ps.preds_start[cur as usize] as usize;
            let p1 = ps.preds_start[cur as usize + 1] as usize;
            for k in p0..p1 {
                let pred = ps.preds[k];
                if ps.in_loop[pred as usize] != ep {
                    ps.in_loop[pred as usize] = ep;
                    ps.bfs.push(pred);
                    body.push(pred);
                }
            }
        }
        let p0 = ps.preds_start[header as usize] as usize;
        let p1 = ps.preds_start[header as usize + 1] as usize;
        let mut preheader = BLK_NONE;
        let mut outside_count = 0u32;
        for k in p0..p1 {
            let pred = ps.preds[k];
            if ps.in_loop[pred as usize] != ep {
                preheader = pred;
                outside_count += 1;
            }
        }
        if outside_count != 1 || preheader == BLK_NONE {
            continue;
        }
        let ph_s0 = ps.succs_start[preheader as usize];
        let ph_s1 = ps.succs_start[preheader as usize + 1];
        if ph_s1 - ph_s0 != 1 || ps.succs[ph_s0 as usize] != header {
            continue;
        }
        let ph_blk = func.blocks[preheader as usize];
        if ph_blk.insts_end <= ph_blk.insts_start {
            continue;
        }
        if !matches!(func.insts[(ph_blk.insts_end - 1) as usize], MInst::Jmp { target } if target == header) {
            continue;
        }
        body.sort_unstable_by_key(|&b| ps.rpo_pos[b as usize]);
        loops.push((header, preheader, body, latches));
    }
    if loops.is_empty() {
        return false;
    }
    loops.sort_unstable_by_key(|(h, _, body, _)| (body.len(), *h));
    for (header, _, body, _) in &loops {
        for &b in body {
            if ps.block_loop_hdr[b as usize] == BLK_NONE {
                ps.block_loop_hdr[b as usize] = *header;
            }
        }
    }

    ps.hoist_dst.clear();
    ps.hoist_dst.resize(func.insts.len(), BLK_NONE);
    ps.hoist_count.clear();
    ps.hoist_count.resize(block_count, 0);
    let mut total_hoisted = 0usize;
    let mut any_dedup = false;

    for (header, preheader, body, latches) in &loops {
        ps.loop_epoch = ps.loop_epoch.wrapping_add(1);
        if ps.loop_epoch == 0 {
            ps.in_loop.fill(0);
            ps.loop_epoch = 1;
        }
        let ep = ps.loop_epoch;
        for &b in body {
            ps.in_loop[b as usize] = ep;
        }
        let mut has_unknown_write = false;
        let mut has_any_write = false;
        let mut written_params: Vec<nanorust_codegen::VReg> = Vec::new();
        for &b in body {
            let blk = func.blocks[b as usize];
            for i in blk.insts_start as usize..blk.insts_end as usize {
                if ps.hoist_dst[i] != BLK_NONE {
                    continue;
                }
                match classify_mem_write(&func.insts[i], param_sret, param_noalias) {
                    MemWriteKind::None => {}
                    MemWriteKind::SafeLocal => {
                        has_any_write = true;
                    }
                    MemWriteKind::ParamBase(p) => {
                        has_any_write = true;
                        if !written_params.contains(&p) {
                            written_params.push(p);
                        }
                    }
                    MemWriteKind::Unknown => {
                        has_any_write = true;
                        has_unknown_write = true;
                        break;
                    }
                }
            }
            if has_unknown_write {
                break;
            }
        }

        let readonly_loop = !has_any_write && !has_volatile;
        let mut gpr_budget = 7u32;
        let mut ymm_budget = 10u32;
        let mut hoisted_leas: Vec<(crate::minst::Amode, nanorust_codegen::VReg)> = Vec::new();

        for &b in body {
            if func.cold.contains(b as usize) {
                continue;
            }
            let blk = func.blocks[b as usize];
            for i in blk.insts_start as usize..blk.insts_end as usize {
                if ps.hoist_dst[i] != BLK_NONE {
                    continue;
                }
                let MInst::Lea {
                    dst: Reg::Virtual(d),
                    src: src @ (crate::minst::Amode::Label { .. } | crate::minst::Amode::Slot { .. }),
                } = func.insts[i]
                else {
                    continue;
                };
                if ps.defs(d.index()) != 1 {
                    continue;
                }
                if let Some(&(_, canon)) = hoisted_leas.iter().find(|&&(prev, _)| prev == src) {
                    func.insts[i] = MInst::Copy {
                        class: RegClass::Int,
                        dst: Reg::Virtual(d),
                        src: Reg::Virtual(canon),
                    };
                    any_dedup = true;
                    continue;
                }
                if gpr_budget == 0 {
                    continue;
                }
                ps.hoist_dst[i] = *preheader;
                ps.hoist_count[*preheader as usize] += 1;
                ps.def_block[d.index()] = *preheader;
                total_hoisted += 1;
                gpr_budget -= 1;
                hoisted_leas.push((src, d));
            }
        }

        for &b in body {
            let dom_all = latches.iter().all(|&l| mach_dominates(&ps.rpo_pos, &ps.idom, b, l));
            if !dom_all && func.cold.contains(b as usize) {
                continue;
            }
            let blk = func.blocks[b as usize];
            let mut seen_trap = false;
            for i in blk.insts_start as usize..blk.insts_end as usize {
                if ps.hoist_dst[i] != BLK_NONE {
                    continue;
                }
                let inst = func.insts[i];
                if matches!(inst, MInst::Trap | MInst::Unreachable | MInst::MulDiv { .. }) {
                    seen_trap = true;
                }
                let (dst_vreg, is_ymm) = match inst {
                    MInst::Lea {
                        dst: Reg::Virtual(d),
                        src: crate::minst::Amode::Label { .. },
                    } if gpr_budget > 0 => (d, false),
                    MInst::MovImm {
                        width: Width::W64,
                        dst: Reg::Virtual(d),
                        imm,
                    } if dom_all && gpr_budget > 0 && (imm < i64::from(i32::MIN) || imm > i64::from(u32::MAX)) => (d, false),
                    _ if !dom_all => continue,
                    MInst::Lea {
                        dst: Reg::Virtual(d),
                        src: crate::minst::Amode::Base { .. },
                    } if gpr_budget > 0 => (d, false),
                    MInst::Load {
                        dst: Reg::Virtual(d),
                        src:
                            crate::minst::Amode::Base {
                                base: Reg::Virtual(_),
                                index: None,
                                ..
                            },
                        ..
                    } if readonly_loop && b == *header && !seen_trap && gpr_budget > 0 => (d, false),
                    MInst::FloatLoad {
                        dst: Reg::Virtual(d),
                        src:
                            crate::minst::Amode::Base {
                                base: Reg::Virtual(_),
                                index: None,
                                ..
                            },
                        ..
                    } if readonly_loop && b == *header && !seen_trap && ymm_budget > 0 => (d, true),
                    MInst::VexLoadDquYmm {
                        dst: Reg::Virtual(d),
                        src:
                            crate::minst::Amode::Base {
                                base: Reg::Virtual(_),
                                index: None,
                                ..
                            },
                    } if readonly_loop && b == *header && !seen_trap && ymm_budget > 0 => (d, true),
                    MInst::VexBroadcastI128 {
                        dst: Reg::Virtual(d),
                        src: crate::minst::Amode::Label { .. },
                    }
                    | MInst::EvexBroadcastI32x4 {
                        dst: Reg::Virtual(d),
                        src: crate::minst::Amode::Label { .. },
                    } if ymm_budget > 0 => (d, true),
                    MInst::VexLoadDquYmm {
                        dst: Reg::Virtual(d),
                        src:
                            crate::minst::Amode::Base {
                                base: Reg::Virtual(p),
                                index: None,
                                disp,
                            },
                    } if ymm_budget > 0 && !has_unknown_write && disp >= 0 => {
                        let ok = param_noalias.iter().any(|&(np, bytes)| {
                            np == p && !written_params.contains(&np) && (disp as u64).saturating_add(32) <= u64::from(bytes)
                        });
                        if !ok {
                            continue;
                        }
                        (d, true)
                    }
                    MInst::VexBroadcastI128 {
                        dst: Reg::Virtual(d),
                        src:
                            crate::minst::Amode::Base {
                                base: Reg::Virtual(p),
                                index: None,
                                disp,
                            },
                    }
                    | MInst::VectorLoad {
                        dst: Reg::Virtual(d),
                        src:
                            crate::minst::Amode::Base {
                                base: Reg::Virtual(p),
                                index: None,
                                disp,
                            },
                    } if ymm_budget > 0 && !has_unknown_write && disp >= 0 => {
                        let ok = param_noalias.iter().any(|&(np, bytes)| {
                            np == p && !written_params.contains(&np) && (disp as u64).saturating_add(16) <= u64::from(bytes)
                        });
                        if !ok {
                            continue;
                        }
                        (d, true)
                    }
                    _ => continue,
                };
                if ps.defs(dst_vreg.index()) != 1 {
                    continue;
                }
                ps.ops.clear();
                inst.collect_operands(&mut ps.ops);
                let mut inv_ok = true;
                for k in 0..ps.ops.len() {
                    let op = ps.ops[k];
                    match op.kind {
                        OperandKind::Def => {
                            if op.reg != Reg::Virtual(dst_vreg) {
                                inv_ok = false;
                                break;
                            }
                        }
                        OperandKind::Mod => {
                            inv_ok = false;
                            break;
                        }
                        OperandKind::Use => {
                            let Reg::Virtual(u) = op.reg else {
                                inv_ok = false;
                                break;
                            };
                            if ps.defs(u.index()) != 1 {
                                inv_ok = false;
                                break;
                            }
                            let db = ps.def_block[u.index()];
                            if db == BLK_NONE || ps.in_loop[db as usize] == ep || !mach_dominates(&ps.rpo_pos, &ps.idom, db, *preheader) {
                                inv_ok = false;
                                break;
                            }
                        }
                    }
                }
                if !inv_ok {
                    continue;
                }
                ps.hoist_dst[i] = *preheader;
                ps.hoist_count[*preheader as usize] += 1;
                ps.def_block[dst_vreg.index()] = *preheader;
                total_hoisted += 1;
                if is_ymm {
                    ymm_budget -= 1;
                } else {
                    gpr_budget -= 1;
                }
            }
        }
    }

    if total_hoisted == 0 {
        return any_dedup;
    }

    ps.hoist_start.clear();
    ps.hoist_start.resize(block_count + 1, 0);
    for b in 0..block_count {
        ps.hoist_start[b + 1] = ps.hoist_start[b] + ps.hoist_count[b];
    }
    ps.hoist_insts.clear();
    ps.hoist_insts.resize(total_hoisted, MInst::Trap);
    for i in 0..func.insts.len() {
        let ph = ps.hoist_dst[i];
        if ph != BLK_NONE {
            let slot = ps.hoist_start[ph as usize] as usize;
            ps.hoist_insts[slot] = func.insts[i];
            ps.hoist_start[ph as usize] += 1;
        }
    }
    for b in (1..=block_count).rev() {
        ps.hoist_start[b] = ps.hoist_start[b - 1];
    }
    ps.hoist_start[0] = 0;

    ps.new_insts.clear();
    ps.new_insts.reserve(func.insts.len());
    for b in 0..block_count {
        let old_start = func.blocks[b].insts_start as usize;
        let old_end = func.blocks[b].insts_end as usize;
        let new_start = ps.new_insts.len() as u32;
        let h0 = ps.hoist_start[b] as usize;
        let h1 = ps.hoist_start[b + 1] as usize;
        if h0 < h1 && old_end > old_start {
            for i in old_start..(old_end - 1) {
                if ps.hoist_dst[i] == BLK_NONE {
                    ps.new_insts.push(func.insts[i]);
                }
            }
            for k in h0..h1 {
                ps.new_insts.push(ps.hoist_insts[k]);
            }
            if ps.hoist_dst[old_end - 1] == BLK_NONE {
                ps.new_insts.push(func.insts[old_end - 1]);
            }
        } else {
            for i in old_start..old_end {
                if ps.hoist_dst[i] == BLK_NONE {
                    ps.new_insts.push(func.insts[i]);
                }
            }
        }
        func.blocks[b].insts_start = new_start;
        func.blocks[b].insts_end = ps.new_insts.len() as u32;
    }
    std::mem::swap(&mut func.insts, &mut ps.new_insts);
    any_dedup
}

fn schedule_ymm_pressure(func: &mut MachFunction<MInst>, float_regs: u32, ps: &mut PeepholeScratch) {
    let vreg_count = func.vreg_classes.len();
    if vreg_count == 0 || func.insts.len() < 16 {
        return;
    }
    if !func.vreg_classes.raw.contains(&RegClass::Float) {
        return;
    }
    ps.reset(vreg_count, func.insts.len());
    ps.first_use_blk.clear();
    ps.first_use_blk.resize(vreg_count, BLK_NONE);
    ps.multi_blk.clear();
    ps.multi_blk.resize(vreg_count, 0);
    ps.def_block.clear();
    ps.def_block.resize(vreg_count, BLK_NONE);
    for (b_idx, blk) in func.blocks.iter().enumerate() {
        for &p in &func.params[blk.params_start as usize..blk.params_end as usize] {
            let vi = p.index();
            ps.touch(vi);
            ps.def_count[vi] = ps.def_count[vi].saturating_add(1);
            ps.def_block[vi] = b_idx as u32;
        }
    }
    for &a in &func.edge_args {
        let vi = a.index();
        if func.vreg_classes[VReg::new(vi)] == RegClass::Float {
            ps.multi_blk[vi] = 1;
        }
    }
    for (b_idx, blk) in func.blocks.iter().enumerate() {
        let b = b_idx as u32;
        for inst in &func.insts[blk.insts_start as usize..blk.insts_end as usize] {
            ps.ops.clear();
            inst.collect_operands(&mut ps.ops);
            for k in 0..ps.ops.len() {
                let op = ps.ops[k];
                if let Reg::Virtual(v) = op.reg {
                    let vi = v.index();
                    ps.touch(vi);
                    if op.kind != OperandKind::Use {
                        ps.def_count[vi] = ps.def_count[vi].saturating_add(1);
                        ps.def_block[vi] = b;
                    }
                    if func.vreg_classes[VReg::new(vi)] == RegClass::Float && op.kind != OperandKind::Def {
                        if ps.first_use_blk[vi] == BLK_NONE {
                            ps.first_use_blk[vi] = b;
                        } else if ps.first_use_blk[vi] != b {
                            ps.multi_blk[vi] = 1;
                        }
                    }
                }
            }
        }
    }
    if ps.block_loop_hdr.len() == func.blocks.len() && ps.rpo_pos.len() == func.blocks.len() {
        for vi in 0..vreg_count {
            if func.vreg_classes[VReg::new(vi)] != RegClass::Float || ps.multi_blk[vi] != 0 {
                continue;
            }
            let ub = ps.first_use_blk[vi];
            let db = ps.def_block[vi];
            if ub != BLK_NONE && db != BLK_NONE && db != ub {
                let hdr = ps.block_loop_hdr[ub as usize];
                if hdr != BLK_NONE && !mach_dominates(&ps.rpo_pos, &ps.idom, hdr, db) {
                    ps.multi_blk[vi] = 1;
                }
            }
        }
    }

    ps.local_def_pos.clear();
    ps.local_def_pos.resize(vreg_count, BLK_NONE);
    ps.local_last_use.clear();
    ps.local_last_use.resize(vreg_count, BLK_NONE);

    for blk_idx in 0..func.blocks.len() {
        let start = func.blocks[blk_idx].insts_start as usize;
        let end = func.blocks[blk_idx].insts_end as usize;
        let len = end.saturating_sub(start);
        if len < 14 {
            continue;
        }
        ps.local_seen.clear();
        for rel in 0..len {
            ps.ops.clear();
            func.insts[start + rel].collect_operands(&mut ps.ops);
            for k in 0..ps.ops.len() {
                if let Reg::Virtual(v) = ps.ops[k].reg
                    && func.vreg_classes[v] == RegClass::Float
                {
                    let vi = v.index();
                    if ps.local_def_pos[vi] == BLK_NONE && ps.local_last_use[vi] == BLK_NONE {
                        ps.local_seen.push(vi as u32);
                    }
                    if ps.ops[k].kind != OperandKind::Use {
                        ps.local_def_pos[vi] = rel as u32;
                    }
                    if ps.ops[k].kind != OperandKind::Def {
                        ps.local_last_use[vi] = rel as u32;
                    }
                }
            }
        }
        let mut live_in = 0u32;
        for &vi_u32 in &ps.local_seen {
            let vi = vi_u32 as usize;
            if ps.local_def_pos[vi] == BLK_NONE {
                live_in += 1;
            }
        }
        let mut live = live_in;
        let mut peak = live;
        for rel in 0..len {
            let r = rel as u32;
            ps.ops.clear();
            func.insts[start + rel].collect_operands(&mut ps.ops);
            let mut defs = 0u32;
            let mut kills = 0u32;
            ps.seen_use.clear();
            for k in 0..ps.ops.len() {
                if let Reg::Virtual(v) = ps.ops[k].reg
                    && func.vreg_classes[v] == RegClass::Float
                {
                    let vi = v.index();
                    if ps.ops[k].kind == OperandKind::Def {
                        defs += 1;
                    } else if !ps.seen_use.contains(&v.0) {
                        ps.seen_use.push(v.0);
                        if ps.multi_blk[vi] == 0 && ps.local_last_use[vi] == r {
                            kills += 1;
                        }
                    }
                }
            }
            live = live.saturating_add(defs);
            if live > peak {
                peak = live;
            }
            live = live.saturating_sub(kills);
        }

        if peak > float_regs {
            for _pass in 0..2 {
                let mut moved = false;
                for &vi_u32 in &ps.local_seen {
                    let vi = vi_u32 as usize;
                    ps.local_def_pos[vi] = BLK_NONE;
                    ps.local_last_use[vi] = BLK_NONE;
                }
                for rel in 0..len {
                    ps.ops.clear();
                    func.insts[start + rel].collect_operands(&mut ps.ops);
                    for k in 0..ps.ops.len() {
                        if let Reg::Virtual(v) = ps.ops[k].reg
                            && func.vreg_classes[v] == RegClass::Float
                        {
                            let vi = v.index();
                            if ps.ops[k].kind != OperandKind::Use {
                                ps.local_def_pos[vi] = rel as u32;
                            }
                            if ps.ops[k].kind != OperandKind::Def {
                                ps.local_last_use[vi] = rel as u32;
                            }
                        }
                    }
                }
                for j in 1..len {
                    let inst = func.insts[start + j];
                    let dst_v = match inst {
                        MInst::VexPackedRR { dst: Reg::Virtual(d), .. }
                        | MInst::VexPackedImmRR { dst: Reg::Virtual(d), .. }
                        | MInst::VexShiftImm { dst: Reg::Virtual(d), .. }
                        | MInst::VexShuffleImm { dst: Reg::Virtual(d), .. }
                        | MInst::VexPblendvb { dst: Reg::Virtual(d), .. }
                        | MInst::EvexPackedRR { dst: Reg::Virtual(d), .. }
                        | MInst::EvexRotateImm { dst: Reg::Virtual(d), .. }
                        | MInst::EvexShiftImm { dst: Reg::Virtual(d), .. }
                        | MInst::EvexShuffleImm { dst: Reg::Virtual(d), .. }
                        | MInst::EvexAlignD { dst: Reg::Virtual(d), .. }
                        | MInst::EvexShufpd { dst: Reg::Virtual(d), .. }
                            if func.vreg_classes[d] == RegClass::Float && ps.defs(d.index()) == 1 =>
                        {
                            d
                        }
                        _ => continue,
                    };
                    ps.ops.clear();
                    inst.collect_operands(&mut ps.ops);
                    let mut earliest = 0usize;
                    let mut kills = 0u32;
                    let mut ok = true;
                    ps.seen_use.clear();
                    for k in 0..ps.ops.len() {
                        let op = ps.ops[k];
                        match op.kind {
                            OperandKind::Def => {
                                if op.reg != Reg::Virtual(dst_v) {
                                    ok = false;
                                    break;
                                }
                            }
                            OperandKind::Mod => {
                                ok = false;
                                break;
                            }
                            OperandKind::Use => {
                                let Reg::Virtual(u) = op.reg else {
                                    ok = false;
                                    break;
                                };
                                if func.vreg_classes[u] != RegClass::Float {
                                    ok = false;
                                    break;
                                }
                                let dp = ps.local_def_pos[u.index()];
                                if dp != BLK_NONE {
                                    earliest = earliest.max(dp as usize + 1);
                                }
                                if !ps.seen_use.contains(&u.0) {
                                    ps.seen_use.push(u.0);
                                    if ps.multi_blk[u.index()] == 0 && ps.local_last_use[u.index()] == j as u32 {
                                        kills += 1;
                                    }
                                }
                            }
                        }
                    }
                    if !ok || earliest >= j || kills == 0 {
                        continue;
                    }
                    let mut true_kills = 0u32;
                    for &u_raw in &ps.seen_use {
                        let ui = u_raw as usize;
                        if ps.multi_blk[ui] == 0 && ps.local_last_use[ui] == j as u32 {
                            let mut used_between = false;
                            for mid in earliest..j {
                                ps.ops.clear();
                                func.insts[start + mid].collect_operands(&mut ps.ops);
                                for m_op in &ps.ops {
                                    if m_op.kind != OperandKind::Def && m_op.reg == Reg::Virtual(nanorust_codegen::VReg(u_raw)) {
                                        used_between = true;
                                        break;
                                    }
                                }
                                if used_between {
                                    break;
                                }
                            }
                            if !used_between {
                                true_kills += 1;
                            }
                        }
                    }
                    if true_kills == 0 {
                        continue;
                    }
                    func.insts[start + earliest..=start + j].rotate_right(1);
                    moved = true;
                    for &vi_u32 in &ps.local_seen {
                        let vi = vi_u32 as usize;
                        ps.local_def_pos[vi] = BLK_NONE;
                        ps.local_last_use[vi] = BLK_NONE;
                    }
                    for rel in 0..len {
                        ps.ops.clear();
                        func.insts[start + rel].collect_operands(&mut ps.ops);
                        for k in 0..ps.ops.len() {
                            if let Reg::Virtual(v) = ps.ops[k].reg
                                && func.vreg_classes[v] == RegClass::Float
                            {
                                let vi = v.index();
                                if ps.ops[k].kind != OperandKind::Use {
                                    ps.local_def_pos[vi] = rel as u32;
                                }
                                if ps.ops[k].kind != OperandKind::Def {
                                    ps.local_last_use[vi] = rel as u32;
                                }
                            }
                        }
                    }
                }
                if !moved {
                    break;
                }
            }
        }

        for &vi_u32 in &ps.local_seen {
            let vi = vi_u32 as usize;
            ps.local_def_pos[vi] = BLK_NONE;
            ps.local_last_use[vi] = BLK_NONE;
        }
    }
}

fn is_pure_flag_setter(inst: &MInst) -> bool {
    matches!(
        inst,
        MInst::Alu { op: AluOp::Cmp, .. }
            | MInst::AluImm { op: AluOp::Cmp, .. }
            | MInst::AluMem { op: AluOp::Cmp, .. }
            | MInst::CmpMemImm { .. }
            | MInst::Test { .. }
            | MInst::TestImm { .. }
            | MInst::TestMemImm { .. }
            | MInst::VexPtest { .. }
            | MInst::EvexTestMask { .. }
            | MInst::Ucomi { .. }
            | MInst::UcomiMem { .. }
    )
}

fn inst_reads_memory(inst: &MInst) -> bool {
    matches!(
        inst,
        MInst::Load { .. }
            | MInst::FloatLoad { .. }
            | MInst::VectorLoad { .. }
            | MInst::VexLoadDquYmm { .. }
            | MInst::VexBroadcastI128 { .. }
            | MInst::VexPackedRM { .. }
            | MInst::VexPackedImmRM { .. }
            | MInst::VexShuffleImmRM { .. }
            | MInst::VexFmaMem { .. }
            | MInst::EvexLoadZmm { .. }
            | MInst::EvexMovqLoad { .. }
            | MInst::EvexBroadcastI32x4 { .. }
            | MInst::EvexPackedRM { .. }
            | MInst::EvexFmaMem { .. }
            | MInst::EvexTernlogMem { .. }
            | MInst::EvexCmpMaskMemToGpr { .. }
            | MInst::EvexCmpImmMemToGpr { .. }
            | MInst::EvexIfmaMem { .. }
            | MInst::MulxMem { .. }
            | MInst::AdcxMem { .. }
            | MInst::AdoxMem { .. }
            | MInst::Vex256FmaMem { .. }
            | MInst::Vex256VarShiftMem { .. }
            | MInst::AluMem { .. }
            | MInst::CmpMemImm { .. }
            | MInst::TestMemImm { .. }
            | MInst::ImulMem { .. }
            | MInst::ImulMemImm { .. }
            | MInst::CmovMem { .. }
            | MInst::SseMem { .. }
            | MInst::UcomiMem { .. }
            | MInst::AluMemImm { .. }
            | MInst::AluMemReg { .. }
            | MInst::Xchg { .. }
            | MInst::LockXadd { .. }
            | MInst::LockCmpxchg { .. }
            | MInst::LockAlu { .. }
            | MInst::LockCmpxchg16b { .. }
            | MInst::RepMovsb
    )
}

fn inst_is_sched_barrier(inst: &MInst, ops: &mut Vec<Operand>) -> bool {
    if matches!(
        inst,
        MInst::Jmp { .. }
            | MInst::Jcc { .. }
            | MInst::JumpTable { .. }
            | MInst::Ret { .. }
            | MInst::Trap
            | MInst::Unreachable
            | MInst::Call { .. }
            | MInst::TailCall { .. }
            | MInst::TlsGetAddr { .. }
            | MInst::Mfence
            | MInst::Xchg { .. }
            | MInst::LockXadd { .. }
            | MInst::LockCmpxchg { .. }
            | MInst::LockAlu { .. }
            | MInst::LockCmpxchg16b { .. }
            | MInst::RepMovsb
            | MInst::RepStosb
            | MInst::Std
            | MInst::Cld
            | MInst::MulDiv { .. }
            | MInst::SignExtendAccumulator { .. }
            | MInst::ShiftCl { .. }
            | MInst::DoubleShiftCl { .. }
    ) {
        return true;
    }
    ops.clear();
    inst.collect_operands(ops);
    ops.iter().any(|op| matches!(op.reg, Reg::Physical(_)))
}

fn inst_latency(inst: &MInst) -> u16 {
    match inst {
        MInst::Load { .. }
        | MInst::FloatLoad { .. }
        | MInst::VectorLoad { .. }
        | MInst::VexLoadDquYmm { .. }
        | MInst::VexBroadcastI128 { .. }
        | MInst::VexPackedRM { .. }
        | MInst::VexPackedImmRM { .. }
        | MInst::VexShuffleImmRM { .. }
        | MInst::EvexLoadZmm { .. }
        | MInst::EvexMovqLoad { .. }
        | MInst::EvexBroadcastI32x4 { .. }
        | MInst::EvexPackedRM { .. }
        | MInst::EvexFmaMem { .. }
        | MInst::EvexTernlogMem { .. }
        | MInst::EvexCmpMaskMemToGpr { .. }
        | MInst::EvexCmpImmMemToGpr { .. }
        | MInst::EvexIfmaMem { .. }
        | MInst::MulxMem { .. }
        | MInst::AdcxMem { .. }
        | MInst::AdoxMem { .. }
        | MInst::AluMem { .. }
        | MInst::SseMem { .. }
        | MInst::ImulMem { .. }
        | MInst::ImulMemImm { .. }
        | MInst::CmovMem { .. }
        | MInst::UcomiMem { .. }
        | MInst::CmpMemImm { .. }
        | MInst::TestMemImm { .. } => 5,
        MInst::VexPackedImmRR {
            op: crate::inst::VexPackedImmOp::Vperm2i128,
            ..
        }
        | MInst::VexShuffleImm {
            op: crate::inst::VexShuffleImmOp::Vpermq,
            ..
        }
        | MInst::VexInsertI128 { .. }
        | MInst::VexExtractI128 { .. }
        | MInst::VexPtest { .. }
        | MInst::VexMovmsk { .. }
        | MInst::VexMovToXmm { .. }
        | MInst::VexMovFromXmm { .. }
        | MInst::VexFma { .. }
        | MInst::EvexFma { .. }
        | MInst::EvexExtractI64x4 { .. }
        | MInst::EvexInsertI64x4 { .. }
        | MInst::EvexCmpMaskToGpr { .. }
        | MInst::EvexCmpImmToGpr { .. }
        | MInst::EvexIfma { .. }
        | MInst::EvexTestMask { .. }
        | MInst::Imul { .. }
        | MInst::ImulImm { .. }
        | MInst::Mulx { .. }
        | MInst::BitScan { .. }
        | MInst::Movmsk { .. }
        | MInst::Pextr { .. }
        | MInst::Pextrw { .. }
        | MInst::Pinsr { .. }
        | MInst::Pinsrw { .. } => 3,
        MInst::VexBroadcast { .. }
        | MInst::VexVarShift { .. }
        | MInst::Sse { .. }
        | MInst::CvtIntToFloat { .. }
        | MInst::CvtFloatToInt { .. }
        | MInst::CvtFloatToFloat { .. }
        | MInst::FloatRound { .. }
        | MInst::RoundScalarVec { .. }
        | MInst::RoundPacked { .. }
        | MInst::CvtFloatToIntRound { .. }
        | MInst::CvtPackedFloatToInt { .. } => 3,
        _ => 1,
    }
}

fn sink_loop_exit_defs(func: &mut MachFunction<MInst>, cold_blocks: &mut DenseBitSet<usize>, ps: &mut PeepholeScratch) {
    let orig_blocks = func.blocks.len();
    let vreg_count = func.vreg_classes.len();
    if orig_blocks <= 2 || vreg_count == 0 || ps.block_loop_hdr.len() != orig_blocks {
        return;
    }
    ps.reset(vreg_count, func.insts.len());
    for &p in &func.params {
        let vi = p.index();
        ps.touch(vi);
        ps.def_count[vi] = ps.def_count[vi].saturating_add(1);
    }
    for &a in &func.edge_args {
        let vi = a.index();
        ps.touch(vi);
        ps.use_count[vi] = ps.use_count[vi].saturating_add(1);
    }
    for inst in &func.insts {
        ps.ops.clear();
        inst.collect_operands(&mut ps.ops);
        ps.seen_use.clear();
        for k in 0..ps.ops.len() {
            let op = ps.ops[k];
            if let Reg::Virtual(v) = op.reg {
                let vi = v.index();
                ps.touch(vi);
                if op.kind != OperandKind::Use {
                    ps.def_count[vi] = ps.def_count[vi].saturating_add(1);
                }
                if op.kind != OperandKind::Def && !ps.seen_use.contains(&v.0) {
                    ps.seen_use.push(v.0);
                    ps.use_count[vi] = ps.use_count[vi].saturating_add(1);
                }
            }
        }
    }

    let mut direct_prepend: Vec<(u32, Vec<MInst>)> = Vec::new();
    let mut stub_plans: Vec<(usize, bool, u32, usize, Vec<usize>)> = Vec::new();
    for b_idx in 0..orig_blocks {
        let hdr = ps.block_loop_hdr[b_idx];
        if hdr == BLK_NONE {
            continue;
        }
        let blk = func.blocks[b_idx];
        let start = blk.insts_start as usize;
        let end = blk.insts_end as usize;
        if end < start + 2 {
            continue;
        }
        let MInst::Jcc { taken, not_taken, .. } = func.insts[end - 1] else {
            continue;
        };
        if taken == not_taken {
            continue;
        }
        let taken_in = (taken as usize) < orig_blocks && ps.block_loop_hdr[taken as usize] == hdr;
        let not_taken_in = (not_taken as usize) < orig_blocks && ps.block_loop_hdr[not_taken as usize] == hdr;
        let (exit_is_taken, exit_blk) = if !taken_in && not_taken_in {
            (true, taken)
        } else if taken_in && !not_taken_in {
            (false, not_taken)
        } else {
            continue;
        };
        let e0 = blk.edges_start as usize;
        let e1 = blk.edges_end as usize;
        let mut exit_edge_idx = None;
        for (off, edge) in func.edges[e0..e1].iter().enumerate() {
            if edge.block == exit_blk {
                exit_edge_idx = Some(e0 + off);
                break;
            }
        }
        let Some(ei) = exit_edge_idx else {
            continue;
        };
        let edge = func.edges[ei];
        let exit_args = &func.edge_args[edge.args_start as usize..edge.args_end as usize];
        let exit_p0 = ps.preds_start[exit_blk as usize] as usize;
        let exit_p1 = ps.preds_start[exit_blk as usize + 1] as usize;
        let exit_single_pred = exit_p1 - exit_p0 == 1 && ps.preds[exit_p0] == b_idx as u32;
        if exit_args.is_empty() && !exit_single_pred {
            continue;
        }
        let mut to_sink_direct: Vec<usize> = Vec::new();
        let mut to_sink_stub: Vec<usize> = Vec::new();
        for i in start..(end - 1) {
            let inst = func.insts[i];
            let dst_v = match inst {
                MInst::Lea { dst: Reg::Virtual(d), .. }
                | MInst::Lea32 { dst: Reg::Virtual(d), .. }
                | MInst::MovImm { dst: Reg::Virtual(d), .. }
                | MInst::Copy { dst: Reg::Virtual(d), .. }
                | MInst::Extend { dst: Reg::Virtual(d), .. } => d,
                _ => continue,
            };
            if ps.defs(dst_v.index()) != 1 || ps.uses(dst_v.index()) != 1 {
                continue;
            }
            let in_exit_args = exit_args.contains(&dst_v);
            let mut in_single_pred_exit = false;
            if !in_exit_args && exit_single_pred {
                let eb = func.blocks[exit_blk as usize];
                for e_ei in eb.edges_start as usize..eb.edges_end as usize {
                    let ee = func.edges[e_ei];
                    if func.edge_args[ee.args_start as usize..ee.args_end as usize].contains(&dst_v) {
                        in_single_pred_exit = true;
                        break;
                    }
                }
                if !in_single_pred_exit {
                    for e_inst in &func.insts[eb.insts_start as usize..eb.insts_end as usize] {
                        ps.ops.clear();
                        e_inst.collect_operands(&mut ps.ops);
                        if ps.ops.iter().any(|op| op.kind != OperandKind::Def && op.reg == Reg::Virtual(dst_v)) {
                            in_single_pred_exit = true;
                            break;
                        }
                    }
                }
            }
            if !in_exit_args && !in_single_pred_exit {
                continue;
            }
            ps.ops.clear();
            inst.collect_operands(&mut ps.ops);
            let mut inputs_ok = true;
            let mut inputs = [nanorust_codegen::VReg(0); 4];
            let mut n_in = 0usize;
            for &op in &ps.ops {
                match op.kind {
                    OperandKind::Def => {
                        if op.reg != Reg::Virtual(dst_v) {
                            inputs_ok = false;
                            break;
                        }
                    }
                    OperandKind::Mod => {
                        inputs_ok = false;
                        break;
                    }
                    OperandKind::Use => {
                        let Reg::Virtual(u) = op.reg else {
                            inputs_ok = false;
                            break;
                        };
                        if n_in < inputs.len() {
                            inputs[n_in] = u;
                            n_in += 1;
                        } else {
                            inputs_ok = false;
                            break;
                        }
                    }
                }
            }
            if !inputs_ok {
                continue;
            }
            for later_inst in &func.insts[(i + 1)..(end - 1)] {
                ps.ops.clear();
                later_inst.collect_operands(&mut ps.ops);
                for &op in &ps.ops {
                    if op.kind != OperandKind::Use
                        && let Reg::Virtual(w) = op.reg
                        && inputs[..n_in].contains(&w)
                    {
                        inputs_ok = false;
                        break;
                    }
                }
                if !inputs_ok {
                    break;
                }
            }
            if !inputs_ok {
                continue;
            }
            if in_single_pred_exit {
                to_sink_direct.push(i);
            } else {
                to_sink_stub.push(i);
            }
        }
        if !to_sink_direct.is_empty() {
            let mut moved = Vec::with_capacity(to_sink_direct.len());
            for idx in to_sink_direct {
                moved.push(func.insts[idx]);
                ps.mark_dead(idx);
            }
            direct_prepend.push((exit_blk, moved));
        }
        if !to_sink_stub.is_empty() {
            stub_plans.push((b_idx, exit_is_taken, exit_blk, ei, to_sink_stub));
        }
    }
    if direct_prepend.is_empty() && stub_plans.is_empty() {
        return;
    }

    let mut stub_insts: Vec<(Vec<MInst>, u32, u32, u32)> = Vec::with_capacity(stub_plans.len());
    for (b_idx, exit_is_taken, exit_blk, ei, to_sink) in stub_plans {
        let stub_id = func.blocks.len() as u32 + stub_insts.len() as u32;
        let orig_edge = func.edges[ei];
        func.edges[ei] = nanorust_codegen::Edge {
            block: stub_id,
            args_start: 0,
            args_end: 0,
        };
        let end = func.blocks[b_idx].insts_end as usize;
        if let MInst::Jcc { taken, not_taken, .. } = &mut func.insts[end - 1] {
            if exit_is_taken {
                *taken = stub_id;
            } else {
                *not_taken = stub_id;
            }
        }
        let mut moved = Vec::with_capacity(to_sink.len() + 1);
        for idx in to_sink {
            moved.push(func.insts[idx]);
            ps.mark_dead(idx);
        }
        moved.push(MInst::Jmp { target: exit_blk });
        stub_insts.push((moved, exit_blk, orig_edge.args_start, orig_edge.args_end));
    }

    ps.new_insts.clear();
    ps.new_insts.reserve(func.insts.len() + stub_insts.len() * 3);
    for b_idx in 0..func.blocks.len() {
        let old_start = func.blocks[b_idx].insts_start as usize;
        let old_end = func.blocks[b_idx].insts_end as usize;
        let new_start = ps.new_insts.len() as u32;
        for (dst_blk, moved) in &direct_prepend {
            if *dst_blk == b_idx as u32 {
                ps.new_insts.extend_from_slice(moved);
            }
        }
        for (off, &inst) in func.insts[old_start..old_end].iter().enumerate() {
            if !ps.is_dead(old_start + off) {
                ps.new_insts.push(inst);
            }
        }
        func.blocks[b_idx].insts_start = new_start;
        func.blocks[b_idx].insts_end = ps.new_insts.len() as u32;
    }
    std::mem::swap(&mut func.insts, &mut ps.new_insts);

    for (moved, exit_blk, args_start, args_end) in stub_insts {
        let insts_start = func.insts.len() as u32;
        func.insts.extend_from_slice(&moved);
        let insts_end = func.insts.len() as u32;
        let edges_start = func.edges.len() as u32;
        func.edges.push(nanorust_codegen::Edge {
            block: exit_blk,
            args_start,
            args_end,
        });
        let edges_end = func.edges.len() as u32;
        let params_end = func.params.len() as u32;
        func.blocks.push(nanorust_codegen::MachBlock {
            insts_start,
            insts_end,
            params_start: params_end,
            params_end,
            edges_start,
            edges_end,
        });
        if func.cold.domain_size() < func.blocks.len() {
            func.cold.resize(func.blocks.len());
        }
        if cold_blocks.domain_size() < func.blocks.len() {
            cold_blocks.resize(func.blocks.len());
        }
        ps.block_loop_hdr.push(BLK_NONE);
    }
}

fn mark_simd_slow_paths_cold(func: &mut MachFunction<MInst>, ps: &mut PeepholeScratch) {
    let block_count = func.blocks.len();
    if block_count <= 3 || ps.block_loop_hdr.len() != block_count || ps.rpo_pos.len() != block_count || ps.idom.len() != block_count {
        return;
    }
    let mut cold_roots: Vec<u32> = Vec::new();
    for b_idx in 0..block_count {
        let hdr = ps.block_loop_hdr[b_idx];
        if hdr == BLK_NONE {
            continue;
        }
        let blk = func.blocks[b_idx];
        let start = blk.insts_start as usize;
        let end = blk.insts_end as usize;
        if end < start + 2 {
            continue;
        }
        let MInst::Jcc { cond, taken, not_taken } = func.insts[end - 1] else {
            continue;
        };
        if taken == not_taken || !matches!(cond, Cond::E | Cond::Ne) {
            continue;
        }
        let is_simd_zero_test = match func.insts[end - 2] {
            MInst::VexPtest { .. } => true,
            MInst::Test {
                left: Reg::Virtual(l),
                right: Reg::Virtual(r),
                ..
            } if l == r && end >= start + 3 => {
                matches!(func.insts[end - 3], MInst::VexMovmsk { dst: Reg::Virtual(d), .. } if d == l)
            }
            _ => false,
        };
        if !is_simd_zero_test {
            continue;
        }
        let (zero_blk, nonzero_blk) = if cond == Cond::E { (taken, not_taken) } else { (not_taken, taken) };
        let zi = zero_blk as usize;
        let ni = nonzero_blk as usize;
        if zi >= block_count || ni >= block_count || ps.block_loop_hdr[zi] != hdr {
            continue;
        }
        let zblk = func.blocks[zi];
        if zblk.insts_end <= zblk.insts_start || zblk.insts_end - zblk.insts_start > 12 {
            continue;
        }
        let zero_is_direct_latch = match func.insts[zblk.insts_end as usize - 1] {
            MInst::Jmp { target } => target == hdr,
            MInst::Jcc {
                taken: t, not_taken: nt, ..
            } => t == hdr || nt == hdr,
            _ => false,
        };
        if !zero_is_direct_latch {
            continue;
        }
        let nblk = func.blocks[ni];
        if nblk.insts_end <= nblk.insts_start {
            continue;
        }
        let nonzero_trivial = nblk.insts_end - nblk.insts_start <= 8
            && matches!(func.insts[nblk.insts_end as usize - 1], MInst::Jmp { target } if target == zero_blk);
        if nonzero_trivial {
            continue;
        }
        let np0 = ps.preds_start[ni] as usize;
        let np1 = ps.preds_start[ni + 1] as usize;
        if np1 - np0 != 1 || ps.preds[np0] != b_idx as u32 {
            continue;
        }
        cold_roots.push(nonzero_blk);
    }
    if cold_roots.is_empty() {
        return;
    }
    if func.cold.domain_size() < block_count {
        func.cold.resize(block_count);
    }
    for root in cold_roots {
        for block in 1..block_count {
            if mach_dominates(&ps.rpo_pos, &ps.idom, root, block as u32) {
                func.cold.insert(block);
            }
        }
    }
}

fn preserve_jcc_macro_fusion(func: &mut MachFunction<MInst>, ps: &mut PeepholeScratch) {
    for blk_idx in 0..func.blocks.len() {
        let start = func.blocks[blk_idx].insts_start as usize;
        let end = func.blocks[blk_idx].insts_end as usize;
        let len = end.saturating_sub(start);
        if len < 3 || !matches!(func.insts[end - 1], MInst::Jcc { .. }) {
            continue;
        }
        let mut scan = len - 2;
        let mut found = None;
        loop {
            let inst = &func.insts[start + scan];
            if reads_flags_minst(inst) {
                break;
            }
            if !inst.preserves_flags() {
                if scan < len - 2 && is_pure_flag_setter(inst) {
                    found = Some(scan);
                }
                break;
            }
            if scan == 0 {
                break;
            }
            scan -= 1;
        }
        let Some(cmp_rel) = found else {
            continue;
        };
        let cmp_inst = func.insts[start + cmp_rel];
        let cmp_reads_mem = inst_reads_memory(&cmp_inst);
        ps.ops.clear();
        cmp_inst.collect_operands(&mut ps.ops);
        let mut cmp_uses = [Reg::Physical(PReg::from_index(0)); 6];
        let mut cmp_use_len = 0usize;
        let mut ok = true;
        for &op in &ps.ops {
            if op.kind != OperandKind::Use {
                ok = false;
                break;
            }
            if cmp_use_len < cmp_uses.len() {
                cmp_uses[cmp_use_len] = op.reg;
                cmp_use_len += 1;
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        for mid in (cmp_rel + 1)..(len - 1) {
            let m = &func.insts[start + mid];
            if !m.preserves_flags() || reads_flags_minst(m) {
                ok = false;
                break;
            }
            if cmp_reads_mem && classify_mem_write(m, None, &[]) != MemWriteKind::None {
                ok = false;
                break;
            }
            ps.ops.clear();
            m.collect_operands(&mut ps.ops);
            for &op in &ps.ops {
                if op.kind != OperandKind::Use && cmp_uses[..cmp_use_len].contains(&op.reg) {
                    ok = false;
                    break;
                }
            }
            if !ok {
                break;
            }
        }
        if ok {
            func.insts[start + cmp_rel..start + len - 1].rotate_left(1);
        }
    }
}

fn resolve_backedge_edge(
    func: &MachFunction<MInst>,
    edge: nanorust_codegen::Edge,
    blk_idx: u32,
    hdr_of_blk: u32,
) -> Option<(u32, usize, usize)> {
    let target = edge.block;
    if target == blk_idx || target == hdr_of_blk {
        return Some((target, edge.args_start as usize, edge.args_end as usize));
    }
    let tb = func.blocks[target as usize];
    if tb.params_start == tb.params_end
        && tb.insts_end == tb.insts_start + 1
        && matches!(func.insts[tb.insts_start as usize], MInst::Jmp { .. })
        && tb.edges_end == tb.edges_start + 1
    {
        let e2 = func.edges[tb.edges_start as usize];
        if e2.block == blk_idx || e2.block == hdr_of_blk {
            return Some((e2.block, e2.args_start as usize, e2.args_end as usize));
        }
    }
    None
}

fn sink_backedge_iv_updates(func: &mut MachFunction<MInst>, ps: &mut PeepholeScratch) {
    if ps.block_loop_hdr.len() != func.blocks.len() {
        return;
    }
    let mut pairs: Vec<(nanorust_codegen::VReg, nanorust_codegen::VReg)> = Vec::new();
    for blk_idx in 0..func.blocks.len() {
        let hdr_of_blk = ps.block_loop_hdr[blk_idx];
        if hdr_of_blk == BLK_NONE {
            continue;
        }
        let blk = func.blocks[blk_idx];
        let start = blk.insts_start as usize;
        let end = blk.insts_end as usize;
        let len = end.saturating_sub(start);
        if !(3..=256).contains(&len) {
            continue;
        }
        pairs.clear();
        for &e in &func.edges[blk.edges_start as usize..blk.edges_end as usize] {
            let Some((target, a0, a1)) = resolve_backedge_edge(func, e, blk_idx as u32, hdr_of_blk) else {
                continue;
            };
            let tb = func.blocks[target as usize];
            let p_slice = &func.params[tb.params_start as usize..tb.params_end as usize];
            let a_slice = &func.edge_args[a0..a1];
            for (&iv, &iv_next) in p_slice.iter().zip(a_slice.iter()) {
                if iv != iv_next && func.vreg_classes[iv] == RegClass::Int {
                    pairs.push((iv, iv_next));
                }
            }
        }
        if pairs.is_empty() {
            continue;
        }
        let insert_pos = if len >= 2 && matches!(func.insts[end - 1], MInst::Jcc { .. }) && is_pure_flag_setter(&func.insts[end - 2]) {
            end - 2
        } else {
            end - 1
        };
        for &(iv, iv_next) in &pairs {
            let mut def_pos = None;
            let mut multiple_defs = false;
            for (off, inst) in func.insts[start..insert_pos].iter().enumerate() {
                let pos = start + off;
                let is_cand = matches!(
                    *inst,
                    MInst::Lea {
                        dst: Reg::Virtual(d),
                        src: Amode::Base {
                            base: Reg::Virtual(b),
                            ..
                        },
                    } | MInst::Lea32 {
                        dst: Reg::Virtual(d),
                        src: Amode::Base {
                            base: Reg::Virtual(b),
                            ..
                        },
                    } if d == iv_next && b == iv
                );
                if is_cand {
                    if def_pos.is_some() {
                        multiple_defs = true;
                        break;
                    }
                    def_pos = Some(pos);
                } else {
                    ps.ops.clear();
                    inst.collect_operands(&mut ps.ops);
                    if ps
                        .ops
                        .iter()
                        .any(|op| op.kind != OperandKind::Use && op.reg == Reg::Virtual(iv_next))
                    {
                        multiple_defs = true;
                        break;
                    }
                }
            }
            let Some(dp) = def_pos else { continue };
            if multiple_defs || dp + 1 >= insert_pos {
                continue;
            }
            let mut ok = true;
            let mut iv_used_after = false;
            for inst in &func.insts[(dp + 1)..insert_pos] {
                ps.ops.clear();
                inst.collect_operands(&mut ps.ops);
                for &op in &ps.ops {
                    if op.reg == Reg::Virtual(iv_next) {
                        ok = false;
                        break;
                    }
                    if op.reg == Reg::Virtual(iv) {
                        if op.kind != OperandKind::Use {
                            ok = false;
                            break;
                        }
                        iv_used_after = true;
                    }
                }
                if !ok {
                    break;
                }
            }
            if ok && iv_used_after {
                func.insts[dp..insert_pos].rotate_left(1);
            }
        }
    }
}

fn schedule_hot_loops(func: &mut MachFunction<MInst>, has_volatile: bool, float_regs: i32, ps: &mut PeepholeScratch) {
    let vreg_count = func.vreg_classes.len();
    if vreg_count == 0 || func.insts.len() < 8 || ps.block_loop_hdr.len() != func.blocks.len() {
        return;
    }
    ps.first_use_blk.clear();
    ps.first_use_blk.resize(vreg_count, BLK_NONE);
    ps.multi_blk.clear();
    ps.multi_blk.resize(vreg_count, 0);
    ps.def_block.clear();
    ps.def_block.resize(vreg_count, BLK_NONE);
    for (b_idx, blk) in func.blocks.iter().enumerate() {
        for &p in &func.params[blk.params_start as usize..blk.params_end as usize] {
            ps.def_block[p.index()] = b_idx as u32;
        }
    }
    for &a in &func.edge_args {
        ps.multi_blk[a.index()] = 1;
    }
    for (b_idx, blk) in func.blocks.iter().enumerate() {
        let b = b_idx as u32;
        for inst in &func.insts[blk.insts_start as usize..blk.insts_end as usize] {
            ps.ops.clear();
            inst.collect_operands(&mut ps.ops);
            for k in 0..ps.ops.len() {
                let op = ps.ops[k];
                if let Reg::Virtual(v) = op.reg {
                    let vi = v.index();
                    if op.kind != OperandKind::Use {
                        ps.def_block[vi] = b;
                    }
                    if op.kind != OperandKind::Def {
                        if ps.first_use_blk[vi] == BLK_NONE {
                            ps.first_use_blk[vi] = b;
                        } else if ps.first_use_blk[vi] != b {
                            ps.multi_blk[vi] = 1;
                        }
                    }
                }
            }
        }
    }
    if ps.rpo_pos.len() == func.blocks.len() {
        for vi in 0..vreg_count {
            if ps.multi_blk[vi] != 0 {
                continue;
            }
            let ub = ps.first_use_blk[vi];
            let db = ps.def_block[vi];
            if ub != BLK_NONE && db != BLK_NONE && db != ub {
                let hdr = ps.block_loop_hdr[ub as usize];
                if hdr != BLK_NONE && !mach_dominates(&ps.rpo_pos, &ps.idom, hdr, db) {
                    ps.multi_blk[vi] = 1;
                }
            }
        }
    }

    let mut edges_head: Vec<usize> = Vec::new();
    let mut edges_to: Vec<u16> = Vec::new();
    let mut edges_lat: Vec<u16> = Vec::new();
    let mut edges_next: Vec<usize> = Vec::new();
    let mut in_deg: Vec<u16> = Vec::new();
    let mut height: Vec<u16> = Vec::new();
    let mut ready_at: Vec<u16> = Vec::new();
    let mut ready: Vec<u16> = Vec::new();
    let mut scheduled: Vec<u16> = Vec::new();
    let mut lats: Vec<u16> = Vec::new();
    let mut inst_ops_start: Vec<usize> = Vec::new();
    let mut inst_ops: Vec<(u32, OperandKind)> = Vec::new();
    let mut last_def: Vec<u16> = Vec::new();
    let mut uses_since_def: Vec<Vec<u16>> = Vec::new();
    let mut vreg_local_id: Vec<u32> = vec![BLK_NONE; vreg_count];
    let mut local_vregs: Vec<u32> = Vec::new();
    let mut local_live_out: Vec<bool> = Vec::new();
    let mut local_is_float: Vec<bool> = Vec::new();
    let mut local_rem_uses: Vec<u16> = Vec::new();
    let mut orig_rem_uses: Vec<u16> = Vec::new();
    let mut tmp_insts: Vec<MInst> = Vec::new();
    let mut loads_since_store: Vec<u16> = Vec::new();
    let mut flag_uses: Vec<u16> = Vec::new();

    for blk_idx in 0..func.blocks.len() {
        if ps.block_loop_hdr[blk_idx] == BLK_NONE {
            continue;
        }
        let start = func.blocks[blk_idx].insts_start as usize;
        let end = func.blocks[blk_idx].insts_end as usize;
        let len = end.saturating_sub(start);
        if !(8..=160).contains(&len) {
            continue;
        }
        let mut r0 = 0usize;
        while r0 < len {
            while r0 < len && inst_is_sched_barrier(&func.insts[start + r0], &mut ps.ops) {
                r0 += 1;
            }
            let mut r1 = r0;
            while r1 < len && !inst_is_sched_barrier(&func.insts[start + r1], &mut ps.ops) {
                r1 += 1;
            }
            if r1 == len - 1
                && r1 > r0
                && matches!(func.insts[start + len - 1], MInst::Jcc { .. })
                && is_pure_flag_setter(&func.insts[start + r1 - 1])
            {
                r1 -= 1;
            }
            let n = r1.saturating_sub(r0);
            let next_r0 = if r1 < len { r1 + 1 } else { len };
            if !(6..=128).contains(&n) {
                r0 = next_r0;
                continue;
            }
            let mut has_interesting = false;
            lats.clear();
            inst_ops_start.clear();
            inst_ops.clear();
            local_vregs.clear();
            for u in 0..n {
                let inst = &func.insts[start + r0 + u];
                let l = inst_latency(inst);
                if l > 1 {
                    has_interesting = true;
                }
                lats.push(l);
                inst_ops_start.push(inst_ops.len());
                ps.ops.clear();
                inst.collect_operands(&mut ps.ops);
                for &op in &ps.ops {
                    if let Reg::Virtual(v) = op.reg {
                        let vi = v.index();
                        let lid = if vreg_local_id[vi] == BLK_NONE {
                            let id = local_vregs.len() as u32;
                            vreg_local_id[vi] = id;
                            local_vregs.push(vi as u32);
                            id
                        } else {
                            vreg_local_id[vi]
                        };
                        inst_ops.push((lid, op.kind));
                    }
                }
            }
            inst_ops_start.push(inst_ops.len());
            if !has_interesting {
                for &vi in &local_vregs {
                    vreg_local_id[vi as usize] = BLK_NONE;
                }
                r0 = next_r0;
                continue;
            }
            let nv = local_vregs.len();
            local_live_out.clear();
            local_is_float.clear();
            orig_rem_uses.clear();
            for &vi in &local_vregs {
                local_live_out.push(ps.multi_blk[vi as usize] != 0);
                local_is_float.push(func.vreg_classes[VReg(vi)] == RegClass::Float);
                orig_rem_uses.push(0);
            }
            for post in r1..len {
                ps.ops.clear();
                func.insts[start + post].collect_operands(&mut ps.ops);
                for &op in &ps.ops {
                    if let Reg::Virtual(v) = op.reg
                        && op.kind != OperandKind::Def
                    {
                        let lid = vreg_local_id[v.index()];
                        if lid != BLK_NONE {
                            local_live_out[lid as usize] = true;
                        }
                    }
                }
            }
            let mut seen_in_region: Vec<bool> = vec![false; nv];
            let mut live_in_region: Vec<bool> = vec![false; nv];
            for u in 0..n {
                let s0 = inst_ops_start[u];
                let s1 = inst_ops_start[u + 1];
                ps.seen_use.clear();
                for &(lid, kind) in &inst_ops[s0..s1] {
                    let li = lid as usize;
                    if !seen_in_region[li] {
                        seen_in_region[li] = true;
                        if kind != OperandKind::Def {
                            live_in_region[li] = true;
                        }
                    }
                    if kind != OperandKind::Def && !ps.seen_use.contains(&lid) {
                        ps.seen_use.push(lid);
                        orig_rem_uses[li] += 1;
                    }
                }
            }

            let mut init_live_gpr = 0i32;
            let mut init_live_ymm = 0i32;
            for lid in 0..nv {
                if live_in_region[lid] {
                    if local_is_float[lid] {
                        init_live_ymm += 1;
                    } else {
                        init_live_gpr += 1;
                    }
                }
            }

            local_rem_uses.clone_from(&orig_rem_uses);
            let mut sim_gpr = init_live_gpr;
            let mut sim_ymm = init_live_ymm;
            let mut orig_peak_gpr = sim_gpr;
            let mut orig_peak_ymm = sim_ymm;
            for u in 0..n {
                let s0 = inst_ops_start[u];
                let s1 = inst_ops_start[u + 1];
                let mut dg = 0i32;
                let mut dy = 0i32;
                let mut kg = 0i32;
                let mut ky = 0i32;
                ps.seen_use.clear();
                for &(lid, kind) in &inst_ops[s0..s1] {
                    if kind == OperandKind::Def {
                        if local_is_float[lid as usize] {
                            dy += 1;
                        } else {
                            dg += 1;
                        }
                    } else if !ps.seen_use.contains(&lid) {
                        ps.seen_use.push(lid);
                        let li = lid as usize;
                        local_rem_uses[li] = local_rem_uses[li].saturating_sub(1);
                        if local_rem_uses[li] == 0 && !local_live_out[li] && kind == OperandKind::Use {
                            if local_is_float[li] {
                                ky += 1;
                            } else {
                                kg += 1;
                            }
                        }
                    }
                }
                let step_g = sim_gpr + (dg - kg).max(0);
                let step_y = sim_ymm + (dy - ky).max(0);
                if step_g > orig_peak_gpr {
                    orig_peak_gpr = step_g;
                }
                if step_y > orig_peak_ymm {
                    orig_peak_ymm = step_y;
                }
                sim_gpr += dg - kg;
                sim_ymm += dy - ky;
            }

            edges_head.clear();
            edges_head.resize(n, usize::MAX);
            edges_to.clear();
            edges_lat.clear();
            edges_next.clear();
            in_deg.clear();
            in_deg.resize(n, 0);

            let add_edge = |u: u16,
                            v: u16,
                            lat: u16,
                            edges_head: &mut [usize],
                            edges_to: &mut Vec<u16>,
                            edges_lat: &mut Vec<u16>,
                            edges_next: &mut Vec<usize>,
                            in_deg: &mut [u16]| {
                if u == v {
                    return;
                }
                let mut e = edges_head[u as usize];
                while e != usize::MAX {
                    if edges_to[e] == v {
                        if lat > edges_lat[e] {
                            edges_lat[e] = lat;
                        }
                        return;
                    }
                    e = edges_next[e];
                }
                let idx = edges_to.len();
                edges_to.push(v);
                edges_lat.push(lat);
                edges_next.push(edges_head[u as usize]);
                edges_head[u as usize] = idx;
                in_deg[v as usize] += 1;
            };

            last_def.clear();
            last_def.resize(nv, u16::MAX);
            if uses_since_def.len() < nv {
                uses_since_def.resize_with(nv, Vec::new);
            }
            for vec in &mut uses_since_def[..nv] {
                vec.clear();
            }
            let mut flags_used = false;
            for u in 0..n {
                if reads_flags_minst(&func.insts[start + r0 + u]) {
                    flags_used = true;
                    break;
                }
            }
            if !flags_used {
                let mut after_reads = false;
                let mut killed = false;
                for post in r1..len {
                    let pi = &func.insts[start + post];
                    if reads_flags_minst(pi) {
                        after_reads = true;
                        break;
                    }
                    if !pi.preserves_flags() {
                        killed = true;
                        break;
                    }
                }
                if after_reads || !killed {
                    flags_used = true;
                }
            }
            let mut last_flag_def = u16::MAX;
            flag_uses.clear();
            let mut last_store = u16::MAX;
            let mut last_load = u16::MAX;
            loads_since_store.clear();

            for v_usize in 0..n {
                let v = v_usize as u16;
                let s0 = inst_ops_start[v_usize];
                let s1 = inst_ops_start[v_usize + 1];
                for &(lid, kind) in &inst_ops[s0..s1] {
                    if kind != OperandKind::Def {
                        let ld = last_def[lid as usize];
                        if ld != u16::MAX {
                            add_edge(
                                ld,
                                v,
                                lats[ld as usize],
                                &mut edges_head,
                                &mut edges_to,
                                &mut edges_lat,
                                &mut edges_next,
                                &mut in_deg,
                            );
                        }
                        uses_since_def[lid as usize].push(v);
                    }
                }
                for &(lid, kind) in &inst_ops[s0..s1] {
                    if kind != OperandKind::Use {
                        let ld = last_def[lid as usize];
                        if ld != u16::MAX {
                            add_edge(
                                ld,
                                v,
                                0,
                                &mut edges_head,
                                &mut edges_to,
                                &mut edges_lat,
                                &mut edges_next,
                                &mut in_deg,
                            );
                        }
                        for &u in &uses_since_def[lid as usize] {
                            add_edge(
                                u,
                                v,
                                0,
                                &mut edges_head,
                                &mut edges_to,
                                &mut edges_lat,
                                &mut edges_next,
                                &mut in_deg,
                            );
                        }
                        uses_since_def[lid as usize].clear();
                        last_def[lid as usize] = v;
                    }
                }
                let inst = &func.insts[start + r0 + v_usize];
                if flags_used {
                    if reads_flags_minst(inst) {
                        if last_flag_def != u16::MAX {
                            add_edge(
                                last_flag_def,
                                v,
                                lats[last_flag_def as usize],
                                &mut edges_head,
                                &mut edges_to,
                                &mut edges_lat,
                                &mut edges_next,
                                &mut in_deg,
                            );
                        }
                        flag_uses.push(v);
                    }
                    if !inst.preserves_flags() {
                        if last_flag_def != u16::MAX {
                            add_edge(
                                last_flag_def,
                                v,
                                0,
                                &mut edges_head,
                                &mut edges_to,
                                &mut edges_lat,
                                &mut edges_next,
                                &mut in_deg,
                            );
                        }
                        for &u in &flag_uses {
                            add_edge(
                                u,
                                v,
                                0,
                                &mut edges_head,
                                &mut edges_to,
                                &mut edges_lat,
                                &mut edges_next,
                                &mut in_deg,
                            );
                        }
                        flag_uses.clear();
                        last_flag_def = v;
                    }
                }
                let is_w = classify_mem_write(inst, None, &[]) != MemWriteKind::None;
                let is_r = inst_reads_memory(inst);
                if is_w {
                    if last_store != u16::MAX {
                        add_edge(
                            last_store,
                            v,
                            0,
                            &mut edges_head,
                            &mut edges_to,
                            &mut edges_lat,
                            &mut edges_next,
                            &mut in_deg,
                        );
                    }
                    for &u in &loads_since_store {
                        add_edge(
                            u,
                            v,
                            0,
                            &mut edges_head,
                            &mut edges_to,
                            &mut edges_lat,
                            &mut edges_next,
                            &mut in_deg,
                        );
                    }
                    loads_since_store.clear();
                    last_store = v;
                    last_load = v;
                } else if is_r {
                    if last_store != u16::MAX {
                        add_edge(
                            last_store,
                            v,
                            1,
                            &mut edges_head,
                            &mut edges_to,
                            &mut edges_lat,
                            &mut edges_next,
                            &mut in_deg,
                        );
                    }
                    if has_volatile && last_load != u16::MAX {
                        add_edge(
                            last_load,
                            v,
                            1,
                            &mut edges_head,
                            &mut edges_to,
                            &mut edges_lat,
                            &mut edges_next,
                            &mut in_deg,
                        );
                    }
                    loads_since_store.push(v);
                    last_load = v;
                }
            }

            {
                let blk_meta = func.blocks[blk_idx];
                let hdr_of_blk = ps.block_loop_hdr[blk_idx];
                for &e in &func.edges[blk_meta.edges_start as usize..blk_meta.edges_end as usize] {
                    let Some((target, a0, a1)) = resolve_backedge_edge(func, e, blk_idx as u32, hdr_of_blk) else {
                        continue;
                    };
                    let tb = func.blocks[target as usize];
                    let p_slice = &func.params[tb.params_start as usize..tb.params_end as usize];
                    let a_slice = &func.edge_args[a0..a1];
                    for (&iv, &iv_next) in p_slice.iter().zip(a_slice.iter()) {
                        if iv == iv_next || func.vreg_classes[iv] != RegClass::Int {
                            continue;
                        }
                        let iv_lid = vreg_local_id[iv.index()];
                        let next_lid = vreg_local_id[iv_next.index()];
                        if iv_lid == BLK_NONE || next_lid == BLK_NONE {
                            continue;
                        }
                        let next_def = last_def[next_lid as usize];
                        if next_def == u16::MAX || edges_head[next_def as usize] != usize::MAX {
                            continue;
                        }
                        for u in 0..n {
                            if u as u16 == next_def {
                                continue;
                            }
                            let s0 = inst_ops_start[u];
                            let s1 = inst_ops_start[u + 1];
                            if inst_ops[s0..s1].iter().any(|&(lid, _)| lid == iv_lid) {
                                add_edge(
                                    u as u16,
                                    next_def,
                                    0,
                                    &mut edges_head,
                                    &mut edges_to,
                                    &mut edges_lat,
                                    &mut edges_next,
                                    &mut in_deg,
                                );
                            }
                        }
                    }
                }
            }

            height.clear();
            height.resize(n, 0);
            for u in (0..n).rev() {
                let mut best = 0u16;
                let mut e = edges_head[u];
                while e != usize::MAX {
                    let to = edges_to[e] as usize;
                    let cand = edges_lat[e].saturating_add(height[to]);
                    if cand > best {
                        best = cand;
                    }
                    e = edges_next[e];
                }
                height[u] = best.max(lats[u]);
            }

            ready_at.clear();
            ready_at.resize(n, 0);
            ready.clear();
            for (u, &deg) in in_deg[..n].iter().enumerate() {
                if deg == 0 {
                    ready.push(u as u16);
                }
            }

            local_rem_uses.clone_from(&orig_rem_uses);
            let mut live_gpr = init_live_gpr;
            let mut live_ymm = init_live_ymm;
            let mut new_peak_gpr = live_gpr;
            let mut new_peak_ymm = live_ymm;
            let mut cur_cycle = 0u16;
            scheduled.clear();

            while !ready.is_empty() {
                let mut best_idx = 0usize;
                let mut best_key = (u8::MAX, u16::MAX, u8::MAX, u16::MAX, u16::MAX);
                for (ri, &u) in ready.iter().enumerate() {
                    let s0 = inst_ops_start[u as usize];
                    let s1 = inst_ops_start[u as usize + 1];
                    let mut dg = 0i32;
                    let mut dy = 0i32;
                    let mut kg = 0i32;
                    let mut ky = 0i32;
                    ps.seen_use.clear();
                    for &(lid, kind) in &inst_ops[s0..s1] {
                        let li = lid as usize;
                        if kind == OperandKind::Def {
                            if local_is_float[li] {
                                dy += 1;
                            } else {
                                dg += 1;
                            }
                        } else if !ps.seen_use.contains(&lid) {
                            ps.seen_use.push(lid);
                            if kind == OperandKind::Use && !local_live_out[li] && local_rem_uses[li] == 1 {
                                if local_is_float[li] {
                                    ky += 1;
                                } else {
                                    kg += 1;
                                }
                            }
                        }
                    }
                    let net_y = dy - ky;
                    let net_g = dg - kg;
                    let peak_y = live_ymm + (dy - ky).max(0);
                    let peak_g = live_gpr + (dg - kg).max(0);
                    let tier = if peak_y > float_regs || peak_g > 13 {
                        3u8
                    } else if live_ymm >= float_regs - 2 {
                        if net_y < 0 {
                            0u8
                        } else if net_y == 0 {
                            1u8
                        } else {
                            2u8
                        }
                    } else if live_gpr >= 12 {
                        if net_g < 0 {
                            0u8
                        } else if net_g == 0 {
                            1u8
                        } else {
                            2u8
                        }
                    } else {
                        0u8
                    };
                    let wait = ready_at[u as usize].saturating_sub(cur_cycle);
                    let load_prio = if inst_reads_memory(&func.insts[start + r0 + u as usize]) {
                        0u8
                    } else {
                        1u8
                    };
                    let key = (tier, wait, load_prio, u16::MAX - height[u as usize], u);
                    if key < best_key {
                        best_key = key;
                        best_idx = ri;
                    }
                }
                let u = ready.swap_remove(best_idx);
                scheduled.push(u);
                let issue = cur_cycle.max(ready_at[u as usize]);
                cur_cycle = issue.saturating_add(1);

                let s0 = inst_ops_start[u as usize];
                let s1 = inst_ops_start[u as usize + 1];
                let mut dg = 0i32;
                let mut dy = 0i32;
                let mut kg = 0i32;
                let mut ky = 0i32;
                ps.seen_use.clear();
                for &(lid, kind) in &inst_ops[s0..s1] {
                    let li = lid as usize;
                    if kind == OperandKind::Def {
                        if local_is_float[li] {
                            dy += 1;
                        } else {
                            dg += 1;
                        }
                    } else if !ps.seen_use.contains(&lid) {
                        ps.seen_use.push(lid);
                        local_rem_uses[li] = local_rem_uses[li].saturating_sub(1);
                        if local_rem_uses[li] == 0 && !local_live_out[li] && kind == OperandKind::Use {
                            if local_is_float[li] {
                                ky += 1;
                            } else {
                                kg += 1;
                            }
                        }
                    }
                }
                let step_g = live_gpr + (dg - kg).max(0);
                let step_y = live_ymm + (dy - ky).max(0);
                if step_g > new_peak_gpr {
                    new_peak_gpr = step_g;
                }
                if step_y > new_peak_ymm {
                    new_peak_ymm = step_y;
                }
                live_gpr += dg - kg;
                live_ymm += dy - ky;

                let mut e = edges_head[u as usize];
                while e != usize::MAX {
                    let v = edges_to[e] as usize;
                    let rdy = issue.saturating_add(edges_lat[e]);
                    if rdy > ready_at[v] {
                        ready_at[v] = rdy;
                    }
                    in_deg[v] -= 1;
                    if in_deg[v] == 0 {
                        ready.push(v as u16);
                    }
                    e = edges_next[e];
                }
            }

            let ymm_ok = new_peak_ymm <= orig_peak_ymm.max(float_regs) && (orig_peak_ymm <= float_regs || new_peak_ymm <= orig_peak_ymm);
            let gpr_ok = new_peak_gpr <= orig_peak_gpr.max(12) && (orig_peak_gpr <= 12 || new_peak_gpr <= orig_peak_gpr);
            let changed = scheduled.len() == n && scheduled.iter().enumerate().any(|(i, &u)| u as usize != i);
            if changed && ymm_ok && gpr_ok {
                tmp_insts.clear();
                for &u in &scheduled {
                    tmp_insts.push(func.insts[start + r0 + u as usize]);
                }
                func.insts[start + r0..start + r1].copy_from_slice(&tmp_insts);
            }

            for &vi in &local_vregs {
                vreg_local_id[vi as usize] = BLK_NONE;
            }
            r0 = next_r0;
        }
    }
}

fn insert_streaming_ymm_prefetches(func: &mut MachFunction<MInst>, ps: &mut PeepholeScratch) {
    if ps.block_loop_hdr.len() != func.blocks.len() {
        return;
    }
    let mut insertions: Vec<(usize, Vec<MInst>)> = Vec::new();
    for blk_idx in 0..func.blocks.len() {
        if ps.block_loop_hdr[blk_idx] != blk_idx as u32 {
            continue;
        }
        let start = func.blocks[blk_idx].insts_start as usize;
        let end = func.blocks[blk_idx].insts_end as usize;
        if end.saturating_sub(start) < 12 || end.saturating_sub(start) > 128 {
            continue;
        }
        let mut ymm_loads = 0usize;
        let mut ymm_stores = 0usize;
        let mut first_load_pos: Option<usize> = None;
        let mut load_streams: Vec<(nanorust_codegen::VReg, Option<(nanorust_codegen::VReg, crate::inst::Scale)>)> = Vec::new();
        let mut store_bases: Vec<nanorust_codegen::VReg> = Vec::new();
        let mut strided: Vec<nanorust_codegen::VReg> = Vec::new();

        for (offset, inst) in func.insts[start..end].iter().enumerate() {
            let pos = start + offset;
            match *inst {
                MInst::VexLoadDquYmm { src, .. } | MInst::VexPackedRM { wide: true, src2: src, .. } => {
                    ymm_loads += 1;
                    if first_load_pos.is_none() {
                        first_load_pos = Some(pos);
                    }
                    if let crate::minst::Amode::Base {
                        base: Reg::Virtual(b),
                        index,
                        ..
                    } = src
                    {
                        let idx_pair = match index {
                            None => Some(None),
                            Some((Reg::Virtual(i), sc)) => Some(Some((i, sc))),
                            _ => None,
                        };
                        if let Some(ip) = idx_pair
                            && !load_streams.contains(&(b, ip))
                        {
                            load_streams.push((b, ip));
                        }
                    }
                }
                MInst::VexStoreDquYmm { dst, .. } => {
                    ymm_stores += 1;
                    if let crate::minst::Amode::Base { base: Reg::Virtual(b), .. } = dst
                        && !store_bases.contains(&b)
                    {
                        store_bases.push(b);
                    }
                }
                MInst::AluImm {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: Reg::Virtual(v),
                    imm,
                } if imm >= 128 && !strided.contains(&v) => {
                    strided.push(v);
                }
                MInst::Lea {
                    src:
                        crate::minst::Amode::Base {
                            base: Reg::Virtual(v),
                            index: None,
                            disp,
                        },
                    ..
                } if disp >= 128 && !strided.contains(&v) => {
                    strided.push(v);
                }
                _ => {}
            }
        }
        if ymm_loads < 4 || ymm_stores < 4 {
            continue;
        }
        let Some(ins_pos) = first_load_pos else {
            continue;
        };
        let mut pref: Vec<MInst> = Vec::new();
        let mut pref_streams: Vec<(nanorust_codegen::VReg, Option<(nanorust_codegen::VReg, crate::inst::Scale)>)> = Vec::new();
        for &(b, idx) in &load_streams {
            if store_bases.contains(&b) {
                continue;
            }
            let ok = match idx {
                None => strided.contains(&b),
                Some((iv, crate::inst::Scale::S1)) => strided.contains(&iv),
                _ => false,
            };
            if ok && !pref_streams.contains(&(b, idx)) {
                pref_streams.push((b, idx));
                if pref_streams.len() >= 2 {
                    break;
                }
            }
        }
        for inst in &func.insts[start..end] {
            if let MInst::VexStoreDquYmm {
                dst:
                    crate::minst::Amode::Base {
                        base: Reg::Virtual(b),
                        index,
                        ..
                    },
                ..
            } = *inst
            {
                let idx_pair = match index {
                    None => Some(None),
                    Some((Reg::Virtual(i), crate::inst::Scale::S1)) => Some(Some((i, crate::inst::Scale::S1))),
                    _ => None,
                };
                if let Some(ip) = idx_pair {
                    let ok = match ip {
                        None => strided.contains(&b),
                        Some((iv, _)) => strided.contains(&iv),
                    };
                    if ok && !pref_streams.contains(&(b, ip)) {
                        pref_streams.push((b, ip));
                        break;
                    }
                }
            }
        }
        for &(b, idx) in &pref_streams {
            let amode_idx = idx.map(|(i, sc)| (Reg::Virtual(i), sc));
            pref.push(MInst::PrefetchT0 {
                src: crate::minst::Amode::Base {
                    base: Reg::Virtual(b),
                    index: amode_idx,
                    disp: 0x400,
                },
            });
            pref.push(MInst::PrefetchT0 {
                src: crate::minst::Amode::Base {
                    base: Reg::Virtual(b),
                    index: amode_idx,
                    disp: 0x440,
                },
            });
        }
        if !pref.is_empty() {
            insertions.push((ins_pos, pref));
        }
    }
    if insertions.is_empty() {
        return;
    }
    let extra: usize = insertions.iter().map(|(_, v)| v.len()).sum();
    let mut new_insts = Vec::with_capacity(func.insts.len() + extra);
    let mut ins_i = 0usize;
    for blk in &mut func.blocks {
        let old_start = blk.insts_start as usize;
        let old_end = blk.insts_end as usize;
        blk.insts_start = new_insts.len() as u32;
        for (offset, &inst) in func.insts[old_start..old_end].iter().enumerate() {
            let pos = old_start + offset;
            if ins_i < insertions.len() && insertions[ins_i].0 == pos {
                new_insts.extend_from_slice(&insertions[ins_i].1);
                ins_i += 1;
            }
            new_insts.push(inst);
        }
        blk.insts_end = new_insts.len() as u32;
    }
    func.insts = new_insts;
}

fn written_registers(func: &MachFunction<MInst>, allocation: &Allocation, env: &MachineEnv) -> PRegSet {
    let mut writes = PRegSet::EMPTY;
    for (index, inst) in func.insts.iter().enumerate() {
        if allocation.is_remat_dead(index as u32) {
            continue;
        }
        let pregs = allocation.inst_pregs(index as u32);
        if let MInst::Copy { .. } = inst
            && pregs.len() == 2
            && pregs[0] == pregs[1]
        {
            continue;
        }
        let mut cursor = 0usize;
        let mut copy = *inst;
        copy.visit(&mut |_, kind| {
            if kind != nanorust_codegen::OperandKind::Use {
                writes.insert(pregs[cursor]);
            }
            cursor += 1;
        });
        for preg in inst.clobbers().iter() {
            writes.insert(preg);
        }
    }
    let edits = &allocation.edits;
    let mut ei = 0usize;
    while ei < edits.len() {
        let inst = edits[ei].inst;
        let mut end = ei + 1;
        while end < edits.len() && edits[end].inst == inst {
            end += 1;
        }
        let slice = &edits[ei..end];
        let is_branch = matches!(func.insts[inst as usize], MInst::Jmp { .. } | MInst::Jcc { .. });
        let mut k = 0usize;
        while k < slice.len() {
            let e0 = slice[k];
            if is_branch
                && !e0.after
                && e0.stage == nanorust_codegen::regalloc::EDIT_STAGE_EDGE
                && e0.class == RegClass::Int
                && let (nanorust_codegen::Location::Reg(a_p), nanorust_codegen::Location::Reg(tmp_p)) = (e0.from, e0.to)
                && a_p != tmp_p
                && let Some(j1) = ((k + 1)..slice.len()).find(|&j| !slice[j].after)
                && let Some(j2) = ((j1 + 1)..slice.len()).find(|&j| !slice[j].after)
                && slice[j1].stage == nanorust_codegen::regalloc::EDIT_STAGE_EDGE
                && slice[j2].stage == nanorust_codegen::regalloc::EDIT_STAGE_EDGE
                && slice[j1].class == RegClass::Int
                && slice[j2].class == RegClass::Int
                && let (nanorust_codegen::Location::Reg(b_p), nanorust_codegen::Location::Reg(a2_p)) = (slice[j1].from, slice[j1].to)
                && let (nanorust_codegen::Location::Reg(tmp2_p), nanorust_codegen::Location::Reg(b2_p)) = (slice[j2].from, slice[j2].to)
                && a2_p == a_p
                && tmp2_p == tmp_p
                && b2_p == b_p
                && b_p != a_p
                && b_p != tmp_p
                && !allocation.inst_pregs(inst).contains(&tmp_p)
                && !slice[(j2 + 1)..]
                    .iter()
                    .any(|e| !e.after && e.from == nanorust_codegen::Location::Reg(tmp_p))
            {
                writes.insert(a_p);
                writes.insert(b_p);
                for mid in &slice[(k + 1)..j2] {
                    if mid.after
                        && let nanorust_codegen::Location::Reg(preg) = mid.to
                    {
                        writes.insert(preg);
                    }
                }
                k = j2 + 1;
                continue;
            }
            if let nanorust_codegen::Location::Reg(preg) = e0.to {
                writes.insert(preg);
            }
            k += 1;
        }
        ei = end;
    }
    for preg in env.scratch.into_iter().flatten() {
        writes.insert(preg);
    }
    writes
}

const SCRATCH_POOL_CAP_MAX: usize = 4;

struct CompilerSlabs {
    scratch: LowerScratch,
    emit_scratch: EmitScratch,
    peephole_scratch: PeepholeScratch,
    env: MachineEnv,
    env_frameless: MachineEnv,
    env_zmm32: MachineEnv,
    env_zmm32_frameless: MachineEnv,
    local_env: MachineEnv,
    local_env_frameless: MachineEnv,
    allocator: Allocator,
    local_allocator: LocalAllocator,
    allocation: Allocation,
    encoder: Encoder,
    frame: Frame,
}

impl CompilerSlabs {
    fn new() -> CompilerSlabs {
        CompilerSlabs {
            scratch: LowerScratch::default(),
            emit_scratch: EmitScratch::default(),
            peephole_scratch: PeepholeScratch::default(),
            env: machine_env(),
            env_frameless: frameless_env(),
            env_zmm32: machine_env_zmm32(),
            env_zmm32_frameless: frameless_env_zmm32(),
            local_env: local_machine_env(),
            local_env_frameless: local_frameless_env(),
            allocator: Allocator::new(),
            local_allocator: LocalAllocator::new(),
            allocation: Allocation::default(),
            encoder: Encoder::new(),
            frame: Frame::default(),
        }
    }
}

thread_local! {
    static SLAB_POOL: std::cell::RefCell<Vec<CompilerSlabs>> = const { std::cell::RefCell::new(Vec::new()) };
    static LOWER_POOL: std::cell::RefCell<Vec<LowerScratch>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub struct Compiler {
    pub local: bool,
    pub stencil_writes: PRegSet,
    slabs: Option<CompilerSlabs>,
}

impl Drop for Compiler {
    fn drop(&mut self) {
        if let Some(slabs) = self.slabs.take() {
            let _ = SLAB_POOL.try_with(|pool| {
                if let Ok(mut p) = pool.try_borrow_mut()
                    && p.len() < SCRATCH_POOL_CAP_MAX
                {
                    p.push(slabs);
                }
            });
        }
    }
}

impl Default for Compiler {
    fn default() -> Self {
        Compiler::new()
    }
}

impl Compiler {
    pub fn new() -> Compiler {
        let slabs = SLAB_POOL
            .try_with(|pool| pool.try_borrow_mut().ok().and_then(|mut p| p.pop()))
            .ok()
            .flatten()
            .unwrap_or_else(CompilerSlabs::new);
        Compiler {
            local: false,
            stencil_writes: PRegSet::EMPTY,
            slabs: Some(slabs),
        }
    }

    pub fn lower(&self, module: &Module, func: FuncId) -> Lowered<LoweredFunction> {
        let mut scratch = LOWER_POOL
            .try_with(|pool| pool.try_borrow_mut().ok().and_then(|mut p| p.pop()))
            .ok()
            .flatten()
            .unwrap_or_default();
        let result = Lower::new(module, func, &mut scratch, false).and_then(Lower::lower_function);
        let _ = LOWER_POOL.try_with(|pool| {
            if let Ok(mut p) = pool.try_borrow_mut()
                && p.len() < SCRATCH_POOL_CAP_MAX
            {
                p.push(scratch);
            }
        });
        result
    }

    pub fn compile_function(&mut self, module: &Module, func: FuncId) -> Lowered<CompiledCode> {
        self.compile_function_observed(module, func, &mut |_| {})
    }

    pub fn compile_function_observed(&mut self, module: &Module, func: FuncId, observe: &mut dyn FnMut(Phase)) -> Lowered<CompiledCode> {
        self.compile_inner(module, func, observe, None)
    }

    pub fn compile_stencil(&mut self, module: &Module, func: FuncId, slot_markers: &[u32]) -> Lowered<CompiledCode> {
        let rewire = StencilRewire {
            inputs: Vec::new(),
            outputs: Vec::new(),
            scratch: None,
        };
        self.compile_inner(module, func, &mut |_| {}, Some((slot_markers, &rewire)))
    }

    pub fn compile_stencil_rewired(
        &mut self,
        module: &Module,
        func: FuncId,
        slot_markers: &[u32],
        rewire: &StencilRewire,
    ) -> Lowered<CompiledCode> {
        self.compile_inner(module, func, &mut |_| {}, Some((slot_markers, rewire)))
    }

    fn compile_inner(
        &mut self,
        module: &Module,
        func: FuncId,
        observe: &mut dyn FnMut(Phase),
        stencil: Option<(&[u32], &StencilRewire)>,
    ) -> Lowered<CompiledCode> {
        let slot_markers = stencil.map(|(markers, _)| markers);
        let use_local = self.local && stencil.is_none();
        let s = self.slabs.as_mut().expect("compiler slabs");
        s.scratch.allow_tail_calls = stencil.is_none();
        let fast_lower = use_local;
        let mut lowered = Lower::new(module, func, &mut s.scratch, fast_lower)?.lower_function()?;
        observe(Phase::Lowered);
        let mut stencil_env: Option<MachineEnv> = None;
        if let Some((_, rewire)) = stencil {
            rewire_stencil(&mut lowered.func, module, func, rewire)?;
            if let Some(scratch) = rewire.scratch {
                let pinned: Vec<PReg> = rewire.inputs.iter().chain(rewire.outputs.iter()).copied().collect();
                let mut ints: Vec<PReg> = ALLOCATABLE_GPRS
                    .iter()
                    .map(|gpr| gpr_preg(*gpr))
                    .filter(|preg| scratch.contains(*preg))
                    .collect();
                ints.sort_by_key(|preg| pinned.contains(preg));
                let floats: Vec<PReg> = (0..XMM_COUNT).map(xmm_preg).filter(|preg| scratch.contains(*preg)).collect();
                let uses_floats = lowered.func.vreg_classes.raw.contains(&RegClass::Float);
                if uses_floats && floats.len() < STENCIL_FLOAT_REGISTERS_MIN {
                    return unsupported("a pinned float stencil needs STENCIL_FLOAT_REGISTERS_MIN allowed vector registers");
                }
                if ints.len() < STENCIL_REGISTERS_MIN {
                    return unsupported("a pinned stencil needs at least STENCIL_REGISTERS_MIN allowed general registers");
                }
                stencil_env = Some(MachineEnv {
                    order: [ints, floats],
                    scratch: s.env.scratch,
                });
            }
        }
        let mut realigned = lowered.outgoing_align > STACK_ALIGN_BYTES;
        for &(_, align) in &lowered.slots {
            if align > STACK_ALIGN_BYTES {
                realigned = true;
            }
        }
        if !use_local {
            peephole_minst(&mut lowered.func, &mut s.peephole_scratch);
            eliminate_redundant_zext(&mut lowered.func, &mut s.peephole_scratch);
            propagate_ssa_copies(&mut lowered.func, &mut s.peephole_scratch);
            if stencil.is_none() {
                eliminate_dead_sret_stores(
                    &mut lowered.func,
                    &lowered.tables,
                    lowered.param_sret,
                    lowered.has_landing_pads,
                    &mut s.peephole_scratch,
                );
                if hoist_loop_invariants(
                    &mut lowered.func,
                    &lowered.tables,
                    &lowered.param_noalias,
                    lowered.param_sret,
                    lowered.has_volatile,
                    &mut s.peephole_scratch,
                ) {
                    propagate_ssa_copies(&mut lowered.func, &mut s.peephole_scratch);
                }
                mark_simd_slow_paths_cold(&mut lowered.func, &mut s.peephole_scratch);
                sink_loop_exit_defs(&mut lowered.func, &mut lowered.cold_blocks, &mut s.peephole_scratch);
                let zmm32_sched = can_use_32_zmm(&lowered.func, module.func(func).target_features);
                let float_regs = if zmm32_sched { 32u32 } else { 16u32 };
                schedule_ymm_pressure(&mut lowered.func, float_regs, &mut s.peephole_scratch);
                sink_backedge_iv_updates(&mut lowered.func, &mut s.peephole_scratch);
                preserve_jcc_macro_fusion(&mut lowered.func, &mut s.peephole_scratch);
                schedule_hot_loops(&mut lowered.func, lowered.has_volatile, float_regs as i32, &mut s.peephole_scratch);
                preserve_jcc_macro_fusion(&mut lowered.func, &mut s.peephole_scratch);
                insert_streaming_ymm_prefetches(&mut lowered.func, &mut s.peephole_scratch);
            }
        }
        let use_zmm32 = !use_local && stencil.is_none() && can_use_32_zmm(&lowered.func, module.func(func).target_features);
        let reserve_rbp = realigned && !nanorust_sim_core::armed(nanorust_sim_core::Canary::X86RbpUnderFramePointer);
        let env = if reserve_rbp {
            if use_local {
                &s.local_env
            } else if use_zmm32 {
                &s.env_zmm32
            } else {
                &s.env
            }
        } else if use_local {
            &s.local_env_frameless
        } else if use_zmm32 {
            &s.env_zmm32_frameless
        } else {
            &s.env_frameless
        };
        let env = stencil_env.as_ref().unwrap_or(env);
        if use_local {
            s.local_allocator.allocate(&lowered.func, env, &mut s.allocation);
        } else {
            s.allocator.allocate(&lowered.func, env, &mut s.allocation);
        }
        if stencil.is_some() {
            self.stencil_writes = written_registers(&lowered.func, &s.allocation, env);
        }
        observe(Phase::Allocated);
        let func_sig = &module.func(func).sig;
        let func_csr = callee_saved_for(func_sig);
        let mut used = s.allocation.used;
        if func_sig.call_conv == CallConv::PreserveMost {
            for &number in func_csr {
                if !CALLEE_SAVED_GPRS.contains(&number) {
                    used.insert(gpr_preg(Gpr::from_number(number)));
                }
            }
        }
        let leaf = !lowered
            .func
            .insts
            .iter()
            .any(|inst| matches!(inst, MInst::Call { .. } | MInst::TlsGetAddr { .. }));
        let has_avx512 = crate::lower::has_avx512(module.func(func).target_features);
        let (xmm_spills, all_spills_in_xmm) =
            compute_leaf_xmm_spills(&lowered.func, &s.allocation, slot_markers.is_some() || use_local, has_avx512);
        s.emit_scratch.xmm_spills = xmm_spills;
        let frame_spill_slots = if all_spills_in_xmm { 0 } else { s.allocation.spill_slots };
        if !s.frame.layout_for_func(
            &lowered.slots,
            frame_spill_slots,
            &s.allocation.edits,
            &lowered.func.insts,
            lowered.outgoing_bytes,
            lowered.outgoing_align,
            s.allocation.used,
            leaf,
            slot_markers.is_some(),
            use_local,
            func_csr,
            &mut s.emit_scratch,
        ) {
            s.scratch.reclaim(lowered);
            return unsupported("stack frame larger than FRAME_BYTES_MAX");
        }
        s.frame.preserve_none = module.func(func).sig.call_conv == nanorust_ir::CallConv::PreserveNone;
        if let Some(markers) = slot_markers {
            if !lowered.constants.is_empty() || !lowered.constants256.is_empty() || !lowered.byte_luts.is_empty() {
                s.scratch.reclaim(lowered);
                return unsupported("stencil needs a vector constant pool");
            }
            if s.allocation.spill_slots > 0 || !s.frame.saved.is_empty() || lowered.outgoing_bytes > 0 || s.frame.frame_pointer {
                s.scratch.reclaim(lowered);
                return unsupported("stencil needs spill slots, callee-saved registers or stack arguments");
            }
            assert!(markers.len() == s.frame.slot_offsets.len(), "one marker per stencil slot");
            s.frame.slot_offsets.copy_from_slice(markers);
            s.frame.frame_bytes = 0;
        }
        s.emit_scratch.stencil = slot_markers.is_some();
        s.emit_scratch.fold_spills = !use_local && slot_markers.is_none();
        s.emit_scratch.fast = use_local;
        s.encoder.clear();
        s.encoder.fast = use_local && slot_markers.is_none();
        s.encoder.reserve_bytes(
            lowered
                .func
                .insts
                .len()
                .saturating_mul(6)
                .saturating_add(s.allocation.edits.len().saturating_mul(5)),
        );
        let cfi_cap = if slot_markers.is_none() && (s.frame.frame_pointer || s.frame.frame_bytes > 0 || !s.frame.saved.is_empty()) {
            3 + s.frame.saved.len() * 2
        } else {
            0
        };
        let mut cfi = Vec::with_capacity(cfi_cap);
        emit_function(&lowered, &s.allocation, &s.frame, &mut s.encoder, &mut cfi, &mut s.emit_scratch);
        let enc_result = if s.encoder.fast {
            s.encoder.finish_fast()
        } else if use_local {
            s.encoder.finish()
        } else {
            s.encoder.finish_optimized()
        };
        if enc_result.is_err() {
            s.scratch.reclaim(lowered);
            return unsupported("function code larger than CODE_BYTES_MAX");
        }
        for entry in &mut cfi {
            entry.0 = s.encoder.final_offset_end(entry.0);
        }
        let mut call_sites: Vec<CallSite> = Vec::new();
        let mut any_landing_pad = false;
        if lowered.has_landing_pads && s.emit_scratch.calls.iter().any(|&(_, _, pad)| pad != LANDING_PAD_NONE) {
            call_sites.reserve(s.emit_scratch.calls.len());
            for &(start, end, pad) in &s.emit_scratch.calls {
                let start = s.encoder.final_offset(start);
                let end = s.encoder.final_offset_end(end);
                let landing_pad = if pad == LANDING_PAD_NONE {
                    None
                } else {
                    any_landing_pad = true;
                    let resolved = s.emit_scratch.forward_of(pad);
                    Some(s.encoder.label_offset(Label(resolved)))
                };
                let action = if landing_pad.is_none() {
                    Action::Cleanup
                } else if lowered.catch_pads.binary_search(&pad).is_ok() {
                    Action::CatchAll
                } else {
                    Action::Cleanup
                };
                if let Some(last) = call_sites.last_mut()
                    && last.landing_pad == landing_pad
                    && last.action == action
                    && start >= last.start + last.length
                {
                    last.length = end - last.start;
                    continue;
                }
                call_sites.push(CallSite {
                    start,
                    length: end - start,
                    landing_pad,
                    action,
                });
            }
            if !any_landing_pad {
                call_sites.clear();
            }
        }
        let relocs = s
            .encoder
            .relocs
            .iter()
            .map(|reloc| CodeReloc {
                offset: reloc.offset,
                kind: reloc.kind,
                target: lowered.symbols[reloc.symbol],
                addend: reloc.addend,
            })
            .collect();
        let personality = any_landing_pad;
        s.scratch.reclaim(lowered);
        let align = if s.emit_scratch.has_32b_align { 32 } else { FUNCTION_ALIGN_BYTES };
        Ok(CompiledCode {
            code: s.encoder.bytes.clone(),
            align,
            relocs,
            cfi,
            call_sites,
            personality: if personality {
                Some(RelocTarget::Extern(PERSONALITY))
            } else {
                None
            },
        })
    }
}

pub fn object_reloc_kind(kind: RelocKind) -> nanorust_object::RelocKind {
    match kind {
        RelocKind::Pc32 => nanorust_object::RelocKind::Pc32,
        RelocKind::Plt32 => nanorust_object::RelocKind::X86Plt32,
        RelocKind::GotPcRel => nanorust_object::RelocKind::X86GotPcRel,
        RelocKind::GotPcRelX => nanorust_object::RelocKind::X86GotPcRelX,
        RelocKind::RexGotPcRelX => nanorust_object::RelocKind::X86RexGotPcRelX,
        RelocKind::TlsGd => nanorust_object::RelocKind::X86TlsGd,
    }
}

thread_local! {
    static COMPILER: std::cell::RefCell<Compiler> = std::cell::RefCell::new(Compiler::new());
}

pub fn compile_function(module: &Module, func: FuncId) -> Lowered<CompiledCode> {
    COMPILER.with(|compiler| compiler.borrow_mut().compile_function(module, func))
}
