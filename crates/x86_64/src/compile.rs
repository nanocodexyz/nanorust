use crate::emit::{EmitScratch, Frame, STACK_ALIGN_BYTES, emit_function};
use crate::encode::{Encoder, RelocKind};
use crate::inst::Label;
use crate::lower::{
    ArgLoc, Lower, LowerScratch, Lowered, LoweredFunction, RelocTarget, XMM_COUNT, callee_saved_for, classify_params, classify_returns,
    unsupported,
};
use crate::minst::{LANDING_PAD_NONE, MInst};
use crate::minst::{gpr_preg, xmm_preg};
use crate::regs::Gpr;
use nanorust_abi::x86_64::CALLEE_SAVED_GPRS;
use nanorust_codegen::{Allocation, Allocator, LocalAllocator, MachFunction, MachInst, MachineEnv, PReg, PRegSet, Reg, RegClass};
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
        for index in 0..func.insts.len() {
            if let MInst::Ret { uses } = &mut func.insts[index] {
                let mut renamed = PRegSet::EMPTY;
                for preg in uses.iter() {
                    let target = back.iter().find(|(from, _)| *from == preg).map_or(preg, |(_, pin)| *pin);
                    renamed.insert(target);
                }
                *uses = renamed;
                let mut at = index;
                while at > 0 {
                    at -= 1;
                    let MInst::Copy { dst, .. } = &mut func.insts[at] else {
                        break;
                    };
                    if let Reg::Physical(preg) = *dst
                        && let Some(&(_, pin)) = back.iter().find(|(from, _)| *from == preg)
                    {
                        *dst = Reg::Physical(pin);
                    }
                }
            }
        }
    }
    Ok(())
}

fn written_registers(func: &MachFunction<MInst>, allocation: &Allocation, env: &MachineEnv) -> PRegSet {
    let mut writes = PRegSet::EMPTY;
    for (index, inst) in func.insts.iter().enumerate() {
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
    for edit in &allocation.edits {
        if let nanorust_codegen::Location::Reg(preg) = edit.to {
            writes.insert(preg);
        }
    }
    for preg in env.scratch.into_iter().flatten() {
        writes.insert(preg);
    }
    writes
}

pub struct Compiler {
    pub local: bool,
    pub stencil_writes: PRegSet,
    scratch: LowerScratch,
    emit_scratch: EmitScratch,
    env: MachineEnv,
    env_frameless: MachineEnv,
    local_env: MachineEnv,
    local_env_frameless: MachineEnv,
    allocator: Allocator,
    local_allocator: LocalAllocator,
    allocation: Allocation,
    encoder: Encoder,
    frame: Frame,
}

impl Default for Compiler {
    fn default() -> Self {
        Compiler::new()
    }
}

impl Compiler {
    pub fn new() -> Compiler {
        Compiler {
            local: false,
            stencil_writes: PRegSet::EMPTY,
            scratch: LowerScratch::default(),
            emit_scratch: EmitScratch::default(),
            env: machine_env(),
            env_frameless: frameless_env(),
            local_env: local_machine_env(),
            local_env_frameless: local_frameless_env(),
            allocator: Allocator::new(),
            local_allocator: LocalAllocator::new(),
            allocation: Allocation::default(),
            encoder: Encoder::new(),
            frame: Frame::default(),
        }
    }

    pub fn lower(&self, module: &Module, func: FuncId) -> Lowered<LoweredFunction> {
        let mut scratch = LowerScratch::default();
        Lower::new(module, func, &mut scratch, false)?.lower_function()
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
        self.scratch.allow_tail_calls = stencil.is_none();
        let fast_lower = self.local && stencil.is_none();
        let mut lowered = Lower::new(module, func, &mut self.scratch, fast_lower)?.lower_function()?;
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
                let uses_floats = lowered.func.vreg_classes.contains(&RegClass::Float);
                if uses_floats && floats.len() < STENCIL_FLOAT_REGISTERS_MIN {
                    return unsupported("a pinned float stencil needs STENCIL_FLOAT_REGISTERS_MIN allowed vector registers");
                }
                if ints.len() < STENCIL_REGISTERS_MIN {
                    return unsupported("a pinned stencil needs at least STENCIL_REGISTERS_MIN allowed general registers");
                }
                stencil_env = Some(MachineEnv {
                    order: [ints, floats],
                    scratch: self.env.scratch,
                });
            }
        }
        let mut realigned = lowered.outgoing_align > STACK_ALIGN_BYTES;
        for &(_, align) in &lowered.slots {
            if align > STACK_ALIGN_BYTES {
                realigned = true;
            }
        }
        let use_local = self.local && stencil.is_none();
        let reserve_rbp = realigned && !nanorust_sim_core::armed(nanorust_sim_core::Canary::X86RbpUnderFramePointer);
        let env = if reserve_rbp {
            if use_local { &self.local_env } else { &self.env }
        } else if use_local {
            &self.local_env_frameless
        } else {
            &self.env_frameless
        };
        let env = stencil_env.as_ref().unwrap_or(env);
        if use_local {
            self.local_allocator.allocate(&lowered.func, env, &mut self.allocation);
        } else {
            self.allocator.allocate(&lowered.func, env, &mut self.allocation);
        }
        if stencil.is_some() {
            self.stencil_writes = written_registers(&lowered.func, &self.allocation, env);
        }
        observe(Phase::Allocated);
        let func_sig = &module.func(func).sig;
        let func_csr = callee_saved_for(func_sig);
        let mut used = self.allocation.used;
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
        if !self.frame.layout_for_func(
            &lowered.slots,
            self.allocation.spill_slots,
            &self.allocation.edits,
            &lowered.func.insts,
            lowered.outgoing_bytes,
            lowered.outgoing_align,
            used,
            leaf,
            slot_markers.is_some(),
            use_local,
            func_csr,
            &mut self.emit_scratch,
        ) {
            self.scratch.reclaim(lowered);
            return unsupported("stack frame larger than FRAME_BYTES_MAX");
        }
        self.frame.preserve_none = module.func(func).sig.call_conv == nanorust_ir::CallConv::PreserveNone;
        if let Some(markers) = slot_markers {
            if !lowered.constants.is_empty() {
                self.scratch.reclaim(lowered);
                return unsupported("stencil needs a vector constant pool");
            }
            if self.allocation.spill_slots > 0 || !self.frame.saved.is_empty() || lowered.outgoing_bytes > 0 || self.frame.frame_pointer {
                self.scratch.reclaim(lowered);
                return unsupported("stencil needs spill slots, callee-saved registers or stack arguments");
            }
            assert!(markers.len() == self.frame.slot_offsets.len(), "one marker per stencil slot");
            self.frame.slot_offsets.copy_from_slice(markers);
            self.frame.frame_bytes = 0;
        }
        self.emit_scratch.stencil = slot_markers.is_some();
        self.emit_scratch.fold_spills = !use_local && slot_markers.is_none();
        self.emit_scratch.fast = use_local;
        self.encoder.clear();
        self.encoder.fast = use_local && slot_markers.is_none();
        self.encoder.reserve_bytes(
            lowered
                .func
                .insts
                .len()
                .saturating_mul(6)
                .saturating_add(self.allocation.edits.len().saturating_mul(5)),
        );
        let cfi_cap = if slot_markers.is_none() && (self.frame.frame_pointer || self.frame.frame_bytes > 0 || !self.frame.saved.is_empty())
        {
            3 + self.frame.saved.len() * 2
        } else {
            0
        };
        let mut cfi = Vec::with_capacity(cfi_cap);
        emit_function(
            &lowered,
            &self.allocation,
            &self.frame,
            &mut self.encoder,
            &mut cfi,
            &mut self.emit_scratch,
        );
        let enc_result = if self.encoder.fast {
            self.encoder.finish_fast()
        } else if use_local {
            self.encoder.finish()
        } else {
            self.encoder.finish_optimized()
        };
        if enc_result.is_err() {
            self.scratch.reclaim(lowered);
            return unsupported("function code larger than CODE_BYTES_MAX");
        }
        for entry in &mut cfi {
            entry.0 = self.encoder.final_offset(entry.0);
        }
        let mut call_sites: Vec<CallSite> = Vec::new();
        let mut any_landing_pad = false;
        if lowered.has_landing_pads && self.emit_scratch.calls.iter().any(|&(_, _, pad)| pad != LANDING_PAD_NONE) {
            call_sites.reserve(self.emit_scratch.calls.len());
            for &(start, end, pad) in &self.emit_scratch.calls {
                let start = self.encoder.final_offset(start);
                let end = self.encoder.final_offset(end);
                let landing_pad = if pad == LANDING_PAD_NONE {
                    None
                } else {
                    any_landing_pad = true;
                    let resolved = self.emit_scratch.forward_of(pad);
                    Some(self.encoder.label_offset(Label(resolved)))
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
        let relocs = self
            .encoder
            .relocs
            .iter()
            .map(|reloc| CodeReloc {
                offset: reloc.offset,
                kind: reloc.kind,
                target: lowered.symbols[reloc.symbol.0 as usize],
                addend: reloc.addend,
            })
            .collect();
        let personality = any_landing_pad;
        self.scratch.reclaim(lowered);
        Ok(CompiledCode {
            code: self.encoder.bytes.clone(),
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
