use crate::emit::{EmitScratch, Frame, STACK_ALIGN_BYTES, emit_function};
use crate::encode::{Encoder, RelocKind};
use crate::inst::Label;
use crate::lower::{Lower, LowerScratch, Lowered, LoweredFunction, RelocTarget, unsupported};
use crate::minst::{LANDING_PAD_NONE, MInst};
use crate::minst::{gpr_preg, xmm_preg};
use crate::regs::Gpr;
use nanorust_codegen::{Allocation, Allocator, MachineEnv, RegClass};
use nanorust_ir::{FuncId, Module};
use nanorust_object::unwind::{Action, CallSite, Cfi};

pub const ALLOCATABLE_GPRS: [Gpr; 13] = [
    Gpr::Rax,
    Gpr::Rcx,
    Gpr::Rdx,
    Gpr::Rsi,
    Gpr::Rdi,
    Gpr::R8,
    Gpr::R9,
    Gpr::R10,
    Gpr::Rbx,
    Gpr::R12,
    Gpr::R13,
    Gpr::R14,
    Gpr::R15,
];
pub const SCRATCH_GPR: Gpr = Gpr::R11;
pub const SCRATCH_XMM: u8 = 15;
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
    let floats = (0..SCRATCH_XMM).map(xmm_preg).collect();
    let _ = RegClass::Int;
    MachineEnv {
        order: [ints, floats],
        scratch: [gpr_preg(SCRATCH_GPR), xmm_preg(SCRATCH_XMM)],
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Phase {
    Lowered,
    Allocated,
}

pub struct Compiler {
    scratch: LowerScratch,
    emit_scratch: EmitScratch,
    env: MachineEnv,
    env_frameless: MachineEnv,
    allocator: Allocator,
    allocation: Allocation,
    encoder: Encoder,
}

impl Default for Compiler {
    fn default() -> Self {
        Compiler::new()
    }
}

impl Compiler {
    pub fn new() -> Compiler {
        Compiler {
            scratch: LowerScratch::default(),
            emit_scratch: EmitScratch::default(),
            env: machine_env(),
            env_frameless: frameless_env(),
            allocator: Allocator::new(),
            allocation: Allocation::default(),
            encoder: Encoder::new(),
        }
    }

    pub fn lower(&self, module: &Module, func: FuncId) -> Lowered<LoweredFunction> {
        let mut scratch = LowerScratch::default();
        Lower::new(module, func, &mut scratch)?.lower_function()
    }

    pub fn compile_function(&mut self, module: &Module, func: FuncId) -> Lowered<CompiledCode> {
        self.compile_function_observed(module, func, &mut |_| {})
    }

    pub fn compile_function_observed(&mut self, module: &Module, func: FuncId, observe: &mut dyn FnMut(Phase)) -> Lowered<CompiledCode> {
        self.compile_inner(module, func, observe, None)
    }

    pub fn compile_stencil(&mut self, module: &Module, func: FuncId, slot_markers: &[u32]) -> Lowered<CompiledCode> {
        self.compile_inner(module, func, &mut |_| {}, Some(slot_markers))
    }

    fn compile_inner(
        &mut self,
        module: &Module,
        func: FuncId,
        observe: &mut dyn FnMut(Phase),
        slot_markers: Option<&[u32]>,
    ) -> Lowered<CompiledCode> {
        let lowered = Lower::new(module, func, &mut self.scratch)?.lower_function()?;
        observe(Phase::Lowered);
        let realigned = lowered.outgoing_align > STACK_ALIGN_BYTES || lowered.slots.iter().any(|&(_, align)| align > STACK_ALIGN_BYTES);
        let env = if realigned && !nanorust_sim_core::armed(nanorust_sim_core::Canary::X86RbpUnderFramePointer) {
            &self.env
        } else {
            &self.env_frameless
        };
        self.allocator.allocate(&lowered.func, env, &mut self.allocation);
        observe(Phase::Allocated);
        let Some(mut frame) = Frame::layout(
            &lowered.slots,
            self.allocation.spill_slots,
            lowered.outgoing_bytes,
            lowered.outgoing_align,
            self.allocation.used,
            !lowered
                .func
                .insts
                .iter()
                .any(|inst| matches!(inst, MInst::Call { .. } | MInst::TlsGetAddr { .. })),
        ) else {
            return unsupported("stack frame larger than FRAME_BYTES_MAX");
        };
        if let Some(markers) = slot_markers {
            if self.allocation.spill_slots > 0 || !frame.saved.is_empty() || lowered.outgoing_bytes > 0 || frame.frame_pointer {
                return unsupported("stencil needs spill slots, callee-saved registers or stack arguments");
            }
            assert!(markers.len() == frame.slot_offsets.len(), "one marker per stencil slot");
            frame.slot_offsets.copy_from_slice(markers);
            frame.frame_bytes = 0;
        }
        self.emit_scratch.stencil = slot_markers.is_some();
        self.encoder.clear();
        let mut cfi = Vec::with_capacity(3 + frame.saved.len());
        emit_function(
            &lowered.func,
            &self.allocation,
            &frame,
            &mut self.encoder,
            &mut cfi,
            &lowered.tables,
            &mut self.emit_scratch,
        );
        if self.encoder.finish().is_err() {
            return unsupported("function code larger than CODE_BYTES_MAX");
        }
        for entry in &mut cfi {
            entry.0 = self.encoder.final_offset(entry.0);
        }
        let mut call_sites = Vec::new();
        if lowered.has_landing_pads {
            call_sites.reserve(self.emit_scratch.calls.len());
            for &(start, end, pad) in &self.emit_scratch.calls {
                let start = self.encoder.final_offset(start);
                let end = self.encoder.final_offset(end);
                let landing_pad = if pad == LANDING_PAD_NONE {
                    None
                } else {
                    Some(self.encoder.label_offset(Label(pad)))
                };
                let action = if lowered.catch_pads.binary_search(&pad).is_ok() {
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
                target: lowered.symbols[reloc.symbol.0 as usize],
                addend: reloc.addend,
            })
            .collect();
        let personality = lowered.has_landing_pads;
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
