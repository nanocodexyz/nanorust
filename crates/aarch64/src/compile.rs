use crate::abi::Abi;
use crate::emit::{EMIT_SCRATCH, Emitted, Frame, WIDE_SCRATCH, emit_function};
use crate::encode::{Encoder, LOOP_ALIGN_BYTES};
use crate::lower::{Lower, Lowered, LoweredFunction, RelocTarget, Scratch, unsupported};
use crate::minst::LANDING_PAD_NONE;
use crate::minst::{float_preg, int_preg};
use nanorust_codegen::{Allocation, Allocator, LocalAllocator, MachineEnv};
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
pub const FUNCTION_ALIGN_BYTES: u64 = 16;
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
        Lower::new(module, func, self.abi, &mut self.scratch)?.lower_function()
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
            self.allocation.used,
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
                self.allocation.used,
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

pub fn compile_function(module: &Module, func: FuncId, abi: Abi) -> Lowered<CompiledCode> {
    Compiler::new(abi).compile_function(module, func)
}
