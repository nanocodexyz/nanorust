use crate::abi::Abi;
use crate::emit::{EMIT_SCRATCH, Frame, emit_function};
use crate::encode::Encoder;
use crate::lower::{Lower, Lowered, LoweredFunction, RelocTarget, unsupported};
use crate::minst::{float_preg, int_preg};
use nanorust_codegen::{Allocation, Allocator, MachineEnv};
use nanorust_ir::{FuncId, Module};
use nanorust_object::RelocKind;
use nanorust_object::unwind::{CallSite, Cfi};

pub const ALLOCATABLE_INTS: [u8; 26] = [
    9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
];
pub const ALLOCATABLE_FLOATS: [u8; 31] = [
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
];
pub const SCRATCH_INT: u8 = 17;
pub const SCRATCH_FLOAT: u8 = 31;
pub const FUNCTION_ALIGN_BYTES: u64 = 4;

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

pub fn machine_env() -> MachineEnv {
    const { assert!(SCRATCH_INT != EMIT_SCRATCH) };
    MachineEnv {
        order: [
            ALLOCATABLE_INTS.iter().map(|n| int_preg(*n)).collect(),
            ALLOCATABLE_FLOATS.iter().map(|n| float_preg(*n)).collect(),
        ],
        scratch: [int_preg(SCRATCH_INT), float_preg(SCRATCH_FLOAT)],
    }
}

pub struct Compiler {
    abi: Abi,
    env: MachineEnv,
    allocator: Allocator,
    allocation: Allocation,
    encoder: Encoder,
}

impl Compiler {
    pub fn new(abi: Abi) -> Compiler {
        Compiler {
            abi,
            env: machine_env(),
            allocator: Allocator::new(),
            allocation: Allocation::default(),
            encoder: Encoder::new(),
        }
    }

    pub fn lower(&self, module: &Module, func: FuncId) -> Lowered<LoweredFunction> {
        Lower::new(module, func, self.abi)?.lower_function()
    }

    pub fn compile_function(&mut self, module: &Module, func: FuncId) -> Lowered<CompiledCode> {
        let lowered = self.lower(module, func)?;
        lowered.func.verify_edges();
        self.allocator.allocate(&lowered.func, &self.env, &mut self.allocation);
        let Some(frame) = Frame::layout(
            &lowered.slots,
            self.allocation.spill_slots,
            lowered.outgoing_bytes,
            self.allocation.used,
        ) else {
            return unsupported("stack frame larger than the AArch64 frame limits");
        };
        self.encoder = Encoder::new();
        let cfi = match emit_function(&lowered.func, &self.allocation, &frame, &mut self.encoder) {
            Ok(cfi) => cfi,
            Err(error) => return unsupported(format!("encoding: {error}")),
        };
        if let Err(error) = self.encoder.finish() {
            return unsupported(format!("encoding: {error}"));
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
        Ok(CompiledCode {
            code: self.encoder.bytes.clone(),
            relocs,
            cfi,
            call_sites: Vec::new(),
            personality: None,
        })
    }
}

pub fn compile_function(module: &Module, func: FuncId, abi: Abi) -> Lowered<CompiledCode> {
    Compiler::new(abi).compile_function(module, func)
}
