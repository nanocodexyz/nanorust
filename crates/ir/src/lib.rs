mod binary;
mod builder;
mod entity;
mod function;
mod hash;
mod inst;
mod kernel;
mod link;
mod module;
mod parse;
mod print;
mod prune;
mod types;
mod vector;
mod verify;

pub use binary::{
    DecodeError, decode_module, decode_module_threads, encode_module, encode_module_into, encode_module_threads, encode_module_threads_into,
};
pub use builder::{FunctionBuilder, FunctionBuilderScratch, Variable};
pub use entity::{Block, BlockCall, DataId, FuncId, Inst, JumpTable, SigId, StackSlot, Value};
pub use function::{BlockCallData, BlockData, Body, JumpTableData, StackSlotData, ValueData, ValueDef};
pub use hash::{FastHasher, FastMap, FastSet};
pub use inst::{AtomicOrdering, BinaryOp, Callee, CastOp, FloatCC, InstData, IntCC, MemFlags, OverflowOp, RmwOp, UnaryOp, ValueList};
pub use kernel::{Expansion, Kernel, KernelInfo, Lowering, kernel_source_hash};
pub use link::{LinkError, link_linked_modules_owned, link_modules, link_modules_owned, link_modules_owned_threads};
pub use module::{
    AbiParam, CallConv, Data, DataInit, Function, InlineHint, Linkage, Module, ParamKind, Reloc, Signature, SymbolRef, Visibility, features,
};
pub use nanorust_index::IndexVec;
pub use parse::{ParseError, ParseReason, parse_module, parse_module_threads};
pub use print::{print_function, print_module};
pub use prune::{PruneScratch, PruneStats, internalize_and_prune, internalize_and_prune_with};
pub use types::Type;
pub use vector::{ArmOp, Lanes, VectorOp, VectorReduceOp, VectorShiftOp, X86Op, shuffle};
pub use verify::{
    Location, VerifyError, VerifyReason, VerifyScratch, verify_decls, verify_function, verify_function_fast_scratch,
    verify_function_scratch, verify_module, verify_module_threads,
};

pub const SYMBOL_NAME_BYTES_MAX: usize = 4096;
pub const BLOCK_PARAMS_MAX: usize = 1 << 16;
pub const CALL_ARGS_MAX: usize = 1 << 12;
pub const STACK_SLOT_BYTES_MAX: u32 = 1 << 30;
pub const ALIGN_BYTES_MAX: u32 = 1 << 29;
