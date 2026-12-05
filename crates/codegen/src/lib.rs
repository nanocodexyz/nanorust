pub mod function;
pub mod moves;
pub mod reg;
pub mod regalloc;

pub use function::{Edge, MachBlock, MachFunction, MachInst, Operand, OperandKind};
pub use moves::{Location, Move, resolve_parallel};
pub use reg::{PReg, PRegSet, Reg, RegClass, VReg};
pub use regalloc::{Allocation, Allocator, Edit, MachineEnv};
