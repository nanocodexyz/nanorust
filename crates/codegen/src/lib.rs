pub mod function;
pub mod local;
pub mod moves;
pub mod reg;
pub mod regalloc;
pub mod small;

pub use function::{Edge, MachBlock, MachFunction, MachInst, Operand, OperandKind};
pub use local::{LocalAllocator, LocalScratch};
pub use moves::{Location, Move, resolve_parallel};
pub use reg::{PReg, PRegSet, Reg, RegClass, VReg};
pub use regalloc::{Allocation, Allocator, Edit, MachineEnv, REMAT_SLOT_BASE, RegallocScratch, is_remat_slot};
pub use small::SmallList;
