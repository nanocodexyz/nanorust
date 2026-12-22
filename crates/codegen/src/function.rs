use crate::reg::{PRegSet, Reg, RegClass, VReg};
use nanorust_index::{DenseBitSet, IndexVec};

pub const BLOCKS_MAX: usize = 1 << 24;
pub const INSTS_MAX: usize = 1 << 28;
pub const VREGS_MAX: usize = 1 << 28;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum OperandKind {
    Use,
    Def,
    Mod,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Operand {
    pub reg: Reg,
    pub kind: OperandKind,
}

impl Operand {
    pub fn use_of(reg: Reg) -> Operand {
        Operand {
            reg,
            kind: OperandKind::Use,
        }
    }

    pub fn def_of(reg: Reg) -> Operand {
        Operand {
            reg,
            kind: OperandKind::Def,
        }
    }

    pub fn mod_of(reg: Reg) -> Operand {
        Operand {
            reg,
            kind: OperandKind::Mod,
        }
    }
}

pub trait MachInst {
    fn collect_operands(&self, operands: &mut Vec<Operand>);
    fn clobbers(&self) -> PRegSet;
    fn copy_regs(&self) -> Option<(Reg, Reg)>;
    fn is_terminator(&self) -> bool;
    fn branch_targets(&self, targets: &mut Vec<u32>);
    fn has_table_targets(&self) -> bool {
        false
    }
    fn is_rematerializable(&self) -> bool {
        false
    }

    fn remat_cost(&self) -> u8 {
        1
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct MachBlock {
    pub insts_start: u32,
    pub insts_end: u32,
    pub params_start: u32,
    pub params_end: u32,
    pub edges_start: u32,
    pub edges_end: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Edge {
    pub block: u32,
    pub args_start: u32,
    pub args_end: u32,
}

#[derive(Clone, Debug)]
pub struct MachFunction<I> {
    pub insts: Vec<I>,
    pub blocks: Vec<MachBlock>,
    pub cold: DenseBitSet<usize>,
    pub params: Vec<VReg>,
    pub edges: Vec<Edge>,
    pub edge_args: Vec<VReg>,
    pub vreg_classes: IndexVec<VReg, RegClass>,
    open_block: bool,
}

impl<I> Default for MachFunction<I> {
    fn default() -> Self {
        MachFunction {
            insts: Vec::new(),
            blocks: Vec::new(),
            cold: DenseBitSet::new_empty(0),
            params: Vec::new(),
            edges: Vec::new(),
            edge_args: Vec::new(),
            vreg_classes: IndexVec::new(),
            open_block: false,
        }
    }
}

impl<I: MachInst> MachFunction<I> {
    pub fn new() -> MachFunction<I> {
        MachFunction::default()
    }

    pub fn clear(&mut self) {
        self.insts.clear();
        self.blocks.clear();
        self.cold.clear_to(0);
        self.params.clear();
        self.edges.clear();
        self.edge_args.clear();
        self.vreg_classes.clear();
        self.open_block = false;
    }

    pub fn vreg(&mut self, class: RegClass) -> VReg {
        assert!(self.vreg_classes.len() < VREGS_MAX);
        self.vreg_classes.push(class)
    }

    pub fn vreg_class(&self, vreg: VReg) -> RegClass {
        self.vreg_classes[vreg]
    }

    pub fn block_count(&self) -> usize {
        self.blocks.len()
    }

    pub fn begin_block(&mut self, params: &[VReg]) -> u32 {
        assert!(!self.open_block, "previous block not ended");
        assert!(self.blocks.len() < BLOCKS_MAX);
        self.open_block = true;
        let params_start = self.params.len() as u32;
        self.params.extend_from_slice(params);
        let insts_start = self.insts.len() as u32;
        let edges_start = self.edges.len() as u32;
        self.blocks.push(MachBlock {
            insts_start,
            insts_end: insts_start,
            params_start,
            params_end: self.params.len() as u32,
            edges_start,
            edges_end: edges_start,
        });
        self.cold.resize(self.blocks.len());
        self.blocks.len() as u32 - 1
    }

    pub fn push(&mut self, inst: I) {
        assert!(self.open_block, "instruction outside a block");
        assert!(self.insts.len() < INSTS_MAX);
        self.insts.push(inst);
    }

    pub fn edge(&mut self, block: u32, args: &[VReg]) {
        assert!(self.open_block);
        let args_start = self.edge_args.len() as u32;
        self.edge_args.extend_from_slice(args);
        self.edges.push(Edge {
            block,
            args_start,
            args_end: self.edge_args.len() as u32,
        });
    }

    pub fn end_block(&mut self) {
        assert!(self.open_block);
        self.open_block = false;
        let block = self.blocks.last_mut().expect("block open");
        block.insts_end = self.insts.len() as u32;
        block.edges_end = self.edges.len() as u32;
        assert!(block.insts_end > block.insts_start, "every block ends in a terminator");
    }

    pub fn block_params(&self, block: u32) -> &[VReg] {
        let data = &self.blocks[block as usize];
        &self.params[data.params_start as usize..data.params_end as usize]
    }

    pub fn block_edges(&self, block: u32) -> &[Edge] {
        let data = &self.blocks[block as usize];
        &self.edges[data.edges_start as usize..data.edges_end as usize]
    }

    pub fn edge_args_of(&self, edge: &Edge) -> &[VReg] {
        &self.edge_args[edge.args_start as usize..edge.args_end as usize]
    }

    pub fn verify_edges(&self) {
        self.verify_edges_with(&mut Vec::new(), &mut Vec::new());
    }

    pub fn verify_edges_with(&self, targets: &mut Vec<u32>, successors: &mut Vec<u32>) {
        assert!(!self.open_block);
        for (index, block) in self.blocks.iter().enumerate() {
            let edges = self.block_edges(index as u32);
            targets.clear();
            let mut table = false;
            for inst in &self.insts[block.insts_start as usize..block.insts_end as usize] {
                inst.branch_targets(targets);
                table |= inst.has_table_targets();
            }
            if !table && targets.len() <= 2 && edges.len() <= 2 {
                let covered = |list: &[u32], other: &[u32]| list.iter().all(|item| other.contains(item));
                let edge_blocks = [
                    edges.first().map_or(u32::MAX, |edge| edge.block),
                    edges.last().map_or(u32::MAX, |edge| edge.block),
                ];
                let edge_blocks = &edge_blocks[..edges.len().min(2)];
                assert!(
                    covered(targets, edge_blocks) && covered(edge_blocks, targets),
                    "block {index} edges match its branch targets"
                );
            } else {
                targets.sort_unstable();
                targets.dedup();
                successors.clear();
                successors.extend(edges.iter().map(|edge| edge.block));
                successors.sort_unstable();
                successors.dedup();
                if table {
                    assert!(!successors.is_empty(), "block {index} with a jump table has edges");
                    assert!(
                        targets.iter().all(|target| successors.binary_search(target).is_ok()),
                        "block {index} edges cover its branch targets"
                    );
                } else {
                    assert!(targets == successors, "block {index} edges match its branch targets");
                }
            }
            for edge in edges {
                assert!((edge.block as usize) < self.blocks.len(), "edge to a missing block");
                let params = self.block_params(edge.block);
                let args = self.edge_args_of(edge);
                assert!(params.len() == args.len(), "edge argument count matches parameters");
                if !args.is_empty() {
                    assert!(edges.len() == 1, "an edge with arguments leaves a block with one successor");
                }
            }
            assert!(block.insts_end > block.insts_start);
        }
        assert!(self.block_params(0).is_empty(), "the entry block takes no parameters");
    }
}
