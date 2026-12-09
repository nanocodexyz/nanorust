use crate::entity::{Block, BlockCall, Inst, JumpTable, StackSlot, Value};
use crate::inst::{Callee, InstData, ValueList};
use crate::types::Type;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ValueDef {
    Param(Block, u32),
    Result(Inst, u32),
    Alias(Value),
    Unused,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ValueData {
    pub ty: Type,
    pub def: ValueDef,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct BlockData {
    pub params: Vec<Value>,
    pub insts: Vec<Inst>,
    pub cold: bool,
    pub catch: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BlockCallData {
    pub block: Block,
    pub args: ValueList,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct JumpTableData {
    pub cases: Vec<(u128, BlockCall)>,
    pub default: BlockCall,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StackSlotData {
    pub size: u32,
    pub align: u32,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Body {
    pub values: Vec<ValueData>,
    pub insts: Vec<InstData>,
    pub results: Vec<ValueList>,
    pub blocks: Vec<BlockData>,
    pub layout: Vec<Block>,
    pub pool: Vec<Value>,
    pub block_calls: Vec<BlockCallData>,
    pub jump_tables: Vec<JumpTableData>,
    pub slots: Vec<StackSlotData>,
    pub shuffles: Vec<[u8; 16]>,
}

impl Body {
    pub fn entry(&self) -> Block {
        assert!(!self.layout.is_empty(), "body has no blocks");
        self.layout[0]
    }

    pub fn value_type(&self, value: Value) -> Type {
        self.values[value.index()].ty
    }

    pub fn list(&self, list: ValueList) -> &[Value] {
        &self.pool[list.range()]
    }

    pub fn inst_results(&self, inst: Inst) -> &[Value] {
        self.list(self.results[inst.index()])
    }

    pub fn block_params(&self, block: Block) -> &[Value] {
        &self.blocks[block.index()].params
    }

    pub fn block_call(&self, call: BlockCall) -> BlockCallData {
        self.block_calls[call.index()]
    }

    pub fn block_call_args(&self, call: BlockCall) -> &[Value] {
        self.list(self.block_calls[call.index()].args)
    }

    pub fn make_list(&mut self, values: &[Value]) -> ValueList {
        if values.is_empty() {
            return ValueList::EMPTY;
        }
        let start = self.pool.len();
        assert!(start + values.len() < u32::MAX as usize, "value pool overflow");
        self.pool.extend_from_slice(values);
        ValueList {
            start: start as u32,
            len: values.len() as u32,
        }
    }

    pub fn make_value(&mut self, ty: Type, def: ValueDef) -> Value {
        let value = Value::new(self.values.len());
        self.values.push(ValueData { ty, def });
        value
    }

    pub fn make_block(&mut self) -> Block {
        let block = Block::new(self.blocks.len());
        self.blocks.push(BlockData::default());
        block
    }

    pub fn make_block_call(&mut self, block: Block, args: &[Value]) -> BlockCall {
        let args = self.make_list(args);
        let call = BlockCall::new(self.block_calls.len());
        self.block_calls.push(BlockCallData { block, args });
        call
    }

    pub fn make_shuffle(&mut self, mask: [u8; 16]) -> u32 {
        if let Some(index) = self.shuffles.iter().position(|existing| *existing == mask) {
            return index as u32;
        }
        self.shuffles.push(mask);
        self.shuffles.len() as u32 - 1
    }

    pub fn make_jump_table(&mut self, cases: Vec<(u128, BlockCall)>, default: BlockCall) -> JumpTable {
        let table = JumpTable::new(self.jump_tables.len());
        self.jump_tables.push(JumpTableData { cases, default });
        table
    }

    pub fn make_slot(&mut self, size: u32, align: u32) -> StackSlot {
        let slot = StackSlot::new(self.slots.len());
        self.slots.push(StackSlotData { size, align });
        slot
    }

    pub fn append_block_param(&mut self, block: Block, ty: Type) -> Value {
        let index = self.blocks[block.index()].params.len();
        let value = self.make_value(ty, ValueDef::Param(block, index as u32));
        self.blocks[block.index()].params.push(value);
        value
    }

    pub fn make_inst(&mut self, data: InstData, result_types: &[Type]) -> Inst {
        let inst = Inst::new(self.insts.len());
        self.insts.push(data);
        let start = self.pool.len();
        assert!(start + result_types.len() < u32::MAX as usize, "value pool overflow");
        for (index, ty) in result_types.iter().enumerate() {
            let value = self.make_value(*ty, ValueDef::Result(inst, index as u32));
            self.pool.push(value);
        }
        let list = if result_types.is_empty() {
            ValueList::EMPTY
        } else {
            ValueList {
                start: start as u32,
                len: result_types.len() as u32,
            }
        };
        self.results.push(list);
        inst
    }

    pub fn append_inst(&mut self, block: Block, data: InstData, result_types: &[Type]) -> Inst {
        let inst = self.make_inst(data, result_types);
        self.blocks[block.index()].insts.push(inst);
        inst
    }

    pub fn terminator(&self, block: Block) -> Option<Inst> {
        let last = *self.blocks[block.index()].insts.last()?;
        if self.insts[last.index()].is_terminator() {
            Some(last)
        } else {
            None
        }
    }

    #[inline]
    pub fn resolve(&self, mut value: Value) -> Value {
        let mut steps: usize = 0;
        while let ValueDef::Alias(target) = self.values[value.index()].def {
            value = target;
            steps += 1;
            assert!(steps <= self.values.len(), "alias cycle");
        }
        value
    }

    pub fn for_each_successor(&self, inst: Inst, mut f: impl FnMut(BlockCall)) {
        match &self.insts[inst.index()] {
            InstData::Jump { dest } => f(*dest),
            InstData::Brif { then_dest, else_dest, .. } => {
                f(*then_dest);
                f(*else_dest);
            }
            InstData::Switch { table, .. } => {
                let data = &self.jump_tables[table.index()];
                for case in &data.cases {
                    f(case.1);
                }
                f(data.default);
            }
            InstData::Invoke { normal, cleanup, .. } => {
                f(*normal);
                f(*cleanup);
            }
            _ => {}
        }
    }

    pub fn successors(&self, inst: Inst) -> Vec<BlockCall> {
        match &self.insts[inst.index()] {
            InstData::Jump { dest } => vec![*dest],
            InstData::Brif { then_dest, else_dest, .. } => vec![*then_dest, *else_dest],
            InstData::Switch { table, .. } => {
                let data = &self.jump_tables[table.index()];
                let mut out: Vec<BlockCall> = data.cases.iter().map(|case| case.1).collect();
                out.push(data.default);
                out
            }
            InstData::Invoke { normal, cleanup, .. } => vec![*normal, *cleanup],
            _ => Vec::new(),
        }
    }

    #[inline]
    pub fn for_each_successor_block(&self, block: Block, mut f: impl FnMut(Block)) {
        if let Some(inst) = self.terminator(block) {
            self.for_each_successor(inst, |call| f(self.block_calls[call.index()].block));
        }
    }

    #[inline]
    pub fn nth_successor_block(&self, block: Block, index: usize) -> Option<Block> {
        let inst = self.terminator(block)?;
        let call = match &self.insts[inst.index()] {
            InstData::Jump { dest } => (index == 0).then_some(*dest),
            InstData::Brif { then_dest, else_dest, .. } => match index {
                0 => Some(*then_dest),
                1 => Some(*else_dest),
                _ => None,
            },
            InstData::Switch { table, .. } => {
                let data = &self.jump_tables[table.index()];
                if index < data.cases.len() {
                    Some(data.cases[index].1)
                } else if index == data.cases.len() {
                    Some(data.default)
                } else {
                    None
                }
            }
            InstData::Invoke { normal, cleanup, .. } => match index {
                0 => Some(*normal),
                1 => Some(*cleanup),
                _ => None,
            },
            _ => None,
        }?;
        Some(self.block_calls[call.index()].block)
    }

    pub fn successor_blocks(&self, block: Block) -> Vec<Block> {
        match self.terminator(block) {
            Some(inst) => self
                .successors(inst)
                .into_iter()
                .map(|call| self.block_calls[call.index()].block)
                .collect(),
            None => Vec::new(),
        }
    }

    pub fn inst_args(&self, inst: Inst) -> Vec<Value> {
        let mut out = Vec::new();
        self.for_each_arg(inst, |value| out.push(value));
        out
    }

    pub fn for_each_arg(&self, inst: Inst, mut f: impl FnMut(Value)) {
        match &self.insts[inst.index()] {
            InstData::Iconst { .. }
            | InstData::Fconst { .. }
            | InstData::StackAddr { .. }
            | InstData::FuncAddr { .. }
            | InstData::DataAddr { .. }
            | InstData::TlsAddr { .. }
            | InstData::Fence { .. }
            | InstData::Unreachable
            | InstData::Trap => {}
            InstData::Unary { arg, .. }
            | InstData::Cast { arg, .. }
            | InstData::Splat { arg, .. }
            | InstData::ExtractLane { arg, .. }
            | InstData::Movemask { arg, .. } => f(*arg),
            InstData::Vector { args, .. }
            | InstData::VectorShift { args, .. }
            | InstData::InsertLane { args, .. }
            | InstData::Shuffle { args, .. } => args.iter().for_each(|value| f(*value)),
            InstData::X86 { args, .. } | InstData::Arm { args, .. } => self.list(*args).iter().for_each(|value| f(*value)),
            InstData::Load { addr, .. } | InstData::AtomicLoad { addr, .. } => f(*addr),
            InstData::Binary { args, .. }
            | InstData::Overflow { args, .. }
            | InstData::Icmp { args, .. }
            | InstData::Fcmp { args, .. }
            | InstData::Store { args, .. }
            | InstData::AtomicStore { args, .. }
            | InstData::AtomicRmw { args, .. } => args.iter().for_each(|value| f(*value)),
            InstData::Select { args }
            | InstData::Memcpy { args }
            | InstData::Memmove { args }
            | InstData::Memset { args }
            | InstData::AtomicCas { args, .. } => args.iter().for_each(|value| f(*value)),
            InstData::Call { args, .. } | InstData::TailCall { args, .. } | InstData::Return { args } => {
                self.list(*args).iter().for_each(|value| f(*value))
            }
            InstData::Invoke { args, normal, cleanup, .. } => {
                self.list(*args).iter().for_each(|value| f(*value));
                self.block_call_args(*normal).iter().for_each(|value| f(*value));
                self.block_call_args(*cleanup).iter().for_each(|value| f(*value));
            }
            InstData::Jump { dest } => self.block_call_args(*dest).iter().for_each(|value| f(*value)),
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                f(*cond);
                self.block_call_args(*then_dest).iter().for_each(|value| f(*value));
                self.block_call_args(*else_dest).iter().for_each(|value| f(*value));
            }
            InstData::Switch { arg, table } => {
                f(*arg);
                let data = &self.jump_tables[table.index()];
                for (_, call) in &data.cases {
                    self.block_call_args(*call).iter().for_each(|value| f(*value));
                }
                self.block_call_args(data.default).iter().for_each(|value| f(*value));
            }
        }
    }

    pub fn map_direct_args(data: &mut InstData, mut f: impl FnMut(Value) -> Value) {
        match data {
            InstData::Unary { arg, .. }
            | InstData::Cast { arg, .. }
            | InstData::Splat { arg, .. }
            | InstData::ExtractLane { arg, .. }
            | InstData::Movemask { arg, .. } => *arg = f(*arg),
            InstData::Vector { args, .. }
            | InstData::VectorShift { args, .. }
            | InstData::InsertLane { args, .. }
            | InstData::Shuffle { args, .. } => args.iter_mut().for_each(|value| *value = f(*value)),
            InstData::Load { addr, .. } | InstData::AtomicLoad { addr, .. } => *addr = f(*addr),
            InstData::Binary { args, .. }
            | InstData::Overflow { args, .. }
            | InstData::Icmp { args, .. }
            | InstData::Fcmp { args, .. }
            | InstData::Store { args, .. }
            | InstData::AtomicStore { args, .. }
            | InstData::AtomicRmw { args, .. } => args.iter_mut().for_each(|value| *value = f(*value)),
            InstData::Select { args }
            | InstData::Memcpy { args }
            | InstData::Memmove { args }
            | InstData::Memset { args }
            | InstData::AtomicCas { args, .. } => args.iter_mut().for_each(|value| *value = f(*value)),
            InstData::Brif { cond, .. } => *cond = f(*cond),
            InstData::Switch { arg, .. } => *arg = f(*arg),
            _ => {}
        }
    }

    pub fn clear(&mut self) {
        self.blocks.clear();
        self.values.clear();
        self.insts.clear();
        self.results.clear();
        self.pool.clear();
        self.block_calls.clear();
        self.jump_tables.clear();
        self.slots.clear();
        self.layout.clear();
        self.shuffles.clear();
    }

    pub fn resolve_aliases(&mut self) {
        let mut scratch = Vec::new();
        self.resolve_aliases_with_scratch(&mut scratch);
    }

    pub fn resolve_aliases_with_scratch(&mut self, resolved: &mut Vec<Value>) {
        let has_alias = self.values.iter().any(|data| matches!(data.def, ValueDef::Alias(_)));
        if !has_alias {
            return;
        }
        resolved.clear();
        resolved.reserve(self.values.len());
        for index in 0..self.values.len() {
            resolved.push(self.resolve(Value::new(index)));
        }
        for value in self.pool.iter_mut() {
            *value = resolved[value.index()];
        }
        for data in self.insts.iter_mut() {
            Body::map_direct_args(data, |value| resolved[value.index()]);
        }
    }

    pub fn callee_of(&self, inst: Inst) -> Option<Callee> {
        match self.insts[inst.index()] {
            InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => Some(callee),
            _ => None,
        }
    }
}
