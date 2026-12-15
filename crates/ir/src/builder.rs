use crate::entity::{Block, BlockCall, DataId, FuncId, Inst, SigId, StackSlot, Value};
use crate::function::{Body, ValueDef};
use crate::hash::FastMap;
use crate::inst::{AtomicOrdering, BinaryOp, Callee, CastOp, FloatCC, InstData, IntCC, MemFlags, OverflowOp, RmwOp, UnaryOp, ValueList};
use crate::module::Signature;
use crate::types::Type;
use nanorust_index::{DenseBitSet, Idx, IndexVec};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Variable(pub u32);

impl Idx for Variable {
    #[inline]
    fn new(index: usize) -> Variable {
        Variable(index as u32)
    }

    #[inline]
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[inline]
fn def_key(block: Block, var: Variable) -> u64 {
    (u64::from(block.0) << 32) | u64::from(var.0)
}

thread_local! {
    static BUILDER_SCRATCH_POOL: std::cell::RefCell<Vec<FunctionBuilderScratch>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn take_builder_scratch() -> FunctionBuilderScratch {
    BUILDER_SCRATCH_POOL.with(|pool| pool.borrow_mut().pop()).unwrap_or_default()
}

fn return_builder_scratch(scratch: FunctionBuilderScratch) {
    BUILDER_SCRATCH_POOL.with(|pool| {
        let mut pool = pool.borrow_mut();
        if pool.len() < 4 {
            pool.push(scratch);
        }
    });
}

#[derive(Default)]
pub struct FunctionBuilderScratch {
    variables: IndexVec<Variable, Type>,
    last_def: IndexVec<Variable, (u32, Value)>,
    defs: FastMap<u64, Value>,
    sealed: DenseBitSet<Block>,
    preds: IndexVec<Block, Vec<(Block, BlockCall, u32)>>,
    incomplete: IndexVec<Block, Vec<(Variable, Value)>>,
    variable_params: IndexVec<Block, u32>,
    chain: Vec<Block>,
    tmp_args: Vec<Value>,
}

pub struct FunctionBuilder {
    pub body: Body,
    current: Option<Block>,
    blocks_used: usize,
    pooled: bool,
    variables: IndexVec<Variable, Type>,
    last_def: IndexVec<Variable, (u32, Value)>,
    defs: FastMap<u64, Value>,
    sealed: DenseBitSet<Block>,
    preds: IndexVec<Block, Vec<(Block, BlockCall, u32)>>,
    incomplete: IndexVec<Block, Vec<(Variable, Value)>>,
    variable_params: IndexVec<Block, u32>,
    chain: Vec<Block>,
    tmp_args: Vec<Value>,
}

impl FunctionBuilder {
    pub fn new(sig: &Signature) -> FunctionBuilder {
        let mut builder = Self::new_with_scratch(sig, take_builder_scratch());
        builder.pooled = true;
        builder
    }

    pub fn new_with_scratch(sig: &Signature, mut scratch: FunctionBuilderScratch) -> FunctionBuilder {
        scratch.variables.clear();
        scratch.last_def.clear();
        scratch.defs.clear();
        scratch.sealed.clear_to(0);
        scratch.variable_params.clear();
        scratch.chain.clear();
        scratch.tmp_args.clear();
        let mut builder = FunctionBuilder {
            body: Body::default(),
            current: None,
            blocks_used: 0,
            pooled: false,
            variables: scratch.variables,
            last_def: scratch.last_def,
            defs: scratch.defs,
            sealed: scratch.sealed,
            preds: scratch.preds,
            incomplete: scratch.incomplete,
            variable_params: scratch.variable_params,
            chain: scratch.chain,
            tmp_args: scratch.tmp_args,
        };
        let entry = builder.create_block();
        for param in &sig.params {
            builder.append_block_param(entry, param.ty);
        }
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        builder
    }

    pub fn reserve_blocks(&mut self, count: usize) {
        self.body.blocks.reserve(count);
        self.body.layout.reserve(count);
        if self.body.insts.capacity() < count.saturating_mul(4) {
            self.body.insts.reserve(count.saturating_mul(4));
            self.body.results.reserve(count.saturating_mul(4));
        }
        if self.body.values.capacity() < count.saturating_mul(4) {
            self.body.values.reserve(count.saturating_mul(4));
        }
        if self.body.pool.capacity() < count.saturating_mul(6) {
            self.body.pool.reserve(count.saturating_mul(6));
        }
        if self.body.block_calls.capacity() < count.saturating_mul(2) {
            self.body.block_calls.reserve(count.saturating_mul(2));
        }
        self.variable_params.reserve(count);
        if self.preds.len() < count {
            self.preds.reserve(count - self.preds.len());
        }
        if self.incomplete.len() < count {
            self.incomplete.reserve(count - self.incomplete.len());
        }
    }

    pub fn entry_block(&self) -> Block {
        Block(0)
    }

    pub fn create_block(&mut self) -> Block {
        let index = Block::new(self.blocks_used);
        let block = self.body.make_block();
        self.blocks_used += 1;
        self.body.layout.push(block);
        self.sealed.resize(self.blocks_used);
        if let Some(preds) = self.preds.get_mut(index) {
            preds.clear();
        } else {
            self.preds.push(Vec::new());
        }
        if let Some(incomplete) = self.incomplete.get_mut(index) {
            incomplete.clear();
        } else {
            self.incomplete.push(Vec::new());
        }
        self.variable_params.push(0);
        block
    }

    pub fn set_cold(&mut self, block: Block) {
        self.body.blocks[block].cold = true;
    }

    pub fn is_cold(&self, block: Block) -> bool {
        self.body.blocks[block].cold
    }

    pub fn set_catch(&mut self, block: Block) {
        self.body.blocks[block].catch = true;
    }

    pub fn append_block_param(&mut self, block: Block, ty: Type) -> Value {
        assert!(
            self.variable_params[block] == 0,
            "explicit block params must precede variable params"
        );
        assert!(
            self.preds[block].is_empty(),
            "block params must be added before branches to the block"
        );
        self.body.append_block_param(block, ty)
    }

    pub fn block_params(&self, block: Block) -> &[Value] {
        self.body.block_params(block)
    }

    pub fn switch_to_block(&mut self, block: Block) {
        assert!(self.body.terminator(block).is_none(), "switching to a terminated block");
        self.current = Some(block);
    }

    pub fn current_block(&self) -> Option<Block> {
        self.current
    }

    pub fn is_terminated(&self) -> bool {
        self.current.is_none()
    }

    pub fn create_slot(&mut self, size: u32, align: u32) -> StackSlot {
        assert!(align.is_power_of_two(), "slot alignment must be a power of two");
        self.body.make_slot(size, align)
    }

    pub fn declare_var(&mut self, ty: Type) -> Variable {
        let var = self.variables.push(ty);
        self.last_def.push((u32::MAX, Value(0)));
        var
    }

    pub fn var_type(&self, var: Variable) -> Type {
        self.variables[var]
    }

    #[inline(always)]
    fn write_def(&mut self, block: Block, var: Variable, value: Value) {
        let slot = &mut self.last_def[var];
        if slot.0 == block.0 || slot.0 == u32::MAX {
            *slot = (block.0, value);
        } else {
            let (prev_block, prev_value) = *slot;
            self.defs.insert(def_key(Block(prev_block), var), prev_value);
            *slot = (block.0, value);
        }
    }

    #[inline(always)]
    fn lookup_def(&self, block: Block, var: Variable) -> Option<Value> {
        let slot = self.last_def[var];
        if slot.0 == block.0 {
            return Some(slot.1);
        }
        if slot.0 == u32::MAX {
            return None;
        }
        self.defs.get(&def_key(block, var)).copied()
    }

    pub fn def_var(&mut self, var: Variable, value: Value) {
        let block = self.current.expect("def_var outside a block");
        assert!(self.body.value_type(value) == self.var_type(var), "def_var type mismatch");
        self.write_def(block, var, value);
    }

    pub fn use_var(&mut self, var: Variable) -> Value {
        let block = self.current.expect("use_var outside a block");
        self.read_var(var, block)
    }

    fn read_var(&mut self, var: Variable, block: Block) -> Value {
        if let Some(value) = self.lookup_def(block, var) {
            return self.body.resolve(value);
        }
        let start = self.chain.len();
        let mut at = block;
        let found = loop {
            if let Some(value) = self.lookup_def(at, var) {
                break self.body.resolve(value);
            }
            if !self.sealed.contains(at) {
                let param = self.add_variable_param(at, var);
                self.incomplete[at].push((var, param));
                break param;
            }
            let preds = &self.preds[at];
            if preds.len() == 1 && self.chain.len() - start <= self.body.blocks.len() {
                let pred = preds[0].0;
                self.chain.push(at);
                at = pred;
                continue;
            }
            if preds.len() <= 1 {
                break self.undefined(at, var);
            }
            let param = self.add_variable_param(at, var);
            break self.add_param_operands(var, at, param);
        };
        for index in start..self.chain.len() {
            let visited = self.chain[index];
            self.write_def(visited, var, found);
        }
        self.chain.truncate(start);
        found
    }

    fn undefined(&mut self, block: Block, var: Variable) -> Value {
        let ty = self.var_type(var);
        let data = if ty.is_float() {
            InstData::Fconst { ty, bits: 0 }
        } else {
            InstData::Iconst { ty, imm: 0 }
        };
        let inst = self.body.make_inst(data, &[ty]);
        self.body.blocks[block].insts.insert(0, inst);
        let value = self.body.inst_results(inst)[0];
        self.write_def(block, var, value);
        value
    }

    fn add_variable_param(&mut self, block: Block, var: Variable) -> Value {
        let ty = self.var_type(var);
        let param = self.body.append_block_param(block, ty);
        self.variable_params[block] += 1;
        self.write_def(block, var, param);
        param
    }

    fn add_param_operands(&mut self, var: Variable, block: Block, param: Value) -> Value {
        let pred_count = self.preds[block].len();
        let mut same: Option<Value> = None;
        let mut trivial = true;
        for i in 0..pred_count {
            let (pred, call, _) = self.preds[block][i];
            let value = self.read_var(var, pred);
            self.push_block_call_arg(call, value);
            let value = self.body.resolve(value);
            if value == param || Some(value) == same {
                continue;
            }
            if same.is_some() {
                trivial = false;
            }
            same = Some(value);
        }
        if !trivial {
            return param;
        }
        let Some(replacement) = same else {
            return param;
        };
        self.remove_param(block, param, replacement);
        replacement
    }

    fn push_block_call_arg(&mut self, call: BlockCall, value: Value) {
        let data = self.body.block_calls[call];
        if data.args.start as usize + data.args.len() == self.body.pool.len() && !data.args.is_empty() {
            self.body.pool.push(value);
            self.body.block_calls[call].args.len += 1;
            return;
        }
        let mut args = std::mem::take(&mut self.tmp_args);
        args.clear();
        args.extend_from_slice(self.body.list(data.args));
        args.push(value);
        let list = self.body.make_list(&args);
        self.body.block_calls[call].args = list;
        self.tmp_args = args;
    }

    fn remove_param(&mut self, block: Block, param: Value, replacement: Value) {
        let ValueDef::Param(owner, index) = self.body.values[param].def else {
            panic!("removing a value that is not a block param");
        };
        assert!(owner == block, "param belongs to another block");
        let index = index as usize;
        let params = &mut self.body.blocks[block].params;
        params.remove(index);
        for &value in &params[index..] {
            if let ValueDef::Param(_, position) = &mut self.body.values[value].def {
                *position -= 1;
            }
        }
        self.body.values[param].def = ValueDef::Alias(replacement);
        self.variable_params[block] -= 1;
        for i in 0..self.preds[block].len() {
            let (_, call, skip) = self.preds[block][i];
            assert!(index >= skip as usize, "removed param precedes the edge's arguments");
            let arg_index = index - skip as usize;
            let list = self.body.block_calls[call].args;
            if list.len() <= arg_index {
                continue;
            }
            let start = list.start as usize;
            self.body
                .pool
                .copy_within(start + arg_index + 1..start + list.len(), start + arg_index);
            self.body.block_calls[call].args.len -= 1;
        }
    }

    pub fn seal_block(&mut self, block: Block) {
        if !self.sealed.insert(block) {
            return;
        }
        let mut pending = std::mem::take(&mut self.incomplete[block]);
        for &(var, param) in &pending {
            if let ValueDef::Alias(_) = self.body.values[param].def {
                continue;
            }
            self.add_param_operands(var, block, param);
        }
        pending.clear();
        self.incomplete[block] = pending;
    }

    pub fn seal_all_blocks(&mut self) {
        for index in 0..self.body.blocks.len() {
            self.seal_block(Block::new(index));
        }
    }

    pub fn finish(self) -> Body {
        let pooled = self.pooled;
        let (body, scratch) = self.finish_with_scratch();
        if pooled {
            return_builder_scratch(scratch);
        }
        body
    }

    pub fn finish_with_scratch(mut self) -> (Body, FunctionBuilderScratch) {
        self.seal_all_blocks();
        self.body.resolve_aliases_with_scratch(&mut self.tmp_args);
        let scratch = FunctionBuilderScratch {
            variables: self.variables,
            last_def: self.last_def,
            defs: self.defs,
            sealed: self.sealed,
            preds: self.preds,
            incomplete: self.incomplete,
            variable_params: self.variable_params,
            chain: self.chain,
            tmp_args: self.tmp_args,
        };
        (self.body, scratch)
    }

    pub fn into_scratch(self) -> FunctionBuilderScratch {
        FunctionBuilderScratch {
            variables: self.variables,
            last_def: self.last_def,
            defs: self.defs,
            sealed: self.sealed,
            preds: self.preds,
            incomplete: self.incomplete,
            variable_params: self.variable_params,
            chain: self.chain,
            tmp_args: self.tmp_args,
        }
    }

    pub fn ins(&mut self, data: InstData, result_types: &[Type]) -> Inst {
        let block = self.current.expect("instruction outside a block");
        let inst = self.body.append_inst(block, data, result_types);
        if data.is_terminator() {
            match data {
                InstData::Jump { dest } => self.record_pred(block, dest, 0),
                InstData::Brif { then_dest, else_dest, .. } => {
                    self.record_pred(block, then_dest, 0);
                    self.record_pred(block, else_dest, 0);
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    self.record_pred(block, normal, 0);
                    self.record_pred(block, cleanup, 1);
                }
                InstData::Switch { table, .. } => {
                    let count = self.body.jump_tables[table].cases.len();
                    for i in 0..count {
                        let call = self.body.jump_tables[table].cases[i].1;
                        self.record_pred(block, call, 0);
                    }
                    let default = self.body.jump_tables[table].default;
                    self.record_pred(block, default, 0);
                }
                _ => {}
            }
            self.current = None;
        }
        inst
    }

    fn record_pred(&mut self, from: Block, call: BlockCall, skip: u32) {
        let target = self.body.block_calls[call].block;
        assert!(!self.sealed.contains(target), "branch to a sealed block");
        self.preds[target].push((from, call, skip));
    }

    fn ins1(&mut self, data: InstData, ty: Type) -> Value {
        let inst = self.ins(data, &[ty]);
        self.body.inst_results(inst)[0]
    }

    pub fn iconst(&mut self, ty: Type, imm: u128) -> Value {
        assert!(!ty.is_float(), "iconst of a float type");
        self.ins1(InstData::Iconst { ty, imm: imm & ty.mask() }, ty)
    }

    pub fn fconst(&mut self, ty: Type, bits: u64) -> Value {
        assert!(ty.is_float(), "fconst of an int type");
        self.ins1(InstData::Fconst { ty, bits }, ty)
    }

    pub fn f64const(&mut self, value: f64) -> Value {
        self.fconst(Type::F64, value.to_bits())
    }

    pub fn f32const(&mut self, value: f32) -> Value {
        self.fconst(Type::F32, u64::from(value.to_bits()))
    }

    pub fn unary(&mut self, op: UnaryOp, arg: Value) -> Value {
        let ty = self.body.value_type(arg);
        self.ins1(InstData::Unary { op, arg }, ty)
    }

    pub fn binary(&mut self, op: BinaryOp, lhs: Value, rhs: Value) -> Value {
        let ty = self.body.value_type(lhs);
        self.ins1(InstData::Binary { op, args: [lhs, rhs] }, ty)
    }

    pub fn overflow(&mut self, op: OverflowOp, lhs: Value, rhs: Value) -> (Value, Value) {
        let ty = self.body.value_type(lhs);
        let inst = self.ins(InstData::Overflow { op, args: [lhs, rhs] }, &[ty, Type::I8]);
        let results = self.body.inst_results(inst);
        (results[0], results[1])
    }

    pub fn icmp(&mut self, cond: IntCC, lhs: Value, rhs: Value) -> Value {
        self.ins1(InstData::Icmp { cond, args: [lhs, rhs] }, Type::I8)
    }

    pub fn fcmp(&mut self, cond: FloatCC, lhs: Value, rhs: Value) -> Value {
        self.ins1(InstData::Fcmp { cond, args: [lhs, rhs] }, Type::I8)
    }

    pub fn select(&mut self, cond: Value, if_true: Value, if_false: Value) -> Value {
        let ty = self.body.value_type(if_true);
        self.ins1(
            InstData::Select {
                args: [cond, if_true, if_false],
            },
            ty,
        )
    }

    pub fn vector(&mut self, op: crate::vector::VectorOp, lanes: crate::vector::Lanes, lhs: Value, rhs: Value) -> Value {
        self.ins1(
            InstData::Vector {
                op,
                lanes,
                args: [lhs, rhs],
            },
            Type::V128,
        )
    }

    pub fn vector_shift(&mut self, op: crate::vector::VectorShiftOp, lanes: crate::vector::Lanes, vector: Value, amount: Value) -> Value {
        self.ins1(
            InstData::VectorShift {
                op,
                lanes,
                args: [vector, amount],
            },
            Type::V128,
        )
    }

    pub fn splat(&mut self, lanes: crate::vector::Lanes, arg: Value) -> Value {
        self.ins1(InstData::Splat { lanes, arg }, Type::V128)
    }

    pub fn extract_lane(&mut self, lanes: crate::vector::Lanes, arg: Value, lane: u8) -> Value {
        self.ins1(InstData::ExtractLane { lanes, lane, arg }, lanes.lane())
    }

    pub fn insert_lane(&mut self, lanes: crate::vector::Lanes, vector: Value, scalar: Value, lane: u8) -> Value {
        self.ins1(
            InstData::InsertLane {
                lanes,
                lane,
                args: [vector, scalar],
            },
            Type::V128,
        )
    }

    pub fn shuffle(&mut self, lhs: Value, rhs: Value, mask: [u8; 16]) -> Value {
        let mask = self.body.make_shuffle(mask);
        self.ins1(InstData::Shuffle { args: [lhs, rhs], mask }, Type::V128)
    }

    pub fn movemask(&mut self, lanes: crate::vector::Lanes, arg: Value) -> Value {
        self.ins1(InstData::Movemask { lanes, arg }, Type::I32)
    }

    pub fn vector_reduce(&mut self, op: crate::vector::VectorReduceOp, lanes: crate::vector::Lanes, arg: Value) -> Value {
        self.ins1(InstData::VectorReduce { op, lanes, arg }, lanes.lane())
    }

    pub fn x86(&mut self, op: crate::vector::X86Op, args: &[Value], imm: u8) -> Value {
        let args = self.body.make_list(args);
        self.ins1(InstData::X86 { op, imm, args }, op.result_type())
    }

    pub fn arm(&mut self, op: crate::vector::ArmOp, args: &[Value]) -> Value {
        let args = self.body.make_list(args);
        self.ins1(InstData::Arm { op, args }, op.result_type())
    }

    pub fn kernel(&mut self, kernel: crate::kernel::Kernel, args: &[Value]) -> Vec<Value> {
        let args = self.body.make_list(args);
        let inst = self.ins(InstData::Kernel { kernel, args }, kernel.info().results);
        self.body.inst_results(inst).to_vec()
    }

    pub fn cast(&mut self, op: CastOp, to: Type, arg: Value) -> Value {
        self.ins1(InstData::Cast { op, to, arg }, to)
    }

    pub fn load(&mut self, ty: Type, flags: MemFlags, addr: Value, offset: i32) -> Value {
        self.ins1(InstData::Load { ty, flags, offset, addr }, ty)
    }

    pub fn store(&mut self, flags: MemFlags, value: Value, addr: Value, offset: i32) {
        self.ins(
            InstData::Store {
                flags,
                offset,
                args: [value, addr],
            },
            &[],
        );
    }

    pub fn stack_addr(&mut self, slot: StackSlot, offset: i32) -> Value {
        self.ins1(InstData::StackAddr { slot, offset }, Type::Ptr)
    }

    pub fn func_addr(&mut self, func: FuncId) -> Value {
        self.ins1(InstData::FuncAddr { func }, Type::Ptr)
    }

    pub fn data_addr(&mut self, data: DataId, offset: i32) -> Value {
        self.ins1(InstData::DataAddr { data, offset }, Type::Ptr)
    }

    pub fn tls_addr(&mut self, data: DataId) -> Value {
        self.ins1(InstData::TlsAddr { data }, Type::Ptr)
    }

    pub fn call(&mut self, func: FuncId, args: &[Value], returns: &[Type]) -> Vec<Value> {
        self.call_with(Callee::Direct(func), args, returns)
    }

    pub fn call_indirect(&mut self, sig: SigId, callee: Value, args: &[Value], returns: &[Type]) -> Vec<Value> {
        self.tmp_args.clear();
        self.tmp_args.reserve(args.len() + 1);
        self.tmp_args.push(callee);
        self.tmp_args.extend_from_slice(args);
        let list = self.body.make_list(&self.tmp_args);
        let inst = self.ins(
            InstData::Call {
                callee: Callee::Indirect(sig),
                args: list,
            },
            returns,
        );
        self.body.inst_results(inst).to_vec()
    }

    pub fn call_with(&mut self, callee: Callee, args: &[Value], returns: &[Type]) -> Vec<Value> {
        let args = self.body.make_list(args);
        let inst = self.ins(InstData::Call { callee, args }, returns);
        self.body.inst_results(inst).to_vec()
    }

    pub fn call_with_into(&mut self, callee: Callee, args: &[Value], returns: &[Type], out: &mut Vec<Value>) {
        out.clear();
        let args = self.body.make_list(args);
        let inst = self.ins(InstData::Call { callee, args }, returns);
        out.extend_from_slice(self.body.inst_results(inst));
    }

    pub fn tail_call(&mut self, func: FuncId, args: &[Value]) {
        self.tail_call_with(Callee::Direct(func), args);
    }

    pub fn tail_call_indirect(&mut self, sig: SigId, callee: Value, args: &[Value]) {
        self.tmp_args.clear();
        self.tmp_args.reserve(args.len() + 1);
        self.tmp_args.push(callee);
        self.tmp_args.extend_from_slice(args);
        let list = self.body.make_list(&self.tmp_args);
        self.ins(
            InstData::TailCall {
                callee: Callee::Indirect(sig),
                args: list,
            },
            &[],
        );
    }

    pub fn tail_call_with(&mut self, callee: Callee, args: &[Value]) {
        let args = self.body.make_list(args);
        self.ins(InstData::TailCall { callee, args }, &[]);
    }

    pub fn invoke(
        &mut self,
        callee: Callee,
        args: &[Value],
        returns: &[Type],
        normal: (Block, &[Value]),
        cleanup: (Block, &[Value]),
    ) -> Vec<Value> {
        let args = self.body.make_list(args);
        let normal = self.body.make_block_call(normal.0, normal.1);
        let cleanup = self.body.make_block_call(cleanup.0, cleanup.1);
        let inst = self.ins(
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            },
            returns,
        );
        self.body.inst_results(inst).to_vec()
    }

    pub fn invoke_into(
        &mut self,
        callee: Callee,
        args: &[Value],
        returns: &[Type],
        normal: (Block, &[Value]),
        cleanup: (Block, &[Value]),
        out: &mut Vec<Value>,
    ) {
        out.clear();
        let args = self.body.make_list(args);
        let normal = self.body.make_block_call(normal.0, normal.1);
        let cleanup = self.body.make_block_call(cleanup.0, cleanup.1);
        let inst = self.ins(
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            },
            returns,
        );
        out.extend_from_slice(self.body.inst_results(inst));
    }

    pub fn memcpy(&mut self, dst: Value, src: Value, len: Value) {
        self.ins(InstData::Memcpy { args: [dst, src, len] }, &[]);
    }

    pub fn memmove(&mut self, dst: Value, src: Value, len: Value) {
        self.ins(InstData::Memmove { args: [dst, src, len] }, &[]);
    }

    pub fn memset(&mut self, dst: Value, byte: Value, len: Value) {
        self.ins(InstData::Memset { args: [dst, byte, len] }, &[]);
    }

    pub fn atomic_load(&mut self, ty: Type, order: AtomicOrdering, addr: Value) -> Value {
        self.ins1(InstData::AtomicLoad { ty, order, addr }, ty)
    }

    pub fn atomic_store(&mut self, order: AtomicOrdering, value: Value, addr: Value) {
        self.ins(
            InstData::AtomicStore {
                order,
                args: [value, addr],
            },
            &[],
        );
    }

    pub fn atomic_rmw(&mut self, op: RmwOp, order: AtomicOrdering, addr: Value, value: Value) -> Value {
        let ty = self.body.value_type(value);
        self.ins1(
            InstData::AtomicRmw {
                ty,
                op,
                order,
                args: [addr, value],
            },
            ty,
        )
    }

    pub fn atomic_cas(
        &mut self,
        success: AtomicOrdering,
        failure: AtomicOrdering,
        addr: Value,
        expected: Value,
        replacement: Value,
    ) -> (Value, Value) {
        let ty = self.body.value_type(expected);
        let inst = self.ins(
            InstData::AtomicCas {
                ty,
                success,
                failure,
                args: [addr, expected, replacement],
            },
            &[ty, Type::I8],
        );
        let results = self.body.inst_results(inst);
        (results[0], results[1])
    }

    pub fn fence(&mut self, order: AtomicOrdering) {
        self.ins(InstData::Fence { order }, &[]);
    }

    pub fn jump(&mut self, block: Block, args: &[Value]) {
        let dest = self.body.make_block_call(block, args);
        self.ins(InstData::Jump { dest }, &[]);
    }

    pub fn brif(&mut self, cond: Value, then_block: Block, then_args: &[Value], else_block: Block, else_args: &[Value]) {
        let then_dest = self.body.make_block_call(then_block, then_args);
        let else_dest = self.body.make_block_call(else_block, else_args);
        self.ins(
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            },
            &[],
        );
    }

    pub fn switch(&mut self, arg: Value, cases: &[(u128, Block)], default: Block) {
        let mut sorted: Vec<(u128, BlockCall)> = Vec::with_capacity(cases.len());
        for (value, block) in cases {
            let call = self.body.make_block_call(*block, &[]);
            sorted.push((*value, call));
        }
        sorted.sort_by_key(|case| case.0);
        let default = self.body.make_block_call(default, &[]);
        let table = self.body.make_jump_table(sorted, default);
        self.ins(InstData::Switch { arg, table }, &[]);
    }

    pub fn ret(&mut self, values: &[Value]) {
        let args: ValueList = self.body.make_list(values);
        self.ins(InstData::Return { args }, &[]);
    }

    pub fn unreachable(&mut self) {
        self.ins(InstData::Unreachable, &[]);
    }

    pub fn trap(&mut self) {
        self.ins(InstData::Trap, &[]);
    }
}
