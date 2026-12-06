use crate::entity::{Block, BlockCall, DataId, FuncId, Inst, SigId, StackSlot, Value};
use crate::function::{Body, ValueDef};
use crate::inst::{AtomicOrdering, BinaryOp, Callee, CastOp, FloatCC, InstData, IntCC, MemFlags, OverflowOp, RmwOp, UnaryOp, ValueList};
use crate::module::Signature;
use crate::types::Type;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Variable(pub u32);

pub struct FunctionBuilder {
    pub body: Body,
    current: Option<Block>,
    variables: Vec<Type>,
    defs: HashMap<(Block, Variable), Value>,
    sealed: Vec<bool>,
    preds: Vec<Vec<(Block, BlockCall, u32)>>,
    incomplete: Vec<Vec<(Variable, Value)>>,
    variable_params: Vec<u32>,
}

impl FunctionBuilder {
    pub fn new(sig: &Signature) -> FunctionBuilder {
        let mut builder = FunctionBuilder {
            body: Body::default(),
            current: None,
            variables: Vec::new(),
            defs: HashMap::new(),
            sealed: Vec::new(),
            preds: Vec::new(),
            incomplete: Vec::new(),
            variable_params: Vec::new(),
        };
        let entry = builder.create_block();
        for param in &sig.params {
            builder.append_block_param(entry, param.ty);
        }
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        builder
    }

    pub fn entry_block(&self) -> Block {
        Block(0)
    }

    pub fn create_block(&mut self) -> Block {
        let block = self.body.make_block();
        self.body.layout.push(block);
        self.sealed.push(false);
        self.preds.push(Vec::new());
        self.incomplete.push(Vec::new());
        self.variable_params.push(0);
        block
    }

    pub fn set_cold(&mut self, block: Block) {
        self.body.blocks[block.index()].cold = true;
    }

    pub fn set_catch(&mut self, block: Block) {
        self.body.blocks[block.index()].catch = true;
    }

    pub fn append_block_param(&mut self, block: Block, ty: Type) -> Value {
        assert!(
            self.variable_params[block.index()] == 0,
            "explicit block params must precede variable params"
        );
        assert!(
            self.preds[block.index()].is_empty(),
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
        let var = Variable(self.variables.len() as u32);
        self.variables.push(ty);
        var
    }

    pub fn var_type(&self, var: Variable) -> Type {
        self.variables[var.0 as usize]
    }

    pub fn def_var(&mut self, var: Variable, value: Value) {
        let block = self.current.expect("def_var outside a block");
        assert!(self.body.value_type(value) == self.var_type(var), "def_var type mismatch");
        self.defs.insert((block, var), value);
    }

    pub fn use_var(&mut self, var: Variable) -> Value {
        let block = self.current.expect("use_var outside a block");
        self.read_var(var, block)
    }

    fn read_var(&mut self, var: Variable, block: Block) -> Value {
        let mut chain: Vec<Block> = Vec::new();
        let mut at = block;
        let found = loop {
            if let Some(value) = self.defs.get(&(at, var)) {
                break self.body.resolve(*value);
            }
            if !self.sealed[at.index()] {
                let param = self.add_variable_param(at, var);
                self.incomplete[at.index()].push((var, param));
                break param;
            }
            let preds = &self.preds[at.index()];
            if preds.len() == 1 && chain.len() <= self.body.blocks.len() {
                let pred = preds[0].0;
                chain.push(at);
                at = pred;
                continue;
            }
            if preds.len() <= 1 {
                break self.undefined(at, var);
            }
            let param = self.add_variable_param(at, var);
            break self.add_param_operands(var, at, param);
        };
        for visited in chain {
            self.defs.insert((visited, var), found);
        }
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
        self.body.blocks[block.index()].insts.insert(0, inst);
        let value = self.body.inst_results(inst)[0];
        self.defs.insert((block, var), value);
        value
    }

    fn add_variable_param(&mut self, block: Block, var: Variable) -> Value {
        let ty = self.var_type(var);
        let param = self.body.append_block_param(block, ty);
        self.variable_params[block.index()] += 1;
        self.defs.insert((block, var), param);
        param
    }

    fn add_param_operands(&mut self, var: Variable, block: Block, param: Value) -> Value {
        let preds = self.preds[block.index()].clone();
        let mut same: Option<Value> = None;
        let mut trivial = true;
        for (pred, call, _) in &preds {
            let value = self.read_var(var, *pred);
            self.push_block_call_arg(*call, value);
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
        let data = self.body.block_calls[call.index()];
        let mut args: Vec<Value> = self.body.list(data.args).to_vec();
        if data.args.start as usize + data.args.len() == self.body.pool.len() && !data.args.is_empty() {
            self.body.pool.push(value);
            self.body.block_calls[call.index()].args.len += 1;
            return;
        }
        args.push(value);
        let list = self.body.make_list(&args);
        self.body.block_calls[call.index()].args = list;
    }

    fn remove_param(&mut self, block: Block, param: Value, replacement: Value) {
        let ValueDef::Param(owner, index) = self.body.values[param.index()].def else {
            panic!("removing a value that is not a block param");
        };
        assert!(owner == block, "param belongs to another block");
        let index = index as usize;
        let params = &mut self.body.blocks[block.index()].params;
        params.remove(index);
        let shifted: Vec<Value> = params[index..].to_vec();
        for value in shifted {
            if let ValueDef::Param(_, position) = &mut self.body.values[value.index()].def {
                *position -= 1;
            }
        }
        self.body.values[param.index()].def = ValueDef::Alias(replacement);
        self.variable_params[block.index()] -= 1;
        let preds = self.preds[block.index()].clone();
        for (_, call, skip) in preds {
            assert!(index >= skip as usize, "removed param precedes the edge's arguments");
            let arg_index = index - skip as usize;
            let list = self.body.block_calls[call.index()].args;
            if list.len() <= arg_index {
                continue;
            }
            let start = list.start as usize;
            self.body
                .pool
                .copy_within(start + arg_index + 1..start + list.len(), start + arg_index);
            self.body.block_calls[call.index()].args.len -= 1;
        }
    }

    pub fn seal_block(&mut self, block: Block) {
        if self.sealed[block.index()] {
            return;
        }
        self.sealed[block.index()] = true;
        let pending = std::mem::take(&mut self.incomplete[block.index()]);
        for (var, param) in pending {
            if let ValueDef::Alias(_) = self.body.values[param.index()].def {
                continue;
            }
            self.add_param_operands(var, block, param);
        }
    }

    pub fn seal_all_blocks(&mut self) {
        for index in 0..self.body.blocks.len() {
            self.seal_block(Block::new(index));
        }
    }

    pub fn finish(mut self) -> Body {
        self.seal_all_blocks();
        self.body.resolve_aliases();
        self.body
    }

    pub fn ins(&mut self, data: InstData, result_types: &[Type]) -> Inst {
        let block = self.current.expect("instruction outside a block");
        let inst = self.body.append_inst(block, data, result_types);
        if data.is_terminator() {
            let cleanup = match data {
                InstData::Invoke { cleanup, .. } => Some(cleanup),
                _ => None,
            };
            for call in self.body.successors(inst) {
                let target = self.body.block_calls[call.index()].block;
                assert!(!self.sealed[target.index()], "branch to a sealed block");
                let skip = u32::from(Some(call) == cleanup);
                self.preds[target.index()].push((block, call, skip));
            }
            self.current = None;
        }
        inst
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

    pub fn x86(&mut self, op: crate::vector::X86Op, args: &[Value], imm: u8) -> Value {
        let args = self.body.make_list(args);
        self.ins1(InstData::X86 { op, imm, args }, op.result_type())
    }

    pub fn arm(&mut self, op: crate::vector::ArmOp, args: &[Value]) -> Value {
        let args = self.body.make_list(args);
        self.ins1(InstData::Arm { op, args }, op.result_type())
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
        let mut all = Vec::with_capacity(args.len() + 1);
        all.push(callee);
        all.extend_from_slice(args);
        self.call_with(Callee::Indirect(sig), &all, returns)
    }

    pub fn call_with(&mut self, callee: Callee, args: &[Value], returns: &[Type]) -> Vec<Value> {
        let args = self.body.make_list(args);
        let inst = self.ins(InstData::Call { callee, args }, returns);
        self.body.inst_results(inst).to_vec()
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
