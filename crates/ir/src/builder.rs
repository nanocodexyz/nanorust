use crate::entity::{Block, BlockCall, DataId, FuncId, Inst, SigId, StackSlot, Value};
use crate::function::{Body, ValueDef};
use crate::hash::FastMap;
use crate::inst::{AtomicOrdering, BinaryOp, Callee, CastOp, FloatCC, InstData, IntCC, MemFlags, OverflowOp, RmwOp, UnaryOp, ValueList};
use crate::module::Signature;
use crate::types::Type;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Variable(pub u32);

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

#[derive(Clone, Copy)]
struct SmallVarDefs {
    entries: [(u32, Value); 4],
    len: u8,
}

impl SmallVarDefs {
    const EMPTY: Self = Self {
        entries: [(u32::MAX, Value(0)); 4],
        len: 0,
    };
}

#[derive(Default)]
pub struct FunctionBuilderScratch {
    variables: Vec<Type>,
    var_def_block: Vec<u32>,
    small_defs: Vec<SmallVarDefs>,
    defs: FastMap<u64, Value>,
    sealed: Vec<bool>,
    preds: Vec<Vec<(Block, BlockCall)>>,
    incomplete: Vec<Vec<(Variable, Value)>>,
    variable_params: Vec<u32>,
    chain: Vec<Block>,
    tmp_args: Vec<Value>,
    cfg_scratch: crate::function::CompactCfgScratch,
}

pub struct FunctionBuilder {
    pub body: Body,
    current: Option<Block>,
    blocks_used: usize,
    pooled: bool,
    compact: bool,
    sealing_all: bool,
    has_aliases: bool,
    const_cache_len: u8,
    const_cache_next: u8,
    const_cache_imm: [u128; 8],
    const_cache_ty: [Type; 8],
    const_cache_val: [Value; 8],
    slot_cache_len: u8,
    slot_cache_next: u8,
    slot_cache_slot: [StackSlot; 8],
    slot_cache_off: [i32; 8],
    slot_cache_val: [Value; 8],
    variables: Vec<Type>,
    var_def_block: Vec<u32>,
    small_defs: Vec<SmallVarDefs>,
    defs: FastMap<u64, Value>,
    sealed: Vec<bool>,
    preds: Vec<Vec<(Block, BlockCall)>>,
    incomplete: Vec<Vec<(Variable, Value)>>,
    variable_params: Vec<u32>,
    chain: Vec<Block>,
    tmp_args: Vec<Value>,
    cfg_scratch: crate::function::CompactCfgScratch,
}

impl FunctionBuilder {
    pub fn new(sig: &Signature) -> FunctionBuilder {
        let mut builder = Self::new_with_scratch(sig, take_builder_scratch());
        builder.pooled = true;
        builder
    }

    pub fn new_with_scratch(sig: &Signature, mut scratch: FunctionBuilderScratch) -> FunctionBuilder {
        scratch.variables.clear();
        scratch.var_def_block.clear();
        scratch.small_defs.clear();
        if !scratch.defs.is_empty() {
            scratch.defs.clear();
        }
        scratch.sealed.clear();
        scratch.variable_params.clear();
        scratch.chain.clear();
        scratch.tmp_args.clear();
        let mut builder = FunctionBuilder {
            body: Body::default(),
            current: None,
            blocks_used: 0,
            pooled: false,
            compact: false,
            sealing_all: false,
            has_aliases: false,
            const_cache_len: 0,
            const_cache_next: 0,
            const_cache_imm: [0; 8],
            const_cache_ty: [Type::I8; 8],
            const_cache_val: [Value(0); 8],
            slot_cache_len: 0,
            slot_cache_next: 0,
            slot_cache_slot: [StackSlot(0); 8],
            slot_cache_off: [0; 8],
            slot_cache_val: [Value(0); 8],
            variables: scratch.variables,
            var_def_block: scratch.var_def_block,
            small_defs: scratch.small_defs,
            defs: scratch.defs,
            sealed: scratch.sealed,
            preds: scratch.preds,
            incomplete: scratch.incomplete,
            variable_params: scratch.variable_params,
            chain: scratch.chain,
            tmp_args: scratch.tmp_args,
            cfg_scratch: scratch.cfg_scratch,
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
        self.sealed.reserve(count);
        self.variable_params.reserve(count);
        if self.preds.len() < count {
            self.preds.reserve(count - self.preds.len());
        }
        if self.incomplete.len() < count {
            self.incomplete.reserve(count - self.incomplete.len());
        }
    }

    #[inline(always)]
    pub fn entry_block(&self) -> Block {
        Block(0)
    }

    #[inline]
    pub fn create_block(&mut self) -> Block {
        let index = self.blocks_used;
        let block = self.body.make_block();
        self.blocks_used += 1;
        self.body.layout.push(block);
        self.sealed.push(false);
        if index < self.preds.len() {
            self.preds[index].clear();
        } else {
            self.preds.push(Vec::new());
        }
        if index < self.incomplete.len() {
            self.incomplete[index].clear();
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

    pub fn set_compact(&mut self, compact: bool) {
        self.compact = compact;
        self.const_cache_len = 0;
        self.const_cache_next = 0;
        self.slot_cache_len = 0;
        self.slot_cache_next = 0;
    }

    #[inline]
    pub fn switch_to_block(&mut self, block: Block) {
        assert!(self.body.terminator(block).is_none(), "switching to a terminated block");
        self.current = Some(block);
        self.const_cache_len = 0;
        self.const_cache_next = 0;
        self.slot_cache_len = 0;
        self.slot_cache_next = 0;
    }

    #[inline(always)]
    pub fn current_block(&self) -> Option<Block> {
        self.current
    }

    #[inline(always)]
    pub fn is_terminated(&self) -> bool {
        self.current.is_none()
    }

    #[inline]
    pub fn create_slot(&mut self, size: u32, align: u32) -> StackSlot {
        assert!(align.is_power_of_two(), "slot alignment must be a power of two");
        self.body.make_slot(size, align)
    }

    #[inline]
    pub fn declare_var(&mut self, ty: Type) -> Variable {
        let var = Variable(self.variables.len() as u32);
        self.variables.push(ty);
        self.var_def_block.push(u32::MAX);
        self.small_defs.push(SmallVarDefs::EMPTY);
        var
    }

    #[inline(always)]
    pub fn var_type(&self, var: Variable) -> Type {
        self.variables[var.0 as usize]
    }

    #[inline(always)]
    fn resolve_val(&self, value: Value) -> Value {
        if self.has_aliases { self.body.resolve(value) } else { value }
    }

    #[inline(always)]
    fn write_def(&mut self, block: Block, var: Variable, value: Value) {
        let sd = &mut self.small_defs[var.0 as usize];
        let len = sd.len as usize;
        if len <= 4 {
            for entry in &mut sd.entries[..len] {
                if entry.0 == block.0 {
                    entry.1 = value;
                    return;
                }
            }
            if len < 4 {
                sd.entries[len] = (block.0, value);
                sd.len = (len + 1) as u8;
                return;
            }
            let entries = sd.entries;
            sd.len = 5;
            sd.entries[0] = (block.0, value);
            for (b, v) in entries {
                self.defs.insert(def_key(Block(b), var), v);
            }
            self.defs.insert(def_key(block, var), value);
        } else {
            sd.entries[0] = (block.0, value);
            self.defs.insert(def_key(block, var), value);
        }
    }

    #[inline(always)]
    fn lookup_def(&self, block: Block, var: Variable) -> Option<Value> {
        let sd = &self.small_defs[var.0 as usize];
        let len = sd.len as usize;
        if len <= 4 {
            for &(b, v) in &sd.entries[..len] {
                if b == block.0 {
                    return Some(v);
                }
            }
            return None;
        }
        if sd.entries[0].0 == block.0 {
            return Some(sd.entries[0].1);
        }
        self.defs.get(&def_key(block, var)).copied()
    }

    #[inline]
    pub fn def_var(&mut self, var: Variable, value: Value) {
        let block = self.current.expect("def_var outside a block");
        assert!(self.body.value_type(value) == self.var_type(var), "def_var type mismatch");
        let db = &mut self.var_def_block[var.0 as usize];
        if *db == u32::MAX {
            *db = block.0;
        } else if *db != block.0 {
            *db = u32::MAX - 1;
        }
        self.write_def(block, var, value);
    }

    #[inline]
    pub fn use_var(&mut self, var: Variable) -> Value {
        let block = self.current.expect("use_var outside a block");
        if let Some(value) = self.lookup_def(block, var) {
            return self.resolve_val(value);
        }
        self.read_var(var, block)
    }

    fn read_var(&mut self, var: Variable, block: Block) -> Value {
        if let Some(value) = self.lookup_def(block, var) {
            return self.resolve_val(value);
        }
        let single_def_blk = self.var_def_block[var.0 as usize];
        if self.sealing_all
            && single_def_blk == 0
            && let Some(value) = self.lookup_def(Block(0), var)
        {
            return self.resolve_val(value);
        }
        let start = self.chain.len();
        let mut at = block;
        let found = loop {
            if let Some(value) = self.lookup_def(at, var) {
                break self.resolve_val(value);
            }
            if !self.sealed[at.index()] {
                let param = self.add_variable_param(at, var);
                self.incomplete[at.index()].push((var, param));
                break param;
            }
            let preds = &self.preds[at.index()];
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
        let chain_len = self.chain.len() - start;
        if chain_len >= 8 {
            let mut idx = start;
            while idx < self.chain.len() {
                let visited = self.chain[idx];
                self.write_def(visited, var, found);
                idx += 8;
            }
            let last = self.chain[self.chain.len() - 1];
            self.write_def(last, var, found);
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
        self.variable_params[block.index()] += 1;
        self.write_def(block, var, param);
        param
    }

    fn remove_unfilled_param(&mut self, block: Block, param: Value, replacement: Value) {
        let ValueDef::Param(owner, index) = self.body.values[param].def else {
            panic!("removing a value that is not a block param");
        };
        assert!(owner == block, "param belongs to another block");
        let index = index as usize;
        let params = &mut self.body.blocks[block].params;
        if index + 1 == params.len() {
            params.pop();
        } else {
            params.remove(index);
            for &value in &params[index..] {
                if let ValueDef::Param(_, position) = &mut self.body.values[value].def {
                    *position -= 1;
                }
            }
        }
        self.body.values[param].def = ValueDef::Alias(replacement);
        self.has_aliases = true;
        self.variable_params[block.index()] -= 1;
    }

    fn add_param_operands(&mut self, var: Variable, block: Block, param: Value) -> Value {
        let pred_count = self.preds[block.index()].len();
        if pred_count == 0 {
            return param;
        }
        if pred_count == 1 {
            let (pred, call) = self.preds[block.index()][0];
            let raw = self.read_var(var, pred);
            let resolved = self.resolve_val(raw);
            if resolved != param {
                self.remove_unfilled_param(block, param, resolved);
                return resolved;
            }
            self.push_block_call_arg(call, raw);
            return param;
        }
        let mut inline_vals = [Value(0); 8];
        let mut overflow_vals: Vec<Value> = Vec::new();
        let mut same: Option<Value> = None;
        let mut trivial = true;
        for i in 0..pred_count {
            let pred = self.preds[block.index()][i].0;
            let raw = self.read_var(var, pred);
            if pred_count <= 8 {
                inline_vals[i] = raw;
            } else {
                overflow_vals.push(raw);
            }
            let value = self.resolve_val(raw);
            if value == param || Some(value) == same {
                continue;
            }
            if same.is_some() {
                trivial = false;
            }
            same = Some(value);
        }
        if trivial && let Some(replacement) = same {
            self.remove_unfilled_param(block, param, replacement);
            return replacement;
        }
        for i in 0..pred_count {
            let call = self.preds[block.index()][i].1;
            let raw = if pred_count <= 8 { inline_vals[i] } else { overflow_vals[i] };
            self.push_block_call_arg(call, raw);
        }
        param
    }

    #[inline]
    fn push_block_call_arg(&mut self, call: BlockCall, value: Value) {
        let data = self.body.block_calls[call];
        if data.args.is_empty() {
            let start = self.body.pool.len();
            assert!(start < u32::MAX as usize, "value pool overflow");
            self.body.pool.push(value);
            self.body.block_calls[call].args = ValueList {
                start: start as u32,
                len: 1,
            };
            return;
        }
        if data.args.start as usize + data.args.len() == self.body.pool.len() {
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

    pub fn seal_block(&mut self, block: Block) {
        let bi = block.index();
        if self.sealed[bi] {
            return;
        }
        self.sealed[bi] = true;
        if self.incomplete[bi].is_empty() {
            return;
        }
        let mut pending = std::mem::take(&mut self.incomplete[bi]);
        for &(var, param) in &pending {
            if let ValueDef::Alias(_) = self.body.values[param].def {
                continue;
            }
            if self.sealing_all
                && self.var_def_block[var.0 as usize] == 0
                && !self.preds[bi].is_empty()
                && let Some(val) = self.lookup_def(Block(0), var)
            {
                let resolved = self.resolve_val(val);
                if resolved != param {
                    self.remove_unfilled_param(block, param, resolved);
                    continue;
                }
            }
            self.add_param_operands(var, block, param);
        }
        pending.clear();
        self.incomplete[bi] = pending;
    }

    pub fn seal_all_blocks(&mut self) {
        let len = self.body.blocks.len();
        if len <= 1 {
            return;
        }
        self.sealing_all = true;
        for index in 1..len {
            self.seal_block(Block::new(index));
        }
        self.sealing_all = false;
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
        if self.has_aliases {
            self.body.resolve_aliases_with_scratch(&mut self.tmp_args);
        }
        if self.compact {
            self.body.compact_cfg_with_scratch(&mut self.cfg_scratch);
        }
        let scratch = FunctionBuilderScratch {
            variables: self.variables,
            var_def_block: self.var_def_block,
            small_defs: self.small_defs,
            defs: self.defs,
            sealed: self.sealed,
            preds: self.preds,
            incomplete: self.incomplete,
            variable_params: self.variable_params,
            chain: self.chain,
            tmp_args: self.tmp_args,
            cfg_scratch: self.cfg_scratch,
        };
        (self.body, scratch)
    }

    pub fn into_scratch(self) -> FunctionBuilderScratch {
        FunctionBuilderScratch {
            variables: self.variables,
            var_def_block: self.var_def_block,
            small_defs: self.small_defs,
            defs: self.defs,
            sealed: self.sealed,
            preds: self.preds,
            incomplete: self.incomplete,
            variable_params: self.variable_params,
            chain: self.chain,
            tmp_args: self.tmp_args,
            cfg_scratch: self.cfg_scratch,
        }
    }

    pub fn ins(&mut self, data: InstData, result_types: &[Type]) -> Inst {
        let block = self.current.expect("instruction outside a block");
        let inst = self.body.append_inst(block, data, result_types);
        if data.is_terminator() {
            match data {
                InstData::Jump { dest } => self.record_pred(block, dest),
                InstData::Brif { then_dest, else_dest, .. } => {
                    self.record_pred(block, then_dest);
                    self.record_pred(block, else_dest);
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    self.record_pred(block, normal);
                    self.record_pred(block, cleanup);
                }
                InstData::Switch { table, .. } => {
                    let count = self.body.jump_tables[table].cases.len();
                    for i in 0..count {
                        let call = self.body.jump_tables[table].cases[i].1;
                        self.record_pred(block, call);
                    }
                    let default = self.body.jump_tables[table].default;
                    self.record_pred(block, default);
                }
                _ => {}
            }
            self.current = None;
        }
        inst
    }

    #[inline]
    fn record_pred(&mut self, from: Block, call: BlockCall) {
        let target = self.body.block_calls[call].block;
        assert!(!self.sealed[target.index()], "branch to a sealed block");
        self.preds[target.index()].push((from, call));
    }

    #[inline(always)]
    fn ins0(&mut self, data: InstData) {
        let block = self.current.expect("instruction outside a block");
        self.body.append_inst0(block, data);
    }

    #[inline(always)]
    fn ins1(&mut self, data: InstData, ty: Type) -> Value {
        let block = self.current.expect("instruction outside a block");
        self.body.append_inst1(block, data, ty)
    }

    #[inline]
    pub fn iconst(&mut self, ty: Type, imm: u128) -> Value {
        assert!(!ty.is_float(), "iconst of a float type");
        let masked = imm & ty.mask();
        if self.compact {
            let n = self.const_cache_len as usize;
            for i in 0..n {
                if self.const_cache_imm[i] == masked && self.const_cache_ty[i] == ty {
                    return self.const_cache_val[i];
                }
            }
            let value = self.ins1(InstData::Iconst { ty, imm: masked }, ty);
            if n < 8 {
                self.const_cache_ty[n] = ty;
                self.const_cache_imm[n] = masked;
                self.const_cache_val[n] = value;
                self.const_cache_len = (n + 1) as u8;
            } else {
                let idx = self.const_cache_next as usize;
                self.const_cache_ty[idx] = ty;
                self.const_cache_imm[idx] = masked;
                self.const_cache_val[idx] = value;
                self.const_cache_next = ((idx + 1) & 7) as u8;
            }
            return value;
        }
        self.ins1(InstData::Iconst { ty, imm: masked }, ty)
    }

    #[inline]
    pub fn fconst(&mut self, ty: Type, bits: u64) -> Value {
        assert!(ty.is_float(), "fconst of an int type");
        self.ins1(InstData::Fconst { ty, bits }, ty)
    }

    #[inline]
    pub fn f64const(&mut self, value: f64) -> Value {
        self.fconst(Type::F64, value.to_bits())
    }

    #[inline]
    pub fn f32const(&mut self, value: f32) -> Value {
        self.fconst(Type::F32, u64::from(value.to_bits()))
    }

    #[inline]
    pub fn unary(&mut self, op: UnaryOp, arg: Value) -> Value {
        let ty = self.body.value_type(arg);
        self.ins1(InstData::Unary { op, arg }, ty)
    }

    #[inline]
    pub fn binary(&mut self, op: BinaryOp, lhs: Value, rhs: Value) -> Value {
        if self.compact {
            match op {
                BinaryOp::Iadd => {
                    if let ValueDef::Result(r_inst, 0) = self.body.values[rhs].def
                        && let InstData::Iconst { imm, .. } = self.body.insts[r_inst]
                    {
                        if imm == 0 {
                            return lhs;
                        }
                        if let Ok(off_i32) = i32::try_from(imm)
                            && let ValueDef::Result(l_inst, 0) = self.body.values[lhs].def
                        {
                            match self.body.insts[l_inst] {
                                InstData::StackAddr { slot, offset } => {
                                    if let Some(sum) = offset.checked_add(off_i32) {
                                        return self.stack_addr(slot, sum);
                                    }
                                }
                                InstData::DataAddr { data, offset } => {
                                    if let Some(sum) = offset.checked_add(off_i32) {
                                        return self.data_addr(data, sum);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                BinaryOp::Isub => {
                    if let ValueDef::Result(r_inst, 0) = self.body.values[rhs].def
                        && let InstData::Iconst { imm: 0, .. } = self.body.insts[r_inst]
                    {
                        return lhs;
                    }
                }
                BinaryOp::Imul => {
                    if let ValueDef::Result(r_inst, 0) = self.body.values[rhs].def
                        && let InstData::Iconst { imm, .. } = self.body.insts[r_inst]
                    {
                        if imm == 1 {
                            return lhs;
                        }
                        if imm == 0 {
                            return rhs;
                        }
                    } else if let ValueDef::Result(l_inst, 0) = self.body.values[lhs].def
                        && let InstData::Iconst { imm, .. } = self.body.insts[l_inst]
                    {
                        if imm == 1 {
                            return rhs;
                        }
                        if imm == 0 {
                            return lhs;
                        }
                    }
                }
                _ => {}
            }
        }
        let ty = self.body.value_type(lhs);
        self.ins1(InstData::Binary { op, args: [lhs, rhs] }, ty)
    }

    pub fn overflow(&mut self, op: OverflowOp, lhs: Value, rhs: Value) -> (Value, Value) {
        let ty = self.body.value_type(lhs);
        let inst = self.ins(InstData::Overflow { op, args: [lhs, rhs] }, &[ty, Type::I8]);
        let results = self.body.inst_results(inst);
        (results[0], results[1])
    }

    #[inline]
    pub fn icmp(&mut self, cond: IntCC, lhs: Value, rhs: Value) -> Value {
        self.ins1(InstData::Icmp { cond, args: [lhs, rhs] }, Type::I8)
    }

    #[inline]
    pub fn fcmp(&mut self, cond: FloatCC, lhs: Value, rhs: Value) -> Value {
        self.ins1(InstData::Fcmp { cond, args: [lhs, rhs] }, Type::I8)
    }

    #[inline]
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

    #[inline]
    pub fn cast(&mut self, op: CastOp, to: Type, arg: Value) -> Value {
        if self.compact && op == CastOp::Bitcast {
            if self.body.value_type(arg) == to {
                return arg;
            }
            if to == Type::Ptr
                && let ValueDef::Result(a_inst, 0) = self.body.values[arg].def
                && let InstData::Iconst { ty: Type::I64, imm } = self.body.insts[a_inst]
            {
                return self.iconst(Type::Ptr, imm);
            }
        }
        self.ins1(InstData::Cast { op, to, arg }, to)
    }

    #[inline]
    pub fn load(&mut self, ty: Type, flags: MemFlags, addr: Value, offset: i32) -> Value {
        self.ins1(InstData::Load { ty, flags, offset, addr }, ty)
    }

    #[inline]
    pub fn store(&mut self, flags: MemFlags, value: Value, addr: Value, offset: i32) {
        self.ins0(InstData::Store {
            flags,
            offset,
            args: [value, addr],
        });
    }

    #[inline]
    pub fn stack_addr(&mut self, slot: StackSlot, offset: i32) -> Value {
        if self.compact {
            let n = self.slot_cache_len as usize;
            for i in 0..n {
                if self.slot_cache_slot[i] == slot && self.slot_cache_off[i] == offset {
                    return self.slot_cache_val[i];
                }
            }
            let value = self.ins1(InstData::StackAddr { slot, offset }, Type::Ptr);
            if n < 8 {
                self.slot_cache_slot[n] = slot;
                self.slot_cache_off[n] = offset;
                self.slot_cache_val[n] = value;
                self.slot_cache_len = (n + 1) as u8;
            } else {
                let idx = self.slot_cache_next as usize;
                self.slot_cache_slot[idx] = slot;
                self.slot_cache_off[idx] = offset;
                self.slot_cache_val[idx] = value;
                self.slot_cache_next = ((idx + 1) & 7) as u8;
            }
            return value;
        }
        self.ins1(InstData::StackAddr { slot, offset }, Type::Ptr)
    }

    #[inline]
    pub fn func_addr(&mut self, func: FuncId) -> Value {
        self.ins1(InstData::FuncAddr { func }, Type::Ptr)
    }

    #[inline]
    pub fn data_addr(&mut self, data: DataId, offset: i32) -> Value {
        self.ins1(InstData::DataAddr { data, offset }, Type::Ptr)
    }

    #[inline]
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

    #[inline]
    pub fn memcpy(&mut self, dst: Value, src: Value, len: Value) {
        self.ins0(InstData::Memcpy { args: [dst, src, len] });
    }

    #[inline]
    pub fn memmove(&mut self, dst: Value, src: Value, len: Value) {
        self.ins0(InstData::Memmove { args: [dst, src, len] });
    }

    #[inline]
    pub fn memset(&mut self, dst: Value, byte: Value, len: Value) {
        self.ins0(InstData::Memset { args: [dst, byte, len] });
    }

    pub fn atomic_load(&mut self, ty: Type, order: AtomicOrdering, addr: Value) -> Value {
        self.ins1(InstData::AtomicLoad { ty, order, addr }, ty)
    }

    pub fn atomic_store(&mut self, order: AtomicOrdering, value: Value, addr: Value) {
        self.ins0(InstData::AtomicStore {
            order,
            args: [value, addr],
        });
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
        self.ins0(InstData::Fence { order });
    }

    #[inline]
    pub fn jump(&mut self, block: Block, args: &[Value]) {
        let cur = self.current.expect("instruction outside a block");
        let dest = self.body.make_block_call(block, args);
        self.body.append_inst0(cur, InstData::Jump { dest });
        self.record_pred(cur, dest);
        self.current = None;
    }

    #[inline]
    pub fn brif(&mut self, cond: Value, then_block: Block, then_args: &[Value], else_block: Block, else_args: &[Value]) {
        let cur = self.current.expect("instruction outside a block");
        let then_dest = self.body.make_block_call(then_block, then_args);
        let else_dest = self.body.make_block_call(else_block, else_args);
        self.body.append_inst0(
            cur,
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            },
        );
        self.record_pred(cur, then_dest);
        self.record_pred(cur, else_dest);
        self.current = None;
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

    #[inline]
    pub fn ret(&mut self, values: &[Value]) {
        let cur = self.current.expect("instruction outside a block");
        let args: ValueList = self.body.make_list(values);
        self.body.append_inst0(cur, InstData::Return { args });
        self.current = None;
    }

    #[inline]
    pub fn unreachable(&mut self) {
        let cur = self.current.expect("instruction outside a block");
        self.body.append_inst0(cur, InstData::Unreachable);
        self.current = None;
    }

    #[inline]
    pub fn trap(&mut self) {
        let cur = self.current.expect("instruction outside a block");
        self.body.append_inst0(cur, InstData::Trap);
        self.current = None;
    }
}
