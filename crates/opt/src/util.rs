use nanorust_ir::{Block, BlockCall, Body, Inst, InstData, Type, Value, ValueDef};

pub const REPL_CHAIN_MAX: usize = 1 << 20;

pub struct Repl {
    map: Vec<Value>,
    pub changed: bool,
}

impl Repl {
    pub fn new(body: &Body) -> Repl {
        Repl {
            map: (0..body.values.len()).map(Value::new).collect(),
            changed: false,
        }
    }

    pub fn get(&self, mut value: Value) -> Value {
        let mut steps: usize = 0;
        while value.index() < self.map.len() && self.map[value.index()] != value {
            value = self.map[value.index()];
            steps += 1;
            assert!(steps <= REPL_CHAIN_MAX, "replacement cycle");
        }
        value
    }

    pub fn set(&mut self, from: Value, to: Value) {
        let to = self.get(to);
        assert!(from != to, "value replaced by itself");
        if from.index() >= self.map.len() {
            let start = self.map.len();
            self.map.extend((start..=from.index()).map(Value::new));
        }
        assert!(self.map[from.index()] == from, "value replaced twice");
        self.map[from.index()] = to;
        self.changed = true;
    }

    pub fn rewrite_inst(&self, body: &mut Body, inst: Inst) {
        if !self.changed {
            return;
        }
        let mut data = body.insts[inst.index()];
        Body::map_direct_args(&mut data, |value| self.get(value));
        body.insts[inst.index()] = data;
        match data {
            InstData::Call { args, .. } | InstData::Return { args } => self.rewrite_list(body, args.range()),
            InstData::Invoke { args, .. } => self.rewrite_list(body, args.range()),
            _ => {}
        }
        if data.is_terminator() {
            for call in body.successors(inst) {
                let range = body.block_calls[call.index()].args.range();
                self.rewrite_list(body, range);
            }
        }
    }

    fn rewrite_list(&self, body: &mut Body, range: std::ops::Range<usize>) {
        for index in range {
            body.pool[index] = self.get(body.pool[index]);
        }
    }

    pub fn apply(&self, body: &mut Body) {
        if !self.changed {
            return;
        }
        for block_index in 0..body.layout.len() {
            let block = body.layout[block_index];
            for index in 0..body.blocks[block.index()].insts.len() {
                let inst = body.blocks[block.index()].insts[index];
                self.rewrite_inst(body, inst);
            }
        }
    }
}

pub fn def_inst(body: &Body, value: Value) -> Option<Inst> {
    match body.values[value.index()].def {
        ValueDef::Result(inst, _) => Some(inst),
        _ => None,
    }
}

pub fn def_data(body: &Body, value: Value) -> Option<InstData> {
    def_inst(body, value).map(|inst| body.insts[inst.index()])
}

pub fn iconst_of(body: &Body, value: Value) -> Option<u128> {
    match def_data(body, value) {
        Some(InstData::Iconst { imm, .. }) => Some(imm),
        _ => None,
    }
}

pub fn is_pure(data: &InstData) -> bool {
    matches!(
        data,
        InstData::Iconst { .. }
            | InstData::Fconst { .. }
            | InstData::Unary { .. }
            | InstData::Binary { .. }
            | InstData::Overflow { .. }
            | InstData::Icmp { .. }
            | InstData::Fcmp { .. }
            | InstData::Select { .. }
            | InstData::Cast { .. }
            | InstData::StackAddr { .. }
            | InstData::FuncAddr { .. }
            | InstData::DataAddr { .. }
            | InstData::TlsAddr { .. }
    )
}

pub fn can_trap(body: &Body, data: &InstData) -> bool {
    match data {
        InstData::Binary { op, args } => match op {
            nanorust_ir::BinaryOp::Udiv | nanorust_ir::BinaryOp::Urem => iconst_of(body, args[1]).is_none_or(|imm| imm == 0),
            nanorust_ir::BinaryOp::Sdiv | nanorust_ir::BinaryOp::Srem => {
                let ty = body.value_type(args[1]);
                iconst_of(body, args[1]).is_none_or(|imm| imm == 0 || imm == ty.mask())
            }
            _ => false,
        },
        _ => !is_pure(data),
    }
}

pub fn new_inst(body: &mut Body, out: &mut Vec<Inst>, data: InstData, results: &[Type]) -> Inst {
    let inst = body.make_inst(data, results);
    out.push(inst);
    inst
}

pub fn new_value(body: &mut Body, out: &mut Vec<Inst>, data: InstData, ty: Type) -> Value {
    let inst = new_inst(body, out, data, &[ty]);
    body.inst_results(inst)[0]
}

pub fn iconst(body: &mut Body, out: &mut Vec<Inst>, ty: Type, imm: u128) -> Value {
    assert!(ty.is_int(), "iconst of a float type");
    new_value(body, out, InstData::Iconst { ty, imm: imm & ty.mask() }, ty)
}

pub fn zero(body: &mut Body, out: &mut Vec<Inst>, ty: Type) -> Value {
    if ty.is_float() {
        new_value(body, out, InstData::Fconst { ty, bits: 0 }, ty)
    } else {
        iconst(body, out, ty, 0)
    }
}

pub fn set_call(body: &mut Body, call: BlockCall, block: Block, args: &[Value]) {
    let list = body.make_list(args);
    body.block_calls[call.index()] = nanorust_ir::BlockCallData { block, args: list };
}

pub fn remove_block(body: &mut Body, block: Block) {
    let data = &mut body.blocks[block.index()];
    for value in data.params.drain(..) {
        body.values[value.index()].def = ValueDef::Unused;
    }
    data.insts.clear();
    body.layout.retain(|candidate| *candidate != block);
}

pub fn remove_params(body: &mut Body, block: Block, keep: &[bool]) {
    let params = std::mem::take(&mut body.blocks[block.index()].params);
    assert!(params.len() == keep.len(), "one flag per parameter");
    let mut kept = Vec::with_capacity(params.len());
    for (param, keep) in params.into_iter().zip(keep) {
        if *keep {
            body.values[param.index()].def = ValueDef::Param(block, kept.len() as u32);
            kept.push(param);
        } else {
            body.values[param.index()].def = ValueDef::Unused;
        }
    }
    body.blocks[block.index()].params = kept;
}

pub struct Edge {
    pub from: Block,
    pub call: BlockCall,
    pub cleanup: bool,
    pub invoke: bool,
}

pub fn incoming_edges(body: &Body) -> Vec<Vec<Edge>> {
    let mut incoming: Vec<Vec<Edge>> = (0..body.blocks.len()).map(|_| Vec::new()).collect();
    for block in &body.layout {
        let Some(term) = body.terminator(*block) else { continue };
        let cleanup_call = match body.insts[term.index()] {
            InstData::Invoke { cleanup, .. } => Some(cleanup),
            _ => None,
        };
        let invoke = cleanup_call.is_some();
        for call in body.successors(term) {
            let target = body.block_calls[call.index()].block;
            incoming[target.index()].push(Edge {
                from: *block,
                call,
                cleanup: cleanup_call == Some(call),
                invoke,
            });
        }
    }
    incoming
}

pub fn remove_unreachable(body: &mut Body) -> bool {
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![body.entry()];
    seen[body.entry().index()] = true;
    while let Some(block) = stack.pop() {
        for succ in body.successor_blocks(block) {
            if !seen[succ.index()] {
                seen[succ.index()] = true;
                stack.push(succ);
            }
        }
    }
    let dead: Vec<Block> = body.layout.iter().copied().filter(|block| !seen[block.index()]).collect();
    for block in &dead {
        remove_block(body, *block);
    }
    !dead.is_empty()
}

pub fn placed_insts(body: &Body) -> usize {
    body.layout.iter().map(|block| body.blocks[block.index()].insts.len()).sum()
}
