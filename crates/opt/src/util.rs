use nanorust_index::{DenseBitSet, IndexVec};
use nanorust_ir::{Block, BlockCall, Body, Inst, InstData, IntCC, Type, Value, ValueDef};

pub const REPL_CHAIN_MAX: usize = 1 << 20;

pub struct Repl {
    map: IndexVec<Value, Value>,
    capacity: usize,
    pub changed: bool,
}

impl Repl {
    pub fn new(body: &Body) -> Repl {
        Repl {
            map: IndexVec::new(),
            capacity: body.values.len(),
            changed: false,
        }
    }

    #[inline(always)]
    pub fn get(&self, mut value: Value) -> Value {
        let mut steps: usize = 0;
        while value.index() < self.map.len() && self.map[value] != value {
            value = self.map[value];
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
            let end = self.capacity.max(from.index() + 1);
            self.map.extend((start..end).map(Value::new));
        }
        assert!(self.map[from] == from, "value replaced twice");
        self.map[from] = to;
        self.changed = true;
    }

    pub fn unset(&mut self, from: Value) {
        if from.index() < self.map.len() {
            self.map[from] = from;
        }
    }

    pub fn rewrite_inst(&self, body: &mut Body, inst: Inst) {
        if !self.changed {
            return;
        }
        let mut data = body.insts[inst];
        Body::map_direct_args(&mut data, |value| self.get(value));
        body.insts[inst] = data;
        match data {
            InstData::Call { args, .. } | InstData::TailCall { args, .. } | InstData::Return { args } => {
                self.rewrite_list(body, args.range())
            }
            InstData::Invoke { args, .. } | InstData::X86 { args, .. } | InstData::Arm { args, .. } | InstData::Kernel { args, .. } => {
                self.rewrite_list(body, args.range())
            }
            _ => {}
        }
        match data {
            InstData::Jump { dest } => self.rewrite_call(body, dest),
            InstData::Brif { then_dest, else_dest, .. } => {
                self.rewrite_call(body, then_dest);
                self.rewrite_call(body, else_dest);
            }
            InstData::Invoke { normal, cleanup, .. } => {
                self.rewrite_call(body, normal);
                self.rewrite_call(body, cleanup);
            }
            InstData::Switch { table, .. } => {
                let count = body.jump_tables[table].cases.len();
                for index in 0..count {
                    let call = body.jump_tables[table].cases[index].1;
                    self.rewrite_call(body, call);
                }
                let default = body.jump_tables[table].default;
                self.rewrite_call(body, default);
            }
            _ => {}
        }
    }

    fn rewrite_call(&self, body: &mut Body, call: BlockCall) {
        let range = body.block_calls[call].args.range();
        self.rewrite_list(body, range);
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
            for index in 0..body.blocks[block].insts.len() {
                let inst = body.blocks[block].insts[index];
                self.rewrite_inst(body, inst);
            }
        }
    }
}

pub fn def_inst(body: &Body, value: Value) -> Option<Inst> {
    match body.values[value].def {
        ValueDef::Result(inst, _) => Some(inst),
        _ => None,
    }
}

pub fn def_data(body: &Body, value: Value) -> Option<InstData> {
    def_inst(body, value).map(|inst| body.insts[inst])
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
            | InstData::Vector { .. }
            | InstData::VectorShift { .. }
            | InstData::Splat { .. }
            | InstData::ExtractLane { .. }
            | InstData::InsertLane { .. }
            | InstData::Shuffle { .. }
            | InstData::Movemask { .. }
            | InstData::VectorReduce { .. }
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
    if ty.is_vector() {
        return new_value(body, out, InstData::Iconst { ty, imm: 0 }, ty);
    }
    if ty.is_float() {
        new_value(body, out, InstData::Fconst { ty, bits: 0 }, ty)
    } else {
        iconst(body, out, ty, 0)
    }
}

pub fn set_call(body: &mut Body, call: BlockCall, block: Block, args: &[Value]) {
    let list = body.make_list(args);
    body.block_calls[call] = nanorust_ir::BlockCallData { block, args: list };
}

pub fn remove_block(body: &mut Body, block: Block) {
    let data = &mut body.blocks[block];
    for value in data.params.drain(..) {
        body.values[value].def = ValueDef::Unused;
    }
    data.insts.clear();
    body.layout.retain(|candidate| *candidate != block);
}

pub fn remove_params(body: &mut Body, block: Block, keep: &DenseBitSet<usize>) {
    let params = std::mem::take(&mut body.blocks[block].params);
    assert!(params.len() == keep.domain_size(), "one flag per parameter");
    let mut kept = Vec::with_capacity(params.len());
    for (index, param) in params.into_iter().enumerate() {
        if keep.contains(index) {
            body.values[param].def = ValueDef::Param(block, kept.len() as u32);
            kept.push(param);
        } else {
            body.values[param].def = ValueDef::Unused;
        }
    }
    body.blocks[block].params = kept;
}

pub struct Edge {
    pub from: Block,
    pub call: BlockCall,
    pub cleanup: bool,
    pub invoke: bool,
}

pub struct Incoming {
    start: Vec<u32>,
    edges: Vec<Edge>,
}

impl std::ops::Index<Block> for Incoming {
    type Output = [Edge];

    fn index(&self, block: Block) -> &[Edge] {
        let block = block.index();
        &self.edges[self.start[block] as usize..self.start[block + 1] as usize]
    }
}

pub fn incoming_edges(body: &Body) -> Incoming {
    let count = body.blocks.len();
    let mut start = vec![0u32; count + 1];
    for block in &body.layout {
        let Some(term) = body.terminator(*block) else { continue };
        crate::cfg::for_each_successor(body, term, |call| start[body.block_calls[call].block.index() + 1] += 1);
    }
    for block in 0..count {
        start[block + 1] += start[block];
    }
    let mut fill = start.clone();
    let mut edges: Vec<Edge> = (0..start[count])
        .map(|_| Edge {
            from: Block(0),
            call: BlockCall(0),
            cleanup: false,
            invoke: false,
        })
        .collect();
    for block in &body.layout {
        let Some(term) = body.terminator(*block) else { continue };
        let cleanup_call = match body.insts[term] {
            InstData::Invoke { cleanup, .. } => Some(cleanup),
            _ => None,
        };
        let invoke = cleanup_call.is_some();
        crate::cfg::for_each_successor(body, term, |call| {
            let target = body.block_calls[call].block.index();
            edges[fill[target] as usize] = Edge {
                from: *block,
                call,
                cleanup: cleanup_call == Some(call),
                invoke,
            };
            fill[target] += 1;
        });
    }
    Incoming { start, edges }
}

pub fn remove_unreachable(body: &mut Body) -> bool {
    let mut seen = DenseBitSet::new_empty(body.blocks.len());
    let mut stack = vec![body.entry()];
    seen.insert(body.entry());
    while let Some(block) = stack.pop() {
        crate::cfg::for_each_successor_block(body, block, |succ| {
            if seen.insert(succ) {
                stack.push(succ);
            }
        });
    }
    if body.layout.iter().all(|block| seen.contains(*block)) {
        return false;
    }
    let layout = std::mem::take(&mut body.layout);
    let mut kept = Vec::with_capacity(layout.len());
    for block in layout {
        if seen.contains(block) {
            kept.push(block);
            continue;
        }
        let data = &mut body.blocks[block];
        for value in data.params.drain(..) {
            body.values[value].def = ValueDef::Unused;
        }
        data.insts.clear();
    }
    body.layout = kept;
    true
}

pub fn placed_insts(body: &Body) -> usize {
    body.layout.iter().map(|block| body.blocks[*block].insts.len()).sum()
}

pub const FX_SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

#[derive(Default, Clone, Copy)]
pub struct FxHasher {
    hash: u64,
}

impl FxHasher {
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(FX_SEED);
    }
}

impl std::hash::Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut buffer = [0u8; 8];
            buffer[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(buffer));
        }
    }

    fn write_u8(&mut self, value: u8) {
        self.add(u64::from(value));
    }

    fn write_u16(&mut self, value: u16) {
        self.add(u64::from(value));
    }

    fn write_u32(&mut self, value: u32) {
        self.add(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    fn write_u128(&mut self, value: u128) {
        self.add(value as u64);
        self.add((value >> 64) as u64);
    }

    fn write_usize(&mut self, value: usize) {
        self.add(value as u64);
    }

    fn finish(&self) -> u64 {
        self.hash
    }
}

pub type FxBuild = std::hash::BuildHasherDefault<FxHasher>;

pub fn invert_cc(cc: IntCC) -> IntCC {
    match cc {
        IntCC::Eq => IntCC::Ne,
        IntCC::Ne => IntCC::Eq,
        IntCC::Slt => IntCC::Sge,
        IntCC::Sle => IntCC::Sgt,
        IntCC::Sgt => IntCC::Sle,
        IntCC::Sge => IntCC::Slt,
        IntCC::Ult => IntCC::Uge,
        IntCC::Ule => IntCC::Ugt,
        IntCC::Ugt => IntCC::Ule,
        IntCC::Uge => IntCC::Ult,
    }
}
