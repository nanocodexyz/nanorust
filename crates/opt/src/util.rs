use nanorust_index::DenseBitSet;
use nanorust_ir::{Block, BlockCall, Body, Inst, InstData, IntCC, Type, Value, ValueDef};

pub const REPL_CHAIN_MAX: usize = 1 << 20;

pub struct Repl {
    stamp: Vec<u32>,
    vals: Vec<Value>,
    epoch: u32,
    capacity: usize,
    pub changed: bool,
}

impl Repl {
    pub const fn empty() -> Repl {
        Repl {
            stamp: Vec::new(),
            vals: Vec::new(),
            epoch: 1,
            capacity: 0,
            changed: false,
        }
    }

    pub fn new(body: &Body) -> Repl {
        Repl {
            stamp: Vec::new(),
            vals: Vec::new(),
            epoch: 1,
            capacity: body.values.len(),
            changed: false,
        }
    }

    pub fn reset(&mut self, body: &Body) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.stamp.fill(0);
            self.epoch = 1;
        }
        self.capacity = body.values.len();
        self.changed = false;
    }

    #[inline(always)]
    pub fn get(&self, mut value: Value) -> Value {
        let mut steps: usize = 0;
        while value.index() < self.stamp.len() && self.stamp[value.index()] == self.epoch {
            value = self.vals[value.index()];
            steps += 1;
            assert!(steps <= REPL_CHAIN_MAX, "replacement cycle");
        }
        value
    }

    pub fn set(&mut self, from: Value, to: Value) {
        let to = self.get(to);
        assert!(from != to, "value replaced by itself");
        let idx = from.index();
        if idx >= self.stamp.len() {
            let end = self.capacity.max(idx + 1);
            self.stamp.resize(end, 0);
            self.vals.resize(end, Value(0));
        }
        assert!(self.stamp[idx] != self.epoch, "value replaced twice");
        self.stamp[idx] = self.epoch;
        self.vals[idx] = to;
        self.changed = true;
    }

    pub fn unset(&mut self, from: Value) {
        if let Some(stamp) = self.stamp.get_mut(from.index())
            && *stamp == self.epoch
        {
            *stamp = 0;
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

#[derive(Clone, Copy)]
pub struct Edge {
    pub from: Block,
    pub call: BlockCall,
    pub cleanup: bool,
    pub invoke: bool,
}

pub struct Incoming {
    start: Vec<u32>,
    fill: Vec<u32>,
    edges: Vec<Edge>,
}

impl Incoming {
    pub fn new() -> Self {
        Self {
            start: Vec::new(),
            fill: Vec::new(),
            edges: Vec::new(),
        }
    }

    pub fn rebuild(&mut self, body: &Body) {
        let count = body.blocks.len();
        self.start.clear();
        self.start.resize(count + 1, 0);
        for block in &body.layout {
            let Some(term) = body.terminator(*block) else { continue };
            crate::cfg::for_each_successor(body, term, |call| {
                self.start[body.block_calls[call].block.index() + 1] += 1;
            });
        }
        for block in 0..count {
            self.start[block + 1] += self.start[block];
        }
        self.fill.clear();
        self.fill.extend_from_slice(&self.start);
        self.edges.clear();
        self.edges.resize(
            self.start[count] as usize,
            Edge {
                from: Block(0),
                call: BlockCall(0),
                cleanup: false,
                invoke: false,
            },
        );
        for block in &body.layout {
            let Some(term) = body.terminator(*block) else { continue };
            let cleanup_call = match body.insts[term] {
                InstData::Invoke { cleanup, .. } => Some(cleanup),
                _ => None,
            };
            let invoke = cleanup_call.is_some();
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_calls[call].block.index();
                let pos = self.fill[target] as usize;
                self.edges[pos] = Edge {
                    from: *block,
                    call,
                    cleanup: cleanup_call == Some(call),
                    invoke,
                };
                self.fill[target] += 1;
            });
        }
    }
}

impl std::ops::Index<Block> for Incoming {
    type Output = [Edge];

    fn index(&self, block: Block) -> &[Edge] {
        let block = block.index();
        &self.edges[self.start[block] as usize..self.start[block + 1] as usize]
    }
}

pub struct PooledIncoming {
    incoming: Option<Incoming>,
}

impl std::ops::Deref for PooledIncoming {
    type Target = Incoming;

    fn deref(&self) -> &Incoming {
        self.incoming.as_ref().expect("pooled incoming")
    }
}

impl std::ops::Index<usize> for PooledIncoming {
    type Output = [Edge];

    fn index(&self, block: usize) -> &[Edge] {
        &self.incoming.as_ref().expect("pooled incoming")[Block::new(block)]
    }
}

impl Drop for PooledIncoming {
    fn drop(&mut self) {
        if let Some(incoming) = self.incoming.take() {
            INCOMING_POOL.with(|pool| {
                let mut pool = pool.borrow_mut();
                if pool.len() < 4 {
                    pool.push(incoming);
                }
            });
        }
    }
}

struct UnreachScratch {
    seen: Vec<u32>,
    epoch: u32,
    stack: Vec<Block>,
}

impl UnreachScratch {
    const fn new() -> Self {
        Self {
            seen: Vec::new(),
            epoch: 0,
            stack: Vec::new(),
        }
    }
}

pub struct PooledRepl {
    repl: Option<Repl>,
}

impl std::ops::Deref for PooledRepl {
    type Target = Repl;
    fn deref(&self) -> &Repl {
        self.repl.as_ref().expect("pooled repl")
    }
}

impl std::ops::DerefMut for PooledRepl {
    fn deref_mut(&mut self) -> &mut Repl {
        self.repl.as_mut().expect("pooled repl")
    }
}

impl Drop for PooledRepl {
    fn drop(&mut self) {
        if let Some(repl) = self.repl.take() {
            let _ = REPL_POOL.try_with(|pool| {
                let mut pool = pool.borrow_mut();
                if pool.len() < 4 {
                    pool.push(repl);
                }
            });
        }
    }
}

pub fn borrow_repl(body: &Body) -> PooledRepl {
    let mut repl = REPL_POOL.with(|pool| pool.borrow_mut().pop()).unwrap_or_else(Repl::empty);
    repl.reset(body);
    PooledRepl { repl: Some(repl) }
}

thread_local! {
    static INCOMING_POOL: std::cell::RefCell<Vec<Incoming>> = const { std::cell::RefCell::new(Vec::new()) };
    static UNREACH_SCRATCH: std::cell::RefCell<UnreachScratch> = const { std::cell::RefCell::new(UnreachScratch::new()) };
    static REPL_POOL: std::cell::RefCell<Vec<Repl>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub fn incoming_edges(body: &Body) -> PooledIncoming {
    let mut incoming = INCOMING_POOL.with(|pool| pool.borrow_mut().pop()).unwrap_or_else(Incoming::new);
    incoming.rebuild(body);
    PooledIncoming { incoming: Some(incoming) }
}

pub fn remove_unreachable(body: &mut Body) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    UNREACH_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let n = body.blocks.len();
        if sc.seen.len() < n {
            sc.seen.resize(n, 0);
        }
        sc.epoch = sc.epoch.wrapping_add(1);
        if sc.epoch == 0 {
            sc.seen.fill(0);
            sc.epoch = 1;
        }
        let epoch = sc.epoch;
        sc.stack.clear();
        let entry = body.entry();
        sc.seen[entry.index()] = epoch;
        sc.stack.push(entry);
        while let Some(block) = sc.stack.pop() {
            crate::cfg::for_each_successor_block(body, block, |succ| {
                let idx = succ.index();
                if sc.seen[idx] != epoch {
                    sc.seen[idx] = epoch;
                    sc.stack.push(succ);
                }
            });
        }
        if body.layout.iter().all(|block| sc.seen[block.index()] == epoch) {
            return false;
        }
        for &block in &body.layout {
            if sc.seen[block.index()] != epoch {
                let data = &mut body.blocks[block];
                for value in data.params.drain(..) {
                    body.values[value].def = ValueDef::Unused;
                }
                data.insts.clear();
            }
        }
        let seen = &sc.seen;
        body.layout.retain(|block| seen[block.index()] == epoch);
        true
    })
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
