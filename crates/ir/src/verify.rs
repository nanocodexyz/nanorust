use crate::entity::{Block, BlockCall, DataId, FuncId, Inst, Value};
use crate::function::{Body, ValueDef};
use crate::inst::{AtomicOrdering, Callee, CastOp, InstData};
use crate::module::{DataInit, Linkage, Module, ParamKind, Signature, SymbolRef};
use crate::types::Type;
use crate::{ALIGN_BYTES_MAX, BLOCK_PARAMS_MAX, CALL_ARGS_MAX, STACK_SLOT_BYTES_MAX, SYMBOL_NAME_BYTES_MAX};
use nanorust_index::{Idx, IndexVec};
use std::cell::RefCell;
use std::fmt;

static VERIFY_SCRATCH_POOL: std::sync::Mutex<Vec<VerifyScratch>> = std::sync::Mutex::new(Vec::new());

fn take_verify_scratch() -> VerifyScratch {
    if let Ok(mut pool) = VERIFY_SCRATCH_POOL.lock()
        && let Some(sc) = pool.pop()
    {
        return sc;
    }
    VerifyScratch::default()
}

fn return_verify_scratch(sc: VerifyScratch) {
    if let Ok(mut pool) = VERIFY_SCRATCH_POOL.lock()
        && pool.len() < 8
    {
        pool.push(sc);
    }
}

#[derive(Clone, Copy)]
struct NameSlot {
    stamp: u32,
    hash: u64,
    entry: u32,
}

struct NameTableScratch {
    slots: Vec<NameSlot>,
    stamp: u32,
}

impl NameTableScratch {
    const fn new() -> Self {
        Self {
            slots: Vec::new(),
            stamp: 0,
        }
    }

    fn reset(&mut self, count: usize) {
        let want = (count.saturating_mul(2)).max(16).next_power_of_two();
        if self.slots.len() < want {
            self.slots.resize(
                want,
                NameSlot {
                    stamp: 0,
                    hash: 0,
                    entry: 0,
                },
            );
        }
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            for slot in &mut self.slots {
                slot.stamp = 0;
            }
            self.stamp = 1;
        }
    }

    #[inline(always)]
    fn hash_str(name: &str) -> u64 {
        let mut h = 0xcbf2_9ce4_8422_2325u64;
        for &b in name.as_bytes() {
            h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
        }
        h
    }

    fn insert(&mut self, module: &Module, name: &str, entry: u32) -> bool {
        let hash = Self::hash_str(name);
        let mask = self.slots.len() - 1;
        let stamp = self.stamp;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot.stamp != stamp {
                self.slots[idx] = NameSlot { stamp, hash, entry };
                return true;
            }
            if slot.hash == hash {
                let existing = if (slot.entry & (1u32 << 31)) == 0 {
                    module.funcs[FuncId::new(slot.entry as usize)].name.as_str()
                } else {
                    module.datas[DataId::new((slot.entry & !(1u32 << 31)) as usize)].name.as_str()
                };
                if existing == name {
                    return false;
                }
            }
            idx = (idx + 1) & mask;
        }
    }
}

thread_local! {
    static VERIFY_SCRATCH: RefCell<VerifyScratch> = RefCell::new(VerifyScratch::default());
    static VERIFY_NAMES_SCRATCH: RefCell<NameTableScratch> = const { RefCell::new(NameTableScratch::new()) };
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Location {
    Module,
    Sig(usize),
    Func(FuncId),
    Data(DataId),
    Block(FuncId, Block),
    Inst(FuncId, Inst),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum VerifyReason {
    NameEmpty,
    NameTooLong { bytes: usize },
    NameDuplicate { name: String },
    LinkageBody { linkage: Linkage, has_body: bool },
    AlignInvalid { align: u32 },
    RelocOutOfBounds { offset: u32 },
    RelocUnsorted { offset: u32 },
    RelocInZeros,
    SymbolOutOfRange,
    ParamKindInvalid { index: usize },
    LayoutEmpty,
    LayoutDuplicate { block: Block },
    LayoutInvalid { block: Block },
    BlockEmpty,
    BlockUnterminated,
    TerminatorInMiddle { inst: Inst },
    InstPlacedTwice { inst: Inst },
    InstOutOfRange { inst: Inst },
    ValueOutOfRange { value: Value },
    ValueNotDefined { value: Value },
    ValueNotDominating { value: Value },
    ResultCount { expected: usize, found: usize },
    TypeMismatch { value: Value, expected: Type, found: Type },
    TypeInvalid { ty: Type },
    ArgCount { expected: usize, found: usize },
    EntryParams,
    EntryIsTarget,
    BranchTargetInvalid { block: Block },
    CasesUnsorted,
    CaseOutOfRange { case: u128 },
    SlotOutOfRange,
    SlotInvalid { size: u32, align: u32 },
    FuncOutOfRange { func: FuncId },
    SigOutOfRange,
    DataOutOfRange { data: DataId },
    AliasInvalid { target: DataId },
    TlsMismatch { data: DataId },
    OrderingInvalid { order: AtomicOrdering },
    CastInvalid { op: CastOp, from: Type, to: Type },
    InvokeNormalShared { block: Block },
    InvokeResultMisused { value: Value },
    BlockCallOutOfRange { call: BlockCall },
    CatchTarget { block: Block },
    TailCallReturnMismatch { expected: Type, found: Type },
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VerifyError {
    pub location: Location,
    pub reason: VerifyReason,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.location {
            Location::Module => write!(f, "module")?,
            Location::Sig(index) => write!(f, "sig{index}")?,
            Location::Func(func) => write!(f, "{func}")?,
            Location::Data(data) => write!(f, "{data}")?,
            Location::Block(func, block) => write!(f, "{func} {block}")?,
            Location::Inst(func, inst) => write!(f, "{func} {inst}")?,
        }
        write!(f, ": {:?}", self.reason)
    }
}

impl std::error::Error for VerifyError {}

#[cold]
#[inline(never)]
fn fail<T>(location: Location, reason: VerifyReason) -> Result<T, VerifyError> {
    Err(VerifyError { location, reason })
}

fn check_name(module: &Module, location: Location, name: &str, entry: u32, seen: &mut NameTableScratch) -> Result<(), VerifyError> {
    if name.is_empty() {
        return fail(location, VerifyReason::NameEmpty);
    }
    if name.len() > SYMBOL_NAME_BYTES_MAX {
        return fail(location, VerifyReason::NameTooLong { bytes: name.len() });
    }
    if !seen.insert(module, name, entry) {
        return fail(location, VerifyReason::NameDuplicate { name: name.to_string() });
    }
    Ok(())
}

fn check_align(location: Location, align: u32) -> Result<(), VerifyError> {
    if !align.is_power_of_two() || align > ALIGN_BYTES_MAX {
        return fail(location, VerifyReason::AlignInvalid { align });
    }
    Ok(())
}

fn check_sig(location: Location, sig: &Signature) -> Result<(), VerifyError> {
    if sig.params.len() > CALL_ARGS_MAX || sig.returns.len() > CALL_ARGS_MAX {
        return fail(
            location,
            VerifyReason::ArgCount {
                expected: CALL_ARGS_MAX,
                found: sig.params.len().max(sig.returns.len()),
            },
        );
    }
    if sig.variadic.is_some_and(|fixed| fixed as usize > sig.params.len()) {
        return fail(location, VerifyReason::ParamKindInvalid { index: sig.params.len() });
    }
    for (index, param) in sig.params.iter().enumerate() {
        let valid = match param.kind {
            ParamKind::Plain => true,
            ParamKind::Zext | ParamKind::Sext => param.ty.is_int() && param.ty != Type::Ptr,
            ParamKind::Sret => param.ty == Type::Ptr && index == 0,
            ParamKind::NoAlias { .. } => param.ty == Type::Ptr,
            ParamKind::Vector => matches!(param.ty, Type::I64 | Type::I128),
            ParamKind::ByVal { align, .. } => param.ty == Type::Ptr && align.is_power_of_two() && align <= ALIGN_BYTES_MAX,
        };
        if !valid {
            return fail(location, VerifyReason::ParamKindInvalid { index });
        }
    }
    for (index, param) in sig.returns.iter().enumerate() {
        let valid = match param.kind {
            ParamKind::Plain => true,
            ParamKind::Zext | ParamKind::Sext => param.ty.is_int() && param.ty != Type::Ptr,
            ParamKind::Vector => matches!(param.ty, Type::I64 | Type::I128),
            ParamKind::Sret | ParamKind::NoAlias { .. } | ParamKind::ByVal { .. } => false,
        };
        if !valid {
            return fail(location, VerifyReason::ParamKindInvalid { index });
        }
    }
    Ok(())
}

pub fn verify_module(module: &Module) -> Result<(), VerifyError> {
    verify_module_threads(module, 1)
}

pub const VERIFY_CHUNK_FUNCTIONS_MAX: usize = 64;

pub fn verify_module_threads(module: &Module, threads: usize) -> Result<(), VerifyError> {
    assert!(threads >= 1);
    verify_decls(module)?;
    let count = module.funcs.len();
    if threads == 1 || count < 2 {
        return VERIFY_SCRATCH.with(|cell| {
            let mut scratch = cell.borrow_mut();
            for func in module.funcs.indices() {
                verify_function_scratch(module, func, &mut scratch)?;
            }
            Ok(())
        });
    }
    let chunk = (count / (threads * 8)).clamp(1, VERIFY_CHUNK_FUNCTIONS_MAX);
    let last_error = nanorust_sim_core::armed(nanorust_sim_core::Canary::VerifyParallelLastError);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let first: std::sync::Mutex<Option<(usize, VerifyError)>> = std::sync::Mutex::new(None);
    std::thread::scope(|scope| {
        for _ in 0..threads.min(count.div_ceil(chunk)) {
            scope.spawn(|| {
                let mut scratch = take_verify_scratch();
                loop {
                    let start = next.fetch_add(chunk, std::sync::atomic::Ordering::Relaxed);
                    if start >= count {
                        break;
                    }
                    for index in start..(start + chunk).min(count) {
                        if let Err(error) = verify_function_scratch(module, FuncId::new(index), &mut scratch) {
                            let mut slot = first.lock().expect("verify error slot");
                            if slot.as_ref().is_none_or(|(at, _)| (index < *at) != last_error) {
                                *slot = Some((index, error));
                            }
                            break;
                        }
                    }
                }
                return_verify_scratch(scratch);
            });
        }
    });
    match first.into_inner().expect("verify error slot") {
        Some((_, error)) => Err(error),
        None => Ok(()),
    }
}

pub fn verify_decls(module: &Module) -> Result<(), VerifyError> {
    for (index, sig) in module.sigs.iter().enumerate() {
        check_sig(Location::Sig(index), sig)?;
    }
    VERIFY_NAMES_SCRATCH.with(|cell| {
        let mut names = cell.borrow_mut();
        names.reset(module.funcs.len() + module.datas.len());
        for (index, func) in module.funcs.iter().enumerate() {
            let location = Location::Func(FuncId::new(index));
            check_name(module, location, &func.name, index as u32, &mut names)?;
            check_sig(location, &func.sig)?;
            if (func.linkage == Linkage::Import) == func.body.is_some() {
                return fail(
                    location,
                    VerifyReason::LinkageBody {
                        linkage: func.linkage,
                        has_body: func.body.is_some(),
                    },
                );
            }
        }
        for (index, data) in module.datas.iter().enumerate() {
            let location = Location::Data(DataId::new(index));
            check_name(module, location, &data.name, (index as u32) | (1u32 << 31), &mut names)?;
            if (data.linkage == Linkage::Import) == data.init.is_some() {
                return fail(
                    location,
                    VerifyReason::LinkageBody {
                        linkage: data.linkage,
                        has_body: data.init.is_some(),
                    },
                );
            }
            check_align(location, data.align)?;
            if data
                .section
                .as_ref()
                .is_some_and(|section| section.is_empty() || section.len() > SYMBOL_NAME_BYTES_MAX)
            {
                return fail(location, VerifyReason::NameEmpty);
            }
        }
        Ok(())
    })?;
    for (id, data) in module.datas.iter_enumerated() {
        let location = Location::Data(id);
        if let Some(DataInit::Alias(target)) = &data.init {
            let mut cur = *target;
            let mut resolved = false;
            for _ in 0..module.datas.len() {
                if cur.index() >= module.datas.len() {
                    return fail(location, VerifyReason::DataOutOfRange { data: cur });
                }
                if cur == id {
                    return fail(location, VerifyReason::AliasInvalid { target: *target });
                }
                let target_data = &module.datas[cur];
                if target_data.tls != data.tls {
                    return fail(location, VerifyReason::TlsMismatch { data: cur });
                }
                match target_data.init {
                    None => return fail(location, VerifyReason::AliasInvalid { target: *target }),
                    Some(DataInit::Alias(next)) => cur = next,
                    Some(DataInit::Zeros(_) | DataInit::Bytes { .. }) => {
                        resolved = true;
                        break;
                    }
                }
            }
            if !resolved {
                return fail(location, VerifyReason::AliasInvalid { target: *target });
            }
        }
        if let Some(DataInit::Bytes { bytes, relocs }) = &data.init {
            let mut end: u64 = 0;
            for reloc in relocs {
                if u64::from(reloc.offset) < end {
                    return fail(location, VerifyReason::RelocUnsorted { offset: reloc.offset });
                }
                end = u64::from(reloc.offset) + u64::from(Type::POINTER_BYTES);
                if end > bytes.len() as u64 {
                    return fail(location, VerifyReason::RelocOutOfBounds { offset: reloc.offset });
                }
                let in_range = match reloc.target {
                    SymbolRef::Func(func) => func.index() < module.funcs.len(),
                    SymbolRef::Data(target) => target.index() < module.datas.len(),
                };
                if !in_range {
                    return fail(location, VerifyReason::SymbolOutOfRange);
                }
            }
        }
    }
    Ok(())
}

struct Checker<'a, 's> {
    module: &'a Module,
    func: FuncId,
    body: &'a Body,
    sig: &'a Signature,
    scratch: &'s mut VerifyScratch,
    use_block: Block,
    use_index: u32,
    use_reachable: bool,
    use_tin: u32,
    use_tout: u32,
}

const NONE_U32: u32 = u32::MAX;
const INVOKE_BIT: u32 = 1 << 31;

#[derive(Default)]
pub struct VerifyScratch {
    position: IndexVec<Inst, (u32, u32)>,
    block_order: IndexVec<Block, u32>,
    idom: IndexVec<Block, u32>,
    rpo_index: IndexVec<Block, u32>,
    pred_offsets: Vec<u32>,
    pred_counts: IndexVec<Block, u32>,
    pred_edges: Vec<Block>,
    pred_seen_gen: IndexVec<Block, u32>,
    visited_gen: IndexVec<Block, u32>,
    stamp: u32,
    post: Vec<Block>,
    dfs_stack: Vec<(Block, usize)>,
    dom_head: IndexVec<Block, u32>,
    dom_next: IndexVec<Block, u32>,
    dom_tin: IndexVec<Block, u32>,
    dom_tout: IndexVec<Block, u32>,
}

impl VerifyScratch {
    fn next_stamp(&mut self) -> u32 {
        if self.stamp == u32::MAX {
            self.pred_seen_gen.raw.fill(0);
            self.visited_gen.raw.fill(0);
            self.stamp = 1;
        } else {
            self.stamp += 1;
        }
        self.stamp
    }

    #[inline]
    fn preds(&self, block: Block) -> &[Block] {
        let start = self.pred_offsets[block.index()] as usize;
        let end = self.pred_offsets[block.index() + 1] as usize;
        &self.pred_edges[start..end]
    }
}

pub fn verify_function(module: &Module, func: FuncId) -> Result<(), VerifyError> {
    VERIFY_SCRATCH.with(|cell| {
        let mut scratch = cell.borrow_mut();
        verify_function_scratch(module, func, &mut scratch)
    })
}

#[inline]
fn reset<I: Idx, T: Copy>(vector: &mut IndexVec<I, T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}

pub fn verify_function_scratch(module: &Module, func: FuncId, scratch: &mut VerifyScratch) -> Result<(), VerifyError> {
    let function = module.func(func);
    let Some(body) = &function.body else {
        return Ok(());
    };
    let blocks = body.blocks.len();
    reset(&mut scratch.position, body.insts.len(), (NONE_U32, 0));
    reset(&mut scratch.block_order, blocks, NONE_U32);
    reset(&mut scratch.idom, blocks, NONE_U32);
    reset(&mut scratch.rpo_index, blocks, NONE_U32);
    reset(&mut scratch.pred_counts, blocks, 0);
    if scratch.pred_seen_gen.len() < blocks {
        scratch.pred_seen_gen.resize(blocks, 0);
    }
    if scratch.visited_gen.len() < blocks {
        scratch.visited_gen.resize(blocks, 0);
    }
    let mut checker = Checker {
        module,
        func,
        body,
        sig: &function.sig,
        scratch,
        use_block: Block(0),
        use_index: 0,
        use_reachable: false,
        use_tin: 0,
        use_tout: 0,
    };
    checker.check_layout().and_then(|()| {
        checker.compute_dominators();
        checker.check_insts()
    })
}

impl<'a, 's> Checker<'a, 's> {
    fn at_func(&self) -> Location {
        Location::Func(self.func)
    }

    fn at_block(&self, block: Block) -> Location {
        Location::Block(self.func, block)
    }

    fn at_inst(&self, inst: Inst) -> Location {
        Location::Inst(self.func, inst)
    }

    fn check_layout(&mut self) -> Result<(), VerifyError> {
        let body = self.body;
        if body.layout.is_empty() {
            return fail(self.at_func(), VerifyReason::LayoutEmpty);
        }
        if body.values.len() >= u32::MAX as usize || body.pool.len() >= u32::MAX as usize {
            return fail(self.at_func(), VerifyReason::LayoutEmpty);
        }
        for (order, block) in body.layout.iter().enumerate() {
            if block.index() >= body.blocks.len() {
                return fail(self.at_func(), VerifyReason::LayoutInvalid { block: *block });
            }
            if self.scratch.block_order[*block] != NONE_U32 {
                return fail(self.at_func(), VerifyReason::LayoutDuplicate { block: *block });
            }
            self.scratch.block_order[*block] = order as u32;
        }
        for (index, data) in body.blocks.iter().enumerate() {
            let block = Block::new(index);
            if self.scratch.block_order[block] == NONE_U32 {
                if !data.insts.is_empty() || !data.params.is_empty() {
                    return fail(self.at_func(), VerifyReason::LayoutInvalid { block });
                }
                continue;
            }
            if data.params.len() > BLOCK_PARAMS_MAX {
                return fail(
                    self.at_block(block),
                    VerifyReason::ArgCount {
                        expected: BLOCK_PARAMS_MAX,
                        found: data.params.len(),
                    },
                );
            }
            for (param_index, param) in data.params.iter().enumerate() {
                if param.index() >= body.values.len() {
                    return fail(self.at_block(block), VerifyReason::ValueOutOfRange { value: *param });
                }
                if body.values[*param].def != ValueDef::Param(block, param_index as u32) {
                    return fail(self.at_block(block), VerifyReason::ValueNotDefined { value: *param });
                }
            }
            if data.insts.is_empty() {
                return fail(self.at_block(block), VerifyReason::BlockEmpty);
            }
            let last_idx = data.insts.len() - 1;
            for (inst_index, inst) in data.insts.iter().enumerate() {
                let idx = inst.index();
                if idx >= body.insts.len() {
                    return fail(self.at_block(block), VerifyReason::InstOutOfRange { inst: *inst });
                }
                if self.scratch.position[*inst].0 != NONE_U32 {
                    return fail(self.at_block(block), VerifyReason::InstPlacedTwice { inst: *inst });
                }
                let inst_data = &body.insts[*inst];
                let is_last = inst_index == last_idx;
                let is_terminator = inst_data.is_terminator();
                if is_terminator && !is_last {
                    return fail(self.at_block(block), VerifyReason::TerminatorInMiddle { inst: *inst });
                }
                if !is_terminator && is_last {
                    return fail(self.at_block(block), VerifyReason::BlockUnterminated);
                }
                let pos_flags = if is_last && matches!(inst_data, InstData::Invoke { .. }) {
                    (inst_index as u32) | INVOKE_BIT
                } else {
                    inst_index as u32
                };
                self.scratch.position[*inst] = (block.0, pos_flags);
            }
        }
        let entry = body.entry();
        let entry_params = body.block_params(entry);
        if entry_params.len() != self.sig.params.len()
            || entry_params
                .iter()
                .zip(&self.sig.params)
                .any(|(value, param)| body.value_type(*value) != param.ty)
        {
            return fail(self.at_block(entry), VerifyReason::EntryParams);
        }
        let mut edge_error: Option<VerifyError> = None;
        for block in &body.layout {
            let inst = *body.blocks[*block].insts.last().expect("checked non-empty");
            let is_invoke = matches!(body.insts[inst], InstData::Invoke { .. });
            let stamp = self.scratch.next_stamp();
            let location = self.at_inst(inst);
            body.for_each_successor(inst, |call| {
                if edge_error.is_some() {
                    return;
                }
                if call.index() >= body.block_calls.len() {
                    edge_error = Some(VerifyError {
                        location,
                        reason: VerifyReason::BlockCallOutOfRange { call },
                    });
                    return;
                }
                let target = body.block_calls[call].block;
                if target.index() >= body.blocks.len() || self.scratch.block_order[target] == NONE_U32 {
                    edge_error = Some(VerifyError {
                        location,
                        reason: VerifyReason::BranchTargetInvalid { block: target },
                    });
                    return;
                }
                if target == entry {
                    edge_error = Some(VerifyError {
                        location,
                        reason: VerifyReason::EntryIsTarget,
                    });
                    return;
                }
                let is_cleanup_edge = matches!(body.insts[inst], InstData::Invoke { cleanup, .. } if cleanup == call);
                if body.blocks[target].catch && !is_cleanup_edge {
                    edge_error = Some(VerifyError {
                        location,
                        reason: VerifyReason::CatchTarget { block: target },
                    });
                    return;
                }
                if is_invoke || self.scratch.pred_seen_gen[target] != stamp {
                    self.scratch.pred_seen_gen[target] = stamp;
                    self.scratch.pred_counts[target] += 1;
                }
            });
            if let Some(error) = edge_error {
                return Err(error);
            }
        }
        let blocks = body.blocks.len();
        self.scratch.pred_offsets.clear();
        self.scratch.pred_offsets.reserve(blocks + 1);
        let mut total = 0u32;
        for count in self.scratch.pred_counts.iter_mut() {
            self.scratch.pred_offsets.push(total);
            total += *count;
            *count = 0;
        }
        self.scratch.pred_offsets.push(total);
        self.scratch.pred_edges.resize(total as usize, Block(0));
        if total == 0 {
            return Ok(());
        }
        for block in &body.layout {
            let inst = *body.blocks[*block].insts.last().expect("checked non-empty");
            let is_invoke = matches!(body.insts[inst], InstData::Invoke { .. });
            let stamp = self.scratch.next_stamp();
            body.for_each_successor(inst, |call| {
                let target = body.block_calls[call].block;
                if is_invoke || self.scratch.pred_seen_gen[target] != stamp {
                    self.scratch.pred_seen_gen[target] = stamp;
                    let slot = (self.scratch.pred_offsets[target.index()] + self.scratch.pred_counts[target]) as usize;
                    self.scratch.pred_edges[slot] = *block;
                    self.scratch.pred_counts[target] += 1;
                }
            });
        }
        Ok(())
    }

    fn compute_dominators(&mut self) {
        let body = self.body;
        let blocks = body.blocks.len();
        let entry = body.entry();
        if body.layout.len() == 1 || self.scratch.pred_edges.is_empty() {
            self.scratch.rpo_index[entry] = 0;
            self.scratch.idom[entry] = entry.0;
            reset(&mut self.scratch.dom_tin, blocks, 0);
            reset(&mut self.scratch.dom_tout, blocks, 0);
            self.scratch.dom_tin[entry] = 1;
            self.scratch.dom_tout[entry] = 1;
            return;
        }
        let stamp = self.scratch.next_stamp();
        self.scratch.post.clear();
        self.scratch.dfs_stack.clear();
        self.scratch.dfs_stack.push((entry, 0));
        self.scratch.visited_gen[entry] = stamp;
        while let Some((block, next)) = self.scratch.dfs_stack.pop() {
            if let Some(succ) = body.nth_successor_block(block, next) {
                self.scratch.dfs_stack.push((block, next + 1));
                if self.scratch.visited_gen[succ] != stamp {
                    self.scratch.visited_gen[succ] = stamp;
                    self.scratch.dfs_stack.push((succ, 0));
                }
            } else {
                self.scratch.post.push(block);
            }
        }
        self.scratch.post.reverse();
        for (index, block) in self.scratch.post.iter().enumerate() {
            self.scratch.rpo_index[*block] = index as u32;
        }
        self.scratch.idom[entry] = entry.0;
        let mut changed = true;
        let post_len = self.scratch.post.len();
        while changed {
            changed = false;
            for i in 1..post_len {
                let block = self.scratch.post[i];
                let start = self.scratch.pred_offsets[block.index()] as usize;
                let end = self.scratch.pred_offsets[block.index() + 1] as usize;
                let mut new_idom = NONE_U32;
                for edge in start..end {
                    let pred = self.scratch.pred_edges[edge];
                    if self.scratch.idom[pred] == NONE_U32 {
                        continue;
                    }
                    new_idom = if new_idom == NONE_U32 {
                        pred.0
                    } else {
                        self.intersect(pred, Block(new_idom)).0
                    };
                }
                if new_idom != NONE_U32 && self.scratch.idom[block] != new_idom {
                    self.scratch.idom[block] = new_idom;
                    changed = true;
                }
            }
        }
        reset(&mut self.scratch.dom_head, blocks, NONE_U32);
        reset(&mut self.scratch.dom_next, blocks, NONE_U32);
        reset(&mut self.scratch.dom_tin, blocks, 0);
        reset(&mut self.scratch.dom_tout, blocks, 0);
        for i in 1..post_len {
            let block = self.scratch.post[i];
            let parent_raw = self.scratch.idom[block];
            if parent_raw != NONE_U32 && parent_raw != block.0 {
                let parent = Block(parent_raw);
                self.scratch.dom_next[block] = self.scratch.dom_head[parent];
                self.scratch.dom_head[parent] = block.0;
            }
        }
        self.scratch.dfs_stack.clear();
        let mut timer = 1u32;
        self.scratch.dom_tin[entry] = timer;
        self.scratch.dfs_stack.push((entry, self.scratch.dom_head[entry] as usize));
        while let Some((block, child_raw)) = self.scratch.dfs_stack.pop() {
            let child_u32 = child_raw as u32;
            if child_u32 != NONE_U32 {
                let child = Block(child_u32);
                self.scratch.dfs_stack.push((block, self.scratch.dom_next[child] as usize));
                timer += 1;
                self.scratch.dom_tin[child] = timer;
                self.scratch.dfs_stack.push((child, self.scratch.dom_head[child] as usize));
            } else {
                self.scratch.dom_tout[block] = timer;
            }
        }
    }

    fn intersect(&self, mut a: Block, mut b: Block) -> Block {
        while a != b {
            while self.scratch.rpo_index[a] > self.scratch.rpo_index[b] {
                a = Block(self.scratch.idom[a]);
            }
            while self.scratch.rpo_index[b] > self.scratch.rpo_index[a] {
                b = Block(self.scratch.idom[b]);
            }
        }
        a
    }

    #[inline]
    fn dominates(&self, a: Block, b: Block) -> bool {
        if a == b {
            return true;
        }
        let ta = self.scratch.dom_tin[a];
        let tb = self.scratch.dom_tin[b];
        ta != 0 && tb != 0 && ta <= tb && self.scratch.dom_tout[b] <= self.scratch.dom_tout[a]
    }

    #[inline]
    fn reachable(&self, block: Block) -> bool {
        self.scratch.rpo_index[block] != NONE_U32
    }

    #[cold]
    #[inline(never)]
    fn check_invoke_use(&self, inst: Inst, value: Value, def_inst: Inst, ty: Type) -> Result<Type, VerifyError> {
        if let InstData::Invoke { normal, .. } = self.body.insts[def_inst] {
            let normal_block = self.body.block_calls[normal].block;
            if def_inst == inst || (self.use_reachable && !self.dominates(normal_block, self.use_block)) {
                return fail(self.at_inst(inst), VerifyReason::InvokeResultMisused { value });
            }
        }
        Ok(ty)
    }

    #[inline(always)]
    fn use_value(&self, inst: Inst, value: Value) -> Result<Type, VerifyError> {
        let body = self.body;
        let idx = value.index();
        if idx >= body.values.len() {
            return fail(self.at_inst(inst), VerifyReason::ValueOutOfRange { value });
        }
        let data = body.values[value];
        match data.def {
            ValueDef::Result(def_inst, _) => {
                let (def_block_raw, def_index) = self.scratch.position[def_inst];
                if def_block_raw == NONE_U32 {
                    return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value });
                }
                if (def_index & INVOKE_BIT) != 0 {
                    return self.check_invoke_use(inst, value, def_inst, data.ty);
                }
                if self.use_reachable {
                    let dominated = if def_block_raw == self.use_block.0 {
                        def_index < self.use_index
                    } else {
                        let def_block = Block(def_block_raw);
                        let ta = self.scratch.dom_tin[def_block];
                        ta != 0 && ta <= self.use_tin && self.use_tout <= self.scratch.dom_tout[def_block]
                    };
                    if !dominated {
                        return fail(self.at_inst(inst), VerifyReason::ValueNotDominating { value });
                    }
                }
                Ok(data.ty)
            }
            ValueDef::Param(block, _) => {
                if self.scratch.block_order[block] == NONE_U32 {
                    return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value });
                }
                if self.use_reachable && block != self.use_block {
                    let ta = self.scratch.dom_tin[block];
                    if ta == 0 || ta > self.use_tin || self.use_tout > self.scratch.dom_tout[block] {
                        return fail(self.at_inst(inst), VerifyReason::ValueNotDominating { value });
                    }
                }
                Ok(data.ty)
            }
            ValueDef::Alias(_) | ValueDef::Unused => fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value }),
        }
    }

    #[inline(always)]
    fn expect_type(&self, inst: Inst, value: Value, expected: Type) -> Result<(), VerifyError> {
        let found = self.use_value(inst, value)?;
        if found != expected {
            return fail(self.at_inst(inst), VerifyReason::TypeMismatch { value, expected, found });
        }
        Ok(())
    }

    #[inline(always)]
    fn expect_int(&self, inst: Inst, value: Value) -> Result<Type, VerifyError> {
        let ty = self.use_value(inst, value)?;
        if !ty.is_int() {
            return fail(self.at_inst(inst), VerifyReason::TypeInvalid { ty });
        }
        Ok(ty)
    }

    #[inline(always)]
    fn expect_results(&self, inst: Inst, expected: &[Type]) -> Result<(), VerifyError> {
        let results = self.body.inst_results(inst);
        if results.len() != expected.len() {
            return fail(
                self.at_inst(inst),
                VerifyReason::ResultCount {
                    expected: expected.len(),
                    found: results.len(),
                },
            );
        }
        if expected.len() == 1 {
            let value = results[0];
            let data = self.body.values[value];
            if data.def != ValueDef::Result(inst, 0) {
                return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value });
            }
            if data.ty != expected[0] {
                return fail(
                    self.at_inst(inst),
                    VerifyReason::TypeMismatch {
                        value,
                        expected: expected[0],
                        found: data.ty,
                    },
                );
            }
            return Ok(());
        }
        for (index, value) in results.iter().enumerate() {
            let data = self.body.values[*value];
            if data.def != ValueDef::Result(inst, index as u32) {
                return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value: *value });
            }
            if data.ty != expected[index] {
                return fail(
                    self.at_inst(inst),
                    VerifyReason::TypeMismatch {
                        value: *value,
                        expected: expected[index],
                        found: data.ty,
                    },
                );
            }
        }
        Ok(())
    }

    fn check_block_call(&self, inst: Inst, call: BlockCall, allow_invoke_results: bool) -> Result<(), VerifyError> {
        self.check_block_call_from(inst, call, allow_invoke_results, 0)
    }

    fn check_block_call_from(&self, inst: Inst, call: BlockCall, allow_invoke_results: bool, skip: usize) -> Result<(), VerifyError> {
        let body = self.body;
        let data = body.block_calls[call];
        let all_params = body.block_params(data.block);
        if all_params.len() < skip {
            return fail(
                self.at_inst(inst),
                VerifyReason::ArgCount {
                    expected: skip,
                    found: all_params.len(),
                },
            );
        }
        for param in &all_params[..skip] {
            let found = body.value_type(*param);
            if found != Type::Ptr {
                return fail(
                    self.at_inst(inst),
                    VerifyReason::TypeMismatch {
                        value: *param,
                        expected: Type::Ptr,
                        found,
                    },
                );
            }
        }
        let params = &all_params[skip..];
        let args = body.list(data.args);
        if params.len() != args.len() {
            return fail(
                self.at_inst(inst),
                VerifyReason::ArgCount {
                    expected: params.len(),
                    found: args.len(),
                },
            );
        }
        let own_results = body.inst_results(inst);
        for (param, arg) in params.iter().zip(args) {
            let expected = body.value_type(*param);
            if own_results.contains(arg) {
                if !allow_invoke_results {
                    return fail(self.at_inst(inst), VerifyReason::InvokeResultMisused { value: *arg });
                }
                let found = body.value_type(*arg);
                if found != expected {
                    return fail(
                        self.at_inst(inst),
                        VerifyReason::TypeMismatch {
                            value: *arg,
                            expected,
                            found,
                        },
                    );
                }
                continue;
            }
            self.expect_type(inst, *arg, expected)?;
        }
        Ok(())
    }

    fn expect_abi_results(&self, inst: Inst, expected: &[crate::module::AbiParam]) -> Result<(), VerifyError> {
        let results = self.body.inst_results(inst);
        if results.len() != expected.len() {
            return fail(
                self.at_inst(inst),
                VerifyReason::ResultCount {
                    expected: expected.len(),
                    found: results.len(),
                },
            );
        }
        for (index, value) in results.iter().enumerate() {
            let data = self.body.values[*value];
            if data.def != ValueDef::Result(inst, index as u32) {
                return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value: *value });
            }
            if data.ty != expected[index].ty {
                return fail(
                    self.at_inst(inst),
                    VerifyReason::TypeMismatch {
                        value: *value,
                        expected: expected[index].ty,
                        found: data.ty,
                    },
                );
            }
        }
        Ok(())
    }

    fn check_call_args(&self, inst: Inst, callee: Callee, args: &[Value]) -> Result<&'a [crate::module::AbiParam], VerifyError> {
        let (sig, args) = match callee {
            Callee::Direct(func) => {
                if func.index() >= self.module.funcs.len() {
                    return fail(self.at_inst(inst), VerifyReason::FuncOutOfRange { func });
                }
                (&self.module.func(func).sig, args)
            }
            Callee::Indirect(sig) => {
                if sig.index() >= self.module.sigs.len() {
                    return fail(self.at_inst(inst), VerifyReason::SigOutOfRange);
                }
                let Some((target, rest)) = args.split_first() else {
                    return fail(self.at_inst(inst), VerifyReason::ArgCount { expected: 1, found: 0 });
                };
                self.expect_type(inst, *target, Type::Ptr)?;
                (self.module.sig(sig), rest)
            }
        };
        if sig.params.len() != args.len() {
            return fail(
                self.at_inst(inst),
                VerifyReason::ArgCount {
                    expected: sig.params.len(),
                    found: args.len(),
                },
            );
        }
        for (param, arg) in sig.params.iter().zip(args) {
            self.expect_type(inst, *arg, param.ty)?;
        }
        Ok(&sig.returns)
    }

    fn check_insts(&mut self) -> Result<(), VerifyError> {
        for &block in &self.body.layout {
            self.use_block = block;
            self.use_reachable = self.reachable(block);
            self.use_tin = self.scratch.dom_tin[block];
            self.use_tout = self.scratch.dom_tout[block];
            let insts = &self.body.blocks[block].insts;
            for (idx, &inst) in insts.iter().enumerate() {
                self.use_index = idx as u32;
                self.check_inst(inst)?;
            }
        }
        Ok(())
    }

    fn check_inst(&self, inst: Inst) -> Result<(), VerifyError> {
        let body = self.body;
        let location = self.at_inst(inst);
        match body.insts[inst] {
            InstData::Iconst { ty, imm } => {
                if !ty.is_int() && !ty.is_vector() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                if imm & !ty.mask() != 0 {
                    return fail(location, VerifyReason::CaseOutOfRange { case: imm });
                }
                self.expect_results(inst, &[ty])
            }
            InstData::Fconst { ty, bits } => {
                if !ty.is_float() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                if ty == Type::F32 && bits > u64::from(u32::MAX) {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(bits) });
                }
                self.expect_results(inst, &[ty])
            }
            InstData::Unary { op, arg } => {
                let ty = self.use_value(inst, arg)?;
                if op.is_float() != ty.is_float() || ty.is_vector() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_results(inst, &[ty])
            }
            InstData::Binary { op, args } => {
                let ty = self.use_value(inst, args[0])?;
                if op.is_float() != ty.is_float() || ty.is_vector() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                if op.is_shift() {
                    self.expect_int(inst, args[1])?;
                } else {
                    self.expect_type(inst, args[1], ty)?;
                }
                self.expect_results(inst, &[ty])
            }
            InstData::Overflow { args, .. } => {
                let ty = self.expect_int(inst, args[0])?;
                self.expect_type(inst, args[1], ty)?;
                self.expect_results(inst, &[ty, Type::I8])
            }
            InstData::Icmp { args, .. } => {
                let ty = self.expect_int(inst, args[0])?;
                self.expect_type(inst, args[1], ty)?;
                self.expect_results(inst, &[Type::I8])
            }
            InstData::Fcmp { args, .. } => {
                let ty = self.use_value(inst, args[0])?;
                if !ty.is_float() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_type(inst, args[1], ty)?;
                self.expect_results(inst, &[Type::I8])
            }
            InstData::Select { args } => {
                self.expect_int(inst, args[0])?;
                let ty = self.use_value(inst, args[1])?;
                self.expect_type(inst, args[2], ty)?;
                self.expect_results(inst, &[ty])
            }
            InstData::Cast { op, to, arg } => {
                let from = self.use_value(inst, arg)?;
                let valid = match op {
                    CastOp::Zext | CastOp::Sext => from.is_int() && to.is_int() && to.bits() > from.bits(),
                    CastOp::Trunc => from.is_int() && to.is_int() && to.bits() < from.bits(),
                    CastOp::Fpromote => from == Type::F32 && to == Type::F64,
                    CastOp::Fdemote => from == Type::F64 && to == Type::F32,
                    CastOp::FtoUSat | CastOp::FtoSSat => from.is_float() && to.is_int(),
                    CastOp::UtoF | CastOp::StoF => from.is_int() && to.is_float(),
                    CastOp::Bitcast => from.bits() == to.bits() && from != to,
                };
                if !valid {
                    return fail(location, VerifyReason::CastInvalid { op, from, to });
                }
                self.expect_results(inst, &[to])
            }
            InstData::Load { ty, flags, addr, .. } => {
                check_align(location, flags.align())?;
                self.expect_type(inst, addr, Type::Ptr)?;
                self.expect_results(inst, &[ty])
            }
            InstData::Store { flags, args, .. } => {
                check_align(location, flags.align())?;
                self.use_value(inst, args[0])?;
                self.expect_type(inst, args[1], Type::Ptr)?;
                self.expect_results(inst, &[])
            }
            InstData::StackAddr { slot, .. } => {
                let Some(data) = body.slots.get(slot) else {
                    return fail(location, VerifyReason::SlotOutOfRange);
                };
                if data.size > STACK_SLOT_BYTES_MAX || !data.align.is_power_of_two() || data.align > ALIGN_BYTES_MAX {
                    return fail(
                        location,
                        VerifyReason::SlotInvalid {
                            size: data.size,
                            align: data.align,
                        },
                    );
                }
                self.expect_results(inst, &[Type::Ptr])
            }
            InstData::FuncAddr { func } => {
                if func.index() >= self.module.funcs.len() {
                    return fail(location, VerifyReason::FuncOutOfRange { func });
                }
                self.expect_results(inst, &[Type::Ptr])
            }
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                let Some(object) = self.module.datas.get(data) else {
                    return fail(location, VerifyReason::DataOutOfRange { data });
                };
                let wants_tls = matches!(body.insts[inst], InstData::TlsAddr { .. });
                if object.tls != wants_tls {
                    return fail(location, VerifyReason::TlsMismatch { data });
                }
                self.expect_results(inst, &[Type::Ptr])
            }
            InstData::Call { callee, args } => {
                let returns = self.check_call_args(inst, callee, body.list(args))?;
                self.expect_abi_results(inst, returns)
            }
            InstData::TailCall { callee, args } => {
                let returns = self.check_call_args(inst, callee, body.list(args))?;
                if returns.len() != self.sig.returns.len() {
                    return fail(
                        location,
                        VerifyReason::ArgCount {
                            expected: self.sig.returns.len(),
                            found: returns.len(),
                        },
                    );
                }
                for (found, expected) in returns.iter().zip(&self.sig.returns) {
                    if found.ty != expected.ty {
                        return fail(
                            location,
                            VerifyReason::TailCallReturnMismatch {
                                expected: expected.ty,
                                found: found.ty,
                            },
                        );
                    }
                }
                self.expect_results(inst, &[])
            }
            InstData::Memcpy { args } | InstData::Memmove { args } => {
                self.expect_type(inst, args[0], Type::Ptr)?;
                self.expect_type(inst, args[1], Type::Ptr)?;
                self.expect_int(inst, args[2])?;
                self.expect_results(inst, &[])
            }
            InstData::Memset { args } => {
                self.expect_type(inst, args[0], Type::Ptr)?;
                self.expect_type(inst, args[1], Type::I8)?;
                self.expect_int(inst, args[2])?;
                self.expect_results(inst, &[])
            }
            InstData::AtomicLoad { ty, order, addr } => {
                if matches!(order, AtomicOrdering::Release | AtomicOrdering::AcqRel | AtomicOrdering::Compiler) {
                    return fail(location, VerifyReason::OrderingInvalid { order });
                }
                if !ty.is_int() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_type(inst, addr, Type::Ptr)?;
                self.expect_results(inst, &[ty])
            }
            InstData::AtomicStore { order, args } => {
                if matches!(order, AtomicOrdering::Acquire | AtomicOrdering::AcqRel | AtomicOrdering::Compiler) {
                    return fail(location, VerifyReason::OrderingInvalid { order });
                }
                self.expect_int(inst, args[0])?;
                self.expect_type(inst, args[1], Type::Ptr)?;
                self.expect_results(inst, &[])
            }
            InstData::AtomicRmw { ty, order, args, .. } => {
                if order == AtomicOrdering::Compiler {
                    return fail(location, VerifyReason::OrderingInvalid { order });
                }
                if !ty.is_int() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_type(inst, args[0], Type::Ptr)?;
                self.expect_type(inst, args[1], ty)?;
                self.expect_results(inst, &[ty])
            }
            InstData::AtomicCas {
                ty,
                success,
                failure,
                args,
                ..
            } => {
                if success == AtomicOrdering::Compiler {
                    return fail(location, VerifyReason::OrderingInvalid { order: success });
                }
                if matches!(failure, AtomicOrdering::Release | AtomicOrdering::AcqRel | AtomicOrdering::Compiler) {
                    return fail(location, VerifyReason::OrderingInvalid { order: failure });
                }
                if !ty.is_int() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_type(inst, args[0], Type::Ptr)?;
                self.expect_type(inst, args[1], ty)?;
                self.expect_type(inst, args[2], ty)?;
                self.expect_results(inst, &[ty, Type::I8])
            }
            InstData::Fence { order } => {
                if order == AtomicOrdering::Relaxed {
                    return fail(location, VerifyReason::OrderingInvalid { order });
                }
                self.expect_results(inst, &[])
            }
            InstData::Jump { dest } => {
                self.check_block_call(inst, dest, false)?;
                self.expect_results(inst, &[])
            }
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                self.expect_int(inst, cond)?;
                self.check_block_call(inst, then_dest, false)?;
                self.check_block_call(inst, else_dest, false)?;
                self.expect_results(inst, &[])
            }
            InstData::Switch { arg, table } => {
                let ty = self.expect_int(inst, arg)?;
                let Some(data) = body.jump_tables.get(table) else {
                    return fail(location, VerifyReason::BlockCallOutOfRange { call: BlockCall(table.0) });
                };
                let mut previous: Option<u128> = None;
                for (case, call) in &data.cases {
                    if previous.is_some_and(|last| last >= *case) {
                        return fail(location, VerifyReason::CasesUnsorted);
                    }
                    if *case & !ty.mask() != 0 {
                        return fail(location, VerifyReason::CaseOutOfRange { case: *case });
                    }
                    previous = Some(*case);
                    self.check_block_call(inst, *call, false)?;
                }
                self.check_block_call(inst, data.default, false)?;
                self.expect_results(inst, &[])
            }
            InstData::Return { args } => {
                let values = body.list(args);
                if values.len() != self.sig.returns.len() {
                    return fail(
                        location,
                        VerifyReason::ArgCount {
                            expected: self.sig.returns.len(),
                            found: values.len(),
                        },
                    );
                }
                for (value, param) in values.iter().zip(&self.sig.returns) {
                    self.expect_type(inst, *value, param.ty)?;
                }
                self.expect_results(inst, &[])
            }
            InstData::Unreachable | InstData::Trap => self.expect_results(inst, &[]),
            InstData::Vector { op, lanes, args } => {
                if !op.legal(lanes) {
                    return fail(location, VerifyReason::TypeInvalid { ty: Type::V128 });
                }
                self.expect_type(inst, args[0], Type::V128)?;
                self.expect_type(inst, args[1], Type::V128)?;
                self.expect_results(inst, &[Type::V128])
            }
            InstData::VectorShift { op, lanes, args } => {
                if !op.legal(lanes) {
                    return fail(location, VerifyReason::TypeInvalid { ty: Type::V128 });
                }
                self.expect_type(inst, args[0], Type::V128)?;
                self.expect_int(inst, args[1])?;
                self.expect_results(inst, &[Type::V128])
            }
            InstData::Splat { lanes, arg } => {
                self.expect_type(inst, arg, lanes.lane())?;
                self.expect_results(inst, &[Type::V128])
            }
            InstData::ExtractLane { lanes, lane, arg } => {
                if u32::from(lane) >= lanes.count() {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(lane) });
                }
                self.expect_type(inst, arg, Type::V128)?;
                self.expect_results(inst, &[lanes.lane()])
            }
            InstData::InsertLane { lanes, lane, args } => {
                if u32::from(lane) >= lanes.count() {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(lane) });
                }
                self.expect_type(inst, args[0], Type::V128)?;
                self.expect_type(inst, args[1], lanes.lane())?;
                self.expect_results(inst, &[Type::V128])
            }
            InstData::Shuffle { args, mask } => {
                let Some(bytes) = body.shuffles.get(mask as usize) else {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(mask) });
                };
                if let Some(byte) = bytes.iter().find(|byte| **byte >= 32) {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(*byte) });
                }
                self.expect_type(inst, args[0], Type::V128)?;
                self.expect_type(inst, args[1], Type::V128)?;
                self.expect_results(inst, &[Type::V128])
            }
            InstData::Movemask { lanes, arg } => {
                if lanes == crate::vector::Lanes::I16x8 {
                    return fail(location, VerifyReason::TypeInvalid { ty: Type::V128 });
                }
                self.expect_type(inst, arg, Type::V128)?;
                self.expect_results(inst, &[Type::I32])
            }
            InstData::VectorReduce { op, lanes, arg } => {
                if !op.legal(lanes) {
                    return fail(location, VerifyReason::TypeInvalid { ty: Type::V128 });
                }
                self.expect_type(inst, arg, Type::V128)?;
                self.expect_results(inst, &[lanes.lane()])
            }
            InstData::Arm { op, args } => {
                let values = body.list(args);
                if values.len() != op.arity() {
                    return fail(
                        location,
                        VerifyReason::ArgCount {
                            expected: op.arity(),
                            found: values.len(),
                        },
                    );
                }
                let types = op.operand_types();
                for (value, ty) in values.iter().zip(types.iter()) {
                    self.expect_type(inst, *value, *ty)?;
                }
                self.expect_results(inst, &[op.result_type()])
            }
            InstData::Kernel { kernel, args } => {
                let info = kernel.info();
                let values = body.list(args);
                if values.len() != info.operands.len() {
                    return fail(
                        location,
                        VerifyReason::ArgCount {
                            expected: info.operands.len(),
                            found: values.len(),
                        },
                    );
                }
                for (value, ty) in values.iter().zip(info.operands.iter()) {
                    self.expect_type(inst, *value, *ty)?;
                }
                self.expect_results(inst, info.results)
            }
            InstData::X86 { op, imm, args } => {
                let values = body.list(args);
                if values.len() != op.arity() {
                    return fail(
                        location,
                        VerifyReason::ArgCount {
                            expected: op.arity(),
                            found: values.len(),
                        },
                    );
                }
                if !op.takes_imm() && imm != 0 {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(imm) });
                }
                let types = op.operand_types();
                for (value, ty) in values.iter().zip(types.iter()) {
                    self.expect_type(inst, *value, *ty)?;
                }
                self.expect_results(inst, &[op.result_type()])
            }
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => {
                let returns = self.check_call_args(inst, callee, body.list(args))?;
                self.expect_abi_results(inst, returns)?;
                let normal_block = body.block_calls[normal].block;
                let cleanup_block = body.block_calls[cleanup].block;
                if self.scratch.preds(normal_block).len() != 1 || normal_block == cleanup_block {
                    return fail(location, VerifyReason::InvokeNormalShared { block: normal_block });
                }
                self.check_block_call(inst, normal, true)?;
                self.check_block_call_from(inst, cleanup, false, 1)
            }
        }
    }
}
