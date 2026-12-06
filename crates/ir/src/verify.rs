use crate::entity::{Block, BlockCall, DataId, FuncId, Inst, Value};
use crate::function::{Body, ValueDef};
use crate::hash::FastSet;
use crate::inst::{AtomicOrdering, Callee, CastOp, InstData};
use crate::module::{DataInit, Linkage, Module, ParamKind, Signature, SymbolRef};
use crate::types::Type;
use crate::{ALIGN_BYTES_MAX, BLOCK_PARAMS_MAX, CALL_ARGS_MAX, STACK_SLOT_BYTES_MAX, SYMBOL_NAME_BYTES_MAX};
use std::fmt;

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
    TlsMismatch { data: DataId },
    OrderingInvalid { order: AtomicOrdering },
    CastInvalid { op: CastOp, from: Type, to: Type },
    InvokeNormalShared { block: Block },
    InvokeResultMisused { value: Value },
    BlockCallOutOfRange { call: BlockCall },
    CatchTarget { block: Block },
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

fn fail<T>(location: Location, reason: VerifyReason) -> Result<T, VerifyError> {
    Err(VerifyError { location, reason })
}

fn check_name<'a>(location: Location, name: &'a str, seen: &mut FastSet<&'a str>) -> Result<(), VerifyError> {
    if name.is_empty() {
        return fail(location, VerifyReason::NameEmpty);
    }
    if name.len() > SYMBOL_NAME_BYTES_MAX {
        return fail(location, VerifyReason::NameTooLong { bytes: name.len() });
    }
    if !seen.insert(name) {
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
        let mut scratch = VerifyScratch::default();
        for index in 0..count {
            verify_function_scratch(module, FuncId::new(index), &mut scratch)?;
        }
        return Ok(());
    }
    let chunk = (count / (threads * 8)).clamp(1, VERIFY_CHUNK_FUNCTIONS_MAX);
    let last_error = nanorust_sim_core::armed(nanorust_sim_core::Canary::VerifyParallelLastError);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let first: std::sync::Mutex<Option<(usize, VerifyError)>> = std::sync::Mutex::new(None);
    std::thread::scope(|scope| {
        for _ in 0..threads.min(count.div_ceil(chunk)) {
            scope.spawn(|| {
                let mut scratch = VerifyScratch::default();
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
    let mut names: FastSet<&str> = FastSet::with_capacity_and_hasher(module.funcs.len() + module.datas.len(), Default::default());
    for (index, func) in module.funcs.iter().enumerate() {
        let location = Location::Func(FuncId::new(index));
        check_name(location, &func.name, &mut names)?;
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
        check_name(location, &data.name, &mut names)?;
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

struct Checker<'a> {
    module: &'a Module,
    func: FuncId,
    body: &'a Body,
    sig: &'a Signature,
    position: Vec<Option<(Block, u32)>>,
    block_order: Vec<Option<u32>>,
    idom: Vec<Option<Block>>,
    rpo_index: Vec<Option<u32>>,
    preds: Vec<Vec<Block>>,
}

#[derive(Default)]
pub struct VerifyScratch {
    position: Vec<Option<(Block, u32)>>,
    block_order: Vec<Option<u32>>,
    idom: Vec<Option<Block>>,
    rpo_index: Vec<Option<u32>>,
    preds: Vec<Vec<Block>>,
}

pub fn verify_function(module: &Module, func: FuncId) -> Result<(), VerifyError> {
    verify_function_scratch(module, func, &mut VerifyScratch::default())
}

fn reset<T: Clone>(vector: &mut Vec<T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}

pub fn verify_function_scratch(module: &Module, func: FuncId, scratch: &mut VerifyScratch) -> Result<(), VerifyError> {
    let function = module.func(func);
    let Some(body) = &function.body else {
        return Ok(());
    };
    let blocks = body.blocks.len();
    reset(&mut scratch.position, body.insts.len(), None);
    reset(&mut scratch.block_order, blocks, None);
    reset(&mut scratch.idom, blocks, None);
    reset(&mut scratch.rpo_index, blocks, None);
    scratch.preds.truncate(blocks);
    for preds in scratch.preds.iter_mut() {
        preds.clear();
    }
    scratch.preds.resize_with(blocks, Vec::new);
    let mut checker = Checker {
        module,
        func,
        body,
        sig: &function.sig,
        position: std::mem::take(&mut scratch.position),
        block_order: std::mem::take(&mut scratch.block_order),
        idom: std::mem::take(&mut scratch.idom),
        rpo_index: std::mem::take(&mut scratch.rpo_index),
        preds: std::mem::take(&mut scratch.preds),
    };
    let result = checker.check_layout().and_then(|()| {
        checker.compute_dominators();
        checker.check_insts()
    });
    scratch.position = checker.position;
    scratch.block_order = checker.block_order;
    scratch.idom = checker.idom;
    scratch.rpo_index = checker.rpo_index;
    scratch.preds = checker.preds;
    result
}

impl<'a> Checker<'a> {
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
            if self.block_order[block.index()].is_some() {
                return fail(self.at_func(), VerifyReason::LayoutDuplicate { block: *block });
            }
            self.block_order[block.index()] = Some(order as u32);
        }
        for (index, data) in body.blocks.iter().enumerate() {
            let block = Block::new(index);
            if self.block_order[index].is_none() {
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
                if body.values[param.index()].def != ValueDef::Param(block, param_index as u32) {
                    return fail(self.at_block(block), VerifyReason::ValueNotDefined { value: *param });
                }
            }
            if data.insts.is_empty() {
                return fail(self.at_block(block), VerifyReason::BlockEmpty);
            }
            for (inst_index, inst) in data.insts.iter().enumerate() {
                if inst.index() >= body.insts.len() {
                    return fail(self.at_block(block), VerifyReason::InstOutOfRange { inst: *inst });
                }
                if self.position[inst.index()].is_some() {
                    return fail(self.at_block(block), VerifyReason::InstPlacedTwice { inst: *inst });
                }
                self.position[inst.index()] = Some((block, inst_index as u32));
                let is_last = inst_index + 1 == data.insts.len();
                let is_terminator = body.insts[inst.index()].is_terminator();
                if is_terminator && !is_last {
                    return fail(self.at_block(block), VerifyReason::TerminatorInMiddle { inst: *inst });
                }
                if !is_terminator && is_last {
                    return fail(self.at_block(block), VerifyReason::BlockUnterminated);
                }
            }
        }
        let entry = body.entry();
        let entry_types: Vec<Type> = body.block_params(entry).iter().map(|value| body.value_type(*value)).collect();
        if entry_types != self.sig.param_types() {
            return fail(self.at_block(entry), VerifyReason::EntryParams);
        }
        for block in &body.layout {
            let inst = *body.blocks[block.index()].insts.last().expect("checked non-empty");
            for call in body.successors(inst) {
                if call.index() >= body.block_calls.len() {
                    return fail(self.at_inst(inst), VerifyReason::BlockCallOutOfRange { call });
                }
                let target = body.block_calls[call.index()].block;
                if target.index() >= body.blocks.len() || self.block_order[target.index()].is_none() {
                    return fail(self.at_inst(inst), VerifyReason::BranchTargetInvalid { block: target });
                }
                if target == entry {
                    return fail(self.at_inst(inst), VerifyReason::EntryIsTarget);
                }
                let is_cleanup_edge = matches!(body.insts[inst.index()], InstData::Invoke { cleanup, .. } if cleanup == call);
                if body.blocks[target.index()].catch && !is_cleanup_edge {
                    return fail(self.at_inst(inst), VerifyReason::CatchTarget { block: target });
                }
                if !self.preds[target.index()].contains(block) || matches!(body.insts[inst.index()], InstData::Invoke { .. }) {
                    self.preds[target.index()].push(*block);
                }
            }
        }
        Ok(())
    }

    fn compute_dominators(&mut self) {
        let body = self.body;
        let entry = body.entry();
        let mut post: Vec<Block> = Vec::new();
        let mut visited = vec![false; body.blocks.len()];
        let mut stack: Vec<(Block, usize)> = vec![(entry, 0)];
        visited[entry.index()] = true;
        while let Some((block, next)) = stack.pop() {
            let succs = body.successor_blocks(block);
            if next < succs.len() {
                stack.push((block, next + 1));
                let succ = succs[next];
                if !visited[succ.index()] {
                    visited[succ.index()] = true;
                    stack.push((succ, 0));
                }
            } else {
                post.push(block);
            }
        }
        post.reverse();
        for (index, block) in post.iter().enumerate() {
            self.rpo_index[block.index()] = Some(index as u32);
        }
        self.idom[entry.index()] = Some(entry);
        let mut changed = true;
        while changed {
            changed = false;
            for block in post.iter().skip(1) {
                let mut new_idom: Option<Block> = None;
                for pred in &self.preds[block.index()] {
                    if self.idom[pred.index()].is_none() {
                        continue;
                    }
                    new_idom = Some(match new_idom {
                        None => *pred,
                        Some(current) => self.intersect(*pred, current),
                    });
                }
                if new_idom.is_some() && self.idom[block.index()] != new_idom {
                    self.idom[block.index()] = new_idom;
                    changed = true;
                }
            }
        }
    }

    fn intersect(&self, mut a: Block, mut b: Block) -> Block {
        while a != b {
            while self.rpo_index[a.index()] > self.rpo_index[b.index()] {
                a = self.idom[a.index()].expect("reachable block has idom");
            }
            while self.rpo_index[b.index()] > self.rpo_index[a.index()] {
                b = self.idom[b.index()].expect("reachable block has idom");
            }
        }
        a
    }

    fn dominates(&self, a: Block, mut b: Block) -> bool {
        loop {
            if a == b {
                return true;
            }
            let Some(up) = self.idom[b.index()] else {
                return false;
            };
            if up == b {
                return false;
            }
            b = up;
        }
    }

    fn reachable(&self, block: Block) -> bool {
        self.rpo_index[block.index()].is_some()
    }

    fn use_value(&self, inst: Inst, value: Value) -> Result<Type, VerifyError> {
        let body = self.body;
        let location = self.at_inst(inst);
        if value.index() >= body.values.len() {
            return fail(location, VerifyReason::ValueOutOfRange { value });
        }
        let (use_block, use_index) = self.position[inst.index()].expect("placed instruction");
        let data = body.values[value.index()];
        match data.def {
            ValueDef::Alias(_) | ValueDef::Unused => fail(location, VerifyReason::ValueNotDefined { value }),
            ValueDef::Param(block, _) => {
                if self.block_order[block.index()].is_none() {
                    return fail(location, VerifyReason::ValueNotDefined { value });
                }
                if self.reachable(use_block) && !self.dominates(block, use_block) {
                    return fail(location, VerifyReason::ValueNotDominating { value });
                }
                Ok(data.ty)
            }
            ValueDef::Result(def_inst, _) => {
                let Some((def_block, def_index)) = self.position[def_inst.index()] else {
                    return fail(location, VerifyReason::ValueNotDefined { value });
                };
                if let InstData::Invoke { normal, .. } = body.insts[def_inst.index()] {
                    let normal_block = body.block_calls[normal.index()].block;
                    if def_inst == inst || !self.reachable(use_block) {
                        return fail(location, VerifyReason::InvokeResultMisused { value });
                    }
                    if !self.dominates(normal_block, use_block) {
                        return fail(location, VerifyReason::InvokeResultMisused { value });
                    }
                    return Ok(data.ty);
                }
                let dominated = if def_block == use_block {
                    def_index < use_index
                } else {
                    self.dominates(def_block, use_block)
                };
                if self.reachable(use_block) && !dominated {
                    return fail(location, VerifyReason::ValueNotDominating { value });
                }
                Ok(data.ty)
            }
        }
    }

    fn expect_type(&self, inst: Inst, value: Value, expected: Type) -> Result<(), VerifyError> {
        let found = self.use_value(inst, value)?;
        if found != expected {
            return fail(self.at_inst(inst), VerifyReason::TypeMismatch { value, expected, found });
        }
        Ok(())
    }

    fn expect_int(&self, inst: Inst, value: Value) -> Result<Type, VerifyError> {
        let ty = self.use_value(inst, value)?;
        if !ty.is_int() {
            return fail(self.at_inst(inst), VerifyReason::TypeInvalid { ty });
        }
        Ok(ty)
    }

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
        for (index, value) in results.iter().enumerate() {
            let data = self.body.values[value.index()];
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
        let data = body.block_calls[call.index()];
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

    fn check_call_args(&self, inst: Inst, callee: Callee, args: &[Value]) -> Result<Vec<Type>, VerifyError> {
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
        Ok(sig.return_types())
    }

    fn check_insts(&self) -> Result<(), VerifyError> {
        for block in &self.body.layout {
            for inst in &self.body.blocks[block.index()].insts {
                self.check_inst(*inst)?;
            }
        }
        Ok(())
    }

    fn check_inst(&self, inst: Inst) -> Result<(), VerifyError> {
        let body = self.body;
        let location = self.at_inst(inst);
        match body.insts[inst.index()] {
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
                let Some(data) = body.slots.get(slot.index()) else {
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
                let Some(object) = self.module.datas.get(data.index()) else {
                    return fail(location, VerifyReason::DataOutOfRange { data });
                };
                let wants_tls = matches!(body.insts[inst.index()], InstData::TlsAddr { .. });
                if object.tls != wants_tls {
                    return fail(location, VerifyReason::TlsMismatch { data });
                }
                self.expect_results(inst, &[Type::Ptr])
            }
            InstData::Call { callee, args } => {
                let returns = self.check_call_args(inst, callee, body.list(args))?;
                self.expect_results(inst, &returns)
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
                if matches!(order, AtomicOrdering::Release | AtomicOrdering::AcqRel) {
                    return fail(location, VerifyReason::OrderingInvalid { order });
                }
                if !ty.is_int() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_type(inst, addr, Type::Ptr)?;
                self.expect_results(inst, &[ty])
            }
            InstData::AtomicStore { order, args } => {
                if matches!(order, AtomicOrdering::Acquire | AtomicOrdering::AcqRel) {
                    return fail(location, VerifyReason::OrderingInvalid { order });
                }
                self.expect_int(inst, args[0])?;
                self.expect_type(inst, args[1], Type::Ptr)?;
                self.expect_results(inst, &[])
            }
            InstData::AtomicRmw { ty, args, .. } => {
                if !ty.is_int() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_type(inst, args[0], Type::Ptr)?;
                self.expect_type(inst, args[1], ty)?;
                self.expect_results(inst, &[ty])
            }
            InstData::AtomicCas { ty, failure, args, .. } => {
                if matches!(failure, AtomicOrdering::Release | AtomicOrdering::AcqRel) {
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
                let Some(data) = body.jump_tables.get(table.index()) else {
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
                self.expect_results(inst, &returns)?;
                let normal_block = body.block_calls[normal.index()].block;
                let cleanup_block = body.block_calls[cleanup.index()].block;
                if self.preds[normal_block.index()].len() != 1 || normal_block == cleanup_block {
                    return fail(location, VerifyReason::InvokeNormalShared { block: normal_block });
                }
                self.check_block_call(inst, normal, true)?;
                self.check_block_call_from(inst, cleanup, false, 1)
            }
        }
    }
}
