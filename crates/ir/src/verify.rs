use crate::entity::{Block, BlockCall, DataId, FuncId, Inst, Value};
use crate::function::{Body, ValueData, ValueDef};
use crate::inst::{AtomicOrdering, Callee, CastOp, InstData, ValueList};
use crate::module::{AbiParam, DataInit, Linkage, Module, ParamKind, Signature, SymbolRef};
use crate::types::Type;
use crate::{ALIGN_BYTES_MAX, BLOCK_PARAMS_MAX, CALL_ARGS_MAX, STACK_SLOT_BYTES_MAX, SYMBOL_NAME_BYTES_MAX};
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
        let bytes = name.as_bytes();
        let mut h = 0xcbf2_9ce4_8422_2325u64 ^ (bytes.len() as u64);
        let mut i = 0usize;
        while i + 8 <= bytes.len() {
            let word = u64::from_le_bytes([
                bytes[i],
                bytes[i + 1],
                bytes[i + 2],
                bytes[i + 3],
                bytes[i + 4],
                bytes[i + 5],
                bytes[i + 6],
                bytes[i + 7],
            ]);
            h = (h.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
            i += 8;
        }
        if i < bytes.len() {
            let mut tail = 0u64;
            let mut shift = 0u32;
            while i < bytes.len() {
                tail |= u64::from(bytes[i]) << shift;
                shift += 8;
                i += 1;
            }
            h = (h.rotate_left(5) ^ tail).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        h ^ (h >> 33)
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
                    module.funcs.raw[slot.entry as usize].name.as_str()
                } else {
                    module.datas.raw[(slot.entry & !(1u32 << 31)) as usize].name.as_str()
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
            for index in 0..count {
                verify_function_scratch(module, FuncId::new(index), &mut scratch)?;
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
    for (index, data) in module.datas.iter().enumerate() {
        let location = Location::Data(DataId::new(index));
        if let Some(DataInit::Alias(target)) = &data.init {
            let mut cur = *target;
            let mut resolved = false;
            for _ in 0..module.datas.len() {
                if cur.index() >= module.datas.len() {
                    return fail(location, VerifyReason::DataOutOfRange { data: cur });
                }
                if cur == DataId::new(index) {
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

const NONE_U32: u32 = u32::MAX;
const SWITCH_TAG: u32 = 1 << 31;
const INVOKE_BIT: u32 = 1 << 31;
const SEQ_INVOKE_BIT: u16 = 1 << 15;
const SEQ_DEAD: u16 = 0x7fff;
const SEQ_BLOCKS_MAX: usize = 0x7ffe;
const ALIGN_LOG2_MAX: u8 = 29;
const LT_THRESHOLD: usize = 64;

const TYPE_MASKS: [u128; 9] = [
    0xff,
    0xffff,
    0xffff_ffff,
    0xffff_ffff_ffff_ffff,
    u128::MAX,
    0,
    0,
    0xffff_ffff_ffff_ffff,
    u128::MAX,
];

#[derive(Clone, Copy, Default)]
struct PosSlot {
    epoch: u32,
    block: u32,
    index: u32,
}

#[derive(Default)]
pub struct VerifyScratch {
    pos: Vec<PosSlot>,
    pos_epoch: u32,
    seq_block: Vec<u16>,
    block_range: Vec<(u32, u32)>,
    succs: Vec<(u32, u32)>,
    first_pred: Vec<u32>,
    in_layout_gen: Vec<u32>,
    layout_epoch: u32,
    idom: Vec<u32>,
    rpo_index: Vec<u32>,
    pred_offsets: Vec<u32>,
    pred_counts: Vec<u32>,
    pred_write: Vec<u32>,
    pred_edges: Vec<Block>,
    raw_edges: Vec<(Block, Block)>,
    pred_seen_gen: Vec<u32>,
    visited_gen: Vec<u32>,
    finished_gen: Vec<u32>,
    stamp: u32,
    post: Vec<Block>,
    dfs_stack: Vec<(u32, u32)>,
    dom_head: Vec<u32>,
    dom_next: Vec<u32>,
    dom_range: Vec<(u32, u32)>,
    dom_timer: u32,
    lt_dfnum: Vec<u32>,
    lt_vertex: Vec<u32>,
    lt_parent: Vec<u32>,
    lt_semi: Vec<u32>,
    lt_ancestor: Vec<u32>,
    lt_label: Vec<u32>,
    lt_dom: Vec<u32>,
    lt_bhead: Vec<u32>,
    lt_bnext: Vec<u32>,
    lt_compress: Vec<u32>,
}

impl VerifyScratch {
    #[inline]
    fn next_pos_epoch(&mut self, len: usize) -> u32 {
        if self.pos.len() < len {
            self.pos.resize(len, PosSlot::default());
        }
        if self.pos_epoch == u32::MAX {
            self.pos.fill(PosSlot::default());
            self.pos_epoch = 1;
        } else {
            self.pos_epoch += 1;
        }
        self.pos_epoch
    }

    #[inline]
    fn next_layout_epoch(&mut self, blocks: usize) -> u32 {
        if self.in_layout_gen.len() < blocks {
            self.in_layout_gen.resize(blocks, 0);
        }
        if self.layout_epoch == u32::MAX {
            self.in_layout_gen.fill(0);
            self.layout_epoch = 1;
        } else {
            self.layout_epoch += 1;
        }
        self.layout_epoch
    }

    #[inline]
    fn next_stamp(&mut self) -> u32 {
        if self.stamp == u32::MAX {
            self.pred_seen_gen.fill(0);
            self.visited_gen.fill(0);
            self.finished_gen.fill(0);
            self.stamp = 1;
        } else {
            self.stamp += 1;
        }
        self.stamp
    }

    #[inline]
    fn ensure_block_vecs(&mut self, blocks: usize) {
        if self.block_range.len() < blocks {
            self.block_range.resize(blocks, (0, 0));
        }
        if self.succs.len() < blocks {
            self.succs.resize(blocks, (NONE_U32, NONE_U32));
        }
        if self.first_pred.len() < blocks {
            self.first_pred.resize(blocks, NONE_U32);
        }
        if self.idom.len() < blocks {
            self.idom.resize(blocks, NONE_U32);
        }
        if self.rpo_index.len() < blocks {
            self.rpo_index.resize(blocks, NONE_U32);
        }
        if self.pred_counts.len() < blocks {
            self.pred_counts.resize(blocks, 0);
        }
        if self.pred_write.len() < blocks {
            self.pred_write.resize(blocks, 0);
        }
        if self.pred_seen_gen.len() < blocks {
            self.pred_seen_gen.resize(blocks, 0);
        }
        if self.visited_gen.len() < blocks {
            self.visited_gen.resize(blocks, 0);
        }
        if self.finished_gen.len() < blocks {
            self.finished_gen.resize(blocks, 0);
        }
        if self.dom_head.len() < blocks {
            self.dom_head.resize(blocks, NONE_U32);
        }
        if self.dom_next.len() < blocks {
            self.dom_next.resize(blocks, NONE_U32);
        }
        if self.dom_range.len() < blocks {
            self.dom_range.resize(blocks, (0, 0));
        }
    }

    #[inline]
    fn ensure_lt_vecs(&mut self, blocks: usize) {
        let cap = blocks + 1;
        if self.lt_dfnum.len() < blocks {
            self.lt_dfnum.resize(blocks, 0);
        }
        if self.lt_vertex.len() < cap {
            self.lt_vertex.resize(cap, 0);
            self.lt_parent.resize(cap, 0);
            self.lt_semi.resize(cap, 0);
            self.lt_ancestor.resize(cap, 0);
            self.lt_label.resize(cap, 0);
            self.lt_dom.resize(cap, 0);
            self.lt_bhead.resize(cap, 0);
            self.lt_bnext.resize(cap, 0);
        }
        if self.dom_head.len() < cap {
            self.dom_head.resize(cap, 0);
            self.dom_next.resize(cap, 0);
        }
    }

    #[inline]
    fn prepare_dom_timer(&mut self, blocks: usize) -> u32 {
        let need = blocks.saturating_mul(2).saturating_add(4);
        if (u32::MAX - self.dom_timer) as usize <= need {
            self.dom_range.fill((0, 0));
            self.dom_timer = 0;
        }
        self.dom_timer
    }

    #[inline(always)]
    fn lt_eval(&mut self, v: u32) -> u32 {
        let a = unsafe { *self.lt_ancestor.get_unchecked(v as usize) };
        if a == 0 {
            return v;
        }
        if unsafe { *self.lt_ancestor.get_unchecked(a as usize) } != 0 {
            self.lt_compress.clear();
            let mut cur = v;
            loop {
                let anc = unsafe { *self.lt_ancestor.get_unchecked(cur as usize) };
                if unsafe { *self.lt_ancestor.get_unchecked(anc as usize) } == 0 {
                    break;
                }
                self.lt_compress.push(cur);
                cur = anc;
            }
            while let Some(w) = self.lt_compress.pop() {
                let wi = w as usize;
                let anc = unsafe { *self.lt_ancestor.get_unchecked(wi) };
                let la = unsafe { *self.lt_label.get_unchecked(anc as usize) };
                let lw = unsafe { *self.lt_label.get_unchecked(wi) };
                if unsafe { *self.lt_semi.get_unchecked(la as usize) < *self.lt_semi.get_unchecked(lw as usize) } {
                    unsafe {
                        *self.lt_label.get_unchecked_mut(wi) = la;
                    }
                }
                unsafe {
                    *self.lt_ancestor.get_unchecked_mut(wi) = *self.lt_ancestor.get_unchecked(anc as usize);
                }
            }
        }
        unsafe { *self.lt_label.get_unchecked(v as usize) }
    }
}

pub fn verify_function(module: &Module, func: FuncId) -> Result<(), VerifyError> {
    VERIFY_SCRATCH.with(|cell| {
        let mut scratch = cell.borrow_mut();
        verify_function_scratch(module, func, &mut scratch)
    })
}

#[inline(always)]
fn list_slice(pool: &[Value], list: ValueList) -> Option<&[Value]> {
    let start = list.start as usize;
    let end = start + list.len as usize;
    if end <= pool.len() {
        Some(unsafe { pool.get_unchecked(start..end) })
    } else {
        None
    }
}

#[inline(always)]
fn expect_no_results_fast(inst: Inst, results: &[ValueList]) -> bool {
    unsafe { results.get_unchecked(inst.index()).len == 0 }
}

#[inline(always)]
fn expect_result1_fast(inst: Inst, expected: Type, results: &[ValueList], pool: &[Value], values: &[ValueData]) -> bool {
    let list = unsafe { *results.get_unchecked(inst.index()) };
    if list.len != 1 {
        return false;
    }
    let start = list.start as usize;
    if start >= pool.len() {
        return false;
    }
    let value = unsafe { *pool.get_unchecked(start) };
    let vi = value.index();
    if vi >= values.len() {
        return false;
    }
    let data = unsafe { *values.get_unchecked(vi) };
    data.ty == expected && data.def == ValueDef::Result(inst, 0)
}

#[inline(always)]
fn expect_result2_fast(inst: Inst, t0: Type, t1: Type, results: &[ValueList], pool: &[Value], values: &[ValueData]) -> bool {
    let list = unsafe { *results.get_unchecked(inst.index()) };
    if list.len != 2 {
        return false;
    }
    let start = list.start as usize;
    if start + 2 > pool.len() {
        return false;
    }
    let v0 = unsafe { *pool.get_unchecked(start) };
    let v1 = unsafe { *pool.get_unchecked(start + 1) };
    if v0.index() >= values.len() || v1.index() >= values.len() {
        return false;
    }
    let d0 = unsafe { *values.get_unchecked(v0.index()) };
    let d1 = unsafe { *values.get_unchecked(v1.index()) };
    d0.ty == t0 && d0.def == ValueDef::Result(inst, 0) && d1.ty == t1 && d1.def == ValueDef::Result(inst, 1)
}

#[inline(always)]
fn expect_abi_results_fast(inst: Inst, expected: &[AbiParam], results: &[ValueList], pool: &[Value], values: &[ValueData]) -> bool {
    let n = expected.len();
    if n == 0 {
        return expect_no_results_fast(inst, results);
    }
    if n == 1 {
        return expect_result1_fast(inst, unsafe { expected.get_unchecked(0).ty }, results, pool, values);
    }
    let list = unsafe { *results.get_unchecked(inst.index()) };
    if list.len as usize != n {
        return false;
    }
    let Some(res_vals) = list_slice(pool, list) else {
        return false;
    };
    for (index, (&value, param)) in res_vals.iter().zip(expected).enumerate() {
        let vi = value.index();
        if vi >= values.len() {
            return false;
        }
        let data = unsafe { *values.get_unchecked(vi) };
        if data.ty != param.ty || data.def != ValueDef::Result(inst, index as u32) {
            return false;
        }
    }
    true
}

#[inline(always)]
fn check_call_args_fast<'a, F: Fn(Inst, Value) -> Option<Type>>(
    inst: Inst,
    callee: Callee,
    args: &[Value],
    module: &'a Module,
    use_val: &F,
) -> Option<&'a [AbiParam]> {
    let (sig, args) = match callee {
        Callee::Direct(func) => {
            let fi = func.index();
            if fi >= module.funcs.len() {
                return None;
            }
            (&unsafe { module.funcs.raw.get_unchecked(fi) }.sig, args)
        }
        Callee::Indirect(sig_id) => {
            let si = sig_id.index();
            if si >= module.sigs.len() {
                return None;
            }
            let (target, rest) = args.split_first()?;
            if use_val(inst, *target) != Some(Type::Ptr) {
                return None;
            }
            (unsafe { module.sigs.raw.get_unchecked(si) }, rest)
        }
    };
    if sig.params.len() != args.len() {
        return None;
    }
    for (param, &arg) in sig.params.iter().zip(args) {
        if use_val(inst, arg) != Some(param.ty) {
            return None;
        }
    }
    Some(&sig.returns)
}

#[inline(never)]
fn verify_rare_inst<F: Fn(Inst, Value) -> Option<Type>>(inst: Inst, data: &InstData, body: &Body, module: &Module, use_val: &F) -> bool {
    let results = body.results.as_slice();
    let pool = body.pool.as_slice();
    let values = body.values.as_slice();
    match data {
        InstData::Fconst { ty, bits } => {
            if !ty.is_float() {
                return false;
            }
            if *ty == Type::F32 && *bits > u64::from(u32::MAX) {
                return false;
            }
            expect_result1_fast(inst, *ty, &results.raw, pool, &values.raw)
        }
        InstData::Fcmp { args, .. } => {
            let Some(ty) = use_val(inst, args[0]) else {
                return false;
            };
            ty.is_float() && use_val(inst, args[1]) == Some(ty) && expect_result1_fast(inst, Type::I8, &results.raw, pool, &values.raw)
        }
        InstData::TlsAddr { data } => {
            let Some(object) = module.datas.get(*data) else {
                return false;
            };
            object.tls && expect_result1_fast(inst, Type::Ptr, &results.raw, pool, &values.raw)
        }
        InstData::AtomicLoad { ty, order, addr } => {
            !matches!(order, AtomicOrdering::Release | AtomicOrdering::AcqRel | AtomicOrdering::Compiler)
                && ty.is_int()
                && use_val(inst, *addr) == Some(Type::Ptr)
                && expect_result1_fast(inst, *ty, &results.raw, pool, &values.raw)
        }
        InstData::AtomicStore { order, args } => {
            !matches!(order, AtomicOrdering::Acquire | AtomicOrdering::AcqRel | AtomicOrdering::Compiler)
                && use_val(inst, args[0]).is_some_and(Type::is_int)
                && use_val(inst, args[1]) == Some(Type::Ptr)
                && expect_no_results_fast(inst, &results.raw)
        }
        InstData::AtomicRmw { ty, order, args, .. } => {
            *order != AtomicOrdering::Compiler
                && ty.is_int()
                && use_val(inst, args[0]) == Some(Type::Ptr)
                && use_val(inst, args[1]) == Some(*ty)
                && expect_result1_fast(inst, *ty, &results.raw, pool, &values.raw)
        }
        InstData::AtomicCas {
            ty,
            success,
            failure,
            args,
            ..
        } => {
            *success != AtomicOrdering::Compiler
                && !matches!(failure, AtomicOrdering::Release | AtomicOrdering::AcqRel | AtomicOrdering::Compiler)
                && ty.is_int()
                && use_val(inst, args[0]) == Some(Type::Ptr)
                && use_val(inst, args[1]) == Some(*ty)
                && use_val(inst, args[2]) == Some(*ty)
                && expect_result2_fast(inst, *ty, Type::I8, &results.raw, pool, &values.raw)
        }
        InstData::Fence { order } => *order != AtomicOrdering::Relaxed && expect_no_results_fast(inst, &results.raw),
        InstData::Vector { op, lanes, args } => {
            op.legal(*lanes)
                && use_val(inst, args[0]) == Some(Type::V128)
                && use_val(inst, args[1]) == Some(Type::V128)
                && expect_result1_fast(inst, Type::V128, &results.raw, pool, &values.raw)
        }
        InstData::VectorShift { op, lanes, args } => {
            op.legal(*lanes)
                && use_val(inst, args[0]) == Some(Type::V128)
                && use_val(inst, args[1]).is_some_and(Type::is_int)
                && expect_result1_fast(inst, Type::V128, &results.raw, pool, &values.raw)
        }
        InstData::Splat { lanes, arg } => {
            use_val(inst, *arg) == Some(lanes.lane()) && expect_result1_fast(inst, Type::V128, &results.raw, pool, &values.raw)
        }
        InstData::ExtractLane { lanes, lane, arg } => {
            u32::from(*lane) < lanes.count()
                && use_val(inst, *arg) == Some(Type::V128)
                && expect_result1_fast(inst, lanes.lane(), &results.raw, pool, &values.raw)
        }
        InstData::InsertLane { lanes, lane, args } => {
            u32::from(*lane) < lanes.count()
                && use_val(inst, args[0]) == Some(Type::V128)
                && use_val(inst, args[1]) == Some(lanes.lane())
                && expect_result1_fast(inst, Type::V128, &results.raw, pool, &values.raw)
        }
        InstData::Shuffle { args, mask } => {
            let Some(bytes) = body.shuffles.get(*mask as usize) else {
                return false;
            };
            !bytes.iter().any(|&b| b >= 32)
                && use_val(inst, args[0]) == Some(Type::V128)
                && use_val(inst, args[1]) == Some(Type::V128)
                && expect_result1_fast(inst, Type::V128, &results.raw, pool, &values.raw)
        }
        InstData::Movemask { lanes, arg } => {
            *lanes != crate::vector::Lanes::I16x8
                && use_val(inst, *arg) == Some(Type::V128)
                && expect_result1_fast(inst, Type::I32, &results.raw, pool, &values.raw)
        }
        InstData::VectorReduce { op, lanes, arg } => {
            op.legal(*lanes)
                && use_val(inst, *arg) == Some(Type::V128)
                && expect_result1_fast(inst, lanes.lane(), &results.raw, pool, &values.raw)
        }
        InstData::Arm { op, args } => {
            let Some(arg_vals) = list_slice(pool, *args) else {
                return false;
            };
            if arg_vals.len() != op.arity() {
                return false;
            }
            let types = op.operand_types();
            for (&value, &ty) in arg_vals.iter().zip(types.iter()) {
                if use_val(inst, value) != Some(ty) {
                    return false;
                }
            }
            expect_result1_fast(inst, op.result_type(), &results.raw, pool, &values.raw)
        }
        InstData::X86 { op, imm, args } => {
            let Some(arg_vals) = list_slice(pool, *args) else {
                return false;
            };
            if arg_vals.len() != op.arity() || (!op.takes_imm() && *imm != 0) {
                return false;
            }
            let types = op.operand_types();
            for (&value, &ty) in arg_vals.iter().zip(types.iter()) {
                if use_val(inst, value) != Some(ty) {
                    return false;
                }
            }
            expect_result1_fast(inst, op.result_type(), &results.raw, pool, &values.raw)
        }
        _ => false,
    }
}

#[inline(always)]
fn verify_non_term_fast<F: Fn(Inst, Value) -> Option<Type>>(
    inst: Inst,
    data: &InstData,
    body: &Body,
    module: &Module,
    use_val: &F,
) -> bool {
    let results = body.results.as_slice();
    let pool = body.pool.as_slice();
    let values = body.values.as_slice();
    let expected_ty = match data {
        InstData::Iconst { ty, imm } => {
            if ty.is_float() || (*imm & !unsafe { *TYPE_MASKS.get_unchecked(*ty as usize) }) != 0 {
                return false;
            }
            *ty
        }
        InstData::Load { ty, flags, addr, .. } => {
            if flags.align_log2 > ALIGN_LOG2_MAX || use_val(inst, *addr) != Some(Type::Ptr) {
                return false;
            }
            *ty
        }
        InstData::StackAddr { slot, .. } => {
            let si = slot.index();
            if si >= body.slots.len() {
                return false;
            }
            let sd = unsafe { *body.slots.raw.get_unchecked(si) };
            if sd.size > STACK_SLOT_BYTES_MAX || !sd.align.is_power_of_two() || sd.align > ALIGN_BYTES_MAX {
                return false;
            }
            Type::Ptr
        }
        InstData::Store { flags, args, .. } => {
            return flags.align_log2 <= ALIGN_LOG2_MAX
                && use_val(inst, args[0]).is_some()
                && use_val(inst, args[1]) == Some(Type::Ptr)
                && expect_no_results_fast(inst, &results.raw);
        }
        InstData::Binary { op, args } => {
            let Some(ty) = use_val(inst, args[0]) else {
                return false;
            };
            if op.is_float() != ty.is_float() || ty.is_vector() {
                return false;
            }
            let rhs_ok = if op.is_shift() {
                use_val(inst, args[1]).is_some_and(Type::is_int)
            } else {
                use_val(inst, args[1]) == Some(ty)
            };
            if !rhs_ok {
                return false;
            }
            ty
        }
        InstData::Icmp { args, .. } => {
            let Some(ty) = use_val(inst, args[0]) else {
                return false;
            };
            if !ty.is_int() || use_val(inst, args[1]) != Some(ty) {
                return false;
            }
            Type::I8
        }
        InstData::Unary { op, arg } => {
            let Some(ty) = use_val(inst, *arg) else {
                return false;
            };
            if op.is_float() != ty.is_float() || ty.is_vector() {
                return false;
            }
            ty
        }
        InstData::Cast { op, to, arg } => {
            let Some(from) = use_val(inst, *arg) else {
                return false;
            };
            let valid = match *op {
                CastOp::Zext | CastOp::Sext => from.is_int() && to.is_int() && to.bits() > from.bits(),
                CastOp::Trunc => from.is_int() && to.is_int() && to.bits() < from.bits(),
                CastOp::Fpromote => from == Type::F32 && *to == Type::F64,
                CastOp::Fdemote => from == Type::F64 && *to == Type::F32,
                CastOp::FtoUSat | CastOp::FtoSSat => from.is_float() && to.is_int(),
                CastOp::UtoF | CastOp::StoF => from.is_int() && to.is_float(),
                CastOp::Bitcast => from.bits() == to.bits() && from != *to,
            };
            if !valid {
                return false;
            }
            *to
        }
        InstData::Memcpy { args } | InstData::Memmove { args } => {
            return use_val(inst, args[0]) == Some(Type::Ptr)
                && use_val(inst, args[1]) == Some(Type::Ptr)
                && use_val(inst, args[2]).is_some_and(Type::is_int)
                && expect_no_results_fast(inst, &results.raw);
        }
        InstData::Memset { args } => {
            return use_val(inst, args[0]) == Some(Type::Ptr)
                && use_val(inst, args[1]) == Some(Type::I8)
                && use_val(inst, args[2]).is_some_and(Type::is_int)
                && expect_no_results_fast(inst, &results.raw);
        }
        InstData::Select { args } => {
            if !use_val(inst, args[0]).is_some_and(Type::is_int) {
                return false;
            }
            let Some(ty) = use_val(inst, args[1]) else {
                return false;
            };
            if use_val(inst, args[2]) != Some(ty) {
                return false;
            }
            ty
        }
        InstData::Overflow { args, .. } => {
            let Some(ty) = use_val(inst, args[0]) else {
                return false;
            };
            return ty.is_int()
                && use_val(inst, args[1]) == Some(ty)
                && expect_result2_fast(inst, ty, Type::I8, &results.raw, pool, &values.raw);
        }
        InstData::Call { callee, args } => {
            let Some(arg_vals) = list_slice(pool, *args) else {
                return false;
            };
            let Some(returns) = check_call_args_fast(inst, *callee, arg_vals, module, use_val) else {
                return false;
            };
            return expect_abi_results_fast(inst, returns, &results.raw, pool, &values.raw);
        }
        InstData::FuncAddr { func } => {
            if func.index() >= module.funcs.len() {
                return false;
            }
            Type::Ptr
        }
        InstData::DataAddr { data, .. } => {
            let di = data.index();
            if di >= module.datas.len() || unsafe { module.datas.raw.get_unchecked(di) }.tls {
                return false;
            }
            Type::Ptr
        }
        InstData::Jump { .. }
        | InstData::Brif { .. }
        | InstData::Switch { .. }
        | InstData::Return { .. }
        | InstData::TailCall { .. }
        | InstData::Unreachable
        | InstData::Trap
        | InstData::Invoke { .. } => return false,
        _ => return verify_rare_inst(inst, data, body, module, use_val),
    };
    expect_result1_fast(inst, expected_ty, &results.raw, pool, &values.raw)
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn check_block_call_fast<F: Fn(Inst, Value) -> Option<Type>>(
    check_target: bool,
    inst: Inst,
    call: BlockCall,
    allow_invoke_results: bool,
    skip: usize,
    entry: Block,
    body: &Body,
    use_val: &F,
) -> bool {
    let ci = call.index();
    if check_target && ci >= body.block_calls.len() {
        return false;
    }
    let data = unsafe { *body.block_calls.raw.get_unchecked(ci) };
    let bi = data.block.index();
    if check_target {
        if bi >= body.blocks.len() || data.block == entry {
            return false;
        }
        if skip == 0 && unsafe { body.blocks.raw.get_unchecked(bi) }.catch {
            return false;
        }
    }
    let all_params = unsafe { body.blocks.raw.get_unchecked(bi) }.params.as_slice();
    if skip == 0 && all_params.is_empty() && data.args.is_empty() {
        return true;
    }
    if all_params.len() < skip {
        return false;
    }
    let values = body.values.as_slice();
    for &param in &all_params[..skip] {
        if unsafe { values.raw.get_unchecked(param.index()) }.ty != Type::Ptr {
            return false;
        }
    }
    let params = &all_params[skip..];
    let Some(args) = list_slice(body.pool.as_slice(), data.args) else {
        return false;
    };
    if params.len() != args.len() {
        return false;
    }
    if allow_invoke_results {
        let Some(own_results) = list_slice(body.pool.as_slice(), unsafe { *body.results.raw.get_unchecked(inst.index()) }) else {
            return false;
        };
        for (&param, &arg) in params.iter().zip(args) {
            let expected = unsafe { values.raw.get_unchecked(param.index()) }.ty;
            if own_results.contains(&arg) {
                if arg.index() >= values.len() || unsafe { values.raw.get_unchecked(arg.index()) }.ty != expected {
                    return false;
                }
            } else if use_val(inst, arg) != Some(expected) {
                return false;
            }
        }
        return true;
    }
    for (&param, &arg) in params.iter().zip(args) {
        let expected = unsafe { values.raw.get_unchecked(param.index()) }.ty;
        if use_val(inst, arg) != Some(expected) {
            return false;
        }
    }
    true
}

#[inline(always)]
fn verify_term_no_succ_fast<F: Fn(Inst, Value) -> Option<Type>>(
    inst: Inst,
    data: &InstData,
    body: &Body,
    sig: &Signature,
    module: &Module,
    use_val: &F,
) -> bool {
    let results = body.results.as_slice();
    let pool = body.pool.as_slice();
    match data {
        InstData::Return { args } => {
            let Some(arg_vals) = list_slice(pool, *args) else {
                return false;
            };
            if arg_vals.len() != sig.returns.len() {
                return false;
            }
            for (&val, param) in arg_vals.iter().zip(&sig.returns) {
                if use_val(inst, val) != Some(param.ty) {
                    return false;
                }
            }
            expect_no_results_fast(inst, &results.raw)
        }
        InstData::Unreachable | InstData::Trap => expect_no_results_fast(inst, &results.raw),
        InstData::TailCall { callee, args } => {
            let Some(arg_vals) = list_slice(pool, *args) else {
                return false;
            };
            let Some(returns) = check_call_args_fast(inst, *callee, arg_vals, module, use_val) else {
                return false;
            };
            if returns.len() != sig.returns.len() {
                return false;
            }
            for (found, expected) in returns.iter().zip(&sig.returns) {
                if found.ty != expected.ty {
                    return false;
                }
            }
            expect_no_results_fast(inst, &results.raw)
        }
        _ => false,
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn verify_term_fast<F: Fn(Inst, Value) -> Option<Type>>(
    check_target: bool,
    inst: Inst,
    data: &InstData,
    entry: Block,
    body: &Body,
    sig: &Signature,
    module: &Module,
    pred_counts: &[u32],
    use_val: &F,
) -> bool {
    let results = body.results.as_slice();
    let pool = body.pool.as_slice();
    let values = body.values.as_slice();
    match data {
        InstData::Jump { dest } => {
            check_block_call_fast(check_target, inst, *dest, false, 0, entry, body, use_val) && expect_no_results_fast(inst, &results.raw)
        }
        InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } => {
            use_val(inst, *cond).is_some_and(Type::is_int)
                && check_block_call_fast(check_target, inst, *then_dest, false, 0, entry, body, use_val)
                && check_block_call_fast(check_target, inst, *else_dest, false, 0, entry, body, use_val)
                && expect_no_results_fast(inst, &results.raw)
        }
        InstData::Return { .. } | InstData::Unreachable | InstData::Trap | InstData::TailCall { .. } => {
            verify_term_no_succ_fast(inst, data, body, sig, module, use_val)
        }
        InstData::Switch { arg, table } => {
            let Some(ty) = use_val(inst, *arg) else {
                return false;
            };
            if !ty.is_int() {
                return false;
            }
            let Some(jt) = body.jump_tables.get(*table) else {
                return false;
            };
            let mask = unsafe { *TYPE_MASKS.get_unchecked(ty as usize) };
            let mut prev: Option<u128> = None;
            for &(case, call) in &jt.cases {
                if prev.is_some_and(|last| last >= case) || (case & !mask) != 0 {
                    return false;
                }
                prev = Some(case);
                if !check_block_call_fast(check_target, inst, call, false, 0, entry, body, use_val) {
                    return false;
                }
            }
            check_block_call_fast(check_target, inst, jt.default, false, 0, entry, body, use_val)
                && expect_no_results_fast(inst, &results.raw)
        }
        InstData::Invoke {
            callee,
            args,
            normal,
            cleanup,
        } => {
            let Some(arg_vals) = list_slice(pool, *args) else {
                return false;
            };
            let Some(returns) = check_call_args_fast(inst, *callee, arg_vals, module, use_val) else {
                return false;
            };
            if !expect_abi_results_fast(inst, returns, &results.raw, pool, &values.raw) {
                return false;
            }
            if check_target && (normal.index() >= body.block_calls.len() || cleanup.index() >= body.block_calls.len()) {
                return false;
            }
            let normal_block = unsafe { body.block_calls.raw.get_unchecked(normal.index()) }.block;
            let cleanup_block = unsafe { body.block_calls.raw.get_unchecked(cleanup.index()) }.block;
            if normal_block == cleanup_block || (!check_target && unsafe { *pred_counts.get_unchecked(normal_block.index()) } != 1) {
                return false;
            }
            check_block_call_fast(check_target, inst, *normal, true, 0, entry, body, use_val)
                && check_block_call_fast(check_target, inst, *cleanup, false, 1, entry, body, use_val)
        }
        _ => false,
    }
}

#[inline(always)]
fn is_sequential_insts(insts: &[Inst], base: u32) -> bool {
    let mut expected = base;
    for &inst in insts {
        if inst.0 != expected {
            return false;
        }
        expected = expected.wrapping_add(1);
    }
    true
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn use_val_invoke_slow(
    cur: Inst,
    def_inst: Inst,
    ty: Type,
    use_block_raw: u32,
    use_reachable: bool,
    use_tin: u32,
    use_tout: u32,
    body: &Body,
    dom_range: &[(u32, u32)],
) -> Option<Type> {
    if def_inst == cur {
        return None;
    }
    if use_reachable && let InstData::Invoke { normal, .. } = unsafe { body.insts.raw.get_unchecked(def_inst.index()) } {
        let nb = unsafe { body.block_calls.raw.get_unchecked(normal.index()) }.block;
        if nb.0 != use_block_raw {
            let (ta_in, ta_out) = unsafe { *dom_range.get_unchecked(nb.index()) };
            if ta_in > use_tin || use_tout > ta_out {
                return None;
            }
        }
    }
    Some(ty)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn use_val_param_slow(
    b: Block,
    ty: Type,
    blocks_len: usize,
    use_block_raw: u32,
    entry_raw: u32,
    use_reachable: bool,
    use_tin: u32,
    use_tout: u32,
    layout_epoch: u32,
    in_layout: &[u32],
    dom_range: &[(u32, u32)],
) -> Option<Type> {
    let b_idx = b.index();
    if b_idx >= blocks_len || unsafe { *in_layout.get_unchecked(b_idx) } != layout_epoch {
        return None;
    }
    if use_reachable && b.0 != use_block_raw && b.0 != entry_raw {
        let (ta_in, ta_out) = unsafe { *dom_range.get_unchecked(b_idx) };
        if ta_in > use_tin || use_tout > ta_out {
            return None;
        }
    }
    Some(ty)
}

fn verify_single_block_fast(module: &Module, body: &Body, sig: &Signature, scratch: &mut VerifyScratch) -> bool {
    let insts = body.insts.as_slice();
    let values = body.values.as_slice();
    let results = body.results.as_slice();
    let pool = body.pool.as_slice();
    let insts_len = insts.len();
    let values_len = values.len();
    if values_len >= u32::MAX as usize || pool.len() >= u32::MAX as usize || results.len() != insts_len {
        return false;
    }
    let data = unsafe { body.blocks.raw.get_unchecked(0) };
    let params = data.params.as_slice();
    if params.len() > BLOCK_PARAMS_MAX || params.len() != sig.params.len() {
        return false;
    }
    for (param_index, (&param, abi)) in params.iter().zip(&sig.params).enumerate() {
        let vi = param.index();
        if vi >= values_len {
            return false;
        }
        let vd = unsafe { *values.raw.get_unchecked(vi) };
        if vd.def != ValueDef::Param(Block(0), param_index as u32) || vd.ty != abi.ty {
            return false;
        }
    }
    let block_insts = data.insts.as_slice();
    if block_insts.is_empty() {
        return false;
    }
    let last_idx = block_insts.len() - 1;
    let last_inst = unsafe { *block_insts.get_unchecked(last_idx) };
    if last_inst.index() >= insts_len {
        return false;
    }
    let last_data = unsafe { insts.raw.get_unchecked(last_inst.index()) };
    if !matches!(
        last_data,
        InstData::Return { .. } | InstData::TailCall { .. } | InstData::Unreachable | InstData::Trap
    ) {
        return false;
    }
    if block_insts.len() == insts_len && is_sequential_insts(block_insts, 0) {
        for idx in 0..last_idx {
            let inst = Inst(idx as u32);
            let inst_data = unsafe { insts.raw.get_unchecked(idx) };
            let use_val = |_cur: Inst, value: Value| -> Option<Type> {
                let vi = value.index();
                if vi >= values_len {
                    return None;
                }
                let vd = unsafe { *values.raw.get_unchecked(vi) };
                match vd.def {
                    ValueDef::Result(def_inst, _) => {
                        if def_inst.0 >= idx as u32 {
                            return None;
                        }
                        Some(vd.ty)
                    }
                    ValueDef::Param(b, _) => {
                        if b.0 != 0 {
                            return None;
                        }
                        Some(vd.ty)
                    }
                    ValueDef::Alias(_) | ValueDef::Unused => None,
                }
            };
            if !verify_non_term_fast(inst, inst_data, body, module, &use_val) {
                return false;
            }
        }
        let use_val = |_cur: Inst, value: Value| -> Option<Type> {
            let vi = value.index();
            if vi >= values_len {
                return None;
            }
            let vd = unsafe { *values.raw.get_unchecked(vi) };
            match vd.def {
                ValueDef::Result(def_inst, _) => {
                    if def_inst.0 >= last_idx as u32 {
                        return None;
                    }
                    Some(vd.ty)
                }
                ValueDef::Param(b, _) => {
                    if b.0 != 0 {
                        return None;
                    }
                    Some(vd.ty)
                }
                ValueDef::Alias(_) | ValueDef::Unused => None,
            }
        };
        return verify_term_no_succ_fast(last_inst, last_data, body, sig, module, &use_val);
    }
    let pos_epoch = scratch.next_pos_epoch(insts_len);
    let pos = scratch.pos.as_mut_slice();
    for &inst in &block_insts[..last_idx] {
        let idx = inst.index();
        if idx >= insts_len {
            return false;
        }
        if unsafe { pos.get_unchecked(idx).epoch } == pos_epoch {
            return false;
        }
        let inst_data = unsafe { insts.raw.get_unchecked(idx) };
        let ok = {
            let pos_ref: &[PosSlot] = pos;
            let use_val = |_cur: Inst, value: Value| -> Option<Type> {
                let vi = value.index();
                if vi >= values_len {
                    return None;
                }
                let vd = unsafe { *values.raw.get_unchecked(vi) };
                match vd.def {
                    ValueDef::Result(def_inst, _) => {
                        let di = def_inst.index();
                        if di >= insts_len || unsafe { pos_ref.get_unchecked(di).epoch } != pos_epoch {
                            return None;
                        }
                        Some(vd.ty)
                    }
                    ValueDef::Param(b, _) => {
                        if b.0 != 0 {
                            return None;
                        }
                        Some(vd.ty)
                    }
                    ValueDef::Alias(_) | ValueDef::Unused => None,
                }
            };
            verify_non_term_fast(inst, inst_data, body, module, &use_val)
        };
        if !ok {
            return false;
        }
        unsafe {
            pos.get_unchecked_mut(idx).epoch = pos_epoch;
        }
    }
    if unsafe { pos.get_unchecked(last_inst.index()).epoch } == pos_epoch {
        return false;
    }
    let pos_ref: &[PosSlot] = pos;
    let use_val = |_cur: Inst, value: Value| -> Option<Type> {
        let vi = value.index();
        if vi >= values_len {
            return None;
        }
        let vd = unsafe { *values.raw.get_unchecked(vi) };
        match vd.def {
            ValueDef::Result(def_inst, _) => {
                let di = def_inst.index();
                if di >= insts_len || unsafe { pos_ref.get_unchecked(di).epoch } != pos_epoch {
                    return None;
                }
                Some(vd.ty)
            }
            ValueDef::Param(b, _) => {
                if b.0 != 0 {
                    return None;
                }
                Some(vd.ty)
            }
            ValueDef::Alias(_) | ValueDef::Unused => None,
        }
    };
    verify_term_no_succ_fast(last_inst, last_data, body, sig, module, &use_val)
}

fn verify_fast_inner(module: &Module, body: &Body, sig: &Signature) -> bool {
    let layout = body.layout.as_slice();
    if layout.is_empty() {
        return false;
    }
    let insts = body.insts.as_slice();
    let values = body.values.as_slice();
    let results = body.results.as_slice();
    let pool = body.pool.as_slice();
    let blocks = body.blocks.as_slice();
    let insts_len = insts.len();
    let values_len = values.len();
    let blocks_len = blocks.len();
    if values_len >= u32::MAX as usize || pool.len() >= u32::MAX as usize || results.len() != insts_len {
        return false;
    }
    let entry = unsafe { *layout.get_unchecked(0) };
    if entry.index() >= blocks_len {
        return false;
    }
    let entry_params = unsafe { blocks.raw.get_unchecked(entry.index()) }.params.as_slice();
    if entry_params.len() != sig.params.len() {
        return false;
    }
    for (&val, abi) in entry_params.iter().zip(&sig.params) {
        let vi = val.index();
        if vi >= values_len || unsafe { values.raw.get_unchecked(vi) }.ty != abi.ty {
            return false;
        }
    }
    let use_val = |cur: Inst, value: Value| -> Option<Type> {
        let vi = value.index();
        if vi >= values_len {
            return None;
        }
        let vd = unsafe { *values.raw.get_unchecked(vi) };
        match vd.def {
            ValueDef::Result(def_inst, _) => {
                if def_inst == cur || def_inst.index() >= insts_len {
                    return None;
                }
                Some(vd.ty)
            }
            ValueDef::Param(block, _) => {
                if block.index() >= blocks_len {
                    return None;
                }
                Some(vd.ty)
            }
            ValueDef::Alias(_) | ValueDef::Unused => None,
        }
    };
    for &block in layout {
        let bi = block.index();
        if bi >= blocks_len {
            return false;
        }
        let data = unsafe { blocks.raw.get_unchecked(bi) };
        if data.params.len() > BLOCK_PARAMS_MAX {
            return false;
        }
        for &param in &data.params {
            if param.index() >= values_len {
                return false;
            }
        }
        let block_insts = data.insts.as_slice();
        if block_insts.is_empty() {
            return false;
        }
        let last_idx = block_insts.len() - 1;
        for &inst in &block_insts[..last_idx] {
            let idx = inst.index();
            if idx >= insts_len {
                return false;
            }
            let inst_data = unsafe { insts.raw.get_unchecked(idx) };
            if !verify_non_term_fast(inst, inst_data, body, module, &use_val) {
                return false;
            }
        }
        let last_inst = unsafe { *block_insts.get_unchecked(last_idx) };
        let lidx = last_inst.index();
        if lidx >= insts_len {
            return false;
        }
        let last_data = unsafe { insts.raw.get_unchecked(lidx) };
        if !verify_term_fast(true, last_inst, last_data, entry, body, sig, module, &[], &use_val) {
            return false;
        }
    }
    true
}

pub fn verify_function_fast_scratch(module: &Module, func: FuncId, scratch: &mut VerifyScratch) -> Result<(), VerifyError> {
    let function = module.func(func);
    let Some(body) = &function.body else {
        return Ok(());
    };
    if verify_fast_inner(module, body, &function.sig) {
        return Ok(());
    }
    verify_fast_exact_error(module, func, body, &function.sig, scratch)
}

pub fn verify_function_scratch(module: &Module, func: FuncId, scratch: &mut VerifyScratch) -> Result<(), VerifyError> {
    let function = module.func(func);
    let Some(body) = &function.body else {
        return Ok(());
    };
    let blocks = body.blocks.len();
    if body.layout.len() == 1 && blocks == 1 && body.layout[0] == Block(0) {
        if verify_single_block_fast(module, body, &function.sig, scratch) {
            return Ok(());
        }
        return verify_single_block_exact_error(module, func, body, &function.sig, scratch);
    }
    let entry_raw = body.layout.first().map_or(0, |b| b.0);
    let layout_epoch = scratch.next_layout_epoch(blocks);
    scratch.ensure_block_vecs(blocks);
    let mut checker = Checker {
        module,
        func,
        body,
        sig: &function.sig,
        scratch,
        pos_epoch: 0,
        layout_epoch,
        dfs_stamp: 0,
        tree_cfg: false,
        sequential: false,
        entry_end: 0,
        entry_raw,
        use_block: Block(0),
        use_index: 0,
        use_last_index: 0,
        use_reachable: false,
        use_tin: 0,
        use_tout: 0,
        fast: false,
    };
    checker.check_layout()?;
    checker.compute_dominators();
    if checker.sequential {
        checker.check_insts_seq()
    } else {
        checker.check_insts_fast()
    }
}

#[cold]
#[inline(never)]
fn verify_single_block_exact_error(
    module: &Module,
    func: FuncId,
    body: &Body,
    sig: &Signature,
    scratch: &mut VerifyScratch,
) -> Result<(), VerifyError> {
    let pos_epoch = scratch.next_pos_epoch(body.insts.len());
    let layout_epoch = scratch.next_layout_epoch(1);
    scratch.in_layout_gen[0] = layout_epoch;
    let mut checker = Checker {
        module,
        func,
        body,
        sig,
        scratch,
        pos_epoch,
        layout_epoch,
        dfs_stamp: 0,
        tree_cfg: true,
        sequential: false,
        entry_end: 0,
        entry_raw: 0,
        use_block: Block(0),
        use_index: 0,
        use_last_index: 0,
        use_reachable: true,
        use_tin: 1,
        use_tout: 1,
        fast: false,
    };
    checker.check_single_block_slow()
}

#[cold]
#[inline(never)]
fn verify_fast_exact_error(
    module: &Module,
    func: FuncId,
    body: &Body,
    sig: &Signature,
    scratch: &mut VerifyScratch,
) -> Result<(), VerifyError> {
    let entry_raw = body.layout.first().map_or(0, |b| b.0);
    let mut checker = Checker {
        module,
        func,
        body,
        sig,
        scratch,
        pos_epoch: 0,
        layout_epoch: 0,
        dfs_stamp: 0,
        tree_cfg: false,
        sequential: false,
        entry_end: 0,
        entry_raw,
        use_block: Block(0),
        use_index: 0,
        use_last_index: 0,
        use_reachable: false,
        use_tin: 0,
        use_tout: 0,
        fast: true,
    };
    checker.check_fast_slow()
}

struct Checker<'a, 's> {
    module: &'a Module,
    func: FuncId,
    body: &'a Body,
    sig: &'a Signature,
    scratch: &'s mut VerifyScratch,
    pos_epoch: u32,
    layout_epoch: u32,
    dfs_stamp: u32,
    tree_cfg: bool,
    sequential: bool,
    entry_end: u32,
    entry_raw: u32,
    use_block: Block,
    use_index: u32,
    use_last_index: u32,
    use_reachable: bool,
    use_tin: u32,
    use_tout: u32,
    fast: bool,
}

impl<'a, 's> Checker<'a, 's> {
    #[inline(always)]
    fn at_func(&self) -> Location {
        Location::Func(self.func)
    }

    #[inline(always)]
    fn at_block(&self, block: Block) -> Location {
        Location::Block(self.func, block)
    }

    #[inline(always)]
    fn at_inst(&self, inst: Inst) -> Location {
        Location::Inst(self.func, inst)
    }

    fn check_single_block_slow(&mut self) -> Result<(), VerifyError> {
        let body = self.body;
        if body.values.len() >= u32::MAX as usize || body.pool.len() >= u32::MAX as usize {
            return fail(self.at_func(), VerifyReason::LayoutEmpty);
        }
        let block = Block(0);
        let data = &body.blocks.raw[0];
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
        if data.params.len() != self.sig.params.len()
            || data
                .params
                .iter()
                .zip(&self.sig.params)
                .any(|(value, param)| body.value_type(*value) != param.ty)
        {
            return fail(self.at_block(block), VerifyReason::EntryParams);
        }
        if data.insts.is_empty() {
            return fail(self.at_block(block), VerifyReason::BlockEmpty);
        }
        let last_idx = data.insts.len() - 1;
        let insts_len = body.insts.len();
        let pos_epoch = self.pos_epoch;
        for (inst_index, &inst) in data.insts[..last_idx].iter().enumerate() {
            let idx = inst.index();
            if idx >= insts_len {
                return fail(self.at_block(block), VerifyReason::InstOutOfRange { inst });
            }
            if self.scratch.pos[idx].epoch == pos_epoch {
                return fail(self.at_block(block), VerifyReason::InstPlacedTwice { inst });
            }
            self.scratch.pos[idx] = PosSlot {
                epoch: pos_epoch,
                block: 0,
                index: inst_index as u32,
            };
        }
        let last_inst = data.insts[last_idx];
        let last_inst_idx = last_inst.index();
        if last_inst_idx >= insts_len {
            return fail(self.at_block(block), VerifyReason::InstOutOfRange { inst: last_inst });
        }
        if self.scratch.pos[last_inst_idx].epoch == pos_epoch {
            return fail(self.at_block(block), VerifyReason::InstPlacedTwice { inst: last_inst });
        }
        let last_data = &body.insts.raw[last_inst_idx];
        if !last_data.is_terminator() {
            return fail(self.at_block(block), VerifyReason::BlockUnterminated);
        }
        if matches!(
            last_data,
            InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } | InstData::Invoke { .. }
        ) {
            let mut err: Option<VerifyError> = None;
            let location = self.at_inst(last_inst);
            body.for_each_successor(last_inst, |call| {
                if err.is_some() {
                    return;
                }
                if call.index() >= body.block_calls.len() {
                    err = Some(VerifyError {
                        location,
                        reason: VerifyReason::BlockCallOutOfRange { call },
                    });
                    return;
                }
                let target = body.block_calls[call].block;
                if target != block {
                    err = Some(VerifyError {
                        location,
                        reason: VerifyReason::BranchTargetInvalid { block: target },
                    });
                } else {
                    err = Some(VerifyError {
                        location,
                        reason: VerifyReason::EntryIsTarget,
                    });
                }
            });
            if let Some(e) = err {
                return Err(e);
            }
        }
        self.scratch.pos[last_inst_idx] = PosSlot {
            epoch: pos_epoch,
            block: 0,
            index: last_idx as u32,
        };
        self.use_last_index = last_idx as u32;
        for (idx, &inst) in data.insts.iter().enumerate() {
            self.use_index = idx as u32;
            self.check_inst_slow(inst)?;
        }
        Ok(())
    }

    fn check_fast_slow(&mut self) -> Result<(), VerifyError> {
        let body = self.body;
        if body.layout.is_empty() {
            return fail(self.at_func(), VerifyReason::LayoutEmpty);
        }
        if body.values.len() >= u32::MAX as usize || body.pool.len() >= u32::MAX as usize {
            return fail(self.at_func(), VerifyReason::LayoutEmpty);
        }
        let entry = body.entry();
        if entry.index() >= body.blocks.len() {
            return fail(self.at_func(), VerifyReason::LayoutInvalid { block: entry });
        }
        let entry_params = body.block_params(entry);
        if entry_params.len() != self.sig.params.len()
            || entry_params
                .iter()
                .zip(&self.sig.params)
                .any(|(value, param)| value.index() >= body.values.len() || body.value_type(*value) != param.ty)
        {
            return fail(self.at_block(entry), VerifyReason::EntryParams);
        }
        let blocks_len = body.blocks.len();
        let insts_len = body.insts.len();
        let values_len = body.values.len();
        for &block in &body.layout {
            if block.index() >= blocks_len {
                return fail(self.at_func(), VerifyReason::LayoutInvalid { block });
            }
            let data = &body.blocks[block];
            if data.params.len() > BLOCK_PARAMS_MAX {
                return fail(
                    self.at_block(block),
                    VerifyReason::ArgCount {
                        expected: BLOCK_PARAMS_MAX,
                        found: data.params.len(),
                    },
                );
            }
            for &param in &data.params {
                if param.index() >= values_len {
                    return fail(self.at_block(block), VerifyReason::ValueOutOfRange { value: param });
                }
            }
            if data.insts.is_empty() {
                return fail(self.at_block(block), VerifyReason::BlockEmpty);
            }
            self.use_block = block;
            let last_idx = data.insts.len() - 1;
            self.use_last_index = last_idx as u32;
            for (inst_index, &inst) in data.insts[..last_idx].iter().enumerate() {
                if inst.index() >= insts_len {
                    return fail(self.at_block(block), VerifyReason::InstOutOfRange { inst });
                }
                self.use_index = inst_index as u32;
                self.check_inst_slow(inst)?;
            }
            let last_inst = data.insts[last_idx];
            if last_inst.index() >= insts_len {
                return fail(self.at_block(block), VerifyReason::InstOutOfRange { inst: last_inst });
            }
            if !body.insts[last_inst].is_terminator() {
                return fail(self.at_block(block), VerifyReason::BlockUnterminated);
            }
            self.use_index = last_idx as u32;
            self.check_inst_slow(last_inst)?;
        }
        Ok(())
    }

    #[inline(always)]
    fn add_edge(&mut self, target: Block, pred: Block, max_pred: &mut u32) {
        let ti = target.index();
        let c = self.scratch.pred_counts[ti] + 1;
        self.scratch.pred_counts[ti] = c;
        if c == 1 {
            self.scratch.first_pred[ti] = pred.0;
        } else {
            if c == 2 {
                let first = Block(self.scratch.first_pred[ti]);
                self.scratch.raw_edges.push((target, first));
            }
            self.scratch.raw_edges.push((target, pred));
        }
        if c > *max_pred {
            *max_pred = c;
        }
    }

    fn check_layout(&mut self) -> Result<(), VerifyError> {
        let body = self.body;
        if body.layout.is_empty() {
            return fail(self.at_func(), VerifyReason::LayoutEmpty);
        }
        if body.values.len() >= u32::MAX as usize || body.pool.len() >= u32::MAX as usize {
            return fail(self.at_func(), VerifyReason::LayoutEmpty);
        }
        let blks_len = body.blocks.len();
        let layout_epoch = self.layout_epoch;
        for &block in &body.layout {
            let bi = block.index();
            if bi >= blks_len {
                return fail(self.at_func(), VerifyReason::LayoutInvalid { block });
            }
            if self.scratch.in_layout_gen[bi] == layout_epoch {
                return fail(self.at_func(), VerifyReason::LayoutDuplicate { block });
            }
            self.scratch.in_layout_gen[bi] = layout_epoch;
            self.scratch.pred_counts[bi] = 0;
            self.scratch.idom[bi] = NONE_U32;
        }
        let insts_len = body.insts.len();
        let values_len = body.values.len();
        let values = body.values.as_slice();
        if body.layout.len() != blks_len {
            for (index, data) in body.blocks.iter().enumerate() {
                if self.scratch.in_layout_gen[index] != layout_epoch && (!data.insts.is_empty() || !data.params.is_empty()) {
                    return fail(self.at_func(), VerifyReason::LayoutInvalid { block: Block::new(index) });
                }
            }
        }
        let mut try_seq = blks_len <= SEQ_BLOCKS_MAX;
        let mut seq_cursor = 0usize;
        if try_seq && self.scratch.seq_block.len() < insts_len {
            self.scratch.seq_block.resize(insts_len, SEQ_DEAD);
        }
        let entry = body.entry();
        let entry_params = body.block_params(entry);
        let bc_len = body.block_calls.len();
        let mut max_pred_count = 0u32;
        let mut any_edge = false;
        self.scratch.raw_edges.clear();

        if try_seq {
            for &block in &body.layout {
                let bi = block.index();
                let data = unsafe { body.blocks.raw.get_unchecked(bi) };
                if data.params.len() > BLOCK_PARAMS_MAX {
                    return fail(
                        self.at_block(block),
                        VerifyReason::ArgCount {
                            expected: BLOCK_PARAMS_MAX,
                            found: data.params.len(),
                        },
                    );
                }
                for (param_index, &param) in data.params.iter().enumerate() {
                    let vi = param.index();
                    if vi >= values_len {
                        return fail(self.at_block(block), VerifyReason::ValueOutOfRange { value: param });
                    }
                    if unsafe { values.raw.get_unchecked(vi) }.def != ValueDef::Param(block, param_index as u32) {
                        return fail(self.at_block(block), VerifyReason::ValueNotDefined { value: param });
                    }
                }
                let block_insts = data.insts.as_slice();
                if block_insts.is_empty() {
                    return fail(self.at_block(block), VerifyReason::BlockEmpty);
                }
                let lo = block_insts[0].index();
                let len = block_insts.len();
                let end = lo + len;
                if lo >= seq_cursor && end <= insts_len && is_sequential_insts(block_insts, lo as u32) {
                    if lo > seq_cursor {
                        self.scratch.seq_block[seq_cursor..lo].fill(SEQ_DEAD);
                    }
                    let last_idx = end - 1;
                    let last_data = unsafe { body.insts.raw.get_unchecked(last_idx) };
                    if !last_data.is_terminator() {
                        return fail(self.at_block(block), VerifyReason::BlockUnterminated);
                    }
                    self.scratch.block_range[bi] = (lo as u32, end as u32);
                    let tag = bi as u16;
                    self.scratch.seq_block[lo..end].fill(tag);
                    if matches!(last_data, InstData::Invoke { .. }) {
                        self.scratch.seq_block[last_idx] = tag | SEQ_INVOKE_BIT;
                    }
                    seq_cursor = end;
                } else {
                    try_seq = false;
                    break;
                }
            }
            if try_seq && seq_cursor < insts_len {
                self.scratch.seq_block[seq_cursor..insts_len].fill(SEQ_DEAD);
            }
        }

        if try_seq {
            self.sequential = true;
            let (elo, ehi) = self.scratch.block_range[entry.index()];
            let entry_last_is_invoke = (self.scratch.seq_block[(ehi - 1) as usize] & SEQ_INVOKE_BIT) != 0;
            self.entry_end = if elo == 0 {
                if entry_last_is_invoke { ehi - 1 } else { ehi }
            } else {
                0
            };
        } else {
            self.sequential = false;
            let pos_epoch = self.scratch.next_pos_epoch(insts_len);
            self.pos_epoch = pos_epoch;
            for (index, data) in body.blocks.iter().enumerate() {
                let block = Block::new(index);
                if self.scratch.in_layout_gen[index] != layout_epoch {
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
                for (param_index, &param) in data.params.iter().enumerate() {
                    let vi = param.index();
                    if vi >= values_len {
                        return fail(self.at_block(block), VerifyReason::ValueOutOfRange { value: param });
                    }
                    if unsafe { values.raw.get_unchecked(vi) }.def != ValueDef::Param(block, param_index as u32) {
                        return fail(self.at_block(block), VerifyReason::ValueNotDefined { value: param });
                    }
                }
                if data.insts.is_empty() {
                    return fail(self.at_block(block), VerifyReason::BlockEmpty);
                }
                let last_idx = data.insts.len() - 1;
                let pos_slice = self.scratch.pos.as_mut_slice();
                for (inst_index, &inst) in data.insts[..last_idx].iter().enumerate() {
                    let idx = inst.index();
                    if idx >= insts_len {
                        return fail(self.at_block(block), VerifyReason::InstOutOfRange { inst });
                    }
                    let slot = unsafe { pos_slice.get_unchecked_mut(idx) };
                    if slot.epoch == pos_epoch {
                        return fail(self.at_block(block), VerifyReason::InstPlacedTwice { inst });
                    }
                    *slot = PosSlot {
                        epoch: pos_epoch,
                        block: block.0,
                        index: inst_index as u32,
                    };
                }
                let last_inst = data.insts[last_idx];
                let last_inst_idx = last_inst.index();
                if last_inst_idx >= insts_len {
                    return fail(self.at_block(block), VerifyReason::InstOutOfRange { inst: last_inst });
                }
                let last_slot = unsafe { pos_slice.get_unchecked_mut(last_inst_idx) };
                if last_slot.epoch == pos_epoch {
                    return fail(self.at_block(block), VerifyReason::InstPlacedTwice { inst: last_inst });
                }
                let last_data = unsafe { body.insts.raw.get_unchecked(last_inst_idx) };
                if !last_data.is_terminator() {
                    return fail(self.at_block(block), VerifyReason::BlockUnterminated);
                }
                let pos_flags = if matches!(last_data, InstData::Invoke { .. }) {
                    (last_idx as u32) | INVOKE_BIT
                } else {
                    last_idx as u32
                };
                *last_slot = PosSlot {
                    epoch: pos_epoch,
                    block: block.0,
                    index: pos_flags,
                };
            }
        }

        if entry_params.len() != self.sig.params.len()
            || entry_params
                .iter()
                .zip(&self.sig.params)
                .any(|(value, param)| body.value_type(*value) != param.ty)
        {
            return fail(self.at_block(entry), VerifyReason::EntryParams);
        }

        for &block in &body.layout {
            let bi = block.index();
            let inst = if self.sequential {
                Inst(self.scratch.block_range[bi].1 - 1)
            } else {
                *unsafe { body.blocks.raw.get_unchecked(bi) }
                    .insts
                    .last()
                    .expect("checked non-empty")
            };
            match unsafe { body.insts.raw.get_unchecked(inst.index()) } {
                InstData::Jump { dest } => {
                    let ci = dest.index();
                    if ci >= bc_len {
                        return fail(self.at_inst(inst), VerifyReason::BlockCallOutOfRange { call: *dest });
                    }
                    let target = unsafe { body.block_calls.raw.get_unchecked(ci) }.block;
                    let ti = target.index();
                    if ti >= blks_len || self.scratch.in_layout_gen[ti] != layout_epoch {
                        return fail(self.at_inst(inst), VerifyReason::BranchTargetInvalid { block: target });
                    }
                    if target == entry {
                        return fail(self.at_inst(inst), VerifyReason::EntryIsTarget);
                    }
                    if unsafe { body.blocks.raw.get_unchecked(ti) }.catch {
                        return fail(self.at_inst(inst), VerifyReason::CatchTarget { block: target });
                    }
                    self.scratch.succs[bi] = (target.0, NONE_U32);
                    any_edge = true;
                    self.add_edge(target, block, &mut max_pred_count);
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    let t_ci = then_dest.index();
                    if t_ci >= bc_len {
                        return fail(self.at_inst(inst), VerifyReason::BlockCallOutOfRange { call: *then_dest });
                    }
                    let t_blk = unsafe { body.block_calls.raw.get_unchecked(t_ci) }.block;
                    let t_ti = t_blk.index();
                    if t_ti >= blks_len || self.scratch.in_layout_gen[t_ti] != layout_epoch {
                        return fail(self.at_inst(inst), VerifyReason::BranchTargetInvalid { block: t_blk });
                    }
                    if t_blk == entry {
                        return fail(self.at_inst(inst), VerifyReason::EntryIsTarget);
                    }
                    if unsafe { body.blocks.raw.get_unchecked(t_ti) }.catch {
                        return fail(self.at_inst(inst), VerifyReason::CatchTarget { block: t_blk });
                    }
                    let e_ci = else_dest.index();
                    if e_ci >= bc_len {
                        return fail(self.at_inst(inst), VerifyReason::BlockCallOutOfRange { call: *else_dest });
                    }
                    let e_blk = unsafe { body.block_calls.raw.get_unchecked(e_ci) }.block;
                    let e_ti = e_blk.index();
                    if e_ti >= blks_len || self.scratch.in_layout_gen[e_ti] != layout_epoch {
                        return fail(self.at_inst(inst), VerifyReason::BranchTargetInvalid { block: e_blk });
                    }
                    if e_blk == entry {
                        return fail(self.at_inst(inst), VerifyReason::EntryIsTarget);
                    }
                    if unsafe { body.blocks.raw.get_unchecked(e_ti) }.catch {
                        return fail(self.at_inst(inst), VerifyReason::CatchTarget { block: e_blk });
                    }
                    self.scratch.succs[bi] = (t_blk.0, e_blk.0);
                    any_edge = true;
                    self.add_edge(t_blk, block, &mut max_pred_count);
                    self.add_edge(e_blk, block, &mut max_pred_count);
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    let n_ci = normal.index();
                    if n_ci >= bc_len {
                        return fail(self.at_inst(inst), VerifyReason::BlockCallOutOfRange { call: *normal });
                    }
                    let n_blk = unsafe { body.block_calls.raw.get_unchecked(n_ci) }.block;
                    let n_ti = n_blk.index();
                    if n_ti >= blks_len || self.scratch.in_layout_gen[n_ti] != layout_epoch {
                        return fail(self.at_inst(inst), VerifyReason::BranchTargetInvalid { block: n_blk });
                    }
                    if n_blk == entry {
                        return fail(self.at_inst(inst), VerifyReason::EntryIsTarget);
                    }
                    if unsafe { body.blocks.raw.get_unchecked(n_ti) }.catch {
                        return fail(self.at_inst(inst), VerifyReason::CatchTarget { block: n_blk });
                    }
                    let c_ci = cleanup.index();
                    if c_ci >= bc_len {
                        return fail(self.at_inst(inst), VerifyReason::BlockCallOutOfRange { call: *cleanup });
                    }
                    let c_blk = unsafe { body.block_calls.raw.get_unchecked(c_ci) }.block;
                    let c_ti = c_blk.index();
                    if c_ti >= blks_len || self.scratch.in_layout_gen[c_ti] != layout_epoch {
                        return fail(self.at_inst(inst), VerifyReason::BranchTargetInvalid { block: c_blk });
                    }
                    if c_blk == entry {
                        return fail(self.at_inst(inst), VerifyReason::EntryIsTarget);
                    }
                    self.scratch.succs[bi] = (n_blk.0, c_blk.0);
                    any_edge = true;
                    self.add_edge(n_blk, block, &mut max_pred_count);
                    self.add_edge(c_blk, block, &mut max_pred_count);
                }
                InstData::Switch { table, .. } => {
                    let stamp = self.scratch.next_stamp();
                    let Some(jt) = body.jump_tables.get(*table) else {
                        return fail(self.at_inst(inst), VerifyReason::BlockCallOutOfRange { call: BlockCall(table.0) });
                    };
                    self.scratch.succs[bi] = (table.0 | SWITCH_TAG, NONE_U32);
                    for &(_, call) in &jt.cases {
                        let ci = call.index();
                        if ci >= bc_len {
                            return fail(self.at_inst(inst), VerifyReason::BlockCallOutOfRange { call });
                        }
                        let target = unsafe { body.block_calls.raw.get_unchecked(ci) }.block;
                        let ti = target.index();
                        if ti >= blks_len || self.scratch.in_layout_gen[ti] != layout_epoch {
                            return fail(self.at_inst(inst), VerifyReason::BranchTargetInvalid { block: target });
                        }
                        if target == entry {
                            return fail(self.at_inst(inst), VerifyReason::EntryIsTarget);
                        }
                        if unsafe { body.blocks.raw.get_unchecked(ti) }.catch {
                            return fail(self.at_inst(inst), VerifyReason::CatchTarget { block: target });
                        }
                        if self.scratch.pred_seen_gen[ti] != stamp {
                            self.scratch.pred_seen_gen[ti] = stamp;
                            any_edge = true;
                            self.add_edge(target, block, &mut max_pred_count);
                        }
                    }
                    let call = jt.default;
                    let ci = call.index();
                    if ci >= bc_len {
                        return fail(self.at_inst(inst), VerifyReason::BlockCallOutOfRange { call });
                    }
                    let target = unsafe { body.block_calls.raw.get_unchecked(ci) }.block;
                    let ti = target.index();
                    if ti >= blks_len || self.scratch.in_layout_gen[ti] != layout_epoch {
                        return fail(self.at_inst(inst), VerifyReason::BranchTargetInvalid { block: target });
                    }
                    if target == entry {
                        return fail(self.at_inst(inst), VerifyReason::EntryIsTarget);
                    }
                    if unsafe { body.blocks.raw.get_unchecked(ti) }.catch {
                        return fail(self.at_inst(inst), VerifyReason::CatchTarget { block: target });
                    }
                    if self.scratch.pred_seen_gen[ti] != stamp {
                        self.scratch.pred_seen_gen[ti] = stamp;
                        any_edge = true;
                        self.add_edge(target, block, &mut max_pred_count);
                    }
                }
                _ => {
                    self.scratch.succs[bi] = (NONE_U32, NONE_U32);
                }
            }
        }
        self.tree_cfg = max_pred_count <= 1;
        if body.layout.len() == 1 || !any_edge || self.tree_cfg {
            self.scratch.pred_edges.clear();
            return Ok(());
        }
        self.scratch.pred_offsets.clear();
        self.scratch.pred_offsets.reserve(blks_len + 1);
        let mut total = 0u32;
        for bi in 0..blks_len {
            self.scratch.pred_offsets.push(total);
            self.scratch.pred_write[bi] = total;
            let c = self.scratch.pred_counts[bi];
            if c >= 2 {
                total += c;
            }
        }
        self.scratch.pred_offsets.push(total);
        self.scratch.pred_edges.resize(total as usize, Block(0));
        for &(target, pred) in &self.scratch.raw_edges {
            let ti = target.index();
            let slot = self.scratch.pred_write[ti] as usize;
            self.scratch.pred_edges[slot] = pred;
            self.scratch.pred_write[ti] = (slot + 1) as u32;
        }
        Ok(())
    }

    fn compute_dominators_lt(&mut self, stamp: u32, mut timer: u32) {
        let body = self.body;
        let blocks = body.blocks.len();
        let entry = body.entry();
        self.scratch.ensure_lt_vecs(blocks);
        self.scratch.dfs_stack.clear();
        let mut n = 1u32;
        self.scratch.visited_gen[entry.index()] = stamp;
        self.scratch.lt_dfnum[entry.index()] = 1;
        self.scratch.lt_vertex[1] = entry.0;
        self.scratch.lt_parent[1] = 0;
        self.scratch.lt_semi[1] = 1;
        self.scratch.lt_ancestor[1] = 0;
        self.scratch.lt_label[1] = 1;
        self.scratch.lt_bhead[1] = 0;
        self.scratch.dfs_stack.push((entry.0, 0));
        while let Some((blk_raw, next)) = self.scratch.dfs_stack.pop() {
            let bi = blk_raw as usize;
            let (s0, s1) = unsafe { *self.scratch.succs.get_unchecked(bi) };
            let (succ_opt, next_state) = if s0 == NONE_U32 {
                (None, NONE_U32)
            } else if (s0 & SWITCH_TAG) == 0 {
                if next == 0 {
                    let ns = if s1 == NONE_U32 { NONE_U32 } else { 1 };
                    (Some(s0), ns)
                } else {
                    (Some(s1), NONE_U32)
                }
            } else {
                let jt = unsafe { body.jump_tables.raw.get_unchecked((s0 & !SWITCH_TAG) as usize) };
                let idx = next as usize;
                if idx < jt.cases.len() {
                    (
                        Some(unsafe { body.block_calls.raw.get_unchecked(jt.cases[idx].1.index()) }.block.0),
                        next + 1,
                    )
                } else if idx == jt.cases.len() {
                    (
                        Some(unsafe { body.block_calls.raw.get_unchecked(jt.default.index()) }.block.0),
                        NONE_U32,
                    )
                } else {
                    (None, NONE_U32)
                }
            };
            if let Some(succ) = succ_opt {
                if next_state != NONE_U32 {
                    self.scratch.dfs_stack.push((blk_raw, next_state));
                }
                let si = succ as usize;
                if self.scratch.visited_gen[si] != stamp {
                    self.scratch.visited_gen[si] = stamp;
                    n += 1;
                    let ni = n as usize;
                    let p_df = unsafe { *self.scratch.lt_dfnum.get_unchecked(bi) };
                    unsafe {
                        *self.scratch.lt_dfnum.get_unchecked_mut(si) = n;
                        *self.scratch.lt_vertex.get_unchecked_mut(ni) = succ;
                        *self.scratch.lt_parent.get_unchecked_mut(ni) = p_df;
                        *self.scratch.lt_semi.get_unchecked_mut(ni) = n;
                        *self.scratch.lt_ancestor.get_unchecked_mut(ni) = 0;
                        *self.scratch.lt_label.get_unchecked_mut(ni) = n;
                        *self.scratch.lt_bhead.get_unchecked_mut(ni) = 0;
                    }
                    if unsafe { self.scratch.succs.get_unchecked(si).0 } != NONE_U32 {
                        self.scratch.dfs_stack.push((succ, 0));
                    }
                }
            }
        }
        for w in (2..=n).rev() {
            let wi = w as usize;
            let wb = unsafe { *self.scratch.lt_vertex.get_unchecked(wi) } as usize;
            let count = unsafe { *self.scratch.pred_counts.get_unchecked(wb) };
            let mut best_semi = unsafe { *self.scratch.lt_semi.get_unchecked(wi) };
            if count == 1 {
                let pb = unsafe { *self.scratch.first_pred.get_unchecked(wb) } as usize;
                if unsafe { *self.scratch.visited_gen.get_unchecked(pb) } == stamp {
                    let v = unsafe { *self.scratch.lt_dfnum.get_unchecked(pb) };
                    let u = self.scratch.lt_eval(v);
                    let su = unsafe { *self.scratch.lt_semi.get_unchecked(u as usize) };
                    if su < best_semi {
                        best_semi = su;
                    }
                }
            } else if count >= 2 {
                let start = unsafe { *self.scratch.pred_offsets.get_unchecked(wb) } as usize;
                let end = unsafe { *self.scratch.pred_offsets.get_unchecked(wb + 1) } as usize;
                for edge in start..end {
                    let pb = unsafe { self.scratch.pred_edges.get_unchecked(edge).index() };
                    if unsafe { *self.scratch.visited_gen.get_unchecked(pb) } != stamp {
                        continue;
                    }
                    let v = unsafe { *self.scratch.lt_dfnum.get_unchecked(pb) };
                    let u = self.scratch.lt_eval(v);
                    let su = unsafe { *self.scratch.lt_semi.get_unchecked(u as usize) };
                    if su < best_semi {
                        best_semi = su;
                    }
                }
            }
            let p = unsafe { *self.scratch.lt_parent.get_unchecked(wi) };
            unsafe {
                *self.scratch.lt_semi.get_unchecked_mut(wi) = best_semi;
                *self.scratch.lt_bnext.get_unchecked_mut(wi) = *self.scratch.lt_bhead.get_unchecked(best_semi as usize);
                *self.scratch.lt_bhead.get_unchecked_mut(best_semi as usize) = w;
                *self.scratch.lt_ancestor.get_unchecked_mut(wi) = p;
            }
            let mut v = unsafe { *self.scratch.lt_bhead.get_unchecked(p as usize) };
            unsafe {
                *self.scratch.lt_bhead.get_unchecked_mut(p as usize) = 0;
            }
            while v != 0 {
                let vi = v as usize;
                let next_v = unsafe { *self.scratch.lt_bnext.get_unchecked(vi) };
                let u = self.scratch.lt_eval(v);
                let dv = if unsafe { *self.scratch.lt_semi.get_unchecked(u as usize) < *self.scratch.lt_semi.get_unchecked(vi) } {
                    u
                } else {
                    p
                };
                unsafe {
                    *self.scratch.lt_dom.get_unchecked_mut(vi) = dv;
                }
                v = next_v;
            }
        }
        self.scratch.dom_head[1..=(n as usize)].fill(0);
        for w in 2..=n {
            let wi = w as usize;
            let mut d = unsafe { *self.scratch.lt_dom.get_unchecked(wi) };
            if d != unsafe { *self.scratch.lt_semi.get_unchecked(wi) } {
                d = unsafe { *self.scratch.lt_dom.get_unchecked(d as usize) };
                unsafe {
                    *self.scratch.lt_dom.get_unchecked_mut(wi) = d;
                }
            }
            unsafe {
                *self.scratch.dom_next.get_unchecked_mut(wi) = *self.scratch.dom_head.get_unchecked(d as usize);
                *self.scratch.dom_head.get_unchecked_mut(d as usize) = w;
            }
        }
        self.scratch.dfs_stack.clear();
        timer += 1;
        unsafe {
            self.scratch.dom_range.get_unchecked_mut(entry.index()).0 = timer;
        }
        self.scratch.dfs_stack.push((1, unsafe { *self.scratch.dom_head.get_unchecked(1) }));
        while let Some((node, child)) = self.scratch.dfs_stack.pop() {
            if child != 0 {
                let ci = child as usize;
                self.scratch
                    .dfs_stack
                    .push((node, unsafe { *self.scratch.dom_next.get_unchecked(ci) }));
                timer += 1;
                let c_blk = unsafe { *self.scratch.lt_vertex.get_unchecked(ci) } as usize;
                let head = unsafe { *self.scratch.dom_head.get_unchecked(ci) };
                if head == 0 {
                    unsafe {
                        *self.scratch.dom_range.get_unchecked_mut(c_blk) = (timer, timer);
                    }
                } else {
                    unsafe {
                        self.scratch.dom_range.get_unchecked_mut(c_blk).0 = timer;
                    }
                    self.scratch.dfs_stack.push((child, head));
                }
            } else {
                let n_blk = unsafe { *self.scratch.lt_vertex.get_unchecked(node as usize) } as usize;
                unsafe {
                    self.scratch.dom_range.get_unchecked_mut(n_blk).1 = timer;
                }
            }
        }
        self.scratch.dom_timer = timer;
    }

    fn compute_dominators(&mut self) {
        let body = self.body;
        let blocks = body.blocks.len();
        let entry = body.entry();
        let stamp = self.scratch.next_stamp();
        self.dfs_stamp = stamp;
        let mut timer = self.scratch.prepare_dom_timer(blocks);
        if body.layout.len() == 1 || self.scratch.succs[entry.index()].0 == NONE_U32 {
            self.scratch.visited_gen[entry.index()] = stamp;
            timer += 1;
            self.scratch.dom_range[entry.index()] = (timer, timer);
            self.scratch.dom_timer = timer;
            return;
        }
        if self.tree_cfg {
            self.scratch.dfs_stack.clear();
            self.scratch.visited_gen[entry.index()] = stamp;
            timer += 1;
            self.scratch.dom_range[entry.index()].0 = timer;
            self.scratch.dfs_stack.push((entry.0, 0));
            while let Some((blk_raw, next)) = self.scratch.dfs_stack.pop() {
                let bi = blk_raw as usize;
                let (s0, s1) = unsafe { *self.scratch.succs.get_unchecked(bi) };
                let succ_opt = if s0 == NONE_U32 {
                    None
                } else if (s0 & SWITCH_TAG) == 0 {
                    if next == 0 {
                        Some(s0)
                    } else if next == 1 && s1 != NONE_U32 {
                        Some(s1)
                    } else {
                        None
                    }
                } else {
                    let jt = unsafe { body.jump_tables.raw.get_unchecked((s0 & !SWITCH_TAG) as usize) };
                    let n = next as usize;
                    if n < jt.cases.len() {
                        Some(unsafe { body.block_calls.raw.get_unchecked(jt.cases[n].1.index()) }.block.0)
                    } else if n == jt.cases.len() {
                        Some(unsafe { body.block_calls.raw.get_unchecked(jt.default.index()) }.block.0)
                    } else {
                        None
                    }
                };
                if let Some(succ) = succ_opt {
                    self.scratch.dfs_stack.push((blk_raw, next + 1));
                    let si = succ as usize;
                    if self.scratch.visited_gen[si] != stamp {
                        self.scratch.visited_gen[si] = stamp;
                        timer += 1;
                        if unsafe { self.scratch.succs.get_unchecked(si).0 } == NONE_U32 {
                            self.scratch.dom_range[si] = (timer, timer);
                        } else {
                            self.scratch.dom_range[si].0 = timer;
                            self.scratch.dfs_stack.push((succ, 0));
                        }
                    }
                } else {
                    self.scratch.dom_range[bi].1 = timer;
                }
            }
            self.scratch.dom_timer = timer;
            return;
        }
        if body.layout.len() >= LT_THRESHOLD {
            self.compute_dominators_lt(stamp, timer);
            return;
        }
        self.scratch.post.clear();
        self.scratch.dfs_stack.clear();
        self.scratch.dfs_stack.push((entry.0, 0));
        self.scratch.visited_gen[entry.index()] = stamp;
        let mut has_back_edge = false;
        while let Some((blk_raw, next)) = self.scratch.dfs_stack.pop() {
            if next == NONE_U32 {
                let bi = blk_raw as usize;
                self.scratch.finished_gen[bi] = stamp;
                self.scratch.post.push(Block(blk_raw));
                continue;
            }
            let bi = blk_raw as usize;
            let (s0, s1) = unsafe { *self.scratch.succs.get_unchecked(bi) };
            let (succ_opt, next_state) = if (s0 & SWITCH_TAG) == 0 {
                if next == 0 {
                    let ns = if s1 == NONE_U32 { NONE_U32 } else { 1 };
                    (Some(s0), ns)
                } else {
                    (Some(s1), NONE_U32)
                }
            } else {
                let jt = unsafe { body.jump_tables.raw.get_unchecked((s0 & !SWITCH_TAG) as usize) };
                let n = next as usize;
                if n < jt.cases.len() {
                    (
                        Some(unsafe { body.block_calls.raw.get_unchecked(jt.cases[n].1.index()) }.block.0),
                        next + 1,
                    )
                } else if n == jt.cases.len() {
                    (
                        Some(unsafe { body.block_calls.raw.get_unchecked(jt.default.index()) }.block.0),
                        NONE_U32,
                    )
                } else {
                    (None, NONE_U32)
                }
            };
            if let Some(succ) = succ_opt {
                self.scratch.dfs_stack.push((blk_raw, next_state));
                let si = succ as usize;
                if self.scratch.visited_gen[si] != stamp {
                    self.scratch.visited_gen[si] = stamp;
                    if unsafe { self.scratch.succs.get_unchecked(si).0 } == NONE_U32 {
                        self.scratch.finished_gen[si] = stamp;
                        self.scratch.post.push(Block(succ));
                    } else {
                        self.scratch.dfs_stack.push((succ, 0));
                    }
                } else if self.scratch.finished_gen[si] != stamp {
                    has_back_edge = true;
                }
            } else {
                self.scratch.finished_gen[bi] = stamp;
                self.scratch.post.push(Block(blk_raw));
            }
        }
        self.scratch.post.reverse();
        for (index, &block) in self.scratch.post.iter().enumerate() {
            let bi = block.index();
            self.scratch.rpo_index[bi] = index as u32;
            self.scratch.dom_head[bi] = NONE_U32;
        }
        self.scratch.idom[entry.index()] = entry.0;
        let post_len = self.scratch.post.len();
        let mut changed = true;
        while changed {
            changed = false;
            for i in 1..post_len {
                let block = unsafe { *self.scratch.post.get_unchecked(i) };
                let bi = block.index();
                let count = unsafe { *self.scratch.pred_counts.get_unchecked(bi) };
                let new_idom = if count == 1 {
                    let pred = unsafe { *self.scratch.first_pred.get_unchecked(bi) };
                    if unsafe { *self.scratch.idom.get_unchecked(pred as usize) } != NONE_U32 {
                        pred
                    } else {
                        NONE_U32
                    }
                } else {
                    let start = unsafe { *self.scratch.pred_offsets.get_unchecked(bi) } as usize;
                    let end = unsafe { *self.scratch.pred_offsets.get_unchecked(bi + 1) } as usize;
                    let mut acc = NONE_U32;
                    for edge in start..end {
                        let pred = unsafe { *self.scratch.pred_edges.get_unchecked(edge) };
                        if unsafe { *self.scratch.idom.get_unchecked(pred.index()) } == NONE_U32 {
                            continue;
                        }
                        acc = if acc == NONE_U32 {
                            pred.0
                        } else {
                            self.intersect(pred, Block(acc)).0
                        };
                        if acc == entry.0 {
                            break;
                        }
                    }
                    acc
                };
                if new_idom != NONE_U32 && unsafe { *self.scratch.idom.get_unchecked(bi) } != new_idom {
                    unsafe {
                        *self.scratch.idom.get_unchecked_mut(bi) = new_idom;
                    }
                    changed = true;
                }
            }
            if !has_back_edge {
                break;
            }
        }
        for i in 1..post_len {
            let block = unsafe { *self.scratch.post.get_unchecked(i) };
            let bi = block.index();
            let parent_raw = unsafe { *self.scratch.idom.get_unchecked(bi) };
            if parent_raw != NONE_U32 && parent_raw != block.0 {
                let parent = parent_raw as usize;
                self.scratch.dom_next[bi] = self.scratch.dom_head[parent];
                self.scratch.dom_head[parent] = block.0;
            }
        }
        self.scratch.dfs_stack.clear();
        timer += 1;
        self.scratch.dom_range[entry.index()].0 = timer;
        self.scratch.dfs_stack.push((entry.0, self.scratch.dom_head[entry.index()]));
        while let Some((blk_raw, child_u32)) = self.scratch.dfs_stack.pop() {
            if child_u32 != NONE_U32 {
                let ci = child_u32 as usize;
                self.scratch
                    .dfs_stack
                    .push((blk_raw, unsafe { *self.scratch.dom_next.get_unchecked(ci) }));
                timer += 1;
                let head = unsafe { *self.scratch.dom_head.get_unchecked(ci) };
                if head == NONE_U32 {
                    unsafe {
                        *self.scratch.dom_range.get_unchecked_mut(ci) = (timer, timer);
                    }
                } else {
                    unsafe {
                        self.scratch.dom_range.get_unchecked_mut(ci).0 = timer;
                    }
                    self.scratch.dfs_stack.push((child_u32, head));
                }
            } else {
                unsafe {
                    self.scratch.dom_range.get_unchecked_mut(blk_raw as usize).1 = timer;
                }
            }
        }
        self.scratch.dom_timer = timer;
    }

    #[inline(always)]
    fn intersect(&self, mut a: Block, mut b: Block) -> Block {
        let rpo = self.scratch.rpo_index.as_slice();
        let idom = self.scratch.idom.as_slice();
        while a != b {
            while unsafe { *rpo.get_unchecked(a.index()) > *rpo.get_unchecked(b.index()) } {
                a = Block(unsafe { *idom.get_unchecked(a.index()) });
            }
            while unsafe { *rpo.get_unchecked(b.index()) > *rpo.get_unchecked(a.index()) } {
                b = Block(unsafe { *idom.get_unchecked(b.index()) });
            }
        }
        a
    }

    #[inline]
    fn dominates(&self, a: Block, b: Block) -> bool {
        if a == b {
            return true;
        }
        let (ta_in, ta_out) = self.scratch.dom_range[a.index()];
        let (tb_in, tb_out) = self.scratch.dom_range[b.index()];
        self.reachable(b) && ta_in <= tb_in && tb_out <= ta_out
    }

    #[inline]
    fn reachable(&self, block: Block) -> bool {
        self.scratch.visited_gen[block.index()] == self.dfs_stamp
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

    fn check_insts_seq(&mut self) -> Result<(), VerifyError> {
        let body = self.body;
        let module = self.module;
        let sig = self.sig;
        let insts = body.insts.as_slice();
        let values = body.values.as_slice();
        let insts_len = insts.len();
        let values_len = values.len();
        let blocks_len = body.blocks.len();
        if body.results.len() != insts_len {
            return self.materialize_pos_and_check_slow();
        }
        let entry = body.entry();
        let entry_raw = self.entry_raw;
        let entry_end = self.entry_end;
        let layout_epoch = self.layout_epoch;
        let dfs_stamp = self.dfs_stamp;
        let seq_block = self.scratch.seq_block.as_slice();
        let in_layout = self.scratch.in_layout_gen.as_slice();
        let block_range = self.scratch.block_range.as_slice();
        let dom_range = self.scratch.dom_range.as_slice();
        let visited_gen = self.scratch.visited_gen.as_slice();
        let pred_counts = self.scratch.pred_counts.as_slice();
        let mut failed: Option<(Block, usize, Inst)> = None;
        'blocks: for &block in &body.layout {
            let bi = block.index();
            let use_reachable = unsafe { *visited_gen.get_unchecked(bi) } == dfs_stamp;
            let (use_tin, use_tout) = unsafe { *dom_range.get_unchecked(bi) };
            let use_block_raw = block.0;
            let entry_fast_end = if use_block_raw == entry_raw { 0 } else { entry_end };
            let (blk_lo, blk_hi) = unsafe { *block_range.get_unchecked(bi) };
            let last_inst_u32 = blk_hi - 1;
            let use_val = |cur: Inst, value: Value| -> Option<Type> {
                let vi = value.index();
                if vi >= values_len {
                    return None;
                }
                let vd = unsafe { *values.raw.get_unchecked(vi) };
                match vd.def {
                    ValueDef::Result(def_inst, _) => {
                        let d = def_inst.0;
                        if d.wrapping_sub(blk_lo) < cur.0 - blk_lo || d < entry_fast_end {
                            return Some(vd.ty);
                        }
                        let di = d as usize;
                        if di >= insts_len {
                            return None;
                        }
                        let tag = unsafe { *seq_block.get_unchecked(di) };
                        if tag < SEQ_DEAD {
                            if !use_reachable {
                                return Some(vd.ty);
                            }
                            if tag as u32 != use_block_raw {
                                let (ta_in, ta_out) = unsafe { *dom_range.get_unchecked(tag as usize) };
                                if ta_in <= use_tin && use_tout <= ta_out {
                                    return Some(vd.ty);
                                }
                            }
                            return None;
                        }
                        if tag == SEQ_DEAD {
                            return None;
                        }
                        use_val_invoke_slow(
                            cur,
                            def_inst,
                            vd.ty,
                            use_block_raw,
                            use_reachable,
                            use_tin,
                            use_tout,
                            body,
                            dom_range,
                        )
                    }
                    ValueDef::Param(b, _) => use_val_param_slow(
                        b,
                        vd.ty,
                        blocks_len,
                        use_block_raw,
                        entry_raw,
                        use_reachable,
                        use_tin,
                        use_tout,
                        layout_epoch,
                        in_layout,
                        dom_range,
                    ),
                    ValueDef::Alias(_) | ValueDef::Unused => None,
                }
            };
            for cur_u32 in blk_lo..last_inst_u32 {
                let inst = Inst(cur_u32);
                let inst_data = unsafe { insts.raw.get_unchecked(cur_u32 as usize) };
                if !verify_non_term_fast(inst, inst_data, body, module, &use_val) {
                    failed = Some((block, (cur_u32 - blk_lo) as usize, inst));
                    break 'blocks;
                }
            }
            let last_inst = Inst(last_inst_u32);
            let last_data = unsafe { insts.raw.get_unchecked(last_inst_u32 as usize) };
            if !verify_term_fast(false, last_inst, last_data, entry, body, sig, module, pred_counts, &use_val) {
                failed = Some((block, (last_inst_u32 - blk_lo) as usize, last_inst));
                break 'blocks;
            }
        }
        if let Some((block, idx, inst)) = failed {
            self.materialize_pos();
            self.use_block = block;
            self.use_reachable = self.reachable(block);
            let (tin, tout) = self.scratch.dom_range[block.index()];
            self.use_tin = tin;
            self.use_tout = tout;
            self.use_last_index = (self.body.blocks[block].insts.len() - 1) as u32;
            self.use_index = idx as u32;
            self.check_inst_slow(inst)?;
            return self.check_insts_slow();
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn materialize_pos(&mut self) {
        let insts_len = self.body.insts.len();
        let pos_epoch = self.scratch.next_pos_epoch(insts_len);
        self.pos_epoch = pos_epoch;
        for &block in &self.body.layout {
            let bi = block.index();
            let (lo, hi) = self.scratch.block_range[bi];
            for idx in lo..hi {
                let is_inv = (self.scratch.seq_block[idx as usize] & SEQ_INVOKE_BIT) != 0;
                let rel = idx - lo;
                self.scratch.pos[idx as usize] = PosSlot {
                    epoch: pos_epoch,
                    block: block.0,
                    index: if is_inv { rel | INVOKE_BIT } else { rel },
                };
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn materialize_pos_and_check_slow(&mut self) -> Result<(), VerifyError> {
        self.materialize_pos();
        self.check_insts_slow()
    }

    fn check_insts_fast(&mut self) -> Result<(), VerifyError> {
        let body = self.body;
        let module = self.module;
        let sig = self.sig;
        let insts = body.insts.as_slice();
        let values = body.values.as_slice();
        let insts_len = insts.len();
        let values_len = values.len();
        let blocks_len = body.blocks.len();
        if body.results.len() != insts_len {
            return self.check_insts_slow();
        }
        let entry = body.entry();
        let entry_raw = self.entry_raw;
        let pos_epoch = self.pos_epoch;
        let layout_epoch = self.layout_epoch;
        let dfs_stamp = self.dfs_stamp;
        let pos = self.scratch.pos.as_slice();
        let in_layout = self.scratch.in_layout_gen.as_slice();
        let dom_range = self.scratch.dom_range.as_slice();
        let visited_gen = self.scratch.visited_gen.as_slice();
        let pred_counts = self.scratch.pred_counts.as_slice();
        let mut failed: Option<(Block, usize, Inst)> = None;
        'blocks: for &block in &body.layout {
            let bi = block.index();
            let use_reachable = unsafe { *visited_gen.get_unchecked(bi) } == dfs_stamp;
            let (use_tin, use_tout) = unsafe { *dom_range.get_unchecked(bi) };
            let use_block_raw = block.0;
            let block_insts = unsafe { body.blocks.raw.get_unchecked(bi) }.insts.as_slice();
            let last_idx = block_insts.len() - 1;
            for (idx, &inst) in block_insts[..last_idx].iter().enumerate() {
                let use_index = idx as u32;
                let use_val = |cur: Inst, value: Value| -> Option<Type> {
                    let vi = value.index();
                    if vi >= values_len {
                        return None;
                    }
                    let vd = unsafe { *values.raw.get_unchecked(vi) };
                    match vd.def {
                        ValueDef::Result(def_inst, _) => {
                            let di = def_inst.index();
                            if di >= insts_len {
                                return None;
                            }
                            let slot = unsafe { *pos.get_unchecked(di) };
                            if slot.epoch != pos_epoch {
                                return None;
                            }
                            if (slot.index & INVOKE_BIT) != 0 {
                                if def_inst == cur {
                                    return None;
                                }
                                if use_reachable && let InstData::Invoke { normal, .. } = unsafe { insts.raw.get_unchecked(di) } {
                                    let nb = unsafe { body.block_calls.raw.get_unchecked(normal.index()) }.block;
                                    if nb.0 != use_block_raw {
                                        let (ta_in, ta_out) = unsafe { *dom_range.get_unchecked(nb.index()) };
                                        if ta_in > use_tin || use_tout > ta_out {
                                            return None;
                                        }
                                    }
                                }
                                return Some(vd.ty);
                            }
                            if use_reachable {
                                let ok = if slot.block == use_block_raw {
                                    slot.index < use_index
                                } else if slot.block == entry_raw {
                                    true
                                } else {
                                    let (ta_in, ta_out) = unsafe { *dom_range.get_unchecked(slot.block as usize) };
                                    ta_in <= use_tin && use_tout <= ta_out
                                };
                                if !ok {
                                    return None;
                                }
                            }
                            Some(vd.ty)
                        }
                        ValueDef::Param(b, _) => use_val_param_slow(
                            b,
                            vd.ty,
                            blocks_len,
                            use_block_raw,
                            entry_raw,
                            use_reachable,
                            use_tin,
                            use_tout,
                            layout_epoch,
                            in_layout,
                            dom_range,
                        ),
                        ValueDef::Alias(_) | ValueDef::Unused => None,
                    }
                };
                let inst_data = unsafe { insts.raw.get_unchecked(inst.index()) };
                if !verify_non_term_fast(inst, inst_data, body, module, &use_val) {
                    failed = Some((block, idx, inst));
                    break 'blocks;
                }
            }
            let last_inst = unsafe { *block_insts.get_unchecked(last_idx) };
            let use_index = last_idx as u32;
            let use_val = |cur: Inst, value: Value| -> Option<Type> {
                let vi = value.index();
                if vi >= values_len {
                    return None;
                }
                let vd = unsafe { *values.raw.get_unchecked(vi) };
                match vd.def {
                    ValueDef::Result(def_inst, _) => {
                        let di = def_inst.index();
                        if di >= insts_len {
                            return None;
                        }
                        let slot = unsafe { *pos.get_unchecked(di) };
                        if slot.epoch != pos_epoch {
                            return None;
                        }
                        if (slot.index & INVOKE_BIT) != 0 {
                            if def_inst == cur {
                                return None;
                            }
                            if use_reachable && let InstData::Invoke { normal, .. } = unsafe { insts.raw.get_unchecked(di) } {
                                let nb = unsafe { body.block_calls.raw.get_unchecked(normal.index()) }.block;
                                if nb.0 != use_block_raw {
                                    let (ta_in, ta_out) = unsafe { *dom_range.get_unchecked(nb.index()) };
                                    if ta_in > use_tin || use_tout > ta_out {
                                        return None;
                                    }
                                }
                            }
                            return Some(vd.ty);
                        }
                        if use_reachable {
                            let ok = if slot.block == use_block_raw {
                                slot.index < use_index
                            } else if slot.block == entry_raw {
                                true
                            } else {
                                let (ta_in, ta_out) = unsafe { *dom_range.get_unchecked(slot.block as usize) };
                                ta_in <= use_tin && use_tout <= ta_out
                            };
                            if !ok {
                                return None;
                            }
                        }
                        Some(vd.ty)
                    }
                    ValueDef::Param(b, _) => use_val_param_slow(
                        b,
                        vd.ty,
                        blocks_len,
                        use_block_raw,
                        entry_raw,
                        use_reachable,
                        use_tin,
                        use_tout,
                        layout_epoch,
                        in_layout,
                        dom_range,
                    ),
                    ValueDef::Alias(_) | ValueDef::Unused => None,
                }
            };
            let last_data = unsafe { insts.raw.get_unchecked(last_inst.index()) };
            if !verify_term_fast(false, last_inst, last_data, entry, body, sig, module, pred_counts, &use_val) {
                failed = Some((block, last_idx, last_inst));
                break 'blocks;
            }
        }
        if let Some((block, idx, inst)) = failed {
            self.use_block = block;
            self.use_reachable = self.reachable(block);
            let (tin, tout) = self.scratch.dom_range[block.index()];
            self.use_tin = tin;
            self.use_tout = tout;
            self.use_last_index = (self.body.blocks[block].insts.len() - 1) as u32;
            self.use_index = idx as u32;
            self.check_inst_slow(inst)?;
            return self.check_insts_slow();
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn check_insts_slow(&mut self) -> Result<(), VerifyError> {
        for &block in &self.body.layout {
            self.use_block = block;
            self.use_reachable = self.reachable(block);
            let (tin, tout) = self.scratch.dom_range[block.index()];
            self.use_tin = tin;
            self.use_tout = tout;
            let insts = &self.body.blocks[block].insts;
            self.use_last_index = (insts.len() - 1) as u32;
            for (idx, &inst) in insts.iter().enumerate() {
                self.use_index = idx as u32;
                self.check_inst_slow(inst)?;
            }
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn use_value_slow(&self, inst: Inst, value: Value) -> Result<Type, VerifyError> {
        let body = self.body;
        let idx = value.index();
        if idx >= body.values.len() {
            return fail(self.at_inst(inst), VerifyReason::ValueOutOfRange { value });
        }
        let data = body.values.raw[idx];
        match data.def {
            ValueDef::Result(def_inst, _) => {
                if self.fast {
                    if def_inst == inst || def_inst.index() >= body.insts.len() {
                        return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value });
                    }
                    return Ok(data.ty);
                }
                if def_inst.index() >= body.insts.len() {
                    return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value });
                }
                let slot = self.scratch.pos[def_inst.index()];
                if slot.epoch != self.pos_epoch {
                    return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value });
                }
                if (slot.index & INVOKE_BIT) != 0 {
                    return self.check_invoke_use(inst, value, def_inst, data.ty);
                }
                if self.use_reachable {
                    let dominated = if slot.block == self.use_block.0 {
                        slot.index < self.use_index
                    } else if slot.block == self.entry_raw {
                        true
                    } else {
                        let (ta_in, ta_out) = self.scratch.dom_range[slot.block as usize];
                        ta_in <= self.use_tin && self.use_tout <= ta_out
                    };
                    if !dominated {
                        return fail(self.at_inst(inst), VerifyReason::ValueNotDominating { value });
                    }
                }
                Ok(data.ty)
            }
            ValueDef::Param(block, _) => {
                if self.fast {
                    if block.index() >= body.blocks.len() {
                        return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value });
                    }
                    return Ok(data.ty);
                }
                if block.index() >= body.blocks.len() || self.scratch.in_layout_gen[block.index()] != self.layout_epoch {
                    return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value });
                }
                if self.use_reachable && block != self.use_block && block.0 != self.entry_raw {
                    let (ta_in, ta_out) = self.scratch.dom_range[block.index()];
                    if ta_in > self.use_tin || self.use_tout > ta_out {
                        return fail(self.at_inst(inst), VerifyReason::ValueNotDominating { value });
                    }
                }
                Ok(data.ty)
            }
            ValueDef::Alias(_) | ValueDef::Unused => fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value }),
        }
    }

    fn expect_type_slow(&self, inst: Inst, value: Value, expected: Type) -> Result<(), VerifyError> {
        let found = self.use_value_slow(inst, value)?;
        if found != expected {
            return fail(self.at_inst(inst), VerifyReason::TypeMismatch { value, expected, found });
        }
        Ok(())
    }

    fn expect_int_slow(&self, inst: Inst, value: Value) -> Result<Type, VerifyError> {
        let ty = self.use_value_slow(inst, value)?;
        if !ty.is_int() {
            return fail(self.at_inst(inst), VerifyReason::TypeInvalid { ty });
        }
        Ok(ty)
    }

    fn expect_results_slow(&self, inst: Inst, expected: &[Type]) -> Result<(), VerifyError> {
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
        for (index, &value) in results.iter().enumerate() {
            if value.index() >= self.body.values.len() {
                return fail(self.at_inst(inst), VerifyReason::ValueOutOfRange { value });
            }
            let data = self.body.values[value];
            if data.def != ValueDef::Result(inst, index as u32) {
                return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value });
            }
            if data.ty != expected[index] {
                return fail(
                    self.at_inst(inst),
                    VerifyReason::TypeMismatch {
                        value,
                        expected: expected[index],
                        found: data.ty,
                    },
                );
            }
        }
        Ok(())
    }

    fn expect_abi_results_slow(&self, inst: Inst, expected: &[AbiParam]) -> Result<(), VerifyError> {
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
        for (index, &value) in results.iter().enumerate() {
            if value.index() >= self.body.values.len() {
                return fail(self.at_inst(inst), VerifyReason::ValueOutOfRange { value });
            }
            let data = self.body.values[value];
            if data.def != ValueDef::Result(inst, index as u32) {
                return fail(self.at_inst(inst), VerifyReason::ValueNotDefined { value });
            }
            if data.ty != expected[index].ty {
                return fail(
                    self.at_inst(inst),
                    VerifyReason::TypeMismatch {
                        value,
                        expected: expected[index].ty,
                        found: data.ty,
                    },
                );
            }
        }
        Ok(())
    }

    fn check_block_call_slow(&self, inst: Inst, call: BlockCall, allow_invoke_results: bool, skip: usize) -> Result<(), VerifyError> {
        let body = self.body;
        if self.fast && call.index() >= body.block_calls.len() {
            return fail(self.at_inst(inst), VerifyReason::BlockCallOutOfRange { call });
        }
        let data = body.block_calls[call];
        if self.fast {
            if data.block.index() >= body.blocks.len() {
                return fail(self.at_inst(inst), VerifyReason::BranchTargetInvalid { block: data.block });
            }
            if data.block == body.entry() {
                return fail(self.at_inst(inst), VerifyReason::EntryIsTarget);
            }
            if body.blocks[data.block].catch && skip == 0 {
                return fail(self.at_inst(inst), VerifyReason::CatchTarget { block: data.block });
            }
        }
        let all_params = body.block_params(data.block);
        if skip == 0 && all_params.is_empty() && data.args.is_empty() {
            return Ok(());
        }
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
            self.expect_type_slow(inst, *arg, expected)?;
        }
        Ok(())
    }

    fn check_call_args_slow(&self, inst: Inst, callee: Callee, args: &[Value]) -> Result<&'a [AbiParam], VerifyError> {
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
                self.expect_type_slow(inst, *target, Type::Ptr)?;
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
            self.expect_type_slow(inst, *arg, param.ty)?;
        }
        Ok(&sig.returns)
    }

    #[cold]
    #[inline(never)]
    fn check_inst_slow(&self, inst: Inst) -> Result<(), VerifyError> {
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
                self.expect_results_slow(inst, &[ty])
            }
            InstData::Fconst { ty, bits } => {
                if !ty.is_float() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                if ty == Type::F32 && bits > u64::from(u32::MAX) {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(bits) });
                }
                self.expect_results_slow(inst, &[ty])
            }
            InstData::Unary { op, arg } => {
                let ty = self.use_value_slow(inst, arg)?;
                if op.is_float() != ty.is_float() || ty.is_vector() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_results_slow(inst, &[ty])
            }
            InstData::Binary { op, args } => {
                let ty = self.use_value_slow(inst, args[0])?;
                if op.is_float() != ty.is_float() || ty.is_vector() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                if op.is_shift() {
                    self.expect_int_slow(inst, args[1])?;
                } else {
                    self.expect_type_slow(inst, args[1], ty)?;
                }
                self.expect_results_slow(inst, &[ty])
            }
            InstData::Overflow { args, .. } => {
                let ty = self.expect_int_slow(inst, args[0])?;
                self.expect_type_slow(inst, args[1], ty)?;
                self.expect_results_slow(inst, &[ty, Type::I8])
            }
            InstData::Icmp { args, .. } => {
                let ty = self.expect_int_slow(inst, args[0])?;
                self.expect_type_slow(inst, args[1], ty)?;
                self.expect_results_slow(inst, &[Type::I8])
            }
            InstData::Fcmp { args, .. } => {
                let ty = self.use_value_slow(inst, args[0])?;
                if !ty.is_float() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_type_slow(inst, args[1], ty)?;
                self.expect_results_slow(inst, &[Type::I8])
            }
            InstData::Select { args } => {
                self.expect_int_slow(inst, args[0])?;
                let ty = self.use_value_slow(inst, args[1])?;
                self.expect_type_slow(inst, args[2], ty)?;
                self.expect_results_slow(inst, &[ty])
            }
            InstData::Cast { op, to, arg } => {
                let from = self.use_value_slow(inst, arg)?;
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
                self.expect_results_slow(inst, &[to])
            }
            InstData::Load { ty, flags, addr, .. } => {
                check_align(location, flags.align())?;
                self.expect_type_slow(inst, addr, Type::Ptr)?;
                self.expect_results_slow(inst, &[ty])
            }
            InstData::Store { flags, args, .. } => {
                check_align(location, flags.align())?;
                self.use_value_slow(inst, args[0])?;
                self.expect_type_slow(inst, args[1], Type::Ptr)?;
                self.expect_results_slow(inst, &[])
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
                self.expect_results_slow(inst, &[Type::Ptr])
            }
            InstData::FuncAddr { func } => {
                if func.index() >= self.module.funcs.len() {
                    return fail(location, VerifyReason::FuncOutOfRange { func });
                }
                self.expect_results_slow(inst, &[Type::Ptr])
            }
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                let Some(object) = self.module.datas.get(data) else {
                    return fail(location, VerifyReason::DataOutOfRange { data });
                };
                let wants_tls = matches!(body.insts[inst], InstData::TlsAddr { .. });
                if object.tls != wants_tls {
                    return fail(location, VerifyReason::TlsMismatch { data });
                }
                self.expect_results_slow(inst, &[Type::Ptr])
            }
            InstData::Call { callee, args } => {
                let returns = self.check_call_args_slow(inst, callee, body.list(args))?;
                self.expect_abi_results_slow(inst, returns)
            }
            InstData::TailCall { callee, args } => {
                if self.use_index != self.use_last_index {
                    return fail(self.at_block(self.use_block), VerifyReason::TerminatorInMiddle { inst });
                }
                let returns = self.check_call_args_slow(inst, callee, body.list(args))?;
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
                self.expect_results_slow(inst, &[])
            }
            InstData::Memcpy { args } | InstData::Memmove { args } => {
                self.expect_type_slow(inst, args[0], Type::Ptr)?;
                self.expect_type_slow(inst, args[1], Type::Ptr)?;
                self.expect_int_slow(inst, args[2])?;
                self.expect_results_slow(inst, &[])
            }
            InstData::Memset { args } => {
                self.expect_type_slow(inst, args[0], Type::Ptr)?;
                self.expect_type_slow(inst, args[1], Type::I8)?;
                self.expect_int_slow(inst, args[2])?;
                self.expect_results_slow(inst, &[])
            }
            InstData::AtomicLoad { ty, order, addr } => {
                if matches!(order, AtomicOrdering::Release | AtomicOrdering::AcqRel | AtomicOrdering::Compiler) {
                    return fail(location, VerifyReason::OrderingInvalid { order });
                }
                if !ty.is_int() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_type_slow(inst, addr, Type::Ptr)?;
                self.expect_results_slow(inst, &[ty])
            }
            InstData::AtomicStore { order, args } => {
                if matches!(order, AtomicOrdering::Acquire | AtomicOrdering::AcqRel | AtomicOrdering::Compiler) {
                    return fail(location, VerifyReason::OrderingInvalid { order });
                }
                self.expect_int_slow(inst, args[0])?;
                self.expect_type_slow(inst, args[1], Type::Ptr)?;
                self.expect_results_slow(inst, &[])
            }
            InstData::AtomicRmw { ty, order, args, .. } => {
                if order == AtomicOrdering::Compiler {
                    return fail(location, VerifyReason::OrderingInvalid { order });
                }
                if !ty.is_int() {
                    return fail(location, VerifyReason::TypeInvalid { ty });
                }
                self.expect_type_slow(inst, args[0], Type::Ptr)?;
                self.expect_type_slow(inst, args[1], ty)?;
                self.expect_results_slow(inst, &[ty])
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
                self.expect_type_slow(inst, args[0], Type::Ptr)?;
                self.expect_type_slow(inst, args[1], ty)?;
                self.expect_type_slow(inst, args[2], ty)?;
                self.expect_results_slow(inst, &[ty, Type::I8])
            }
            InstData::Fence { order } => {
                if order == AtomicOrdering::Relaxed {
                    return fail(location, VerifyReason::OrderingInvalid { order });
                }
                self.expect_results_slow(inst, &[])
            }
            InstData::Jump { dest } => {
                if self.use_index != self.use_last_index {
                    return fail(self.at_block(self.use_block), VerifyReason::TerminatorInMiddle { inst });
                }
                self.check_block_call_slow(inst, dest, false, 0)?;
                self.expect_results_slow(inst, &[])
            }
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                if self.use_index != self.use_last_index {
                    return fail(self.at_block(self.use_block), VerifyReason::TerminatorInMiddle { inst });
                }
                self.expect_int_slow(inst, cond)?;
                self.check_block_call_slow(inst, then_dest, false, 0)?;
                self.check_block_call_slow(inst, else_dest, false, 0)?;
                self.expect_results_slow(inst, &[])
            }
            InstData::Switch { arg, table } => {
                if self.use_index != self.use_last_index {
                    return fail(self.at_block(self.use_block), VerifyReason::TerminatorInMiddle { inst });
                }
                let ty = self.expect_int_slow(inst, arg)?;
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
                    self.check_block_call_slow(inst, *call, false, 0)?;
                }
                self.check_block_call_slow(inst, data.default, false, 0)?;
                self.expect_results_slow(inst, &[])
            }
            InstData::Return { args } => {
                if self.use_index != self.use_last_index {
                    return fail(self.at_block(self.use_block), VerifyReason::TerminatorInMiddle { inst });
                }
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
                    self.expect_type_slow(inst, *value, param.ty)?;
                }
                self.expect_results_slow(inst, &[])
            }
            InstData::Unreachable | InstData::Trap => {
                if self.use_index != self.use_last_index {
                    return fail(self.at_block(self.use_block), VerifyReason::TerminatorInMiddle { inst });
                }
                self.expect_results_slow(inst, &[])
            }
            InstData::Vector { op, lanes, args } => {
                if !op.legal(lanes) {
                    return fail(location, VerifyReason::TypeInvalid { ty: Type::V128 });
                }
                self.expect_type_slow(inst, args[0], Type::V128)?;
                self.expect_type_slow(inst, args[1], Type::V128)?;
                self.expect_results_slow(inst, &[Type::V128])
            }
            InstData::VectorShift { op, lanes, args } => {
                if !op.legal(lanes) {
                    return fail(location, VerifyReason::TypeInvalid { ty: Type::V128 });
                }
                self.expect_type_slow(inst, args[0], Type::V128)?;
                self.expect_int_slow(inst, args[1])?;
                self.expect_results_slow(inst, &[Type::V128])
            }
            InstData::Splat { lanes, arg } => {
                self.expect_type_slow(inst, arg, lanes.lane())?;
                self.expect_results_slow(inst, &[Type::V128])
            }
            InstData::ExtractLane { lanes, lane, arg } => {
                if u32::from(lane) >= lanes.count() {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(lane) });
                }
                self.expect_type_slow(inst, arg, Type::V128)?;
                self.expect_results_slow(inst, &[lanes.lane()])
            }
            InstData::InsertLane { lanes, lane, args } => {
                if u32::from(lane) >= lanes.count() {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(lane) });
                }
                self.expect_type_slow(inst, args[0], Type::V128)?;
                self.expect_type_slow(inst, args[1], lanes.lane())?;
                self.expect_results_slow(inst, &[Type::V128])
            }
            InstData::Shuffle { args, mask } => {
                let Some(bytes) = body.shuffles.get(mask as usize) else {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(mask) });
                };
                if let Some(byte) = bytes.iter().find(|byte| **byte >= 32) {
                    return fail(location, VerifyReason::CaseOutOfRange { case: u128::from(*byte) });
                }
                self.expect_type_slow(inst, args[0], Type::V128)?;
                self.expect_type_slow(inst, args[1], Type::V128)?;
                self.expect_results_slow(inst, &[Type::V128])
            }
            InstData::Movemask { lanes, arg } => {
                if lanes == crate::vector::Lanes::I16x8 {
                    return fail(location, VerifyReason::TypeInvalid { ty: Type::V128 });
                }
                self.expect_type_slow(inst, arg, Type::V128)?;
                self.expect_results_slow(inst, &[Type::I32])
            }
            InstData::VectorReduce { op, lanes, arg } => {
                if !op.legal(lanes) {
                    return fail(location, VerifyReason::TypeInvalid { ty: Type::V128 });
                }
                self.expect_type_slow(inst, arg, Type::V128)?;
                self.expect_results_slow(inst, &[lanes.lane()])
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
                    self.expect_type_slow(inst, *value, *ty)?;
                }
                self.expect_results_slow(inst, &[op.result_type()])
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
                    self.expect_type_slow(inst, *value, *ty)?;
                }
                self.expect_results_slow(inst, info.results)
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
                    self.expect_type_slow(inst, *value, *ty)?;
                }
                self.expect_results_slow(inst, &[op.result_type()])
            }
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => {
                if self.use_index != self.use_last_index {
                    return fail(self.at_block(self.use_block), VerifyReason::TerminatorInMiddle { inst });
                }
                let returns = self.check_call_args_slow(inst, callee, body.list(args))?;
                self.expect_abi_results_slow(inst, returns)?;
                if self.fast && (normal.index() >= body.block_calls.len() || cleanup.index() >= body.block_calls.len()) {
                    return fail(location, VerifyReason::BlockCallOutOfRange { call: normal });
                }
                let normal_block = body.block_calls[normal].block;
                let cleanup_block = body.block_calls[cleanup].block;
                if normal_block == cleanup_block || (!self.fast && self.scratch.pred_counts[normal_block.index()] != 1) {
                    return fail(location, VerifyReason::InvokeNormalShared { block: normal_block });
                }
                self.check_block_call_slow(inst, normal, true, 0)?;
                self.check_block_call_slow(inst, cleanup, false, 1)
            }
        }
    }
}
