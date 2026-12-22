use nanorust_ir::{
    BinaryOp, Body, Callee, Data, DataId, DataInit, FuncId, Function, IndexVec, InlineHint, InstData, Linkage, Module, SigId, Signature,
    Type, VerifyError, verify_module,
};
use std::cell::RefCell;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum FunctionTier {
    Fast = 0,
    Warm = 1,
    Hot = 2,
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct AutoTierSummary {
    pub fast_funcs: usize,
    pub warm_funcs: usize,
    pub hot_funcs: usize,
}

const MAX_INLINE_HELPERS: usize = 16;
const MAX_INLINE_HELPER_TOTAL_INSTS: usize = 1536;
const MAX_CONST_DATA_CLONE_BYTES: usize = 65_536;

#[inline]
pub fn is_cold_or_glue_symbol(name: &str) -> bool {
    name == "_Unwind_Resume"
        || name == "abort"
        || name == "rust_panic"
        || name.contains("drop_in_place")
        || name.contains("drop_glue")
        || name.contains("drop_slow")
        || name.contains("panicking")
        || name.contains("panic_bounds_check")
        || name.contains("panic_fmt")
        || name.contains("panic_str")
        || name.contains("panic_explicit")
        || name.contains("panic_nounwind")
        || name.contains("panic_cold")
        || name.contains("panic_const")
        || name.contains("panic_in_cleanup")
        || name.contains("panic_cannot_unwind")
        || name.contains("panic_")
        || name.contains("begin_panic")
        || name.contains("rust_begin_unwind")
        || name.contains("__rust_start_panic")
        || name.contains("assert_failed")
        || name.contains("assert_matches_failed")
        || name.contains("slice_index_fail")
        || name.contains("slice_start_index_len_fail")
        || name.contains("slice_end_index_len_fail")
        || name.contains("slice_index_order_fail")
        || name.contains("slice_error_fail")
        || name.contains("index_fail")
        || name.contains("bounds_check")
        || name.contains("unwrap_failed")
        || name.contains("unwrap_none")
        || name.contains("unwrap_err")
        || name.contains("expect_failed")
        || name.contains("expect_none")
        || name.contains("expect_err")
        || name.contains("capacity_overflow")
        || name.contains("handle_alloc_error")
        || name.contains("handle_reserve")
        || name.contains("RawVec::grow")
        || name.contains("RawVecInner::grow")
        || name.contains("RawVecInner::reserve")
        || name.contains("RawVecInner::finish_grow")
        || name.contains("reserve_for_push")
        || name.contains("grow_one")
        || name.contains("grow_amortized")
        || name.contains("cold_path")
        || name.contains("core3fmt")
        || name.contains("core::fmt::")
        || name.contains("fmt::Write::")
        || name.contains("io::Write::")
        || name.contains("write_fmt")
        || name.contains("write_str")
        || name.contains("write_char")
        || name.contains("format_args")
        || name.contains("Formatter::")
        || name.contains("DebugStruct")
        || name.contains("DebugTuple")
        || name.contains("DebugList")
        || name.contains("DebugSet")
        || name.contains("DebugMap")
        || name.contains("3fmt5Debug3fmt")
        || name.contains("3fmt7Display3fmt")
        || name.contains("fmt::Debug::fmt")
        || name.contains("fmt::Display::fmt")
        || name.contains("Error>::source")
        || name.contains("Error>::description")
        || name.ends_with("::fmt")
        || name.ends_with("::drop")
        || name.contains("::fmt<")
        || name.contains("::drop<")
        || name.contains("Debug>::fmt")
        || name.contains("Display>::fmt")
        || name.contains("Drop>::drop")
        || name.contains("__front_fmt_")
        || name.contains("__front_drop_glue_")
        || name.contains("__nr_tls_init_")
        || name.contains("__nr_thread_entry_")
}

#[inline]
fn next_succ(body: &Body, bi: usize, edge_idx: u32) -> Option<usize> {
    let &term = body.blocks.raw[bi].insts.last()?;
    match body.insts[term] {
        InstData::Jump { dest } => (edge_idx == 0).then(|| body.block_call(dest).block.index()),
        InstData::Brif { then_dest, else_dest, .. } => match edge_idx {
            0 => Some(body.block_call(then_dest).block.index()),
            1 => Some(body.block_call(else_dest).block.index()),
            _ => None,
        },
        InstData::Invoke { normal, cleanup, .. } => match edge_idx {
            0 => Some(body.block_call(normal).block.index()),
            1 => Some(body.block_call(cleanup).block.index()),
            _ => None,
        },
        InstData::Switch { table, .. } => {
            let jt = &body.jump_tables[table];
            if edge_idx == 0 {
                Some(body.block_call(jt.default).block.index())
            } else {
                jt.cases
                    .get((edge_idx - 1) as usize)
                    .map(|&(_, c)| body.block_call(c).block.index())
            }
        }
        _ => None,
    }
}

#[inline]
fn is_kernel_binary_op(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Bxor
            | BinaryOp::Rotl
            | BinaryOp::Rotr
            | BinaryOp::Ishl
            | BinaryOp::Ushr
            | BinaryOp::Sshr
            | BinaryOp::Imul
            | BinaryOp::Udiv
            | BinaryOp::Sdiv
            | BinaryOp::Urem
            | BinaryOp::Srem
            | BinaryOp::Fadd
            | BinaryOp::Fsub
            | BinaryOp::Fmul
            | BinaryOp::Fdiv
    )
}

#[inline]
fn body_has_kernel_op(body: &Body) -> bool {
    for data in &body.insts {
        match *data {
            InstData::Vector { .. }
            | InstData::VectorShift { .. }
            | InstData::Shuffle { .. }
            | InstData::VectorReduce { .. }
            | InstData::Kernel { .. }
            | InstData::X86 { .. }
            | InstData::Arm { .. } => return true,
            InstData::Binary { op, args } if is_kernel_binary_op(op) || body.values[args[0]].ty == Type::I128 => {
                return true;
            }
            _ => {}
        }
    }
    false
}

#[inline]
fn is_inline_helper_callee(module: &Module, id: FuncId) -> bool {
    let idx = id.index();
    if idx >= module.funcs.len() {
        return false;
    }
    let callee = &module.funcs.raw[idx];
    let Some(cbody) = &callee.body else {
        return false;
    };
    if callee.cold || is_cold_or_glue_symbol(&callee.name) || callee.inline == InlineHint::Never {
        return false;
    }
    callee.inline == InlineHint::Always
        || (callee.inline == InlineHint::Hint && cbody.insts.len() <= 64 && body_has_kernel_op(cbody))
        || (cbody.insts.len() <= 32 && body_has_kernel_op(cbody))
}

#[inline]
fn is_cold_callee(module: &Module, id: FuncId) -> bool {
    let idx = id.index();
    if idx >= module.funcs.len() {
        return false;
    }
    let callee = &module.funcs.raw[idx];
    callee.cold || is_cold_or_glue_symbol(&callee.name)
}

struct LoopClassifyScratch {
    color: Vec<u8>,
    stack: Vec<(u32, u32)>,
    back_edges: Vec<(u32, u32)>,
    pred_head: Vec<u32>,
    pred_val: Vec<u32>,
    pred_next: Vec<u32>,
    in_loop: Vec<u8>,
    is_header: Vec<u8>,
    loop_blocks: Vec<u32>,
    work: Vec<u32>,
}

impl LoopClassifyScratch {
    const fn new() -> LoopClassifyScratch {
        LoopClassifyScratch {
            color: Vec::new(),
            stack: Vec::new(),
            back_edges: Vec::new(),
            pred_head: Vec::new(),
            pred_val: Vec::new(),
            pred_next: Vec::new(),
            in_loop: Vec::new(),
            is_header: Vec::new(),
            loop_blocks: Vec::new(),
            work: Vec::new(),
        }
    }
}

thread_local! {
    static LOOP_SCRATCH: RefCell<LoopClassifyScratch> = const { RefCell::new(LoopClassifyScratch::new()) };
}

fn body_is_hot_straight_line_kernel(body: &Body) -> bool {
    let n = body.insts.len();
    if n == 0 {
        return false;
    }
    let mut kernel_ops = 0u32;
    let mut calls = 0u32;
    let mut has_tailcall = false;
    let mut has_big_switch = false;
    for data in &body.insts {
        match *data {
            InstData::Vector { .. }
            | InstData::VectorShift { .. }
            | InstData::Shuffle { .. }
            | InstData::VectorReduce { .. }
            | InstData::Kernel { .. }
            | InstData::X86 { .. }
            | InstData::Arm { .. } => {
                return true;
            }
            InstData::Binary { op, args } => {
                if is_kernel_binary_op(op) || body.values[args[0]].ty == Type::I128 {
                    kernel_ops += 1;
                }
            }
            InstData::Call { .. } | InstData::Invoke { .. } => {
                calls += 1;
            }
            InstData::TailCall { .. } => {
                has_tailcall = true;
            }
            InstData::Switch { table, .. } if body.jump_tables[table].cases.len() >= 8 => {
                has_big_switch = true;
            }
            _ => {}
        }
    }
    (n >= 24 && kernel_ops >= 16 && calls <= 2) || (has_tailcall && has_big_switch)
}

fn classify_body_with_loops(module: &Module, body: &Body) -> FunctionTier {
    let n_layout = body.layout.len();
    if n_layout == 0 {
        return FunctionTier::Fast;
    }
    for data in &body.insts {
        if matches!(
            *data,
            InstData::Vector { .. }
                | InstData::VectorShift { .. }
                | InstData::VectorReduce { .. }
                | InstData::Kernel { .. }
                | InstData::Shuffle { .. }
                | InstData::X86 { .. }
                | InstData::Arm { .. }
        ) {
            return FunctionTier::Hot;
        }
    }
    let n_blocks = body.blocks.len();
    let entry = body.entry().index();
    LOOP_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        sc.color.clear();
        sc.color.resize(n_blocks, 0);
        sc.stack.clear();
        sc.back_edges.clear();
        sc.pred_head.clear();
        sc.pred_head.resize(n_blocks, u32::MAX);
        sc.pred_val.clear();
        sc.pred_next.clear();

        sc.color[entry] = 1;
        sc.stack.push((entry as u32, 0));
        while let Some((bi_u32, edge_idx)) = sc.stack.last().copied() {
            let bi = bi_u32 as usize;
            if let Some(succ) = next_succ(body, bi, edge_idx) {
                sc.stack.last_mut().expect("non-empty").1 = edge_idx + 1;
                let pidx = sc.pred_val.len() as u32;
                let prev = sc.pred_head[succ];
                sc.pred_val.push(bi_u32);
                sc.pred_next.push(prev);
                sc.pred_head[succ] = pidx;
                match sc.color[succ] {
                    1 => sc.back_edges.push((bi_u32, succ as u32)),
                    0 => {
                        sc.color[succ] = 1;
                        sc.stack.push((succ as u32, 0));
                    }
                    _ => {}
                }
            } else {
                sc.color[bi] = 2;
                sc.stack.pop();
            }
        }

        if sc.back_edges.is_empty() {
            return if body_is_hot_straight_line_kernel(body) {
                FunctionTier::Hot
            } else {
                FunctionTier::Fast
            };
        }

        sc.in_loop.clear();
        sc.in_loop.resize(n_blocks, 0);
        sc.is_header.clear();
        sc.is_header.resize(n_blocks, 0);
        sc.loop_blocks.clear();
        sc.work.clear();

        let mut distinct_headers = 0u32;
        for i in 0..sc.back_edges.len() {
            let head = sc.back_edges[i].1 as usize;
            if sc.is_header[head] == 0 {
                sc.is_header[head] = 1;
                distinct_headers += 1;
            }
        }

        let mut nested_loop = false;
        let mut loop_mark = 1u8;
        for i in 0..sc.back_edges.len() {
            let (tail_u32, head_u32) = sc.back_edges[i];
            let tail = tail_u32 as usize;
            let head = head_u32 as usize;
            if sc.in_loop[head] == 0 {
                sc.loop_blocks.push(head_u32);
            }
            sc.in_loop[head] = loop_mark;
            if tail != head {
                if sc.in_loop[tail] != loop_mark {
                    if sc.in_loop[tail] == 0 {
                        sc.loop_blocks.push(tail_u32);
                    }
                    sc.in_loop[tail] = loop_mark;
                    if sc.is_header[tail] != 0 {
                        nested_loop = true;
                    }
                    sc.work.push(tail_u32);
                }
                while let Some(u_u32) = sc.work.pop() {
                    let mut p = sc.pred_head[u_u32 as usize];
                    while p != u32::MAX {
                        let pr = sc.pred_val[p as usize];
                        let pri = pr as usize;
                        if pri != head && sc.in_loop[pri] != loop_mark {
                            if sc.in_loop[pri] == 0 {
                                sc.loop_blocks.push(pr);
                            }
                            sc.in_loop[pri] = loop_mark;
                            if sc.is_header[pri] != 0 {
                                nested_loop = true;
                            }
                            sc.work.push(pr);
                        }
                        p = sc.pred_next[p as usize];
                    }
                }
            }
            loop_mark = if loop_mark == 254 { 1 } else { loop_mark + 1 };
        }

        let mut loop_insts = 0u32;
        let mut loop_compute = 0u32;
        let mut loop_kernel_ops = 0u32;
        let mut loop_mem = 0u32;
        let mut loop_inline_calls = 0u32;
        let mut loop_opaque_calls = 0u32;
        let mut loop_cold_calls = 0u32;
        let mut loop_dispatch = false;
        let mut loop_tailcall = false;

        for &bi_u32 in &sc.loop_blocks {
            let blk = &body.blocks.raw[bi_u32 as usize];
            if blk.cold || blk.catch {
                continue;
            }
            loop_insts += blk.insts.len() as u32;
            for &inst in &blk.insts {
                match body.insts[inst] {
                    InstData::Binary { op, args } => {
                        loop_compute += 1;
                        if is_kernel_binary_op(op) || body.values[args[0]].ty == Type::I128 {
                            loop_kernel_ops += 1;
                        }
                    }
                    InstData::Unary { .. } | InstData::Overflow { .. } | InstData::Select { .. } => {
                        loop_compute += 1;
                    }
                    InstData::Load { .. }
                    | InstData::Store { .. }
                    | InstData::AtomicLoad { .. }
                    | InstData::AtomicStore { .. }
                    | InstData::AtomicRmw { .. }
                    | InstData::AtomicCas { .. }
                    | InstData::Memcpy { .. }
                    | InstData::Memset { .. }
                    | InstData::Memmove { .. } => {
                        loop_mem += 1;
                    }
                    InstData::Switch { table, .. } if body.jump_tables[table].cases.len() >= 8 => {
                        loop_dispatch = true;
                    }
                    InstData::TailCall { .. } => {
                        loop_tailcall = true;
                    }
                    InstData::Call { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                        Callee::Direct(id) => {
                            if is_cold_callee(module, id) {
                                loop_cold_calls += 1;
                            } else if is_inline_helper_callee(module, id) {
                                loop_inline_calls += 1;
                            } else {
                                loop_opaque_calls += 1;
                            }
                        }
                        Callee::Indirect(_) => {
                            loop_opaque_calls += 1;
                        }
                    },
                    _ => {}
                }
            }
        }

        let fn_insts = body.insts.len();
        if loop_tailcall {
            return FunctionTier::Hot;
        }
        if loop_dispatch {
            if fn_insts <= 3000
                && loop_insts <= 1000
                && loop_opaque_calls <= 4
                && (loop_opaque_calls <= 1 || loop_compute + loop_mem >= 5 * loop_opaque_calls)
            {
                return FunctionTier::Hot;
            }
            if fn_insts <= 2000 && loop_insts <= 700 && loop_opaque_calls <= 8 {
                return FunctionTier::Warm;
            }
            return FunctionTier::Fast;
        }
        if loop_cold_calls > 0 && loop_opaque_calls == 0 && loop_inline_calls == 0 && loop_kernel_ops == 0 && loop_compute <= 2 {
            return FunctionTier::Fast;
        }
        if loop_opaque_calls == 0 {
            if fn_insts <= 2000
                && ((loop_kernel_ops >= 3 && loop_insts <= 300)
                    || (loop_kernel_ops >= 2 && loop_insts <= 80)
                    || (nested_loop && (loop_compute >= 2 || loop_mem >= 2))
                    || (loop_inline_calls >= 1 && loop_insts <= 180 && (loop_compute >= 1 || loop_kernel_ops >= 1 || loop_mem >= 1)))
            {
                return FunctionTier::Hot;
            }
            if fn_insts <= 6000 && (loop_kernel_ops >= 16 || (nested_loop && loop_kernel_ops >= 6)) {
                return FunctionTier::Hot;
            }
            if fn_insts <= 1600 && (loop_inline_calls >= 1 || loop_kernel_ops >= 1 || loop_compute >= 2 || loop_mem >= 3) {
                return FunctionTier::Warm;
            }
            return FunctionTier::Fast;
        }
        if nested_loop && fn_insts <= 1000 && loop_insts <= 300 && loop_opaque_calls <= 1 && loop_kernel_ops >= 3 {
            return FunctionTier::Hot;
        }
        if fn_insts <= 1200
            && loop_insts <= 320
            && loop_opaque_calls <= 2
            && ((loop_compute + loop_mem >= 5 * loop_opaque_calls && (loop_kernel_ops >= 2 || loop_compute >= 6))
                || (nested_loop && distinct_headers >= 2 && loop_compute >= 4))
        {
            return FunctionTier::Warm;
        }
        FunctionTier::Fast
    })
}

#[inline]
pub fn classify_function_tier(module: &Module, func: FuncId) -> FunctionTier {
    let f = module.func(func);
    let Some(body) = &f.body else {
        return FunctionTier::Fast;
    };
    if f.cold || is_cold_or_glue_symbol(&f.name) {
        return FunctionTier::Fast;
    }
    if f.sig.params.iter().any(|p| p.ty == Type::V128) || f.sig.returns.iter().any(|r| r.ty == Type::V128) {
        return FunctionTier::Hot;
    }
    classify_body_with_loops(module, body)
}

pub fn classify_module_tiers(module: &Module) -> Vec<FunctionTier> {
    let count = module.funcs.len();
    let mut tiers = vec![FunctionTier::Fast; count];
    let mut initial_hot: Vec<usize> = Vec::new();
    for index in 0..count {
        if module.funcs.raw[index].body.is_none() {
            continue;
        }
        let tier = classify_function_tier(module, FuncId::new(index));
        tiers[index] = tier;
        if tier == FunctionTier::Hot {
            initial_hot.push(index);
        }
    }
    for caller_idx in initial_hot {
        let Some(body) = &module.funcs.raw[caller_idx].body else {
            continue;
        };
        for inst in &body.insts {
            let target = match *inst {
                InstData::Call {
                    callee: Callee::Direct(id),
                    ..
                }
                | InstData::TailCall {
                    callee: Callee::Direct(id),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Direct(id),
                    ..
                } => id.index(),
                _ => continue,
            };
            if target >= count || tiers[target] == FunctionTier::Hot {
                continue;
            }
            let callee = &module.funcs.raw[target];
            let Some(cbody) = &callee.body else {
                continue;
            };
            if callee.cold || is_cold_or_glue_symbol(&callee.name) {
                continue;
            }
            let promote = callee.inline == InlineHint::Always || (callee.inline == InlineHint::Hint && cbody.insts.len() <= 48);
            if promote {
                tiers[target] = FunctionTier::Hot;
            }
        }
    }
    tiers
}

pub fn summarize_tiers(module: &Module, tiers: &[FunctionTier]) -> AutoTierSummary {
    let mut summary = AutoTierSummary::default();
    for (func, &tier) in module.funcs.iter().zip(tiers.iter()) {
        if func.body.is_none() {
            continue;
        }
        match tier {
            FunctionTier::Fast => summary.fast_funcs += 1,
            FunctionTier::Warm => summary.warm_funcs += 1,
            FunctionTier::Hot => summary.hot_funcs += 1,
        }
    }
    summary
}

struct HotOptScratch {
    serial: u32,
    func_stamp: Vec<u32>,
    func_to_mini: Vec<u32>,
    data_stamp: Vec<u32>,
    data_to_mini: Vec<u32>,
    sig_stamp: Vec<u32>,
    sig_to_mini: Vec<u32>,
    helper_stamp: Vec<u32>,
    mini_to_orig_func: Vec<u32>,
    mini_to_orig_data: Vec<u32>,
    mini_to_orig_sig: Vec<u32>,
    helpers: Vec<usize>,
}

impl HotOptScratch {
    const fn new() -> HotOptScratch {
        HotOptScratch {
            serial: 0,
            func_stamp: Vec::new(),
            func_to_mini: Vec::new(),
            data_stamp: Vec::new(),
            data_to_mini: Vec::new(),
            sig_stamp: Vec::new(),
            sig_to_mini: Vec::new(),
            helper_stamp: Vec::new(),
            mini_to_orig_func: Vec::new(),
            mini_to_orig_data: Vec::new(),
            mini_to_orig_sig: Vec::new(),
            helpers: Vec::new(),
        }
    }

    fn reset(&mut self, n_funcs: usize, n_datas: usize, n_sigs: usize) -> u32 {
        if self.func_stamp.len() < n_funcs {
            self.func_stamp.resize(n_funcs, 0);
            self.func_to_mini.resize(n_funcs, 0);
            self.helper_stamp.resize(n_funcs, 0);
        }
        if self.data_stamp.len() < n_datas {
            self.data_stamp.resize(n_datas, 0);
            self.data_to_mini.resize(n_datas, 0);
        }
        if self.sig_stamp.len() < n_sigs {
            self.sig_stamp.resize(n_sigs, 0);
            self.sig_to_mini.resize(n_sigs, 0);
        }
        self.serial = self.serial.wrapping_add(1);
        if self.serial == 0 {
            self.func_stamp.fill(0);
            self.data_stamp.fill(0);
            self.sig_stamp.fill(0);
            self.helper_stamp.fill(0);
            self.serial = 1;
        }
        self.mini_to_orig_func.clear();
        self.mini_to_orig_data.clear();
        self.mini_to_orig_sig.clear();
        self.helpers.clear();
        self.serial
    }
}

thread_local! {
    static HOT_OPT_SCRATCH: RefCell<HotOptScratch> = const { RefCell::new(HotOptScratch::new()) };
    static WARM_NOALIAS: RefCell<Vec<Option<u32>>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn optimize_warm_function_isolated(module: &Module, orig_idx: usize) -> Body {
    let mut body = module.funcs.raw[orig_idx].body.as_ref().expect("warm body").clone();
    WARM_NOALIAS.with(|cell| {
        let mut noalias = cell.borrow_mut();
        nanorust_opt::noalias_params_into(module, FuncId::new(orig_idx), &mut noalias);
        nanorust_opt::run_function_pass(module, &mut body, nanorust_opt::Pass::Fold, &noalias);
        nanorust_opt::run_function_pass(module, &mut body, nanorust_opt::Pass::Sroa, &noalias);
        nanorust_opt::run_function_pass(module, &mut body, nanorust_opt::Pass::Cfg, &noalias);
    });
    body.resolve_aliases();
    body
}

fn clone_const_data_for_mini(data: &Data) -> Data {
    let init = if !data.mutable && !data.tls {
        match &data.init {
            Some(DataInit::Bytes { bytes, relocs }) if relocs.is_empty() && bytes.len() <= MAX_CONST_DATA_CLONE_BYTES => {
                Some(DataInit::Bytes {
                    bytes: bytes.clone(),
                    relocs: Vec::new(),
                })
            }
            Some(DataInit::Zeros(n)) => Some(DataInit::Zeros(*n)),
            _ => None,
        }
    } else {
        None
    };
    let linkage = if init.is_some() { data.linkage } else { Linkage::Import };
    Data {
        name: data.name.clone(),
        linkage,
        visibility: data.visibility,
        align: data.align,
        mutable: data.mutable,
        tls: data.tls,
        section: data.section.clone(),
        init,
    }
}

pub(crate) fn optimize_hot_function_isolated(
    module: &Module,
    tiers: &[FunctionTier],
    orig_idx: usize,
    verify: bool,
) -> Result<Body, VerifyError> {
    HOT_OPT_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let n_funcs = module.funcs.len();
        let n_datas = module.datas.len();
        let n_sigs = module.sigs.len();
        let serial = sc.reset(n_funcs, n_datas, n_sigs);

        sc.helper_stamp[orig_idx] = serial;
        sc.helpers.push(orig_idx);

        let mut scan_pos = 0usize;
        let mut helper_insts = 0usize;
        while scan_pos < sc.helpers.len() && sc.helpers.len() <= MAX_INLINE_HELPERS {
            let cur_idx = sc.helpers[scan_pos];
            scan_pos += 1;
            let Some(body) = &module.funcs.raw[cur_idx].body else {
                continue;
            };
            for inst in &body.insts {
                let target = match *inst {
                    InstData::Call {
                        callee: Callee::Direct(id),
                        ..
                    }
                    | InstData::TailCall {
                        callee: Callee::Direct(id),
                        ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(id),
                        ..
                    } => id.index(),
                    _ => continue,
                };
                if target >= n_funcs || sc.helper_stamp[target] == serial {
                    continue;
                }
                let callee = &module.funcs.raw[target];
                let Some(cbody) = &callee.body else {
                    continue;
                };
                if callee.cold || is_cold_or_glue_symbol(&callee.name) || callee.inline == InlineHint::Never {
                    continue;
                }
                let clen = cbody.insts.len();
                let eligible = callee.inline == InlineHint::Always
                    || (callee.inline == InlineHint::Hint && clen <= 64)
                    || (tiers.get(target).copied() == Some(FunctionTier::Hot) && clen <= 128);
                if eligible && helper_insts + clen <= MAX_INLINE_HELPER_TOTAL_INSTS {
                    sc.helper_stamp[target] = serial;
                    sc.helpers.push(target);
                    helper_insts += clen;
                    if sc.helpers.len() > MAX_INLINE_HELPERS {
                        break;
                    }
                }
            }
        }

        let mut mini_funcs: Vec<Function> = Vec::with_capacity(sc.helpers.len() + 16);
        let mut mini_datas: Vec<Data> = Vec::new();
        let mut mini_sigs: Vec<Signature> = Vec::new();

        for i in 0..sc.helpers.len() {
            let fi = sc.helpers[i];
            let mini_id = mini_funcs.len() as u32;
            sc.func_stamp[fi] = serial;
            sc.func_to_mini[fi] = mini_id;
            sc.mini_to_orig_func.push(fi as u32);
            let mut cloned = module.funcs.raw[fi].clone();
            cloned.linkage = Linkage::Export;
            mini_funcs.push(cloned);
        }

        let defined_count = mini_funcs.len();
        for mi in 0..defined_count {
            let mut body = mini_funcs[mi].body.take().expect("defined mini body");
            for inst in &mut body.insts {
                match inst {
                    InstData::FuncAddr { func } => {
                        let fi = func.index();
                        let mapped = if sc.func_stamp[fi] == serial {
                            sc.func_to_mini[fi]
                        } else {
                            let id = mini_funcs.len() as u32;
                            sc.func_stamp[fi] = serial;
                            sc.func_to_mini[fi] = id;
                            sc.mini_to_orig_func.push(fi as u32);
                            let f = &module.funcs.raw[fi];
                            mini_funcs.push(Function {
                                name: f.name.clone(),
                                linkage: Linkage::Import,
                                visibility: f.visibility,
                                sig: f.sig.clone(),
                                body: None,
                                cold: f.cold,
                                inline: f.inline,
                                target_features: f.target_features,
                            });
                            id
                        };
                        *func = FuncId::new(mapped as usize);
                    }
                    InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                        Callee::Direct(func) => {
                            let fi = func.index();
                            let mapped = if sc.func_stamp[fi] == serial {
                                sc.func_to_mini[fi]
                            } else {
                                let id = mini_funcs.len() as u32;
                                sc.func_stamp[fi] = serial;
                                sc.func_to_mini[fi] = id;
                                sc.mini_to_orig_func.push(fi as u32);
                                let f = &module.funcs.raw[fi];
                                mini_funcs.push(Function {
                                    name: f.name.clone(),
                                    linkage: Linkage::Import,
                                    visibility: f.visibility,
                                    sig: f.sig.clone(),
                                    body: None,
                                    cold: f.cold,
                                    inline: f.inline,
                                    target_features: f.target_features,
                                });
                                id
                            };
                            *func = FuncId::new(mapped as usize);
                        }
                        Callee::Indirect(sig) => {
                            let si = sig.index();
                            let mapped = if sc.sig_stamp[si] == serial {
                                sc.sig_to_mini[si]
                            } else {
                                let id = mini_sigs.len() as u32;
                                sc.sig_stamp[si] = serial;
                                sc.sig_to_mini[si] = id;
                                sc.mini_to_orig_sig.push(si as u32);
                                mini_sigs.push(module.sigs.raw[si].clone());
                                id
                            };
                            *sig = SigId::new(mapped as usize);
                        }
                    },
                    InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                        let di = data.index();
                        let mapped = if sc.data_stamp[di] == serial {
                            sc.data_to_mini[di]
                        } else {
                            let id = mini_datas.len() as u32;
                            sc.data_stamp[di] = serial;
                            sc.data_to_mini[di] = id;
                            sc.mini_to_orig_data.push(di as u32);
                            mini_datas.push(clone_const_data_for_mini(&module.datas.raw[di]));
                            id
                        };
                        *data = DataId::new(mapped as usize);
                    }
                    _ => {}
                }
            }
            mini_funcs[mi].body = Some(body);
        }

        let mut mini = Module {
            sigs: IndexVec::from_raw(mini_sigs),
            funcs: IndexVec::from_raw(mini_funcs),
            datas: IndexVec::from_raw(mini_datas),
        };
        nanorust_opt::optimize_with_profile(&mut mini, nanorust_opt::OptProfile::Speed);
        if verify {
            verify_module(&mini)?;
        }

        let mut opt_body = mini.funcs[FuncId::new(0)].body.take().expect("root hot body");
        for inst in &mut opt_body.insts {
            match inst {
                InstData::FuncAddr { func } => {
                    *func = FuncId::new(sc.mini_to_orig_func[func.index()] as usize);
                }
                InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                    Callee::Direct(func) => {
                        *func = FuncId::new(sc.mini_to_orig_func[func.index()] as usize);
                    }
                    Callee::Indirect(sig) => {
                        *sig = SigId::new(sc.mini_to_orig_sig[sig.index()] as usize);
                    }
                },
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                    *data = DataId::new(sc.mini_to_orig_data[data.index()] as usize);
                }
                _ => {}
            }
        }
        Ok(opt_body)
    })
}

pub(crate) fn build_hot_codegen_module(module: &Module, mut hot_bodies: Vec<Option<Body>>) -> Module {
    let mut funcs = IndexVec::with_capacity(module.funcs.len());
    for (idx, func) in module.funcs.iter().enumerate() {
        let body = hot_bodies.get_mut(idx).and_then(Option::take);
        funcs.push(Function {
            name: func.name.clone(),
            linkage: func.linkage,
            visibility: func.visibility,
            sig: func.sig.clone(),
            body,
            cold: func.cold,
            inline: func.inline,
            target_features: func.target_features,
        });
    }
    let mut datas = IndexVec::with_capacity(module.datas.len());
    for data in &module.datas {
        let init = data.init.as_ref().map(|_| DataInit::Zeros(0));
        datas.push(Data {
            name: data.name.clone(),
            linkage: data.linkage,
            visibility: data.visibility,
            align: data.align,
            mutable: data.mutable,
            tls: data.tls,
            section: data.section.clone(),
            init,
        });
    }
    Module {
        sigs: module.sigs.clone(),
        funcs,
        datas,
    }
}
