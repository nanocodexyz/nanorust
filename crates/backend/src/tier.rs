use nanorust_ir::{BinaryOp, Body, Callee, DataId, DataInit, FuncId, Function, InlineHint, InstData, Linkage, Module, SymbolRef, Type};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum FunctionTier {
    Fast = 0,
    Hot = 1,
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct AutoTierSummary {
    pub fast_funcs: usize,
    pub hot_funcs: usize,
}

#[inline]
pub fn is_cold_or_glue_symbol(name: &str) -> bool {
    name == "_Unwind_Resume"
        || name == "abort"
        || name == "rust_panic"
        || name.contains("drop_in_place")
        || name.contains("drop_glue")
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
        || name.contains("unwrap_failed")
        || name.contains("expect_failed")
        || name.contains("capacity_overflow")
        || name.contains("handle_alloc_error")
        || name.contains("core3fmt")
        || name.contains("core::fmt::")
        || name.contains("3fmt5Debug3fmt")
        || name.contains("3fmt7Display3fmt")
        || name.contains("fmt::Debug::fmt")
        || name.contains("fmt::Display::fmt")
        || name.ends_with("::fmt")
        || name.ends_with("::drop")
        || name.contains("Debug>::fmt")
        || name.contains("Display>::fmt")
        || name.contains("Drop>::drop")
        || name.contains("__front_fmt_")
        || name.contains("__front_drop_glue_")
}

#[inline]
fn next_succ(body: &Body, bi: usize, edge_idx: u32) -> Option<usize> {
    let &term = body.blocks[bi].insts.last()?;
    match body.insts[term.index()] {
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
            let jt = &body.jump_tables[table.index()];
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
fn body_has_back_edge(body: &Body) -> bool {
    let n_layout = body.layout.len();
    if n_layout == 0 {
        return false;
    }
    let entry = body.entry().index();
    if n_layout == 1 {
        let mut e = 0u32;
        while let Some(s) = next_succ(body, entry, e) {
            if s == entry {
                return true;
            }
            e += 1;
        }
        return false;
    }
    let n_blocks = body.blocks.len();
    if n_blocks <= 128 {
        let mut color = [0u8; 128];
        let mut stack = [(0u16, 0u32); 128];
        let mut top = 1usize;
        color[entry] = 1;
        stack[0] = (entry as u16, 0);
        while top > 0 {
            let (bi_u16, edge_idx) = stack[top - 1];
            let bi = bi_u16 as usize;
            if let Some(succ) = next_succ(body, bi, edge_idx) {
                stack[top - 1].1 = edge_idx + 1;
                match color[succ] {
                    1 => return true,
                    0 => {
                        color[succ] = 1;
                        stack[top] = (succ as u16, 0);
                        top += 1;
                    }
                    _ => {}
                }
            } else {
                color[bi] = 2;
                top -= 1;
            }
        }
        false
    } else {
        let mut color = vec![0u8; n_blocks];
        let mut stack: Vec<(u32, u32)> = Vec::with_capacity(64);
        color[entry] = 1;
        stack.push((entry as u32, 0));
        while let Some((bi_u32, edge_idx)) = stack.last().copied() {
            let bi = bi_u32 as usize;
            if let Some(succ) = next_succ(body, bi, edge_idx) {
                stack.last_mut().expect("non-empty").1 = edge_idx + 1;
                match color[succ] {
                    1 => return true,
                    0 => {
                        color[succ] = 1;
                        stack.push((succ as u32, 0));
                    }
                    _ => {}
                }
            } else {
                color[bi] = 2;
                stack.pop();
            }
        }
        false
    }
}

#[inline]
fn body_is_hot_kernel_or_simd(body: &Body) -> bool {
    let insts = body.insts.as_slice();
    let n = insts.len();
    if n == 0 {
        return false;
    }
    let mut kernel_ops = 0u32;
    let mut calls = 0u32;
    let mut has_tailcall = false;
    let mut has_big_switch = false;
    for data in insts {
        match *data {
            InstData::Vector { .. } | InstData::VectorShift { .. } | InstData::Shuffle { .. } | InstData::X86 { .. } => return true,
            InstData::Binary { op, args } => {
                let is_kernel = matches!(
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
                        | BinaryOp::Fadd
                        | BinaryOp::Fsub
                        | BinaryOp::Fmul
                        | BinaryOp::Fdiv
                ) || body.values[args[0].index()].ty == Type::I128;
                if is_kernel {
                    kernel_ops += 1;
                }
            }
            InstData::Call { .. } | InstData::Invoke { .. } => {
                calls += 1;
            }
            InstData::TailCall { .. } => {
                has_tailcall = true;
            }
            InstData::Switch { table, .. } if body.jump_tables[table.index()].cases.len() >= 8 => {
                has_big_switch = true;
            }
            _ => {}
        }
    }
    (n >= 24 && kernel_ops >= 16 && calls <= 2) || (has_tailcall && has_big_switch)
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
    if body_has_back_edge(body) {
        return FunctionTier::Hot;
    }
    if body_is_hot_kernel_or_simd(body) {
        return FunctionTier::Hot;
    }
    FunctionTier::Fast
}

pub fn classify_module_tiers(module: &Module) -> Vec<FunctionTier> {
    let count = module.funcs.len();
    let mut tiers = vec![FunctionTier::Fast; count];
    let mut initial_hot: Vec<usize> = Vec::new();
    for index in 0..count {
        if module.funcs[index].body.is_none() {
            continue;
        }
        let tier = classify_function_tier(module, FuncId::new(index));
        tiers[index] = tier;
        if tier == FunctionTier::Hot {
            initial_hot.push(index);
        }
    }
    for caller_idx in initial_hot {
        let Some(body) = &module.funcs[caller_idx].body else {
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
            let callee = &module.funcs[target];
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
            FunctionTier::Hot => summary.hot_funcs += 1,
        }
    }
    summary
}

pub(crate) fn build_hot_sub_module(module: &Module, tiers: &[FunctionTier]) -> Module {
    let func_count = module.funcs.len();
    let data_count = module.datas.len();
    let mut used_datas = vec![false; data_count];
    let mut data_queue: Vec<usize> = Vec::new();
    let mut funcs: Vec<Function> = Vec::with_capacity(func_count);
    for (idx, func) in module.funcs.iter().enumerate() {
        let is_hot = tiers.get(idx).copied() == Some(FunctionTier::Hot) && func.body.is_some();
        if is_hot {
            let body = func.body.as_ref().expect("checked hot body");
            for inst in &body.insts {
                match *inst {
                    InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                        let di = data.index();
                        if di < data_count && !used_datas[di] {
                            used_datas[di] = true;
                            data_queue.push(di);
                        }
                    }
                    _ => {}
                }
            }
            let mut cloned = func.clone();
            if cloned.linkage == Linkage::Local {
                cloned.linkage = Linkage::Export;
            }
            funcs.push(cloned);
        } else {
            funcs.push(Function {
                name: func.name.clone(),
                linkage: Linkage::Import,
                visibility: func.visibility,
                sig: func.sig.clone(),
                body: None,
                cold: func.cold,
                inline: func.inline,
                target_features: func.target_features,
            });
        }
    }
    while let Some(di) = data_queue.pop() {
        let data = &module.datas[di];
        match &data.init {
            Some(DataInit::Alias(target)) => {
                let ti = target.index();
                if ti < data_count && !used_datas[ti] {
                    used_datas[ti] = true;
                    data_queue.push(ti);
                }
            }
            Some(DataInit::Bytes { relocs, .. }) => {
                for reloc in relocs {
                    if let SymbolRef::Data(d) = reloc.target {
                        let ti = d.index();
                        if ti < data_count && !used_datas[ti] {
                            used_datas[ti] = true;
                            data_queue.push(ti);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let mut datas = Vec::with_capacity(data_count);
    for (idx, data) in module.datas.iter().enumerate() {
        if used_datas[idx] {
            datas.push(data.clone());
        } else {
            datas.push(nanorust_ir::Data {
                name: data.name.clone(),
                linkage: Linkage::Import,
                visibility: data.visibility,
                align: data.align,
                mutable: data.mutable,
                tls: data.tls,
                section: data.section.clone(),
                init: None,
            });
        }
    }
    let _ = DataId::new(0);
    Module {
        sigs: module.sigs.clone(),
        funcs,
        datas,
    }
}
