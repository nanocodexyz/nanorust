use nanorust_index::{DenseBitSet, GrowableBitSet, IndexSlice, IndexVec};
use nanorust_ir::{
    Block, BlockCall, Body, Callee, FuncId, Inst, InstData, JumpTable, Linkage, Module, ParamKind, StackSlot, Value, ValueDef,
};
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeMap;

pub const INLINE_COST_MAX: u32 = 60;
pub const INLINE_HINT_COST_MAX: u32 = 150;
pub const INLINE_ALWAYS_COST_MAX: u32 = 4_000;
pub const INLINE_SITE_COST_FACTOR: u32 = 2;
pub const INLINE_SLOT_ARG_BONUS: u32 = 16;
pub const INLINE_SRET_SLOT_BONUS: u32 = 48;
pub const INLINE_CONST_ARG_BONUS: u32 = 8;
pub const INLINE_FUNC_ARG_BONUS: u32 = 32;
pub const INLINE_SINGLE_SITE_COST_MAX: u32 = 260;
pub const INLINE_SINGLE_SITE_SLOT_COST_MAX: u32 = 380;
pub const INLINE_SINGLE_SITE_LOOP_COST_MAX: u32 = 520;
pub const INLINE_SINGLE_SITE_LOOP_SLOT_COST_MAX: u32 = 760;
pub const INLINE_MULTI_SITE_INSTS_MAX: usize = 96;
pub const INLINE_MULTI_SITE_HINT_INSTS_MAX: usize = 220;
pub const INLINE_INVOKE_CALL_PENALTY: u32 = 14;
pub const INLINE_SCC_COST_MAX: u32 = 80;
pub const INLINE_SCC_LOOP_COST_MAX: u32 = 160;
pub const INLINE_SCC_MEMBERS_MAX: usize = 16;
pub const INLINE_SCC_SITES_MAX: usize = 4;
pub const INLINE_COLD_INSTS_MAX: usize = 4;
pub const INLINE_COLD_BLOCK_COST_MAX: u32 = 2;
pub const INLINE_PRUNED_SITE_COST_MAX: u32 = 32;
pub const CALLER_INSTS_MAX: usize = 3_000;
pub const CALLER_ALWAYS_INSTS_MAX: usize = 10_000;
pub const CALLER_GROWTH_FACTOR: usize = 3;
pub const CALLER_GROWTH_SLACK: usize = 500;
pub const INLINE_SPECIALIZE_INSTS_MAX: usize = 256;
pub const INLINE_SPECIALIZE_ROUNDS: usize = 2;
pub const INLINE_SPECIALIZED_COST_MAX: u32 = 48;

fn inst_cost(body: &Body, inst: Inst) -> u32 {
    match body.insts[inst] {
        InstData::Iconst { .. } | InstData::Fconst { .. } | InstData::StackAddr { .. } | InstData::Jump { .. } => 0,
        InstData::Call { args, .. } | InstData::TailCall { args, .. } | InstData::Invoke { args, .. } => 3 + args.len() as u32 / 2,
        InstData::Switch { table, .. } => 1 + (body.jump_tables[table].cases.len() as u32) / 2,
        InstData::Memcpy { .. } | InstData::Memmove { .. } => 3,
        InstData::Kernel { kernel, .. } => kernel.info().cost(),
        InstData::Return { .. } => 0,
        _ => 1,
    }
}

fn is_cold_block(body: &Body, block: Block) -> bool {
    if body.blocks[block].cold {
        return true;
    }
    matches!(
        body.terminator(block).map(|inst| body.insts[inst]),
        Some(InstData::Trap | InstData::Unreachable)
    )
}

fn block_cost(body: &Body, block: Block) -> u32 {
    let raw = body.blocks[block]
        .insts
        .iter()
        .fold(0u32, |total, inst| total.saturating_add(inst_cost(body, *inst)));
    if is_cold_block(body, block) {
        let insts = &body.blocks[block].insts;
        if insts.len() == 1 && matches!(body.insts[insts[0]], InstData::Trap | InstData::Unreachable) {
            0
        } else if raw <= 5 {
            raw.min(INLINE_COLD_BLOCK_COST_MAX)
        } else {
            raw
        }
    } else {
        raw
    }
}

pub fn cost(body: &Body) -> u32 {
    let insts = body
        .layout
        .iter()
        .fold(0u32, |total, block| total.saturating_add(block_cost(body, *block)));
    let sb = slot_bytes(body);
    let slot_pen = if sb > 64 { (sb - 64) / 16 } else { 0 };
    insts.saturating_add(slot_pen)
}

fn site_cost(callee: &Body, caller: &Body, args: &[Value]) -> u32 {
    let entry = callee.entry();
    let known: Vec<Option<u128>> = args.iter().map(|arg| crate::util::iconst_of(caller, *arg)).collect();
    let const_args = known.iter().filter(|k| k.is_some()).count() as u32;
    let slot_args = args
        .iter()
        .filter(|arg| matches!(crate::alias::root_of(caller, **arg, 0).0, crate::alias::Root::Slot(_)))
        .count() as u32;
    let func_args = args
        .iter()
        .filter(|arg| {
            matches!(
                crate::util::def_data(caller, **arg),
                Some(InstData::FuncAddr { .. } | InstData::DataAddr { .. })
            )
        })
        .count() as u32;
    let lookup = |value: Value| -> Option<u128> {
        match callee.values[value].def {
            ValueDef::Param(block, index) if block == entry => known.get(index as usize).copied().flatten(),
            _ => crate::util::iconst_of(callee, value),
        }
    };
    let eval_inner = |value: Value| -> Option<u128> {
        lookup(value).or_else(|| match crate::util::def_data(callee, value) {
            Some(InstData::Cast { op, to, arg }) => {
                let v = lookup(arg)?;
                let from = callee.value_type(arg);
                match op {
                    nanorust_ir::CastOp::Zext => Some(v & from.mask()),
                    nanorust_ir::CastOp::Trunc => Some(v & to.mask()),
                    _ => None,
                }
            }
            Some(InstData::Binary { op, args }) => {
                let (a, b) = (lookup(args[0])?, lookup(args[1])?);
                let mask = callee.value_type(args[0]).mask();
                match op {
                    nanorust_ir::BinaryOp::Iadd => Some(a.wrapping_add(b) & mask),
                    nanorust_ir::BinaryOp::Isub => Some(a.wrapping_sub(b) & mask),
                    nanorust_ir::BinaryOp::Band => Some((a & b) & mask),
                    nanorust_ir::BinaryOp::Bor => Some((a | b) & mask),
                    nanorust_ir::BinaryOp::Bxor => Some((a ^ b) & mask),
                    _ => None,
                }
            }
            _ => None,
        })
    };
    let eval = |value: Value| -> Option<u128> {
        eval_inner(value).or_else(|| match crate::util::def_data(callee, value) {
            Some(InstData::Icmp { cond, args }) => {
                let (a, b) = (eval_inner(args[0])?, eval_inner(args[1])?);
                Some(u128::from(crate::fold::eval_icmp(callee.value_type(args[0]), cond, a, b)))
            }
            Some(InstData::Select { args }) => {
                let c = eval_inner(args[0])?;
                if c != 0 { eval_inner(args[1]) } else { eval_inner(args[2]) }
            }
            _ => None,
        })
    };
    let mut seen = DenseBitSet::new_empty(callee.blocks.len());
    let mut work: Vec<Block> = vec![entry];
    seen.insert(entry);
    let mut total: u32 = 0;
    while let Some(block) = work.pop() {
        total = total.saturating_add(block_cost(callee, block));
        let Some(term) = callee.terminator(block) else { continue };
        let mut push = |call: BlockCall| {
            let target = callee.block_calls[call].block;
            if seen.insert(target) {
                work.push(target);
            }
        };
        match callee.insts[term] {
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => match eval(cond) {
                Some(imm) => push(if imm != 0 { then_dest } else { else_dest }),
                None => {
                    push(then_dest);
                    push(else_dest);
                }
            },
            InstData::Switch { arg, table } => {
                let data = &callee.jump_tables[table];
                match lookup(arg) {
                    Some(key) => push(match data.cases.binary_search_by_key(&key, |case| case.0) {
                        Ok(index) => data.cases[index].1,
                        Err(_) => data.default,
                    }),
                    None => {
                        for case in &data.cases {
                            push(case.1);
                        }
                        push(data.default);
                    }
                }
            }
            _ => crate::cfg::for_each_successor(callee, term, &mut push),
        }
    }
    let bonus = INLINE_SLOT_ARG_BONUS
        .saturating_mul(slot_args)
        .saturating_add(INLINE_CONST_ARG_BONUS.saturating_mul(const_args))
        .saturating_add(INLINE_FUNC_ARG_BONUS.saturating_mul(func_args))
        .min(total / 2);
    total.saturating_sub(bonus)
}

fn specialized_cost(module: &Module, callee: &Body, caller: &Body, args: &[Value]) -> u32 {
    let mut body = callee.clone();
    let entry = body.entry();
    let params = body.block_params(entry).to_vec();
    let mut repl = crate::util::Repl::new(&body);
    let mut consts: Vec<Inst> = Vec::new();
    for (&param, &arg) in params.iter().zip(args) {
        let Some(imm) = crate::util::iconst_of(caller, arg) else { continue };
        let ty = body.value_type(param);
        let inst = body.make_inst(InstData::Iconst { ty, imm }, &[ty]);
        repl.set(param, body.inst_results(inst)[0]);
        consts.push(inst);
    }
    for block in body.layout.clone() {
        for index in 0..body.blocks[block].insts.len() {
            let inst = body.blocks[block].insts[index];
            repl.rewrite_inst(&mut body, inst);
        }
    }
    body.blocks[entry].insts.splice(0..0, consts);
    crate::run_function_pass(module, &mut body, crate::Pass::Fold, &[]);
    crate::run_function_pass(module, &mut body, crate::Pass::Cfg, &[]);
    if crate::unroll::run_full(&mut body, crate::unroll::EARLY_UNROLLED_INSTS_MAX) {
        for _ in 0..INLINE_SPECIALIZE_ROUNDS {
            let changed = crate::run_function_pass(module, &mut body, crate::Pass::Fold, &[])
                | crate::run_function_pass(module, &mut body, crate::Pass::Sroa, &[])
                | crate::run_function_pass(module, &mut body, crate::Pass::Cond, &[])
                | crate::run_function_pass(module, &mut body, crate::Pass::Cfg, &[])
                | crate::run_function_pass(module, &mut body, crate::Pass::Dce, &[]);
            if !changed {
                break;
            }
        }
    }
    cost(&body)
}

pub fn resume_func(module: &Module) -> Option<FuncId> {
    module
        .funcs
        .iter_enumerated()
        .find(|(_, function)| {
            function.name == "_Unwind_Resume"
                && function.linkage == Linkage::Import
                && function.sig.params.len() == 1
                && function.sig.params[0].ty == nanorust_ir::Type::Ptr
                && function.sig.returns.is_empty()
        })
        .map(|(func, _)| func)
}

fn is_trivial_resume(body: &Body, target: Block, resume: FuncId) -> bool {
    let mut cur = target;
    let params = body.block_params(cur);
    if params.is_empty() {
        return false;
    }
    let mut exn = params[0];
    for _ in 0..4 {
        let data = &body.blocks[cur];
        if data.catch {
            return false;
        }
        let insts = &data.insts;
        if insts.len() == 1 {
            let InstData::Jump { dest } = body.insts[insts[0]] else {
                return false;
            };
            let call = body.block_call(dest);
            let args = body.list(call.args);
            let next_exn = match body.values[exn].def {
                ValueDef::Param(owner, _) if owner == cur => {
                    let Some(pos) = args.iter().position(|arg| *arg == exn) else {
                        return false;
                    };
                    body.block_params(call.block)[pos]
                }
                _ => exn,
            };
            cur = call.block;
            exn = next_exn;
            continue;
        }
        if insts.len() == 2 {
            let InstData::Call {
                callee: Callee::Direct(callee),
                args,
            } = body.insts[insts[0]]
            else {
                return false;
            };
            let list = body.list(args);
            return callee == resume
                && list.len() == 1
                && list[0] == exn
                && matches!(body.insts[insts[1]], InstData::Trap | InstData::Unreachable);
        }
        return false;
    }
    false
}

pub(crate) fn is_known_nounwind_extern(name: &str) -> bool {
    if matches!(
        name,
        "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "bcmp"
            | "strlen"
            | "strnlen"
            | "memchr"
            | "memrchr"
            | "abort"
            | "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "posix_memalign"
            | "aligned_alloc"
            | "sqrt"
            | "sqrtf"
            | "floor"
            | "floorf"
            | "ceil"
            | "ceilf"
            | "trunc"
            | "truncf"
            | "round"
            | "roundf"
            | "fabs"
            | "fabsf"
            | "fma"
            | "fmaf"
            | "sin"
            | "sinf"
            | "cos"
            | "cosf"
            | "tan"
            | "tanf"
            | "exp"
            | "expf"
            | "exp2"
            | "exp2f"
            | "log"
            | "logf"
            | "log2"
            | "log2f"
            | "log10"
            | "log10f"
            | "pow"
            | "powf"
            | "fmod"
            | "fmodf"
            | "copysign"
            | "copysignf"
            | "__rdl_alloc"
            | "__rdl_alloc_zeroed"
            | "__rdl_dealloc"
            | "__rdl_realloc"
            | "__rust_alloc"
            | "__rust_alloc_zeroed"
            | "__rust_dealloc"
            | "__rust_realloc"
            | "__rust_no_alloc_shim_is_unstable_v2"
            | "___rdl_alloc"
            | "___rdl_alloc_zeroed"
            | "___rdl_dealloc"
            | "___rdl_realloc"
            | "___rust_alloc"
            | "___rust_alloc_zeroed"
            | "___rust_dealloc"
            | "___rust_realloc"
            | "___rust_no_alloc_shim_is_unstable_v2"
    ) {
        return true;
    }
    if name.contains("7___rustc")
        && (name.ends_with("11___rdl_alloc")
            || name.ends_with("18___rdl_alloc_zeroed")
            || name.ends_with("13___rdl_dealloc")
            || name.ends_with("13___rdl_realloc")
            || name.ends_with("12___rust_alloc")
            || name.ends_with("19___rust_alloc_zeroed")
            || name.ends_with("14___rust_dealloc")
            || name.ends_with("14___rust_realloc")
            || name.ends_with("35___rust_no_alloc_shim_is_unstable_v2"))
    {
        return true;
    }
    if name.contains("4core9panicking")
        && (name.ends_with("14panic_nounwind")
            || name.ends_with("18panic_nounwind_fmt")
            || name.ends_with("26panic_nounwind_nobacktrace")
            || name.ends_with("16panic_in_cleanup")
            || name.ends_with("19panic_cannot_unwind")
            || name.contains("14panic_nounwind")
            || name.contains("18panic_nounwind_fmt")
            || name.contains("26panic_nounwind_nobacktrace")
            || name.contains("16panic_in_cleanup")
            || name.contains("19panic_cannot_unwind"))
    {
        return true;
    }
    false
}

fn body_is_nounwind(body: &Body, nounwind: &GrowableBitSet<FuncId>) -> bool {
    if body.layout.is_empty() || is_stub(body) {
        return true;
    }
    let mut seen = DenseBitSet::new_empty(body.blocks.len());
    let entry = body.entry();
    seen.insert(entry);
    let mut stack = vec![entry];
    while let Some(block) = stack.pop() {
        for &inst in &body.blocks[block].insts {
            match body.insts[inst] {
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::TailCall {
                    callee: Callee::Direct(func),
                    ..
                } => {
                    if !nounwind.contains(func) {
                        return false;
                    }
                }
                InstData::Call {
                    callee: Callee::Indirect(_),
                    ..
                }
                | InstData::TailCall {
                    callee: Callee::Indirect(_),
                    ..
                } => return false,
                InstData::Invoke {
                    callee, normal, cleanup, ..
                } => {
                    let nb = body.block_call(normal).block;
                    if seen.insert(nb) {
                        stack.push(nb);
                    }
                    let callee_nw = matches!(callee, Callee::Direct(func) if nounwind.contains(func));
                    if !callee_nw {
                        let cb = body.block_call(cleanup).block;
                        if seen.insert(cb) {
                            stack.push(cb);
                        }
                    }
                }
                data if data.is_terminator() => {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        if seen.insert(target) {
                            stack.push(target);
                        }
                    });
                }
                _ => {}
            }
        }
    }
    true
}

pub fn compute_nounwind(module: &Module) -> GrowableBitSet<FuncId> {
    let count = module.funcs.len();
    let mut nounwind = GrowableBitSet::with_capacity(count);
    let mut callers: IndexVec<FuncId, Vec<FuncId>> = IndexVec::from_elem_n(Vec::new(), count);
    for (func, function) in module.funcs.iter_enumerated() {
        if let Some(body) = &function.body {
            nounwind.insert(func);
            for &block in &body.layout {
                for &inst in &body.blocks[block].insts {
                    if let InstData::Call {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::TailCall {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(target),
                        ..
                    } = body.insts[inst]
                    {
                        callers[target].push(func);
                    }
                }
            }
        } else if is_known_nounwind_extern(&function.name) {
            nounwind.insert(func);
        }
    }
    for list in &mut callers {
        list.sort_unstable();
        list.dedup();
    }
    let mut work: Vec<FuncId> = Vec::new();
    for (func, function) in module.funcs.iter_enumerated() {
        if !nounwind.contains(func) {
            continue;
        }
        let Some(body) = &function.body else {
            continue;
        };
        if !body_is_nounwind(body, &nounwind) {
            nounwind.remove(func);
            work.push(func);
        }
    }
    while let Some(changed) = work.pop() {
        for &caller in &callers[changed] {
            if !nounwind.contains(caller) {
                continue;
            }
            let Some(body) = &module.func(caller).body else {
                continue;
            };
            if !body_is_nounwind(body, &nounwind) {
                nounwind.remove(caller);
                work.push(caller);
            }
        }
    }
    nounwind
}

pub fn simplify_invokes(body: &mut Body, resume: Option<FuncId>, nounwind: &GrowableBitSet<FuncId>) -> bool {
    if !body
        .layout
        .iter()
        .any(|&b| body.terminator(b).is_some_and(|t| matches!(body.insts[t], InstData::Invoke { .. })))
    {
        return false;
    }
    let mut changed = false;
    for block in body.layout.clone() {
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Invoke {
            callee,
            args,
            normal,
            cleanup,
        } = body.insts[term]
        else {
            continue;
        };
        let callee_nw = matches!(callee, Callee::Direct(func) if nounwind.contains(func));
        let trivial_resume = resume.is_some_and(|r| is_trivial_resume(body, body.block_call(cleanup).block, r));
        if !callee_nw && !trivial_resume {
            continue;
        }
        body.insts[term] = InstData::Call { callee, args };
        let jump = body.make_inst(InstData::Jump { dest: normal }, &[]);
        body.blocks[block].insts.push(jump);
        changed = true;
    }
    if changed {
        crate::util::remove_unreachable(body);
    }
    changed
}

fn module_has_invoke(module: &Module) -> bool {
    for function in &module.funcs {
        let Some(body) = &function.body else {
            continue;
        };
        for &block in &body.layout {
            if body
                .terminator(block)
                .is_some_and(|t| matches!(body.insts[t], InstData::Invoke { .. }))
            {
                return true;
            }
        }
    }
    false
}

pub fn lower_nounwind_invokes(module: &mut Module) -> bool {
    if !module_has_invoke(module) {
        return false;
    }
    let nounwind = compute_nounwind(module);
    let resume = resume_func(module);
    let mut any = false;
    for function in &mut module.funcs {
        let Some(body) = &mut function.body else {
            continue;
        };
        if is_stub(body) {
            continue;
        }
        if simplify_invokes(body, resume, &nounwind) {
            crate::dce::run(body);
            crate::cfgopt::run(body);
            crate::compact::run(body);
            any = true;
        }
    }
    any
}

pub(crate) fn lower_nounwind_invokes_keep(module: &mut Module) -> (bool, GrowableBitSet<FuncId>) {
    let nounwind = compute_nounwind(module);
    if !module_has_invoke(module) {
        return (false, nounwind);
    }
    let resume = resume_func(module);
    let mut any = false;
    for function in &mut module.funcs {
        let Some(body) = &mut function.body else {
            continue;
        };
        if is_stub(body) {
            continue;
        }
        if simplify_invokes(body, resume, &nounwind) {
            crate::dce::run(body);
            crate::cfgopt::run(body);
            crate::compact::run(body);
            any = true;
        }
    }
    if any { (true, compute_nounwind(module)) } else { (false, nounwind) }
}

fn has_any_call(body: &Body) -> bool {
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            if matches!(
                body.insts[inst],
                InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. }
            ) {
                return true;
            }
        }
    }
    false
}

fn has_tail_call(body: &Body) -> bool {
    for &block in &body.layout {
        if let Some(term) = body.terminator(block)
            && matches!(body.insts[term], InstData::TailCall { .. })
        {
            return true;
        }
    }
    false
}

fn is_diverging(body: &Body) -> bool {
    for &block in &body.layout {
        if let Some(term) = body.terminator(block)
            && matches!(body.insts[term], InstData::Return { .. } | InstData::TailCall { .. })
        {
            return false;
        }
    }
    true
}

fn slot_bytes(body: &Body) -> u32 {
    let mut total = 0u32;
    for slot in &body.slots {
        total = total.saturating_add(slot.size);
    }
    total
}

fn calls_self(body: &Body, func: FuncId) -> bool {
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            if body.callee_of(inst) == Some(Callee::Direct(func)) {
                return true;
            }
        }
    }
    false
}

fn count_unwinding_calls(body: &Body, nounwind: &GrowableBitSet<FuncId>) -> u32 {
    let mut count = 0u32;
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            match body.insts[inst] {
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::TailCall {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Direct(func),
                    ..
                } => {
                    if !nounwind.contains(func) {
                        count = count.saturating_add(1);
                    }
                }
                InstData::Call {
                    callee: Callee::Indirect(_),
                    ..
                }
                | InstData::TailCall {
                    callee: Callee::Indirect(_),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Indirect(_),
                    ..
                } => {
                    count = count.saturating_add(1);
                }
                _ => {}
            }
        }
    }
    count
}

fn has_unwind(body: &Body) -> bool {
    body.layout.iter().any(|block| {
        body.blocks[*block].catch
            || body.blocks[*block]
                .insts
                .iter()
                .any(|inst| matches!(body.insts[*inst], InstData::Invoke { .. }))
    })
}

fn can_inline_unwind(callee: &Body, resume: Option<FuncId>) -> bool {
    for block in &callee.layout {
        let data = &callee.blocks[*block];
        if data.catch {
            return false;
        }
        for (pos, inst) in data.insts.iter().enumerate() {
            if let InstData::Call {
                callee: Callee::Direct(func),
                args,
            } = callee.insts[*inst]
                && Some(func) == resume
            {
                let list = callee.list(args);
                if list.len() != 1
                    || !callee.inst_results(*inst).is_empty()
                    || callee.value_type(list[0]) != nanorust_ir::Type::Ptr
                    || pos + 2 != data.insts.len()
                    || !matches!(callee.insts[data.insts[pos + 1]], InstData::Trap | InstData::Unreachable)
                {
                    return false;
                }
            }
        }
    }
    true
}

fn reachable_blocks(body: &Body) -> GrowableBitSet<Block> {
    let mut seen = GrowableBitSet::with_capacity(body.blocks.len());
    if body.layout.is_empty() {
        return seen;
    }
    let entry = body.entry();
    let mut stack = vec![entry];
    seen.insert(entry);
    while let Some(block) = stack.pop() {
        let Some(term) = body.terminator(block) else { continue };
        crate::cfg::for_each_successor(body, term, &mut |call: BlockCall| {
            let target = body.block_calls[call].block;
            if seen.insert(target) {
                stack.push(target);
            }
        });
    }
    seen
}

pub struct CallGraph {
    pub order: Vec<Vec<FuncId>>,
    pub scc: IndexVec<FuncId, u32>,
    pub sites: IndexVec<FuncId, u32>,
    pub address_taken: DenseBitSet<FuncId>,
}

fn direct_callees(body: &Body) -> Vec<FuncId> {
    let mut out = Vec::new();
    for block in &body.layout {
        for inst in &body.blocks[*block].insts {
            if let Some(Callee::Direct(func)) = body.callee_of(*inst) {
                out.push(func);
            }
        }
    }
    out
}

pub fn call_graph(module: &Module) -> CallGraph {
    let count = module.funcs.len();
    let mut edges: IndexVec<FuncId, Vec<FuncId>> = IndexVec::from_elem_n(Vec::new(), count);
    let mut sites = IndexVec::from_elem_n(0u32, count);
    let mut address_taken = DenseBitSet::new_empty(count);
    for data in &module.datas {
        if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &data.init {
            for reloc in relocs {
                if let nanorust_ir::SymbolRef::Func(func) = reloc.target {
                    address_taken.insert(func);
                }
            }
        }
    }
    for (func, function) in module.funcs.iter_enumerated() {
        let Some(body) = &function.body else { continue };
        for callee in direct_callees(body) {
            sites[callee] += 1;
            edges[func].push(callee);
        }
        edges[func].sort_unstable();
        edges[func].dedup();
        for block in &body.layout {
            for inst in &body.blocks[*block].insts {
                if let InstData::FuncAddr { func } = body.insts[*inst] {
                    address_taken.insert(func);
                }
            }
        }
    }
    let mut tarjan = Tarjan {
        edges: &edges,
        index: IndexVec::from_elem_n(u32::MAX, count),
        low: IndexVec::from_elem_n(0, count),
        on_stack: DenseBitSet::new_empty(count),
        stack: Vec::new(),
        next: 0,
        order: Vec::new(),
        scc: IndexVec::from_elem_n(u32::MAX, count),
    };
    for func in edges.indices() {
        if tarjan.index[func] == u32::MAX {
            tarjan.visit(func);
        }
    }
    CallGraph {
        order: tarjan.order,
        scc: tarjan.scc,
        sites,
        address_taken,
    }
}

struct Tarjan<'a> {
    edges: &'a IndexSlice<FuncId, Vec<FuncId>>,
    index: IndexVec<FuncId, u32>,
    low: IndexVec<FuncId, u32>,
    on_stack: DenseBitSet<FuncId>,
    stack: Vec<FuncId>,
    next: u32,
    order: Vec<Vec<FuncId>>,
    scc: IndexVec<FuncId, u32>,
}

impl Tarjan<'_> {
    fn visit(&mut self, root: FuncId) {
        let mut work: Vec<(FuncId, usize)> = vec![(root, 0)];
        self.index[root] = self.next;
        self.low[root] = self.next;
        self.next += 1;
        self.stack.push(root);
        self.on_stack.insert(root);
        while let Some((node, child)) = work.pop() {
            if child < self.edges[node].len() {
                work.push((node, child + 1));
                let next = self.edges[node][child];
                if self.index[next] == u32::MAX {
                    self.index[next] = self.next;
                    self.low[next] = self.next;
                    self.next += 1;
                    self.stack.push(next);
                    self.on_stack.insert(next);
                    work.push((next, 0));
                } else if self.on_stack.contains(next) {
                    self.low[node] = self.low[node].min(self.index[next]);
                }
                continue;
            }
            if let Some((parent, _)) = work.last() {
                let parent = *parent;
                self.low[parent] = self.low[parent].min(self.low[node]);
            }
            if self.low[node] == self.index[node] {
                let id = self.order.len() as u32;
                let mut members = Vec::new();
                loop {
                    let member = self.stack.pop().expect("tarjan stack");
                    self.on_stack.remove(member);
                    self.scc[member] = id;
                    members.push(member);
                    if member == node {
                        break;
                    }
                }
                members.sort();
                self.order.push(members);
            }
        }
    }
}

trait Source {
    fn body(&self, func: FuncId) -> Option<&Body>;
    fn cost(&self, func: FuncId) -> u32;
    fn was_devirt(&self, _func: FuncId) -> bool {
        false
    }
}

struct InModule<'a> {
    module: &'a Module,
    costs: &'a IndexSlice<FuncId, u32>,
    devirt: &'a GrowableBitSet<FuncId>,
}

impl Source for InModule<'_> {
    fn body(&self, func: FuncId) -> Option<&Body> {
        self.module.func(func).body.as_ref()
    }

    fn cost(&self, func: FuncId) -> u32 {
        self.costs[func]
    }

    fn was_devirt(&self, func: FuncId) -> bool {
        self.devirt.contains(func)
    }
}

struct Finished<'a> {
    done: &'a IndexSlice<FuncId, std::sync::OnceLock<(Body, u32)>>,
    devirt: &'a IndexSlice<FuncId, std::sync::atomic::AtomicBool>,
}

impl Source for Finished<'_> {
    fn body(&self, func: FuncId) -> Option<&Body> {
        self.done[func].get().map(|(body, _)| body)
    }

    fn cost(&self, func: FuncId) -> u32 {
        self.done[func].get().map_or(u32::MAX, |(_, cost)| *cost)
    }

    fn was_devirt(&self, func: FuncId) -> bool {
        self.devirt
            .get(func)
            .is_some_and(|flag| flag.load(std::sync::atomic::Ordering::Acquire))
    }
}

struct WithScc<'a, S: Source> {
    base: &'a S,
    scc: &'a BTreeMap<FuncId, (Body, u32)>,
}

impl<S: Source> Source for WithScc<'_, S> {
    fn body(&self, func: FuncId) -> Option<&Body> {
        self.base.body(func).or_else(|| self.scc.get(&func).map(|(b, _)| b))
    }

    fn cost(&self, func: FuncId) -> u32 {
        if let Some((_, c)) = self.scc.get(&func) {
            *c
        } else {
            self.base.cost(func)
        }
    }

    fn was_devirt(&self, func: FuncId) -> bool {
        self.base.was_devirt(func)
    }
}

fn has_direct_call(body: &Body) -> bool {
    for block in &body.layout {
        for inst in &body.blocks[*block].insts {
            if matches!(
                body.insts[*inst],
                InstData::Call {
                    callee: Callee::Direct(_),
                    ..
                } | InstData::TailCall {
                    callee: Callee::Direct(_),
                    ..
                } | InstData::Invoke {
                    callee: Callee::Direct(_),
                    ..
                }
            ) {
                return true;
            }
        }
    }
    false
}

fn indirect_calls(body: &Body) -> usize {
    let mut count = 0usize;
    for block in &body.layout {
        for inst in &body.blocks[*block].insts {
            if matches!(
                body.insts[*inst],
                InstData::Call {
                    callee: Callee::Indirect(_),
                    ..
                } | InstData::TailCall {
                    callee: Callee::Indirect(_),
                    ..
                } | InstData::Invoke {
                    callee: Callee::Indirect(_),
                    ..
                }
            ) {
                count += 1;
            }
        }
    }
    count
}

fn loop_blocks(body: &Body) -> GrowableBitSet<Block> {
    let mut in_loop = GrowableBitSet::with_capacity(body.blocks.len());
    if body.layout.len() <= 1 || !has_direct_call(body) {
        return in_loop;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let mut work: Vec<Block> = Vec::new();
    for &header in &cfg.rpo {
        let mut has_latch = false;
        for &pred in cfg.preds(header) {
            if cfg.dominates(header, pred) {
                has_latch = true;
                work.push(pred);
            }
        }
        if !has_latch {
            continue;
        }
        in_loop.insert(header);
        while let Some(block) = work.pop() {
            if !in_loop.insert(block) {
                continue;
            }
            for &pred in cfg.preds(block) {
                if !in_loop.contains(pred) {
                    work.push(pred);
                }
            }
        }
    }
    in_loop
}

fn signature_inlinable(module: &Module, callee: FuncId) -> bool {
    let function = module.func(callee);
    matches!(function.linkage, Linkage::Local | Linkage::Export | Linkage::Weak)
        && function.sig.variadic.is_none()
        && function.sig.call_conv == nanorust_ir::CallConv::C
        && function
            .sig
            .params
            .iter()
            .all(|param| !matches!(param.kind, ParamKind::ByVal { .. }))
}

pub type EarlyMut<'a> = &'a mut dyn FnMut(&Module, FuncId, &mut Body, &GrowableBitSet<FuncId>);
pub type EarlySync<'a> = &'a (dyn Fn(&Module, FuncId, &mut Body, &GrowableBitSet<FuncId>) + Sync);

pub fn run(module: &mut Module, early: EarlyMut<'_>) {
    let graph = call_graph(module);
    let resume = resume_func(module);
    let nounwind = compute_nounwind(module);
    let mut costs: IndexVec<FuncId, u32> = module
        .funcs
        .iter()
        .map(|function| function.body.as_ref().map_or(u32::MAX, cost))
        .collect();
    let mut devirt: Vec<FuncId> = Vec::new();
    let mut devirt_flags = GrowableBitSet::with_capacity(module.funcs.len());
    for scc in graph.order.clone() {
        let mut scc_snap: BTreeMap<FuncId, (Body, u32)> = BTreeMap::new();
        if scc.len() > 1 && scc.len() <= INLINE_SCC_MEMBERS_MAX {
            for &func in &scc {
                if signature_inlinable(module, func)
                    && costs[func] <= INLINE_SCC_LOOP_COST_MAX
                    && let Some(body) = &module.funcs[func].body
                {
                    scc_snap.insert(func, (body.clone(), costs[func]));
                }
            }
        }
        for func in scc {
            let Some(mut body) = module.funcs[func].body.take() else {
                continue;
            };
            let base = InModule {
                module,
                costs: &costs,
                devirt: &devirt_flags,
            };
            let wrapped = WithScc {
                base: &base,
                scc: &scc_snap,
            };
            let (_, inlined_devirt) = inline_into(module, &graph, &wrapped, &scc_snap, func, &mut body, resume, &nounwind);
            let ind_before = indirect_calls(&body);
            early(module, func, &mut body, &nounwind);
            if inlined_devirt || (ind_before > 0 && indirect_calls(&body) < ind_before) {
                devirt_flags.insert(func);
                devirt.push(func);
            }
            costs[func] = cost(&body);
            module.funcs[func].body = Some(body);
        }
    }
    for _ in 0..2 {
        if devirt.is_empty() {
            break;
        }
        devirt.sort();
        let empty_scc: BTreeMap<FuncId, (Body, u32)> = BTreeMap::new();
        let mut updated: Vec<(FuncId, Body, bool)> = Vec::new();
        for &func in &devirt {
            let Some(mut body) = module.funcs[func].body.clone() else {
                continue;
            };
            let base = InModule {
                module,
                costs: &costs,
                devirt: &devirt_flags,
            };
            let (changed, _) = inline_into(module, &graph, &base, &empty_scc, func, &mut body, resume, &nounwind);
            if changed {
                let ind_before = indirect_calls(&body);
                early(module, func, &mut body, &nounwind);
                let more = ind_before > 0 && indirect_calls(&body) < ind_before;
                updated.push((func, body, more));
            }
        }
        let mut next_devirt = Vec::new();
        for (func, body, more) in updated {
            costs[func] = cost(&body);
            module.funcs[func].body = Some(body);
            if more {
                next_devirt.push(func);
            }
        }
        devirt = next_devirt;
    }
}

type SccMembers = Vec<(FuncId, Option<Body>)>;

pub fn run_parallel(module: &mut Module, threads: usize, early: EarlySync<'_>) {
    use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
    assert!(threads >= 1);
    let graph = call_graph(module);
    let resume = resume_func(module);
    let nounwind = compute_nounwind(module);
    let scc_count = graph.order.len();
    let pending: Vec<AtomicU32> = (0..scc_count).map(|_| AtomicU32::new(0)).collect();
    let mut dependents: Vec<Vec<u32>> = vec![Vec::new(); scc_count];
    for (scc, members) in graph.order.iter().enumerate() {
        let mut callees: Vec<u32> = Vec::new();
        for func in members {
            let Some(body) = &module.funcs[*func].body else {
                continue;
            };
            for callee in direct_callees(body) {
                let other = graph.scc[callee];
                if other as usize != scc {
                    callees.push(other);
                }
            }
        }
        callees.sort_unstable();
        callees.dedup();
        pending[scc].store(callees.len() as u32, Ordering::Relaxed);
        for other in callees {
            dependents[other as usize].push(scc as u32);
        }
    }
    let tasks: Vec<std::sync::Mutex<SccMembers>> = graph
        .order
        .iter()
        .map(|members| std::sync::Mutex::new(members.iter().map(|func| (*func, module.funcs[*func].body.take())).collect()))
        .collect();
    let done: IndexVec<FuncId, std::sync::OnceLock<(Body, u32)>> = (0..module.funcs.len()).map(|_| std::sync::OnceLock::new()).collect();
    let devirt_flags: IndexVec<FuncId, std::sync::atomic::AtomicBool> =
        (0..module.funcs.len()).map(|_| std::sync::atomic::AtomicBool::new(false)).collect();
    let ready: std::sync::Mutex<Vec<u32>> = std::sync::Mutex::new(
        (0..scc_count as u32)
            .rev()
            .filter(|scc| pending[*scc as usize].load(Ordering::Relaxed) == 0)
            .collect(),
    );
    struct PanicGuard<'a> {
        ready: &'a std::sync::Mutex<Vec<u32>>,
        wake: &'a std::sync::Condvar,
        poisoned: &'a std::sync::atomic::AtomicBool,
        armed: bool,
    }
    impl Drop for PanicGuard<'_> {
        fn drop(&mut self) {
            if self.armed {
                self.poisoned.store(true, Ordering::Release);
                let _queue = self.ready.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                self.wake.notify_all();
            }
        }
    }
    let wake = std::sync::Condvar::new();
    let remaining = AtomicUsize::new(scc_count);
    let poisoned = std::sync::atomic::AtomicBool::new(false);
    {
        let shared: &Module = module;
        let source = Finished {
            done: &done,
            devirt: &devirt_flags,
        };
        let graph_ref = &graph;
        let run = || {
            let mut guard = PanicGuard {
                ready: &ready,
                wake: &wake,
                poisoned: &poisoned,
                armed: true,
            };
            loop {
                let scc = {
                    let mut queue = ready.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                    loop {
                        if poisoned.load(Ordering::Acquire) {
                            break None;
                        }
                        if let Some(scc) = queue.pop() {
                            break Some(scc);
                        }
                        if remaining.load(Ordering::Acquire) == 0 {
                            break None;
                        }
                        queue = wake.wait(queue).unwrap_or_else(std::sync::PoisonError::into_inner);
                    }
                };
                let Some(scc) = scc else {
                    guard.armed = false;
                    wake.notify_all();
                    return;
                };
                let mut members = std::mem::take(&mut *tasks[scc as usize].lock().expect("each task has one owner"));
                let mut scc_snap: BTreeMap<FuncId, (Body, u32)> = BTreeMap::new();
                if members.len() > 1 && members.len() <= INLINE_SCC_MEMBERS_MAX {
                    for (func, body) in &members {
                        if let Some(body) = body
                            && signature_inlinable(shared, *func)
                        {
                            let c = cost(body);
                            if c <= INLINE_SCC_LOOP_COST_MAX {
                                scc_snap.insert(*func, (body.clone(), c));
                            }
                        }
                    }
                }
                let wrapped = WithScc {
                    base: &source,
                    scc: &scc_snap,
                };
                for (func, body) in members.iter_mut() {
                    let Some(body) = body else {
                        continue;
                    };
                    let (_, inlined_devirt) = inline_into(shared, graph_ref, &wrapped, &scc_snap, *func, body, resume, &nounwind);
                    let ind_before = indirect_calls(body);
                    early(shared, *func, body, &nounwind);
                    if inlined_devirt || (ind_before > 0 && indirect_calls(body) < ind_before) {
                        devirt_flags[*func].store(true, Ordering::Release);
                    }
                }
                for (func, body) in members {
                    if let Some(body) = body {
                        let body_cost = if nanorust_sim_core::armed(nanorust_sim_core::Canary::OptParallelStaleCost) {
                            0
                        } else {
                            cost(&body)
                        };
                        assert!(done[func].set((body, body_cost)).is_ok(), "each function finishes once");
                    }
                }
                let mut newly = Vec::new();
                for dependent in &dependents[scc as usize] {
                    if pending[*dependent as usize].fetch_sub(1, Ordering::AcqRel) == 1 {
                        newly.push(*dependent);
                    }
                }
                let left = remaining.fetch_sub(1, Ordering::AcqRel) - 1;
                assert!(left < scc_count);
                let mut queue = ready.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                queue.extend(newly);
                drop(queue);
                let _ = left;
                wake.notify_all();
            }
        };
        if threads == 1 {
            run();
        } else {
            std::thread::scope(|scope| {
                for _ in 0..threads.min(scc_count.max(1)) {
                    scope.spawn(run);
                }
            });
        }
    }
    for (func, slot) in done.into_iter_enumerated() {
        if let Some((body, _)) = slot.into_inner() {
            module.funcs[func].body = Some(body);
        }
    }
    let mut devirt: Vec<FuncId> = devirt_flags
        .into_iter_enumerated()
        .filter_map(|(func, flag)| flag.into_inner().then_some(func))
        .collect();
    for _ in 0..2 {
        if devirt.is_empty() {
            break;
        }
        let costs: IndexVec<FuncId, u32> = module
            .funcs
            .iter()
            .map(|function| function.body.as_ref().map_or(u32::MAX, cost))
            .collect();
        let empty_scc: BTreeMap<FuncId, (Body, u32)> = BTreeMap::new();
        let results: Vec<std::sync::Mutex<Option<(Body, bool)>>> = (0..devirt.len()).map(|_| std::sync::Mutex::new(None)).collect();
        let next = AtomicUsize::new(0);
        {
            let shared: &Module = module;
            let source = InModule {
                module: shared,
                costs: &costs,
                devirt: &GrowableBitSet::new_empty(),
            };
            let work = || loop {
                let pos = next.fetch_add(1, Ordering::Relaxed);
                let Some(&func) = devirt.get(pos) else {
                    break;
                };
                let Some(mut body) = shared.funcs[func].body.clone() else {
                    continue;
                };
                if inline_into(shared, &graph, &source, &empty_scc, func, &mut body, resume, &nounwind).0 {
                    let ind_before = indirect_calls(&body);
                    early(shared, func, &mut body, &nounwind);
                    let more = ind_before > 0 && indirect_calls(&body) < ind_before;
                    *results[pos].lock().expect("unique slot") = Some((body, more));
                }
            };
            if threads == 1 || devirt.len() == 1 {
                work();
            } else {
                std::thread::scope(|scope| {
                    for _ in 0..threads.min(devirt.len()) {
                        scope.spawn(work);
                    }
                });
            }
        }
        let mut next_devirt = Vec::new();
        for (func, slot) in devirt.into_iter().zip(results) {
            if let Some((body, more)) = slot.into_inner().expect("unique slot") {
                module.funcs[func].body = Some(body);
                if more {
                    next_devirt.push(func);
                }
            }
        }
        devirt = next_devirt;
    }
}

#[allow(clippy::too_many_arguments)]
fn inline_into(
    module: &Module,
    graph: &CallGraph,
    source: &impl Source,
    scc_snap: &BTreeMap<FuncId, (Body, u32)>,
    caller: FuncId,
    body: &mut Body,
    resume: Option<FuncId>,
    nounwind: &GrowableBitSet<FuncId>,
) -> (bool, bool) {
    simplify_invokes(body, resume, nounwind);
    if !has_direct_call(body) {
        return (false, false);
    }
    crate::cfgopt::mark_cold(module, body);
    let mut did_inline = false;
    let mut inlined_devirt = false;
    let original = crate::util::placed_insts(body);
    let budget = (original * CALLER_GROWTH_FACTOR)
        .max(original + CALLER_GROWTH_SLACK)
        .min(CALLER_INSTS_MAX);
    let mut size = original;
    let mut reachable = reachable_blocks(body);
    let mut in_loop = loop_blocks(body);
    let mut scc_inlined = 0usize;
    let mut work: Vec<Block> = Vec::with_capacity(body.layout.len());
    for &b in body.layout.iter().rev() {
        if body.blocks[b].cold {
            work.push(b);
        }
    }
    for &b in body.layout.iter().rev() {
        if !body.blocks[b].cold && !in_loop.contains(b) {
            work.push(b);
        }
    }
    for &b in body.layout.iter().rev() {
        if !body.blocks[b].cold && in_loop.contains(b) {
            work.push(b);
        }
    }
    let mut layout_after: IndexVec<Block, Vec<Block>> = IndexVec::new();
    while let Some(block) = work.pop() {
        if !reachable.contains(block) {
            continue;
        }
        let mut position = 0;
        while position < body.blocks[block].insts.len() {
            let inst = body.blocks[block].insts[position];
            let data = body.insts[inst];
            let (callee, is_invoke, caller_cleanup_catch) = match data {
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                } => (func, false, false),
                InstData::Invoke {
                    callee: Callee::Direct(func),
                    cleanup,
                    ..
                } => (func, true, body.blocks[body.block_call(cleanup).block].catch),
                _ => {
                    position += 1;
                    continue;
                }
            };
            let args = body.inst_args(inst);
            let same_scc = graph.scc[callee] == graph.scc[caller];
            if same_scc && scc_inlined >= INLINE_SCC_SITES_MAX {
                position += 1;
                continue;
            }
            let block_in_loop = in_loop.contains(block);
            if !should_inline(
                module,
                graph,
                source,
                scc_snap,
                caller,
                callee,
                is_invoke,
                caller_cleanup_catch,
                resume,
                nounwind,
                body.blocks[block].cold,
                block_in_loop,
                body,
                &args,
            ) {
                position += 1;
                continue;
            }
            let callee_body = source.body(callee).expect("inlinable callee has a body");
            let added = crate::util::placed_insts(callee_body);
            let cap = if module.func(callee).inline == nanorust_ir::InlineHint::Always {
                CALLER_ALWAYS_INSTS_MAX
            } else {
                budget
            };
            if added > 1 && size + added > cap {
                position += 1;
                continue;
            }
            size += added;
            if same_scc {
                scc_inlined += 1;
            }
            did_inline = true;
            if source.was_devirt(callee) {
                inlined_devirt = true;
            }
            let (cont, cont_reachable, inserted) = inline_site(body, block, position, callee_body, resume, nounwind);
            *layout_after.ensure_contains_elem(block, Vec::new) = inserted;
            if cont_reachable {
                reachable.insert(cont);
                if block_in_loop {
                    in_loop.insert(cont);
                } else {
                    in_loop.remove(cont);
                }
                work.push(cont);
            }
            break;
        }
    }
    if did_inline {
        let old_layout = std::mem::take(&mut body.layout);
        let mut new_layout: Vec<Block> = Vec::with_capacity(body.blocks.len());
        let mut cold_roots: Vec<Block> = Vec::new();
        let mut stack: Vec<Block> = Vec::with_capacity(old_layout.len());
        for &root in old_layout.iter().rev() {
            stack.push(root);
        }
        while let Some(b) = stack.pop() {
            new_layout.push(b);
            let parent_cold = body.blocks[b].cold;
            if let Some(children) = layout_after.get(b) {
                if !parent_cold {
                    for &child in children {
                        if body.blocks[child].cold {
                            cold_roots.push(child);
                        }
                    }
                    for &child in children.iter().rev() {
                        if !body.blocks[child].cold {
                            stack.push(child);
                        }
                    }
                } else {
                    for &child in children.iter().rev() {
                        stack.push(child);
                    }
                }
            }
        }
        if !cold_roots.is_empty() {
            for &root in cold_roots.iter().rev() {
                stack.push(root);
            }
            while let Some(b) = stack.pop() {
                new_layout.push(b);
                if let Some(children) = layout_after.get(b) {
                    for &child in children.iter().rev() {
                        stack.push(child);
                    }
                }
            }
        }
        body.layout = new_layout;
    }
    (did_inline, inlined_devirt)
}

#[allow(clippy::too_many_arguments)]
fn should_inline(
    module: &Module,
    graph: &CallGraph,
    source: &impl Source,
    scc_snap: &BTreeMap<FuncId, (Body, u32)>,
    caller: FuncId,
    callee: FuncId,
    is_invoke: bool,
    caller_cleanup_catch: bool,
    resume: Option<FuncId>,
    nounwind: &GrowableBitSet<FuncId>,
    cold: bool,
    in_loop: bool,
    caller_body: &Body,
    args: &[Value],
) -> bool {
    if callee == caller || !signature_inlinable(module, callee) {
        return false;
    }
    let same_scc = graph.scc[callee] == graph.scc[caller];
    if same_scc && (cold || !scc_snap.contains_key(&callee)) {
        return false;
    }
    let Some(callee_body) = source.body(callee) else {
        return false;
    };
    let (caller_function, callee_function) = (module.func(caller), module.func(callee));
    if callee_function.target_features & !caller_function.target_features != 0
        || callee_function.inline == nanorust_ir::InlineHint::Never
        || has_tail_call(callee_body)
    {
        return false;
    }
    if callee_function.inline != nanorust_ir::InlineHint::Always && is_diverging(callee_body) {
        return false;
    }
    if is_invoke && has_unwind(callee_body) && (caller_cleanup_catch || !can_inline_unwind(callee_body, resume)) {
        return false;
    }
    let total_insts = crate::util::placed_insts(callee_body);
    if (callee_function.cold || crate::cfgopt::is_cold_symbol(&callee_function.name))
        && callee_function.inline != nanorust_ir::InlineHint::Always
        && (total_insts > INLINE_COLD_INSTS_MAX || has_any_call(callee_body))
    {
        return false;
    }
    if cold && callee_function.inline != nanorust_ir::InlineHint::Always {
        return total_insts <= INLINE_COLD_INSTS_MAX && !has_any_call(callee_body);
    }
    let raw_cost = source.cost(callee);
    let sites = graph.sites[callee];
    let single = sites == 1 && !graph.address_taken.contains(callee) && module.func(callee).linkage == Linkage::Local;
    let invoke_penalty = if is_invoke {
        let unwind_calls = count_unwinding_calls(callee_body, nounwind);
        if !single && !in_loop && unwind_calls >= 3 && callee_function.inline != nanorust_ir::InlineHint::Always {
            return false;
        }
        unwind_calls.saturating_mul(INLINE_INVOKE_CALL_PENALTY)
    } else {
        0
    };
    let cost = raw_cost.saturating_add(invoke_penalty);
    if same_scc {
        let scc_limit = if in_loop { INLINE_SCC_LOOP_COST_MAX } else { INLINE_SCC_COST_MAX };
        return cost <= scc_limit;
    }
    let callee_slots = slot_bytes(callee_body);
    let caller_is_drop = caller_function.name.contains("drop_in_place")
        || caller_function.name.contains("drop_glue")
        || caller_function.name.contains("Dying")
        || caller_function.name.contains("Drop");
    let callee_is_drop = callee_function.name.contains("drop_in_place")
        || callee_function.name.contains("drop_glue")
        || callee_function.name.contains("4Drop4drop")
        || callee_function.name.contains("Dying");
    let slow_cold_helper = callee_function.name.contains("small_sort")
        || callee_function.name.contains("smallsort")
        || callee_function.name.contains("driftsort")
        || callee_function.name.contains("do_reserve_and_handle")
        || callee_function.name.contains("grow_one")
        || callee_function.name.contains("grow_amortized")
        || callee_function.name.contains("finish_grow")
        || callee_function.name.contains("reserve_rehash")
        || callee_function.name.contains("handle_error")
        || callee_function.name.contains("handle_alloc_error")
        || callee_function.name.contains("lock_contended")
        || callee_function.name.contains("is_zero_slow_path")
        || callee_function.name.contains("invalid_type")
        || callee_function.name.contains("invalid_length")
        || callee_function.name.contains("peek_error")
        || callee_function.name.contains("parse_escape");
    let slow_drop_or_sort = slow_cold_helper || (callee_is_drop && !caller_is_drop);
    if slow_drop_or_sort
        && callee_function.inline != nanorust_ir::InlineHint::Always
        && total_insts > if in_loop { 40 } else { 20 }
        && has_any_call(callee_body)
    {
        return false;
    }
    let recursive_caller = graph.order[graph.scc[caller] as usize].len() > 1 || calls_self(caller_body, caller);
    if !in_loop
        && (!single || recursive_caller)
        && callee_function.inline != nanorust_ir::InlineHint::Always
        && callee_slots >= 256
        && slot_bytes(caller_body).saturating_add(callee_slots) > 640
    {
        return false;
    }
    if callee_function.inline == nanorust_ir::InlineHint::Hint
        && !armed(Canary::InlinePrunedSiteIgnored)
        && args.iter().any(|&arg| crate::util::iconst_of(caller_body, arg).is_some())
    {
        if site_cost(callee_body, caller_body, args).saturating_add(invoke_penalty) <= INLINE_PRUNED_SITE_COST_MAX {
            return true;
        }
        if !armed(Canary::InlineSpecializedSiteIgnored)
            && total_insts <= INLINE_SPECIALIZE_INSTS_MAX
            && crate::has_cycle(callee_body)
            && specialized_cost(module, callee_body, caller_body, args).saturating_add(invoke_penalty) <= INLINE_SPECIALIZED_COST_MAX
        {
            return true;
        }
    }
    let has_slot_arg = args.iter().any(|&a| {
        matches!(crate::util::def_data(caller_body, a), Some(InstData::StackAddr { .. }))
            || matches!(
                crate::util::def_data(caller_body, a),
                Some(InstData::Binary { op: nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Isub, args: inner })
                    if matches!(crate::util::def_data(caller_body, inner[0]), Some(InstData::StackAddr { .. }))
            )
    });
    let has_sret_slot_arg = callee_function.sig.params.first().is_some_and(|p| p.kind == ParamKind::Sret)
        && args
            .first()
            .is_some_and(|&a| matches!(crate::alias::root_of(caller_body, a, 0).0, crate::alias::Root::Slot(_)));
    let callee_has_call = has_any_call(callee_body);
    if !single && !in_loop {
        let inst_cap = match callee_function.inline {
            nanorust_ir::InlineHint::None => Some(if sites >= 6 { 64 } else { INLINE_MULTI_SITE_INSTS_MAX }),
            nanorust_ir::InlineHint::Hint => Some(if sites >= 8 { 96 } else { INLINE_MULTI_SITE_HINT_INSTS_MAX }),
            nanorust_ir::InlineHint::Always | nanorust_ir::InlineHint::Never => None,
        };
        if let Some(cap) = inst_cap {
            let eff_cap = if has_sret_slot_arg && sites < 6 { cap + 64 } else { cap };
            if total_insts > eff_cap {
                return false;
            }
        }
        if callee_slots >= 128 && (graph.order[graph.scc[caller] as usize].len() > 1 || calls_self(caller_body, caller)) {
            return false;
        }
    } else if !single && in_loop && sites >= 4 && callee_has_call {
        let loop_cap = match callee_function.inline {
            nanorust_ir::InlineHint::None => Some(110),
            nanorust_ir::InlineHint::Hint => Some(180),
            nanorust_ir::InlineHint::Always | nanorust_ir::InlineHint::Never => None,
        };
        if let Some(cap) = loop_cap
            && total_insts > cap
        {
            return false;
        }
    }
    let base_limit = match callee_function.inline {
        nanorust_ir::InlineHint::Always => INLINE_ALWAYS_COST_MAX,
        nanorust_ir::InlineHint::Hint => INLINE_HINT_COST_MAX,
        nanorust_ir::InlineHint::None => INLINE_COST_MAX,
        nanorust_ir::InlineHint::Never => return false,
    };
    let limit = if in_loop {
        if !single && sites >= 6 && callee_has_call && callee_function.inline != nanorust_ir::InlineHint::Always {
            base_limit
        } else if callee_function.inline == nanorust_ir::InlineHint::Hint && !single && callee_has_call {
            base_limit.saturating_add(60)
        } else {
            base_limit.saturating_mul(2)
        }
    } else if !single && sites >= 6 && callee_function.inline != nanorust_ir::InlineHint::Always {
        base_limit.saturating_mul(2) / 3
    } else {
        base_limit
    };
    if cost <= limit {
        return true;
    }
    let single_limit = if in_loop && has_slot_arg {
        INLINE_SINGLE_SITE_LOOP_SLOT_COST_MAX
    } else if in_loop {
        INLINE_SINGLE_SITE_LOOP_COST_MAX
    } else if has_slot_arg {
        INLINE_SINGLE_SITE_SLOT_COST_MAX
    } else {
        INLINE_SINGLE_SITE_COST_MAX
    };
    if single && cost <= single_limit {
        return true;
    }
    let sret_bonus = if has_sret_slot_arg { INLINE_SRET_SLOT_BONUS } else { 0 };
    cost <= limit.saturating_mul(INLINE_SITE_COST_FACTOR).saturating_add(sret_bonus)
        && site_cost(callee_body, caller_body, args)
            .saturating_add(invoke_penalty)
            .saturating_sub(sret_bonus)
            <= limit
}

struct Cloner<'a> {
    src: &'a Body,
    values: IndexVec<Value, Value>,
    blocks: IndexVec<Block, Block>,
    slots: IndexVec<StackSlot, StackSlot>,
}

impl Cloner<'_> {
    fn value(&self, value: Value) -> Value {
        let mapped = self.values[value];
        assert!(mapped.0 != u32::MAX, "value cloned before its definition");
        mapped
    }

    fn list(&self, dst: &mut Body, list: nanorust_ir::ValueList) -> nanorust_ir::ValueList {
        let values: Vec<Value> = self.src.list(list).iter().map(|value| self.value(*value)).collect();
        dst.make_list(&values)
    }

    fn call(&self, dst: &mut Body, call: BlockCall) -> BlockCall {
        let data = self.src.block_call(call);
        let args: Vec<Value> = self.src.list(data.args).iter().map(|value| self.value(*value)).collect();
        dst.make_block_call(self.blocks[data.block], &args)
    }

    fn table(&self, dst: &mut Body, table: JumpTable) -> JumpTable {
        let data = self.src.jump_tables[table].clone();
        let cases = data.cases.iter().map(|(key, call)| (*key, self.call(dst, *call))).collect();
        let default = self.call(dst, data.default);
        dst.make_jump_table(cases, default)
    }
}

fn inline_site(
    body: &mut Body,
    block: Block,
    position: usize,
    callee: &Body,
    resume: Option<FuncId>,
    nounwind: &GrowableBitSet<FuncId>,
) -> (Block, bool, Vec<Block>) {
    let call_inst = body.blocks[block].insts[position];
    let call_data = body.insts[call_inst];
    let (args, normal, cleanup_info) = match call_data {
        InstData::Call { args, .. } => (body.list(args).to_vec(), None, None),
        InstData::Invoke { args, normal, cleanup, .. } => {
            let target = body.block_call(cleanup).block;
            let cargs = body.block_call_args(cleanup).to_vec();
            (body.list(args).to_vec(), Some(normal), Some((target, cargs)))
        }
        _ => unreachable!("inline site is a call"),
    };
    let results = body.inst_results(call_inst).to_vec();
    let cont = body.make_block();
    body.blocks[cont].cold = body.blocks[block].cold;
    let tail: Vec<Inst> = body.blocks[block].insts.split_off(position + 1);
    body.blocks[block].insts.pop();
    for (index, result) in results.iter().enumerate() {
        body.values[*result].def = ValueDef::Param(cont, index as u32);
        body.blocks[cont].params.push(*result);
    }
    match normal {
        None => body.blocks[cont].insts = tail,
        Some(normal) => {
            assert!(tail.is_empty(), "invoke ends its block");
            let jump = body.make_inst(InstData::Jump { dest: normal }, &[]);
            body.blocks[cont].insts.push(jump);
        }
    }
    let mut cloner = Cloner {
        src: callee,
        values: IndexVec::from_elem_n(Value(u32::MAX), callee.values.len()),
        blocks: IndexVec::from_elem_n(Block(u32::MAX), callee.blocks.len()),
        slots: IndexVec::with_capacity(callee.slots.len()),
    };
    for slot in &callee.slots {
        cloner.slots.push(body.make_slot(slot.size, slot.align));
    }
    let entry = callee.entry();
    let mut args = args;
    if armed(Canary::OptInline) && args.len() >= 2 && body.value_type(args[0]) == body.value_type(args[1]) {
        args.swap(0, 1);
    }
    for (param, arg) in callee.block_params(entry).iter().zip(&args) {
        cloner.values[*param] = *arg;
    }
    let caller_cold = body.blocks[block].cold;
    let callee_reachable = reachable_blocks(callee);
    let mut new_blocks = Vec::with_capacity(callee.layout.len());
    for src_block in &callee.layout {
        if !callee_reachable.contains(*src_block) {
            continue;
        }
        let dst_block = body.make_block();
        body.blocks[dst_block].cold = caller_cold || callee.blocks[*src_block].cold;
        body.blocks[dst_block].catch = callee.blocks[*src_block].catch;
        cloner.blocks[*src_block] = dst_block;
        new_blocks.push(dst_block);
        if *src_block != entry {
            for param in callee.block_params(*src_block) {
                let value = body.append_block_param(dst_block, callee.value_type(*param));
                cloner.values[*param] = value;
            }
        }
    }
    let mut pending: Vec<(Inst, Inst)> = Vec::new();
    let mut has_return = false;
    for src_block in &callee.layout {
        if !callee_reachable.contains(*src_block) {
            continue;
        }
        let dst_block = cloner.blocks[*src_block];
        for src_inst in &callee.blocks[*src_block].insts {
            let types: Vec<nanorust_ir::Type> = callee
                .inst_results(*src_inst)
                .iter()
                .map(|value| callee.value_type(*value))
                .collect();
            let dst_inst = body.make_inst(InstData::Unreachable, &types);
            for (src_value, dst_value) in callee.inst_results(*src_inst).iter().zip(body.inst_results(dst_inst).to_vec()) {
                cloner.values[*src_value] = dst_value;
            }
            body.blocks[dst_block].insts.push(dst_inst);
            pending.push((*src_inst, dst_inst));
        }
    }
    for (src_inst, dst_inst) in pending {
        let mut data = callee.insts[src_inst];
        Body::map_direct_args(&mut data, |value| cloner.value(value));
        let data = match data {
            InstData::StackAddr { slot, offset } => InstData::StackAddr {
                slot: cloner.slots[slot],
                offset,
            },
            InstData::Call { callee, args } => InstData::Call {
                callee,
                args: cloner.list(body, args),
            },
            InstData::TailCall { callee, args } => InstData::TailCall {
                callee,
                args: cloner.list(body, args),
            },
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => InstData::Invoke {
                callee,
                args: cloner.list(body, args),
                normal: cloner.call(body, normal),
                cleanup: cloner.call(body, cleanup),
            },
            InstData::Arm { op, args } => InstData::Arm {
                op,
                args: cloner.list(body, args),
            },
            InstData::Kernel { kernel, args } => InstData::Kernel {
                kernel,
                args: cloner.list(body, args),
            },
            InstData::X86 { op, imm, args } => InstData::X86 {
                op,
                imm,
                args: cloner.list(body, args),
            },
            InstData::Shuffle { args, mask } => InstData::Shuffle {
                args,
                mask: body.make_shuffle(callee.shuffles[mask as usize]),
            },
            InstData::Jump { dest } => InstData::Jump {
                dest: cloner.call(body, dest),
            },
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => InstData::Brif {
                cond,
                then_dest: cloner.call(body, then_dest),
                else_dest: cloner.call(body, else_dest),
            },
            InstData::Switch { arg, table } => InstData::Switch {
                arg,
                table: cloner.table(body, table),
            },
            InstData::Return { args } => {
                has_return = true;
                let values: Vec<Value> = callee.list(args).iter().map(|value| cloner.value(*value)).collect();
                InstData::Jump {
                    dest: body.make_block_call(cont, &values),
                }
            }
            InstData::Iconst { ty, imm } if armed(Canary::OptInline) => InstData::Iconst {
                ty,
                imm: (imm ^ 1) & ty.mask(),
            },
            other => other,
        };
        body.insts[dst_inst] = data;
    }
    let inserted = if let Some((cleanup_target, cleanup_args)) = cleanup_info {
        let mut expanded = Vec::with_capacity(new_blocks.len() + 1);
        for dst_block in new_blocks {
            let has_call = body.blocks[dst_block]
                .insts
                .iter()
                .any(|inst| matches!(body.insts[*inst], InstData::Call { .. }));
            if !has_call {
                expanded.push(dst_block);
                continue;
            }
            let insts = std::mem::take(&mut body.blocks[dst_block].insts);
            let cold = body.blocks[dst_block].cold;
            let mut cur = dst_block;
            expanded.push(cur);
            for inst in insts {
                if let InstData::Call { callee, args } = body.insts[inst] {
                    if let Callee::Direct(func) = callee {
                        if Some(func) == resume {
                            let exn = body.list(args)[0];
                            let mut jump_args = Vec::with_capacity(1 + cleanup_args.len());
                            jump_args.push(exn);
                            jump_args.extend_from_slice(&cleanup_args);
                            let dest = body.make_block_call(cleanup_target, &jump_args);
                            body.insts[inst] = InstData::Jump { dest };
                            body.blocks[cur].insts.push(inst);
                            break;
                        }
                        if nounwind.contains(func) {
                            body.blocks[cur].insts.push(inst);
                            continue;
                        }
                    }
                    let after = body.make_block();
                    body.blocks[after].cold = cold;
                    let normal = body.make_block_call(after, &[]);
                    let cleanup = body.make_block_call(cleanup_target, &cleanup_args);
                    body.insts[inst] = InstData::Invoke {
                        callee,
                        args,
                        normal,
                        cleanup,
                    };
                    body.blocks[cur].insts.push(inst);
                    cur = after;
                    expanded.push(cur);
                } else {
                    body.blocks[cur].insts.push(inst);
                }
            }
        }
        expanded.push(cont);
        expanded
    } else {
        let mut inserted = new_blocks;
        inserted.push(cont);
        inserted
    };
    let dest = body.make_block_call(cloner.blocks[entry], &[]);
    let jump = body.make_inst(InstData::Jump { dest }, &[]);
    body.blocks[block].insts.push(jump);
    (cont, has_return, inserted)
}

pub fn is_stub(body: &Body) -> bool {
    body.layout.len() == 1 && body.blocks[body.layout[0]].insts.len() == 1 && {
        let inst = body.blocks[body.layout[0]].insts[0];
        matches!(body.insts[inst], InstData::Unreachable)
    }
}

pub fn strip_noop_calls(module: &mut Module) -> bool {
    let count = module.funcs.len();
    let mut is_noop = DenseBitSet::new_empty(count);
    let mut any_noop = false;
    for (id, func) in module.funcs.iter_enumerated() {
        if !matches!(func.linkage, Linkage::Local | Linkage::Export | Linkage::Weak)
            || func.inline == nanorust_ir::InlineHint::Never
            || !func.sig.returns.is_empty()
        {
            continue;
        }
        let Some(body) = &func.body else { continue };
        let entry = body.entry();
        let insts = &body.blocks[entry].insts;
        if insts.len() == 1
            && let InstData::Return { args } = body.insts[insts[0]]
            && body.list(args).is_empty()
        {
            is_noop.insert(id);
            any_noop = true;
        }
    }
    if !any_noop {
        return false;
    }
    let mut changed = false;
    for func in &mut module.funcs {
        let Some(body) = &mut func.body else { continue };
        let mut fn_changed = false;
        let mut invoke_changed = false;
        for &block in &body.layout {
            let insts = &mut body.blocks[block].insts;
            let mut w = 0usize;
            for r in 0..insts.len() {
                let inst = insts[r];
                match body.insts[inst] {
                    InstData::Call {
                        callee: Callee::Direct(cid),
                        ..
                    } if is_noop.contains(cid) => {
                        fn_changed = true;
                        continue;
                    }
                    InstData::Invoke {
                        callee: Callee::Direct(cid),
                        normal,
                        ..
                    } if is_noop.contains(cid) => {
                        body.insts[inst] = InstData::Jump { dest: normal };
                        fn_changed = true;
                        invoke_changed = true;
                    }
                    _ => {}
                }
                insts[w] = inst;
                w += 1;
            }
            insts.truncate(w);
        }
        if fn_changed {
            if invoke_changed {
                crate::util::remove_unreachable(body);
            }
            crate::dce::run(body);
            changed = true;
        }
    }
    changed
}

pub fn strip_dead_locals(module: &mut Module) {
    let count = module.funcs.len();
    let mut live = DenseBitSet::new_empty(count);
    let mut work: Vec<FuncId> = Vec::new();
    for (func, function) in module.funcs.iter_enumerated() {
        if function.linkage != Linkage::Local && function.linkage != Linkage::Import {
            live.insert(func);
            work.push(func);
        }
    }
    for data in &module.datas {
        if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &data.init {
            for reloc in relocs {
                if let nanorust_ir::SymbolRef::Func(func) = reloc.target
                    && live.insert(func)
                {
                    work.push(func);
                }
            }
        }
    }
    while let Some(func) = work.pop() {
        let Some(body) = &module.funcs[func].body else {
            continue;
        };
        for &block in &body.layout {
            for &inst in &body.blocks[block].insts {
                let target = match body.insts[inst] {
                    InstData::Call {
                        callee: Callee::Direct(f), ..
                    }
                    | InstData::TailCall {
                        callee: Callee::Direct(f), ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(f), ..
                    }
                    | InstData::FuncAddr { func: f } => Some(f),
                    _ => None,
                };
                if let Some(target) = target
                    && live.insert(target)
                {
                    work.push(target);
                }
            }
        }
    }
    for (func, function) in module.funcs.iter_enumerated_mut() {
        if function.linkage != Linkage::Local || live.contains(func) {
            continue;
        }
        let Some(body) = &function.body else { continue };
        if is_stub(body) {
            continue;
        }
        function.body = Some(make_stub(&function.sig));
    }
}

fn make_stub(sig: &nanorust_ir::Signature) -> Body {
    let mut stub = Body::default();
    let entry = stub.make_block();
    stub.layout.push(entry);
    for ty in sig.param_types() {
        stub.append_block_param(entry, ty);
    }
    stub.append_inst(entry, InstData::Unreachable, &[]);
    stub
}

fn strip_lto_suffix(name: &str) -> Option<&str> {
    if !name.starts_with("_R") && !name.starts_with("_ZN") {
        return None;
    }
    if let Some(pos) = name.rfind(".lto") {
        let rest = &name[pos + 4..];
        let mut parts = rest.split('.');
        if let (Some(a), Some(b), None) = (parts.next(), parts.next(), parts.next())
            && !a.is_empty()
            && !b.is_empty()
            && a.bytes().all(|c| c.is_ascii_digit())
            && b.bytes().all(|c| c.is_ascii_digit())
        {
            return Some(&name[..pos]);
        }
    }
    Some(name)
}

fn fnv_mix(h: &mut u64, v: u64) {
    *h ^= v;
    *h = h.wrapping_mul(0x100000001b3);
}

fn fnv_hash_any<T: std::hash::Hash>(val: &T) -> u64 {
    struct Fnv(u64);
    impl std::hash::Hasher for Fnv {
        fn finish(&self) -> u64 {
            self.0
        }
        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.0 ^= u64::from(b);
                self.0 = self.0.wrapping_mul(0x100000001b3);
            }
        }
    }
    let mut f = Fnv(0xcbf29ce484222325);
    std::hash::Hash::hash(val, &mut f);
    std::hash::Hasher::finish(&f)
}

fn body_fingerprint(function: &nanorust_ir::Function, self_id: FuncId, body: &Body) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    fnv_mix(&mut h, function.target_features);
    fnv_mix(&mut h, u64::from(function.cold));
    fnv_mix(&mut h, fnv_hash_any(&function.sig));
    fnv_mix(&mut h, body.layout.len() as u64);
    let mut block_ord = IndexVec::from_elem_n(u32::MAX, body.blocks.len());
    for (ord, &block) in body.layout.iter().enumerate() {
        block_ord[block] = ord as u32;
    }
    let mut val_ord = IndexVec::from_elem_n(u32::MAX, body.values.len());
    let mut next_val = 0u32;
    for &block in &body.layout {
        let data = &body.blocks[block];
        fnv_mix(&mut h, u64::from(data.cold));
        fnv_mix(&mut h, u64::from(data.catch));
        let params = body.block_params(block);
        fnv_mix(&mut h, params.len() as u64);
        for &p in params {
            val_ord[p] = next_val;
            next_val += 1;
            fnv_mix(&mut h, body.value_type(p) as u64);
        }
        fnv_mix(&mut h, data.insts.len() as u64);
        for &inst in &data.insts {
            for &r in body.inst_results(inst) {
                val_ord[r] = next_val;
                next_val += 1;
                fnv_mix(&mut h, body.value_type(r) as u64);
            }
        }
    }
    let mut slot_ord = IndexVec::from_elem_n(u32::MAX, body.slots.len());
    let mut next_slot = 0u32;
    let map_f = |f: FuncId| -> u64 { if f == self_id { u64::MAX } else { u64::from(f.0) } };
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            let d = body.insts[inst];
            fnv_mix(&mut h, fnv_hash_any(&std::mem::discriminant(&d)));
            match d {
                InstData::Iconst { ty, imm } => {
                    fnv_mix(&mut h, ty as u64);
                    fnv_mix(&mut h, imm as u64 ^ ((imm >> 64) as u64));
                }
                InstData::Fconst { ty, bits } => {
                    fnv_mix(&mut h, ty as u64);
                    fnv_mix(&mut h, bits);
                }
                InstData::StackAddr { slot, offset } => {
                    let s = slot_ord[slot];
                    let s = if s == u32::MAX {
                        let id = next_slot;
                        next_slot += 1;
                        slot_ord[slot] = id;
                        let sd = body.slots[slot];
                        fnv_mix(&mut h, u64::from(sd.size));
                        fnv_mix(&mut h, u64::from(sd.align));
                        id
                    } else {
                        s
                    };
                    fnv_mix(&mut h, u64::from(s));
                    fnv_mix(&mut h, offset as u64);
                }
                InstData::FuncAddr { func } => fnv_mix(&mut h, map_f(func)),
                InstData::DataAddr { data, offset } => {
                    fnv_mix(&mut h, u64::from(data.0));
                    fnv_mix(&mut h, offset as u64);
                }
                InstData::TlsAddr { data } => fnv_mix(&mut h, u64::from(data.0)),
                InstData::Call { callee, args } | InstData::TailCall { callee, args } => {
                    match callee {
                        Callee::Direct(f) => fnv_mix(&mut h, map_f(f)),
                        Callee::Indirect(sig) => fnv_mix(&mut h, u64::from(sig.0) ^ 0x55aa55aa),
                    }
                    for &a in body.list(args) {
                        fnv_mix(&mut h, u64::from(val_ord[a]));
                    }
                }
                InstData::Invoke {
                    callee,
                    args,
                    normal,
                    cleanup,
                } => {
                    match callee {
                        Callee::Direct(f) => fnv_mix(&mut h, map_f(f)),
                        Callee::Indirect(sig) => fnv_mix(&mut h, u64::from(sig.0) ^ 0x55aa55aa),
                    }
                    for &a in body.list(args) {
                        fnv_mix(&mut h, u64::from(val_ord[a]));
                    }
                    fnv_mix(&mut h, u64::from(block_ord[body.block_call(normal).block]));
                    fnv_mix(&mut h, u64::from(block_ord[body.block_call(cleanup).block]));
                }
                _ => {
                    for a in body.inst_args(inst) {
                        fnv_mix(&mut h, u64::from(val_ord[a]));
                    }
                }
            }
        }
    }
    h
}

fn funcs_structurally_equal(
    fa: &nanorust_ir::Function,
    id_a: FuncId,
    fb: &nanorust_ir::Function,
    id_b: FuncId,
    match_inline: bool,
) -> bool {
    if fa.sig != fb.sig || fa.target_features != fb.target_features || fa.cold != fb.cold || (match_inline && fa.inline != fb.inline) {
        return false;
    }
    let (Some(a), Some(b)) = (&fa.body, &fb.body) else {
        return false;
    };
    if a.layout.len() != b.layout.len() {
        return false;
    }
    let mut b_ord_a = IndexVec::from_elem_n(u32::MAX, a.blocks.len());
    let mut b_ord_b = IndexVec::from_elem_n(u32::MAX, b.blocks.len());
    for (ord, (&ba, &bb)) in a.layout.iter().zip(b.layout.iter()).enumerate() {
        b_ord_a[ba] = ord as u32;
        b_ord_b[bb] = ord as u32;
    }
    let mut v_ord_a = IndexVec::from_elem_n(u32::MAX, a.values.len());
    let mut v_ord_b = IndexVec::from_elem_n(u32::MAX, b.values.len());
    let mut next_v = 0u32;
    for (&ba, &bb) in a.layout.iter().zip(b.layout.iter()) {
        let da = &a.blocks[ba];
        let db = &b.blocks[bb];
        if da.cold != db.cold || da.catch != db.catch || da.insts.len() != db.insts.len() {
            return false;
        }
        let pa = a.block_params(ba);
        let pb = b.block_params(bb);
        if pa.len() != pb.len() {
            return false;
        }
        for (&va, &vb) in pa.iter().zip(pb.iter()) {
            if a.value_type(va) != b.value_type(vb) {
                return false;
            }
            v_ord_a[va] = next_v;
            v_ord_b[vb] = next_v;
            next_v += 1;
        }
        for (&ia, &ib) in da.insts.iter().zip(db.insts.iter()) {
            let ra = a.inst_results(ia);
            let rb = b.inst_results(ib);
            if ra.len() != rb.len() {
                return false;
            }
            for (&va, &vb) in ra.iter().zip(rb.iter()) {
                if a.value_type(va) != b.value_type(vb) {
                    return false;
                }
                v_ord_a[va] = next_v;
                v_ord_b[vb] = next_v;
                next_v += 1;
            }
        }
    }
    let mut s_ord_a = IndexVec::from_elem_n(u32::MAX, a.slots.len());
    let mut s_ord_b = IndexVec::from_elem_n(u32::MAX, b.slots.len());
    let mut next_s = 0u32;
    let eq_val = |va: Value, vb: Value| v_ord_a[va] == v_ord_b[vb] && v_ord_a[va] != u32::MAX;
    let eq_list = |la: nanorust_ir::ValueList, lb: nanorust_ir::ValueList| {
        let sa = a.list(la);
        let sb = b.list(lb);
        sa.len() == sb.len() && sa.iter().zip(sb.iter()).all(|(&va, &vb)| eq_val(va, vb))
    };
    let eq_bc = |ca: BlockCall, cb: BlockCall| {
        let ba = a.block_call(ca);
        let bb = b.block_call(cb);
        b_ord_a[ba.block] == b_ord_b[bb.block] && b_ord_a[ba.block] != u32::MAX && eq_list(ba.args, bb.args)
    };
    let eq_func = |fa_id: FuncId, fb_id: FuncId| {
        if fa_id == id_a && fb_id == id_b {
            true
        } else {
            fa_id != id_a && fb_id != id_b && fa_id == fb_id
        }
    };
    let eq_callee = |ca: Callee, cb: Callee| match (ca, cb) {
        (Callee::Direct(x), Callee::Direct(y)) => eq_func(x, y),
        (Callee::Indirect(x), Callee::Indirect(y)) => x == y,
        _ => false,
    };
    for (&ba, &bb) in a.layout.iter().zip(b.layout.iter()) {
        let da = &a.blocks[ba];
        let db = &b.blocks[bb];
        for (&ia, &ib) in da.insts.iter().zip(db.insts.iter()) {
            let x = a.insts[ia];
            let y = b.insts[ib];
            let same = match (x, y) {
                (InstData::Iconst { ty: t1, imm: x }, InstData::Iconst { ty: t2, imm: y }) => t1 == t2 && x == y,
                (InstData::Fconst { ty: t1, bits: x }, InstData::Fconst { ty: t2, bits: y }) => t1 == t2 && x == y,
                (InstData::Binary { op: o1, args: a1 }, InstData::Binary { op: o2, args: a2 }) => {
                    o1 == o2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (InstData::Unary { op: o1, arg: a1 }, InstData::Unary { op: o2, arg: a2 }) => o1 == o2 && eq_val(a1, a2),
                (InstData::Icmp { cond: c1, args: a1 }, InstData::Icmp { cond: c2, args: a2 }) => {
                    c1 == c2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (InstData::Fcmp { cond: c1, args: a1 }, InstData::Fcmp { cond: c2, args: a2 }) => {
                    c1 == c2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (InstData::Overflow { op: o1, args: a1 }, InstData::Overflow { op: o2, args: a2 }) => {
                    o1 == o2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (InstData::Cast { op: o1, to: t1, arg: a1 }, InstData::Cast { op: o2, to: t2, arg: a2 }) => {
                    o1 == o2 && t1 == t2 && eq_val(a1, a2)
                }
                (InstData::Select { args: a1 }, InstData::Select { args: a2 }) => {
                    eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]) && eq_val(a1[2], a2[2])
                }
                (InstData::StackAddr { slot: s1, offset: o1 }, InstData::StackAddr { slot: s2, offset: o2 }) => {
                    if o1 != o2 {
                        false
                    } else {
                        let k1 = s_ord_a[s1];
                        let k2 = s_ord_b[s2];
                        if k1 == u32::MAX && k2 == u32::MAX {
                            if a.slots[s1] != b.slots[s2] {
                                false
                            } else {
                                s_ord_a[s1] = next_s;
                                s_ord_b[s2] = next_s;
                                next_s += 1;
                                true
                            }
                        } else {
                            k1 == k2
                        }
                    }
                }
                (InstData::FuncAddr { func: f1 }, InstData::FuncAddr { func: f2 }) => eq_func(f1, f2),
                (InstData::DataAddr { data: d1, offset: o1 }, InstData::DataAddr { data: d2, offset: o2 }) => d1 == d2 && o1 == o2,
                (InstData::TlsAddr { data: d1 }, InstData::TlsAddr { data: d2 }) => d1 == d2,
                (
                    InstData::Load {
                        ty: t1,
                        flags: f1,
                        offset: o1,
                        addr: a1,
                    },
                    InstData::Load {
                        ty: t2,
                        flags: f2,
                        offset: o2,
                        addr: a2,
                    },
                ) => t1 == t2 && f1 == f2 && o1 == o2 && eq_val(a1, a2),
                (
                    InstData::Store {
                        flags: f1,
                        offset: o1,
                        args: a1,
                    },
                    InstData::Store {
                        flags: f2,
                        offset: o2,
                        args: a2,
                    },
                ) => f1 == f2 && o1 == o2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]),
                (
                    InstData::AtomicLoad {
                        ty: t1,
                        order: o1,
                        addr: a1,
                    },
                    InstData::AtomicLoad {
                        ty: t2,
                        order: o2,
                        addr: a2,
                    },
                ) => t1 == t2 && o1 == o2 && eq_val(a1, a2),
                (InstData::AtomicStore { order: o1, args: a1 }, InstData::AtomicStore { order: o2, args: a2 }) => {
                    o1 == o2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (
                    InstData::AtomicRmw {
                        ty: t1,
                        op: op1,
                        order: o1,
                        args: a1,
                    },
                    InstData::AtomicRmw {
                        ty: t2,
                        op: op2,
                        order: o2,
                        args: a2,
                    },
                ) => t1 == t2 && op1 == op2 && o1 == o2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]),
                (
                    InstData::AtomicCas {
                        ty: t1,
                        success: s1,
                        failure: f1,
                        args: a1,
                    },
                    InstData::AtomicCas {
                        ty: t2,
                        success: s2,
                        failure: f2,
                        args: a2,
                    },
                ) => t1 == t2 && s1 == s2 && f1 == f2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]) && eq_val(a1[2], a2[2]),
                (InstData::Fence { order: o1 }, InstData::Fence { order: o2 }) => o1 == o2,
                (InstData::Memcpy { args: a1 }, InstData::Memcpy { args: a2 })
                | (InstData::Memmove { args: a1 }, InstData::Memmove { args: a2 })
                | (InstData::Memset { args: a1 }, InstData::Memset { args: a2 }) => {
                    eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]) && eq_val(a1[2], a2[2])
                }
                (InstData::Call { callee: c1, args: a1 }, InstData::Call { callee: c2, args: a2 })
                | (InstData::TailCall { callee: c1, args: a1 }, InstData::TailCall { callee: c2, args: a2 }) => {
                    eq_callee(c1, c2) && eq_list(a1, a2)
                }
                (
                    InstData::Invoke {
                        callee: c1,
                        args: a1,
                        normal: n1,
                        cleanup: cl1,
                    },
                    InstData::Invoke {
                        callee: c2,
                        args: a2,
                        normal: n2,
                        cleanup: cl2,
                    },
                ) => eq_callee(c1, c2) && eq_list(a1, a2) && eq_bc(n1, n2) && eq_bc(cl1, cl2),
                (InstData::Jump { dest: d1 }, InstData::Jump { dest: d2 }) => eq_bc(d1, d2),
                (
                    InstData::Brif {
                        cond: c1,
                        then_dest: t1,
                        else_dest: e1,
                    },
                    InstData::Brif {
                        cond: c2,
                        then_dest: t2,
                        else_dest: e2,
                    },
                ) => eq_val(c1, c2) && eq_bc(t1, t2) && eq_bc(e1, e2),
                (InstData::Switch { arg: a1, table: t1 }, InstData::Switch { arg: a2, table: t2 }) => {
                    if !eq_val(a1, a2) {
                        false
                    } else {
                        let jt1 = &a.jump_tables[t1];
                        let jt2 = &b.jump_tables[t2];
                        jt1.cases.len() == jt2.cases.len()
                            && eq_bc(jt1.default, jt2.default)
                            && jt1
                                .cases
                                .iter()
                                .zip(jt2.cases.iter())
                                .all(|((k1, c1), (k2, c2))| k1 == k2 && eq_bc(*c1, *c2))
                    }
                }
                (InstData::Return { args: v1 }, InstData::Return { args: v2 }) => eq_list(v1, v2),
                (InstData::Trap, InstData::Trap) | (InstData::Unreachable, InstData::Unreachable) => true,
                (
                    InstData::Vector {
                        op: o1,
                        lanes: l1,
                        args: a1,
                    },
                    InstData::Vector {
                        op: o2,
                        lanes: l2,
                        args: a2,
                    },
                ) => o1 == o2 && l1 == l2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]),
                (
                    InstData::VectorShift {
                        op: o1,
                        lanes: l1,
                        args: a1,
                    },
                    InstData::VectorShift {
                        op: o2,
                        lanes: l2,
                        args: a2,
                    },
                ) => o1 == o2 && l1 == l2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]),
                (InstData::Splat { lanes: l1, arg: a1 }, InstData::Splat { lanes: l2, arg: a2 }) => l1 == l2 && eq_val(a1, a2),
                (
                    InstData::ExtractLane {
                        lanes: l1,
                        lane: n1,
                        arg: a1,
                    },
                    InstData::ExtractLane {
                        lanes: l2,
                        lane: n2,
                        arg: a2,
                    },
                ) => l1 == l2 && n1 == n2 && eq_val(a1, a2),
                (
                    InstData::InsertLane {
                        lanes: l1,
                        lane: n1,
                        args: a1,
                    },
                    InstData::InsertLane {
                        lanes: l2,
                        lane: n2,
                        args: a2,
                    },
                ) => l1 == l2 && n1 == n2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]),
                (InstData::Shuffle { args: a1, mask: m1 }, InstData::Shuffle { args: a2, mask: m2 }) => {
                    a.shuffles[m1 as usize] == b.shuffles[m2 as usize] && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (InstData::Movemask { lanes: l1, arg: a1 }, InstData::Movemask { lanes: l2, arg: a2 }) => l1 == l2 && eq_val(a1, a2),
                (
                    InstData::VectorReduce {
                        op: o1,
                        lanes: l1,
                        arg: a1,
                    },
                    InstData::VectorReduce {
                        op: o2,
                        lanes: l2,
                        arg: a2,
                    },
                ) => o1 == o2 && l1 == l2 && eq_val(a1, a2),
                (InstData::X86 { op: o1, imm: i1, args: a1 }, InstData::X86 { op: o2, imm: i2, args: a2 }) => {
                    o1 == o2 && i1 == i2 && eq_list(a1, a2)
                }
                (InstData::Arm { op: o1, args: a1 }, InstData::Arm { op: o2, args: a2 }) => o1 == o2 && eq_list(a1, a2),
                (InstData::Kernel { kernel: k1, args: a1 }, InstData::Kernel { kernel: k2, args: a2 }) => k1 == k2 && eq_list(a1, a2),
                _ => false,
            };
            if !same {
                return false;
            }
        }
    }
    true
}

pub fn dedup_local_funcs(module: &mut Module, match_inline: bool) -> bool {
    let count = module.funcs.len();
    if count < 2 {
        return false;
    }
    let mut any_merged = false;
    for _round in 0..3 {
        let mut addr_taken = DenseBitSet::new_empty(count);
        for function in &module.funcs {
            let Some(body) = &function.body else {
                continue;
            };
            if is_stub(body) {
                continue;
            }
            for &block in &body.layout {
                for &inst in &body.blocks[block].insts {
                    if let InstData::FuncAddr { func } = body.insts[inst] {
                        addr_taken.insert(func);
                    }
                }
            }
        }
        for data in &module.datas {
            if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &data.init {
                for reloc in relocs {
                    if let nanorust_ir::SymbolRef::Func(func) = reloc.target {
                        addr_taken.insert(func);
                    }
                }
            }
        }
        let mut buckets: BTreeMap<u64, Vec<FuncId>> = BTreeMap::new();
        for (func, function) in module.funcs.iter_enumerated() {
            if function.linkage != Linkage::Local {
                continue;
            }
            let Some(body) = &function.body else {
                continue;
            };
            if is_stub(body) {
                continue;
            }
            if addr_taken.contains(func) && strip_lto_suffix(&function.name).is_none() {
                continue;
            }
            let fp = body_fingerprint(function, func, body);
            buckets.entry(fp).or_default().push(func);
        }
        let mut remap: IndexVec<FuncId, FuncId> = module.funcs.indices().collect();
        let mut merged_any_round = false;
        for indices in buckets.values() {
            if indices.len() < 2 {
                continue;
            }
            let mut reps: Vec<FuncId> = Vec::new();
            for &idx in indices {
                let mut found = None;
                for &rep in &reps {
                    let allow = (!addr_taken.contains(rep) && !addr_taken.contains(idx))
                        || (strip_lto_suffix(&module.funcs[rep].name).is_some()
                            && strip_lto_suffix(&module.funcs[rep].name) == strip_lto_suffix(&module.funcs[idx].name));
                    if allow && funcs_structurally_equal(&module.funcs[rep], rep, &module.funcs[idx], idx, match_inline) {
                        found = Some(rep);
                        break;
                    }
                }
                if let Some(rep) = found {
                    remap[idx] = rep;
                    merged_any_round = true;
                } else {
                    reps.push(idx);
                }
            }
        }
        if !merged_any_round {
            break;
        }
        any_merged = true;
        for (func, function) in module.funcs.iter_enumerated_mut() {
            let Some(body) = &mut function.body else {
                continue;
            };
            if remap[func] != func {
                *body = make_stub(&function.sig);
                continue;
            }
            if is_stub(body) {
                continue;
            }
            for inst in &mut body.insts {
                match inst {
                    InstData::Call {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::TailCall {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::FuncAddr { func: target } => {
                        *target = remap[*target];
                    }
                    _ => {}
                }
            }
        }
        for data in &mut module.datas {
            if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &mut data.init {
                for reloc in relocs {
                    if let nanorust_ir::SymbolRef::Func(target) = &mut reloc.target {
                        *target = remap[*target];
                    }
                }
            }
        }
    }
    any_merged
}
