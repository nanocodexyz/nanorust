use nanorust_ir::{
    Block, BlockCall, Body, Callee, FuncId, Inst, InstData, JumpTable, Linkage, Module, ParamKind, StackSlot, Value, ValueDef,
};
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeMap;

pub const INLINE_COST_MAX: u32 = 100;
pub const INLINE_HINT_COST_MAX: u32 = 180;
pub const INLINE_ALWAYS_COST_MAX: u32 = 400;
pub const INLINE_SITE_COST_FACTOR: u32 = 4;
pub const INLINE_SLOT_ARG_BONUS: u32 = 12;
pub const INLINE_CONST_ARG_BONUS: u32 = 4;
pub const INLINE_FUNC_ARG_BONUS: u32 = 16;
pub const INLINE_SINGLE_SITE_COST_MAX: u32 = 600;
pub const INLINE_MULTI_SITE_INSTS_MAX: usize = 1000;
pub const INLINE_SCC_COST_MAX: u32 = 110;
pub const INLINE_SCC_LOOP_COST_MAX: u32 = 140;
pub const INLINE_SCC_MEMBERS_MAX: usize = 16;
pub const INLINE_SCC_SITES_MAX: usize = 4;
pub const INLINE_COLD_COST_MAX: u32 = 4;
pub const INLINE_COLD_BLOCK_COST_MAX: u32 = 2;
pub const CALLER_INSTS_MAX: usize = 40_000;
pub const CALLER_GROWTH_FACTOR: usize = 4;
pub const CALLER_GROWTH_SLACK: usize = 2000;

fn inst_cost(body: &Body, inst: Inst) -> u32 {
    match body.insts[inst.index()] {
        InstData::Iconst { .. } | InstData::Fconst { .. } | InstData::StackAddr { .. } | InstData::Jump { .. } => 0,
        InstData::Call { args, .. } | InstData::Invoke { args, .. } => 2 + args.len() as u32 / 2,
        InstData::Return { .. } => 0,
        _ => 1,
    }
}

fn is_cold_block(body: &Body, block: Block) -> bool {
    if body.blocks[block.index()].cold {
        return true;
    }
    matches!(
        body.terminator(block).map(|inst| body.insts[inst.index()]),
        Some(InstData::Trap | InstData::Unreachable)
    )
}

fn block_cost(body: &Body, block: Block) -> u32 {
    let raw = body.blocks[block.index()]
        .insts
        .iter()
        .fold(0u32, |total, inst| total.saturating_add(inst_cost(body, *inst)));
    if is_cold_block(body, block) {
        let insts = &body.blocks[block.index()].insts;
        if insts.len() == 1 && matches!(body.insts[insts[0].index()], InstData::Trap | InstData::Unreachable) {
            0
        } else {
            raw.min(INLINE_COLD_BLOCK_COST_MAX)
        }
    } else {
        raw
    }
}

pub fn cost(body: &Body) -> u32 {
    body.layout
        .iter()
        .fold(0u32, |total, block| total.saturating_add(block_cost(body, *block)))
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
        match callee.values[value.index()].def {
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
    let mut seen = vec![false; callee.blocks.len()];
    let mut work: Vec<Block> = vec![entry];
    seen[entry.index()] = true;
    let mut total: u32 = 0;
    while let Some(block) = work.pop() {
        total = total.saturating_add(block_cost(callee, block));
        let Some(term) = callee.terminator(block) else { continue };
        let mut push = |call: BlockCall| {
            let target = callee.block_calls[call.index()].block;
            if !seen[target.index()] {
                seen[target.index()] = true;
                work.push(target);
            }
        };
        match callee.insts[term.index()] {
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
                let data = &callee.jump_tables[table.index()];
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
        .saturating_add(INLINE_FUNC_ARG_BONUS.saturating_mul(func_args));
    total.saturating_sub(bonus)
}

pub fn resume_func(module: &Module) -> Option<FuncId> {
    module
        .funcs
        .iter()
        .enumerate()
        .find(|(_, function)| {
            function.name == "_Unwind_Resume"
                && function.linkage == Linkage::Import
                && function.sig.params.len() == 1
                && function.sig.params[0].ty == nanorust_ir::Type::Ptr
                && function.sig.returns.is_empty()
        })
        .map(|(index, _)| FuncId(index as u32))
}

fn is_trivial_resume(body: &Body, target: Block, resume: FuncId) -> bool {
    let mut cur = target;
    let params = body.block_params(cur);
    if params.is_empty() {
        return false;
    }
    let mut exn = params[0];
    for _ in 0..4 {
        let data = &body.blocks[cur.index()];
        if data.catch {
            return false;
        }
        let insts = &data.insts;
        if insts.len() == 1 {
            let InstData::Jump { dest } = body.insts[insts[0].index()] else {
                return false;
            };
            let call = body.block_call(dest);
            let args = body.list(call.args);
            let next_exn = match body.values[exn.index()].def {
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
            } = body.insts[insts[0].index()]
            else {
                return false;
            };
            let list = body.list(args);
            return callee == resume
                && list.len() == 1
                && list[0] == exn
                && matches!(body.insts[insts[1].index()], InstData::Trap | InstData::Unreachable);
        }
        return false;
    }
    false
}

pub fn simplify_trivial_invokes(body: &mut Body, resume: Option<FuncId>) -> bool {
    let Some(resume) = resume else {
        return false;
    };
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
        } = body.insts[term.index()]
        else {
            continue;
        };
        let target = body.block_call(cleanup).block;
        if !is_trivial_resume(body, target, resume) {
            continue;
        }
        body.insts[term.index()] = InstData::Call { callee, args };
        let jump = body.make_inst(InstData::Jump { dest: normal }, &[]);
        body.blocks[block.index()].insts.push(jump);
        changed = true;
    }
    if changed {
        crate::util::remove_unreachable(body);
    }
    changed
}

fn has_unwind(body: &Body) -> bool {
    body.layout.iter().any(|block| {
        body.blocks[block.index()].catch
            || body.blocks[block.index()]
                .insts
                .iter()
                .any(|inst| matches!(body.insts[inst.index()], InstData::Invoke { .. }))
    })
}

fn can_inline_unwind(callee: &Body, resume: Option<FuncId>) -> bool {
    for block in &callee.layout {
        let data = &callee.blocks[block.index()];
        if data.catch {
            return false;
        }
        for (pos, inst) in data.insts.iter().enumerate() {
            if let InstData::Call {
                callee: Callee::Direct(func),
                args,
            } = callee.insts[inst.index()]
                && Some(func) == resume
            {
                let list = callee.list(args);
                if list.len() != 1
                    || !callee.inst_results(*inst).is_empty()
                    || callee.value_type(list[0]) != nanorust_ir::Type::Ptr
                    || pos + 2 != data.insts.len()
                    || !matches!(callee.insts[data.insts[pos + 1].index()], InstData::Trap | InstData::Unreachable)
                {
                    return false;
                }
            }
        }
    }
    true
}

fn reachable_blocks(body: &Body) -> Vec<bool> {
    let mut seen = vec![false; body.blocks.len()];
    if body.layout.is_empty() {
        return seen;
    }
    let entry = body.entry();
    let mut stack = vec![entry];
    seen[entry.index()] = true;
    while let Some(block) = stack.pop() {
        let Some(term) = body.terminator(block) else { continue };
        crate::cfg::for_each_successor(body, term, &mut |call: BlockCall| {
            let target = body.block_calls[call.index()].block;
            if !seen[target.index()] {
                seen[target.index()] = true;
                stack.push(target);
            }
        });
    }
    seen
}

pub struct CallGraph {
    pub order: Vec<Vec<FuncId>>,
    pub scc: Vec<u32>,
    pub sites: Vec<u32>,
    pub address_taken: Vec<bool>,
}

fn direct_callees(body: &Body) -> Vec<FuncId> {
    let mut out = Vec::new();
    for block in &body.layout {
        for inst in &body.blocks[block.index()].insts {
            if let Some(Callee::Direct(func)) = body.callee_of(*inst) {
                out.push(func);
            }
        }
    }
    out
}

pub fn call_graph(module: &Module) -> CallGraph {
    let count = module.funcs.len();
    let mut edges: Vec<Vec<FuncId>> = vec![Vec::new(); count];
    let mut sites = vec![0u32; count];
    let mut address_taken = vec![false; count];
    for data in &module.datas {
        if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &data.init {
            for reloc in relocs {
                if let nanorust_ir::SymbolRef::Func(func) = reloc.target {
                    address_taken[func.index()] = true;
                }
            }
        }
    }
    for (index, function) in module.funcs.iter().enumerate() {
        let Some(body) = &function.body else { continue };
        for callee in direct_callees(body) {
            sites[callee.index()] += 1;
            edges[index].push(callee);
        }
        edges[index].sort_unstable();
        edges[index].dedup();
        for block in &body.layout {
            for inst in &body.blocks[block.index()].insts {
                if let InstData::FuncAddr { func } = body.insts[inst.index()] {
                    address_taken[func.index()] = true;
                }
            }
        }
    }
    let mut tarjan = Tarjan {
        edges: &edges,
        index: vec![u32::MAX; count],
        low: vec![0; count],
        on_stack: vec![false; count],
        stack: Vec::new(),
        next: 0,
        order: Vec::new(),
        scc: vec![u32::MAX; count],
    };
    for func in 0..count {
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
    edges: &'a [Vec<FuncId>],
    index: Vec<u32>,
    low: Vec<u32>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    next: u32,
    order: Vec<Vec<FuncId>>,
    scc: Vec<u32>,
}

impl Tarjan<'_> {
    fn visit(&mut self, root: usize) {
        let mut work: Vec<(usize, usize)> = vec![(root, 0)];
        self.index[root] = self.next;
        self.low[root] = self.next;
        self.next += 1;
        self.stack.push(root);
        self.on_stack[root] = true;
        while let Some((node, child)) = work.pop() {
            if child < self.edges[node].len() {
                work.push((node, child + 1));
                let next = self.edges[node][child].index();
                if self.index[next] == u32::MAX {
                    self.index[next] = self.next;
                    self.low[next] = self.next;
                    self.next += 1;
                    self.stack.push(next);
                    self.on_stack[next] = true;
                    work.push((next, 0));
                } else if self.on_stack[next] {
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
                    self.on_stack[member] = false;
                    self.scc[member] = id;
                    members.push(FuncId::new(member));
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
}

struct InModule<'a> {
    module: &'a Module,
    costs: &'a [u32],
}

impl Source for InModule<'_> {
    fn body(&self, func: FuncId) -> Option<&Body> {
        self.module.func(func).body.as_ref()
    }

    fn cost(&self, func: FuncId) -> u32 {
        self.costs[func.index()]
    }
}

struct Finished<'a> {
    done: &'a [std::sync::OnceLock<(Body, u32)>],
}

impl Source for Finished<'_> {
    fn body(&self, func: FuncId) -> Option<&Body> {
        self.done[func.index()].get().map(|(body, _)| body)
    }

    fn cost(&self, func: FuncId) -> u32 {
        self.done[func.index()].get().map_or(u32::MAX, |(_, cost)| *cost)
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
}

fn has_direct_call(body: &Body) -> bool {
    for block in &body.layout {
        for inst in &body.blocks[block.index()].insts {
            if matches!(
                body.insts[inst.index()],
                InstData::Call {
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
        for inst in &body.blocks[block.index()].insts {
            if matches!(
                body.insts[inst.index()],
                InstData::Call {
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

fn loop_blocks(body: &Body) -> Vec<bool> {
    let mut in_loop = vec![false; body.blocks.len()];
    if body.layout.len() <= 1 || !has_direct_call(body) {
        return in_loop;
    }
    let cfg = crate::cfg::Cfg::new(body);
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
        in_loop[header.index()] = true;
        while let Some(block) = work.pop() {
            if in_loop[block.index()] {
                continue;
            }
            in_loop[block.index()] = true;
            for &pred in cfg.preds(block) {
                if !in_loop[pred.index()] {
                    work.push(pred);
                }
            }
        }
    }
    in_loop
}

fn signature_inlinable(module: &Module, callee: FuncId) -> bool {
    let function = module.func(callee);
    matches!(function.linkage, Linkage::Local | Linkage::Export)
        && function.sig.variadic.is_none()
        && function.sig.call_conv == nanorust_ir::CallConv::C
        && function
            .sig
            .params
            .iter()
            .all(|param| !matches!(param.kind, ParamKind::ByVal { .. }))
}

pub fn run(module: &mut Module, early: &mut dyn FnMut(&Module, FuncId, &mut Body)) {
    let graph = call_graph(module);
    let resume = resume_func(module);
    let mut costs: Vec<u32> = module
        .funcs
        .iter()
        .map(|function| function.body.as_ref().map_or(u32::MAX, cost))
        .collect();
    let mut devirt: Vec<FuncId> = Vec::new();
    for scc in graph.order.clone() {
        let mut scc_snap: BTreeMap<FuncId, (Body, u32)> = BTreeMap::new();
        if scc.len() > 1 && scc.len() <= INLINE_SCC_MEMBERS_MAX {
            for &func in &scc {
                if signature_inlinable(module, func)
                    && costs[func.index()] <= INLINE_SCC_LOOP_COST_MAX
                    && let Some(body) = &module.funcs[func.index()].body
                {
                    scc_snap.insert(func, (body.clone(), costs[func.index()]));
                }
            }
        }
        for func in scc {
            let Some(mut body) = module.funcs[func.index()].body.take() else {
                continue;
            };
            let base = InModule { module, costs: &costs };
            let wrapped = WithScc {
                base: &base,
                scc: &scc_snap,
            };
            inline_into(module, &graph, &wrapped, &scc_snap, func, &mut body, resume);
            let ind_before = indirect_calls(&body);
            early(module, func, &mut body);
            if ind_before > 0 && indirect_calls(&body) < ind_before {
                devirt.push(func);
            }
            costs[func.index()] = cost(&body);
            module.funcs[func.index()].body = Some(body);
        }
    }
    if !devirt.is_empty() {
        devirt.sort();
        let empty_scc: BTreeMap<FuncId, (Body, u32)> = BTreeMap::new();
        let mut updated: Vec<(FuncId, Body)> = Vec::new();
        for &func in &devirt {
            let Some(mut body) = module.funcs[func.index()].body.clone() else {
                continue;
            };
            let base = InModule { module, costs: &costs };
            if inline_into(module, &graph, &base, &empty_scc, func, &mut body, resume) {
                early(module, func, &mut body);
                updated.push((func, body));
            }
        }
        for (func, body) in updated {
            module.funcs[func.index()].body = Some(body);
        }
    }
}

type SccMembers = Vec<(FuncId, Option<Body>)>;

pub fn run_parallel(module: &mut Module, threads: usize, early: &(dyn Fn(&Module, FuncId, &mut Body) + Sync)) {
    use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
    assert!(threads >= 1);
    let graph = call_graph(module);
    let resume = resume_func(module);
    let scc_count = graph.order.len();
    let pending: Vec<AtomicU32> = (0..scc_count).map(|_| AtomicU32::new(0)).collect();
    let mut dependents: Vec<Vec<u32>> = vec![Vec::new(); scc_count];
    for (scc, members) in graph.order.iter().enumerate() {
        let mut callees: Vec<u32> = Vec::new();
        for func in members {
            let Some(body) = &module.funcs[func.index()].body else {
                continue;
            };
            for callee in direct_callees(body) {
                let other = graph.scc[callee.index()];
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
        .map(|members| std::sync::Mutex::new(members.iter().map(|func| (*func, module.funcs[func.index()].body.take())).collect()))
        .collect();
    let done: Vec<std::sync::OnceLock<(Body, u32)>> = (0..module.funcs.len()).map(|_| std::sync::OnceLock::new()).collect();
    let devirt_flags: Vec<std::sync::atomic::AtomicBool> =
        (0..module.funcs.len()).map(|_| std::sync::atomic::AtomicBool::new(false)).collect();
    let ready: std::sync::Mutex<Vec<u32>> = std::sync::Mutex::new(
        (0..scc_count as u32)
            .rev()
            .filter(|scc| pending[*scc as usize].load(Ordering::Relaxed) == 0)
            .collect(),
    );
    let wake = std::sync::Condvar::new();
    let remaining = AtomicUsize::new(scc_count);
    {
        let shared: &Module = module;
        let source = Finished { done: &done };
        let graph_ref = &graph;
        let run = || loop {
            let scc = {
                let mut queue = ready.lock().expect("ready queue");
                loop {
                    if let Some(scc) = queue.pop() {
                        break Some(scc);
                    }
                    if remaining.load(Ordering::Acquire) == 0 {
                        break None;
                    }
                    queue = wake.wait(queue).expect("ready queue");
                }
            };
            let Some(scc) = scc else {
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
                inline_into(shared, graph_ref, &wrapped, &scc_snap, *func, body, resume);
                let ind_before = indirect_calls(body);
                early(shared, *func, body);
                if ind_before > 0 && indirect_calls(body) < ind_before {
                    devirt_flags[func.index()].store(true, Ordering::Relaxed);
                }
            }
            for (func, body) in members {
                if let Some(body) = body {
                    let body_cost = if nanorust_sim_core::armed(nanorust_sim_core::Canary::OptParallelStaleCost) {
                        0
                    } else {
                        cost(&body)
                    };
                    assert!(done[func.index()].set((body, body_cost)).is_ok(), "each function finishes once");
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
            let mut queue = ready.lock().expect("ready queue");
            queue.extend(newly);
            drop(queue);
            let _ = left;
            wake.notify_all();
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
    for (index, slot) in done.into_iter().enumerate() {
        if let Some((body, _)) = slot.into_inner() {
            module.funcs[index].body = Some(body);
        }
    }
    let devirt: Vec<FuncId> = devirt_flags
        .into_iter()
        .enumerate()
        .filter_map(|(index, flag)| flag.into_inner().then_some(FuncId::new(index)))
        .collect();
    if !devirt.is_empty() {
        let costs: Vec<u32> = module
            .funcs
            .iter()
            .map(|function| function.body.as_ref().map_or(u32::MAX, cost))
            .collect();
        let empty_scc: BTreeMap<FuncId, (Body, u32)> = BTreeMap::new();
        let results: Vec<std::sync::Mutex<Option<Body>>> = (0..devirt.len()).map(|_| std::sync::Mutex::new(None)).collect();
        let next = AtomicUsize::new(0);
        {
            let shared: &Module = module;
            let source = InModule {
                module: shared,
                costs: &costs,
            };
            let work = || loop {
                let pos = next.fetch_add(1, Ordering::Relaxed);
                let Some(&func) = devirt.get(pos) else {
                    break;
                };
                let Some(mut body) = shared.funcs[func.index()].body.clone() else {
                    continue;
                };
                if inline_into(shared, &graph, &source, &empty_scc, func, &mut body, resume) {
                    early(shared, func, &mut body);
                    *results[pos].lock().expect("unique slot") = Some(body);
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
        for (func, slot) in devirt.into_iter().zip(results) {
            if let Some(body) = slot.into_inner().expect("unique slot") {
                module.funcs[func.index()].body = Some(body);
            }
        }
    }
}

fn inline_into(
    module: &Module,
    graph: &CallGraph,
    source: &impl Source,
    scc_snap: &BTreeMap<FuncId, (Body, u32)>,
    caller: FuncId,
    body: &mut Body,
    resume: Option<FuncId>,
) -> bool {
    simplify_trivial_invokes(body, resume);
    if !has_direct_call(body) {
        return false;
    }
    crate::cfgopt::mark_cold(module, body);
    let mut did_inline = false;
    let original = crate::util::placed_insts(body);
    let budget = (original * CALLER_GROWTH_FACTOR)
        .max(original + CALLER_GROWTH_SLACK)
        .min(CALLER_INSTS_MAX);
    let mut size = original;
    let mut reachable = reachable_blocks(body);
    let mut in_loop = loop_blocks(body);
    let mut scc_inlined = 0usize;
    let mut work: Vec<Block> = body.layout.clone();
    let mut layout_after: Vec<Vec<Block>> = Vec::new();
    work.reverse();
    while let Some(block) = work.pop() {
        if !reachable.get(block.index()).copied().unwrap_or(false) {
            continue;
        }
        let mut position = 0;
        while position < body.blocks[block.index()].insts.len() {
            let inst = body.blocks[block.index()].insts[position];
            let data = body.insts[inst.index()];
            let (callee, is_invoke, caller_cleanup_catch) = match data {
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                } => (func, false, false),
                InstData::Invoke {
                    callee: Callee::Direct(func),
                    cleanup,
                    ..
                } => (func, true, body.blocks[body.block_call(cleanup).block.index()].catch),
                _ => {
                    position += 1;
                    continue;
                }
            };
            let args = body.inst_args(inst);
            let same_scc = graph.scc[callee.index()] == graph.scc[caller.index()];
            if same_scc && scc_inlined >= INLINE_SCC_SITES_MAX {
                position += 1;
                continue;
            }
            let block_in_loop = in_loop.get(block.index()).copied().unwrap_or(false);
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
                body.blocks[block.index()].cold,
                block_in_loop,
                body,
                &args,
            ) {
                position += 1;
                continue;
            }
            let callee_body = source.body(callee).expect("inlinable callee has a body");
            let added = crate::util::placed_insts(callee_body);
            if size + added > budget {
                position += 1;
                continue;
            }
            size += added;
            if same_scc {
                scc_inlined += 1;
            }
            did_inline = true;
            let (cont, cont_reachable, inserted) = inline_site(body, block, position, callee_body, resume);
            if block.index() >= layout_after.len() {
                layout_after.resize_with(block.index() + 1, Vec::new);
            }
            layout_after[block.index()] = inserted;
            if cont_reachable {
                if cont.index() >= reachable.len() {
                    reachable.resize(cont.index() + 1, false);
                }
                reachable[cont.index()] = true;
                if cont.index() >= in_loop.len() {
                    in_loop.resize(cont.index() + 1, false);
                }
                in_loop[cont.index()] = block_in_loop;
                work.push(cont);
            }
            break;
        }
    }
    if did_inline {
        let old_layout = std::mem::take(&mut body.layout);
        let mut new_layout: Vec<Block> = Vec::with_capacity(body.blocks.len());
        let mut stack: Vec<Block> = Vec::with_capacity(old_layout.len());
        for &root in old_layout.iter().rev() {
            stack.push(root);
        }
        while let Some(b) = stack.pop() {
            new_layout.push(b);
            if let Some(children) = layout_after.get(b.index()) {
                for &child in children.iter().rev() {
                    stack.push(child);
                }
            }
        }
        body.layout = new_layout;
    }
    did_inline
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
    cold: bool,
    in_loop: bool,
    caller_body: &Body,
    args: &[Value],
) -> bool {
    if callee == caller || !signature_inlinable(module, callee) {
        return false;
    }
    let same_scc = graph.scc[callee.index()] == graph.scc[caller.index()];
    if same_scc && (cold || !scc_snap.contains_key(&callee)) {
        return false;
    }
    let Some(callee_body) = source.body(callee) else {
        return false;
    };
    let (caller_function, callee_function) = (module.func(caller), module.func(callee));
    if callee_function.target_features & !caller_function.target_features != 0 || callee_function.inline == nanorust_ir::InlineHint::Never {
        return false;
    }
    if callee_function.cold && callee_function.inline != nanorust_ir::InlineHint::Always {
        return false;
    }
    if is_invoke && has_unwind(callee_body) && (caller_cleanup_catch || !can_inline_unwind(callee_body, resume)) {
        return false;
    }
    let cost = source.cost(callee);
    if cold {
        return cost <= INLINE_COLD_COST_MAX;
    }
    if same_scc {
        let scc_limit = if in_loop { INLINE_SCC_LOOP_COST_MAX } else { INLINE_SCC_COST_MAX };
        return cost <= scc_limit;
    }
    let single = graph.sites[callee.index()] == 1 && !graph.address_taken[callee.index()] && module.func(callee).linkage == Linkage::Local;
    if !single && !in_loop && callee_function.inline == nanorust_ir::InlineHint::None {
        let hot_insts: usize = callee_body
            .layout
            .iter()
            .filter(|b| !is_cold_block(callee_body, **b))
            .map(|b| callee_body.blocks[b.index()].insts.len())
            .sum();
        if hot_insts > INLINE_MULTI_SITE_INSTS_MAX {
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
        base_limit.saturating_add(base_limit / 2)
    } else {
        base_limit
    };
    if cost <= limit {
        return true;
    }
    if single && cost <= INLINE_SINGLE_SITE_COST_MAX {
        return true;
    }
    cost <= limit.saturating_mul(INLINE_SITE_COST_FACTOR) && site_cost(callee_body, caller_body, args) <= limit
}

struct Cloner<'a> {
    src: &'a Body,
    values: Vec<Value>,
    blocks: Vec<Block>,
    slots: Vec<StackSlot>,
}

impl Cloner<'_> {
    fn value(&self, value: Value) -> Value {
        let mapped = self.values[value.index()];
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
        dst.make_block_call(self.blocks[data.block.index()], &args)
    }

    fn table(&self, dst: &mut Body, table: JumpTable) -> JumpTable {
        let data = self.src.jump_tables[table.index()].clone();
        let cases = data.cases.iter().map(|(key, call)| (*key, self.call(dst, *call))).collect();
        let default = self.call(dst, data.default);
        dst.make_jump_table(cases, default)
    }
}

fn inline_site(body: &mut Body, block: Block, position: usize, callee: &Body, resume: Option<FuncId>) -> (Block, bool, Vec<Block>) {
    let call_inst = body.blocks[block.index()].insts[position];
    let call_data = body.insts[call_inst.index()];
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
    body.blocks[cont.index()].cold = body.blocks[block.index()].cold;
    let tail: Vec<Inst> = body.blocks[block.index()].insts.split_off(position + 1);
    body.blocks[block.index()].insts.pop();
    for (index, result) in results.iter().enumerate() {
        body.values[result.index()].def = ValueDef::Param(cont, index as u32);
        body.blocks[cont.index()].params.push(*result);
    }
    match normal {
        None => body.blocks[cont.index()].insts = tail,
        Some(normal) => {
            assert!(tail.is_empty(), "invoke ends its block");
            let jump = body.make_inst(InstData::Jump { dest: normal }, &[]);
            body.blocks[cont.index()].insts.push(jump);
        }
    }
    let mut cloner = Cloner {
        src: callee,
        values: vec![Value(u32::MAX); callee.values.len()],
        blocks: vec![Block(u32::MAX); callee.blocks.len()],
        slots: Vec::with_capacity(callee.slots.len()),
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
        cloner.values[param.index()] = *arg;
    }
    let callee_reachable = reachable_blocks(callee);
    let mut new_blocks = Vec::with_capacity(callee.layout.len());
    for src_block in &callee.layout {
        if !callee_reachable[src_block.index()] {
            continue;
        }
        let dst_block = body.make_block();
        body.blocks[dst_block.index()].cold = callee.blocks[src_block.index()].cold;
        body.blocks[dst_block.index()].catch = callee.blocks[src_block.index()].catch;
        cloner.blocks[src_block.index()] = dst_block;
        new_blocks.push(dst_block);
        if *src_block != entry {
            for param in callee.block_params(*src_block) {
                let value = body.append_block_param(dst_block, callee.value_type(*param));
                cloner.values[param.index()] = value;
            }
        }
    }
    let mut pending: Vec<(Inst, Inst)> = Vec::new();
    let mut has_return = false;
    for src_block in &callee.layout {
        if !callee_reachable[src_block.index()] {
            continue;
        }
        let dst_block = cloner.blocks[src_block.index()];
        for src_inst in &callee.blocks[src_block.index()].insts {
            let types: Vec<nanorust_ir::Type> = callee
                .inst_results(*src_inst)
                .iter()
                .map(|value| callee.value_type(*value))
                .collect();
            let dst_inst = body.make_inst(InstData::Unreachable, &types);
            for (src_value, dst_value) in callee.inst_results(*src_inst).iter().zip(body.inst_results(dst_inst).to_vec()) {
                cloner.values[src_value.index()] = dst_value;
            }
            body.blocks[dst_block.index()].insts.push(dst_inst);
            pending.push((*src_inst, dst_inst));
        }
    }
    for (src_inst, dst_inst) in pending {
        let mut data = callee.insts[src_inst.index()];
        Body::map_direct_args(&mut data, |value| cloner.value(value));
        let data = match data {
            InstData::StackAddr { slot, offset } => InstData::StackAddr {
                slot: cloner.slots[slot.index()],
                offset,
            },
            InstData::Call { callee, args } => InstData::Call {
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
        body.insts[dst_inst.index()] = data;
    }
    let inserted = if let Some((cleanup_target, cleanup_args)) = cleanup_info {
        let mut expanded = Vec::with_capacity(new_blocks.len() + 1);
        for dst_block in new_blocks {
            let has_call = body.blocks[dst_block.index()]
                .insts
                .iter()
                .any(|inst| matches!(body.insts[inst.index()], InstData::Call { .. }));
            if !has_call {
                expanded.push(dst_block);
                continue;
            }
            let insts = std::mem::take(&mut body.blocks[dst_block.index()].insts);
            let cold = body.blocks[dst_block.index()].cold;
            let mut cur = dst_block;
            expanded.push(cur);
            for inst in insts {
                if let InstData::Call { callee, args } = body.insts[inst.index()] {
                    if let Callee::Direct(func) = callee
                        && Some(func) == resume
                    {
                        let exn = body.list(args)[0];
                        let mut jump_args = Vec::with_capacity(1 + cleanup_args.len());
                        jump_args.push(exn);
                        jump_args.extend_from_slice(&cleanup_args);
                        let dest = body.make_block_call(cleanup_target, &jump_args);
                        body.insts[inst.index()] = InstData::Jump { dest };
                        body.blocks[cur.index()].insts.push(inst);
                        break;
                    }
                    let after = body.make_block();
                    body.blocks[after.index()].cold = cold;
                    let normal = body.make_block_call(after, &[]);
                    let cleanup = body.make_block_call(cleanup_target, &cleanup_args);
                    body.insts[inst.index()] = InstData::Invoke {
                        callee,
                        args,
                        normal,
                        cleanup,
                    };
                    body.blocks[cur.index()].insts.push(inst);
                    cur = after;
                    expanded.push(cur);
                } else {
                    body.blocks[cur.index()].insts.push(inst);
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
    let dest = body.make_block_call(cloner.blocks[entry.index()], &[]);
    let jump = body.make_inst(InstData::Jump { dest }, &[]);
    body.blocks[block.index()].insts.push(jump);
    (cont, has_return, inserted)
}

pub fn is_stub(body: &Body) -> bool {
    body.layout.len() == 1 && body.blocks[body.layout[0].index()].insts.len() == 1 && {
        let inst = body.blocks[body.layout[0].index()].insts[0];
        matches!(body.insts[inst.index()], InstData::Unreachable)
    }
}

pub fn strip_dead_locals(module: &mut Module) {
    let count = module.funcs.len();
    let mut live = vec![false; count];
    let mut work: Vec<FuncId> = Vec::new();
    for (index, function) in module.funcs.iter().enumerate() {
        if function.linkage != Linkage::Local && function.linkage != Linkage::Import {
            live[index] = true;
            work.push(FuncId::new(index));
        }
    }
    for data in &module.datas {
        if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &data.init {
            for reloc in relocs {
                if let nanorust_ir::SymbolRef::Func(func) = reloc.target
                    && !live[func.index()]
                {
                    live[func.index()] = true;
                    work.push(func);
                }
            }
        }
    }
    while let Some(func) = work.pop() {
        let Some(body) = &module.funcs[func.index()].body else {
            continue;
        };
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                let target = match body.insts[inst.index()] {
                    InstData::Call {
                        callee: Callee::Direct(f), ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(f), ..
                    }
                    | InstData::FuncAddr { func: f } => Some(f),
                    _ => None,
                };
                if let Some(target) = target
                    && !live[target.index()]
                {
                    live[target.index()] = true;
                    work.push(target);
                }
            }
        }
    }
    for (index, function) in module.funcs.iter_mut().enumerate() {
        if function.linkage != Linkage::Local || live[index] {
            continue;
        }
        let Some(body) = &function.body else { continue };
        if is_stub(body) {
            continue;
        }
        let mut stub = Body::default();
        let entry = stub.make_block();
        stub.layout.push(entry);
        for ty in function.sig.param_types() {
            stub.append_block_param(entry, ty);
        }
        stub.append_inst(entry, InstData::Unreachable, &[]);
        function.body = Some(stub);
    }
}
