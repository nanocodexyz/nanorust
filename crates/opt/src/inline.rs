use nanorust_ir::{
    Block, BlockCall, Body, Callee, FuncId, Inst, InstData, JumpTable, Linkage, Module, ParamKind, StackSlot, Value, ValueDef,
};
use nanorust_sim_core::{Canary, armed};

pub const INLINE_COST_MAX: u32 = 40;
pub const INLINE_HINT_COST_MAX: u32 = 60;
pub const INLINE_SITE_COST_FACTOR: u32 = 4;
pub const INLINE_SLOT_ARG_BONUS: u32 = 8;
pub const INLINE_SINGLE_SITE_COST_MAX: u32 = 400;
pub const INLINE_COLD_COST_MAX: u32 = 4;
pub const CALLER_INSTS_MAX: usize = 50_000;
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

fn block_cost(body: &Body, block: Block) -> u32 {
    body.blocks[block.index()]
        .insts
        .iter()
        .fold(0u32, |total, inst| total.saturating_add(inst_cost(body, *inst)))
}

pub fn cost(body: &Body) -> u32 {
    body.layout
        .iter()
        .fold(0u32, |total, block| total.saturating_add(block_cost(body, *block)))
}

fn site_cost(callee: &Body, caller: &Body, args: &[Value]) -> u32 {
    let entry = callee.entry();
    let known: Vec<Option<u128>> = args.iter().map(|arg| crate::util::iconst_of(caller, *arg)).collect();
    let slot_args = args
        .iter()
        .filter(|arg| matches!(crate::util::def_data(caller, **arg), Some(InstData::StackAddr { .. })))
        .count() as u32;
    let lookup = |value: Value| -> Option<u128> {
        match callee.values[value.index()].def {
            ValueDef::Param(block, index) if block == entry => known.get(index as usize).copied().flatten(),
            _ => crate::util::iconst_of(callee, value),
        }
    };
    let eval = |value: Value| -> Option<u128> {
        lookup(value).or_else(|| match crate::util::def_data(callee, value) {
            Some(InstData::Icmp { cond, args }) => {
                let (a, b) = (lookup(args[0])?, lookup(args[1])?);
                Some(u128::from(crate::fold::eval_icmp(callee.value_type(args[0]), cond, a, b)))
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
    total.saturating_sub(INLINE_SLOT_ARG_BONUS.saturating_mul(slot_args))
}

fn calls_anything(body: &Body) -> bool {
    body.layout.iter().any(|block| {
        body.blocks[block.index()]
            .insts
            .iter()
            .any(|inst| matches!(body.insts[inst.index()], InstData::Call { .. } | InstData::Invoke { .. }))
    })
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
            if !edges[index].contains(&callee) {
                edges[index].push(callee);
            }
        }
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

pub fn inlinable(module: &Module, callee: FuncId) -> bool {
    let function = module.func(callee);
    function.body.is_some()
        && matches!(function.linkage, Linkage::Local | Linkage::Export)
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
    let mut costs: Vec<u32> = module
        .funcs
        .iter()
        .map(|function| function.body.as_ref().map_or(u32::MAX, cost))
        .collect();
    for scc in graph.order.clone() {
        for func in scc {
            let Some(mut body) = module.funcs[func.index()].body.take() else {
                continue;
            };
            inline_into(module, &graph, &costs, func, &mut body);
            early(module, func, &mut body);
            costs[func.index()] = cost(&body);
            module.funcs[func.index()].body = Some(body);
        }
    }
}

fn inline_into(module: &Module, graph: &CallGraph, costs: &[u32], caller: FuncId, body: &mut Body) {
    let original = crate::util::placed_insts(body);
    let budget = (original * CALLER_GROWTH_FACTOR)
        .max(original + CALLER_GROWTH_SLACK)
        .min(CALLER_INSTS_MAX);
    let mut size = original;
    let mut work: Vec<Block> = body.layout.clone();
    work.reverse();
    while let Some(block) = work.pop() {
        let mut position = 0;
        while position < body.blocks[block.index()].insts.len() {
            let inst = body.blocks[block.index()].insts[position];
            let data = body.insts[inst.index()];
            let (callee, is_invoke) = match data {
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                } => (func, false),
                InstData::Invoke {
                    callee: Callee::Direct(func),
                    ..
                } => (func, true),
                _ => {
                    position += 1;
                    continue;
                }
            };
            let args = body.inst_args(inst);
            if !should_inline(
                module,
                graph,
                costs,
                caller,
                callee,
                is_invoke,
                body.blocks[block.index()].cold,
                body,
                &args,
            ) {
                position += 1;
                continue;
            }
            let callee_body = module.func(callee).body.as_ref().expect("inlinable callee has a body");
            let added = crate::util::placed_insts(callee_body);
            if size + added > budget {
                position += 1;
                continue;
            }
            size += added;
            let cont = inline_site(body, block, position, callee_body);
            work.push(cont);
            break;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn should_inline(
    module: &Module,
    graph: &CallGraph,
    costs: &[u32],
    caller: FuncId,
    callee: FuncId,
    is_invoke: bool,
    cold: bool,
    caller_body: &Body,
    args: &[Value],
) -> bool {
    if callee == caller || graph.scc[callee.index()] == graph.scc[caller.index()] || !inlinable(module, callee) {
        return false;
    }
    let (caller_function, callee_function) = (module.func(caller), module.func(callee));
    if callee_function.target_features & !caller_function.target_features != 0 || callee_function.inline == nanorust_ir::InlineHint::Never {
        return false;
    }
    let callee_body = module.func(callee).body.as_ref().expect("checked");
    if is_invoke && calls_anything(callee_body) {
        return false;
    }
    let cost = costs[callee.index()];
    if cold {
        return cost <= INLINE_COLD_COST_MAX;
    }
    let limit = if callee_function.inline == nanorust_ir::InlineHint::Hint {
        INLINE_HINT_COST_MAX
    } else {
        INLINE_COST_MAX
    };
    if cost <= limit {
        return true;
    }
    let single = graph.sites[callee.index()] == 1 && !graph.address_taken[callee.index()] && module.func(callee).linkage == Linkage::Local;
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

fn inline_site(body: &mut Body, block: Block, position: usize, callee: &Body) -> Block {
    let call_inst = body.blocks[block.index()].insts[position];
    let call_data = body.insts[call_inst.index()];
    let (args, normal) = match call_data {
        InstData::Call { args, .. } => (body.list(args).to_vec(), None),
        InstData::Invoke { args, normal, .. } => (body.list(args).to_vec(), Some(normal)),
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
    let mut new_blocks = Vec::with_capacity(callee.layout.len());
    for src_block in &callee.layout {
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
    for src_block in &callee.layout {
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
    let dest = body.make_block_call(cloner.blocks[entry.index()], &[]);
    let jump = body.make_inst(InstData::Jump { dest }, &[]);
    body.blocks[block.index()].insts.push(jump);
    let at = body
        .layout
        .iter()
        .position(|candidate| *candidate == block)
        .expect("caller block in layout");
    let mut inserted = new_blocks;
    inserted.push(cont);
    body.layout.splice(at + 1..at + 1, inserted);
    cont
}

pub fn is_stub(body: &Body) -> bool {
    body.layout.len() == 1 && body.blocks[body.layout[0].index()].insts.len() == 1 && {
        let inst = body.blocks[body.layout[0].index()].insts[0];
        matches!(body.insts[inst.index()], InstData::Unreachable)
    }
}

pub fn strip_dead_locals(module: &mut Module) {
    let graph = call_graph(module);
    for (index, function) in module.funcs.iter_mut().enumerate() {
        if function.linkage != Linkage::Local || graph.sites[index] != 0 || graph.address_taken[index] {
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
