use crate::cfg::Cfg;
use crate::fold::eval_icmp;
use crate::util::{def_data, iconst_of, remove_unreachable, set_call};
use nanorust_ir::{BinaryOp, Block, BlockCall, Body, InstData, Value, ValueDef};
use nanorust_sim_core::{Canary, armed};

pub const TRIPS_MAX: u64 = 16;
pub const UNROLLED_INSTS_MAX: usize = 1024;
pub const ROUNDS_MAX: u32 = 8;
pub const EXITS_MAX: usize = 8;

struct Plan {
    header: Block,
    blocks: Vec<Block>,
    exits: Vec<Block>,
    entry_call: BlockCall,
    exit_call: BlockCall,
    latch: Option<Block>,
    trips: u64,
}

pub fn run(body: &mut Body) -> bool {
    remove_unreachable(body);
    let mut changed = false;
    for _ in 0..ROUNDS_MAX {
        let cfg = Cfg::new(body);
        let Some(plan) = find(body, &cfg) else { break };
        apply(body, &plan);
        remove_unreachable(body);
        changed = true;
    }
    changed
}

fn find(body: &Body, cfg: &Cfg) -> Option<Plan> {
    let mut plans: Vec<Plan> = Vec::new();
    for header in &cfg.rpo {
        let latches: Vec<Block> = cfg
            .preds(*header)
            .iter()
            .copied()
            .filter(|pred| cfg.dominates(*header, *pred))
            .collect();
        if latches.is_empty() || body.blocks[header.index()].catch {
            continue;
        }
        let mut in_loop = vec![false; body.blocks.len()];
        in_loop[header.index()] = true;
        let mut blocks = vec![*header];
        let mut work = latches.clone();
        while let Some(block) = work.pop() {
            if in_loop[block.index()] {
                continue;
            }
            in_loop[block.index()] = true;
            blocks.push(block);
            work.extend(cfg.preds(block).iter().copied().filter(|pred| !in_loop[pred.index()]));
        }
        let size: usize = blocks.iter().map(|block| body.blocks[block.index()].insts.len()).sum();
        if size > UNROLLED_INSTS_MAX {
            continue;
        }
        if let Some(plan) = plan_loop(body, cfg, *header, &latches, blocks, &in_loop) {
            let unrolled = size * plan.trips as usize;
            if unrolled <= UNROLLED_INSTS_MAX {
                plans.push(plan);
            }
        }
    }
    plans.sort_by_key(|plan| plan.blocks.len());
    plans.into_iter().next()
}

fn dead_end(body: &Body, block: Block) -> bool {
    !body.blocks[block.index()].catch
        && body.blocks[block.index()].params.is_empty()
        && body
            .terminator(block)
            .is_some_and(|term| matches!(body.insts[term.index()], InstData::Trap | InstData::Unreachable))
}

fn latch_test(body: &Body, header: Block, latches: &[Block], in_loop: &[bool]) -> Option<(Block, BlockCall)> {
    let [latch] = latches else { return None };
    if *latch == header {
        return None;
    }
    let term = body.terminator(*latch)?;
    let InstData::Brif { then_dest, else_dest, .. } = body.insts[term.index()] else {
        return None;
    };
    let (then_block, else_block) = (body.block_call(then_dest).block, body.block_call(else_dest).block);
    match (then_block == header, else_block == header) {
        (true, false) if !in_loop[else_block.index()] => Some((*latch, else_dest)),
        (false, true) if !in_loop[then_block.index()] => Some((*latch, then_dest)),
        _ => None,
    }
}

fn plan_loop(body: &Body, cfg: &Cfg, header: Block, latches: &[Block], blocks: Vec<Block>, in_loop: &[bool]) -> Option<Plan> {
    let mut exits: Vec<Block> = Vec::new();
    let header_tests = body.terminator(header).is_some_and(|term| match body.insts[term.index()] {
        InstData::Brif { then_dest, else_dest, .. } => {
            in_loop[body.block_call(then_dest).block.index()] != in_loop[body.block_call(else_dest).block.index()]
        }
        _ => false,
    });
    let latch_exit = if header_tests {
        None
    } else {
        latch_test(body, header, latches, in_loop)
    };
    for block in &blocks {
        for inst in &body.blocks[block.index()].insts {
            if matches!(body.insts[inst.index()], InstData::Invoke { .. }) {
                return None;
            }
        }
        if *block == header {
            continue;
        }
        let term = body.terminator(*block)?;
        let mut leaves = false;
        crate::cfg::for_each_successor(body, term, |call| {
            let target = body.block_calls[call.index()].block;
            if in_loop[target.index()] || latch_exit.is_some_and(|(latch, exit)| latch == *block && exit == call) {
                return;
            }
            if dead_end(body, target) && exits.len() < EXITS_MAX {
                if !exits.contains(&target) {
                    exits.push(target);
                }
                return;
            }
            leaves = true;
        });
        if leaves || body.blocks[block.index()].catch {
            return None;
        }
    }
    let test_block = latch_exit.map_or(header, |(latch, _)| latch);
    let term = body.terminator(test_block)?;
    let InstData::Brif {
        cond,
        then_dest,
        else_dest,
    } = body.insts[term.index()]
    else {
        return None;
    };
    let then_in = in_loop[body.block_call(then_dest).block.index()];
    let else_in = in_loop[body.block_call(else_dest).block.index()];
    if then_in == else_in {
        return None;
    }
    let exit_call = if then_in { else_dest } else { then_dest };
    let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) else {
        return None;
    };
    let (tested, limit, cc) = match (iconst_of(body, args[0]), iconst_of(body, args[1])) {
        (None, Some(limit)) => (args[0], limit, cc),
        (Some(limit), None) => (args[1], limit, crate::fold::swap_cond(cc)),
        _ => return None,
    };
    let (iv, bias) = match body.values[tested.index()].def {
        ValueDef::Param(..) => (tested, 0),
        _ => match def_data(body, tested) {
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [base, delta],
            }) => (base, iconst_of(body, delta)?),
            _ => return None,
        },
    };
    let ValueDef::Param(owner, index) = body.values[iv.index()].def else {
        return None;
    };
    if owner != header {
        return None;
    }
    let outside: Vec<Block> = cfg.preds(header).iter().copied().filter(|pred| !in_loop[pred.index()]).collect();
    if outside.len() != 1 || cfg.edges_in[header.index()] as usize != 1 + latches.len() {
        return None;
    }
    let mut entry_call = None;
    let mut steps: Vec<Option<u128>> = Vec::new();
    let mut preds = vec![outside[0]];
    preds.extend_from_slice(latches);
    for pred in preds {
        let pred_term = body.terminator(pred)?;
        let is_latch = pred != outside[0];
        crate::cfg::for_each_successor(body, pred_term, |call| {
            if body.block_calls[call.index()].block != header {
                return;
            }
            let arg = body.block_call_args(call)[index as usize];
            if is_latch {
                let step = match def_data(body, arg) {
                    Some(InstData::Binary { op: BinaryOp::Iadd, args }) if args[0] == iv => iconst_of(body, args[1]),
                    _ => None,
                };
                steps.push(step);
            } else {
                entry_call = Some((call, iconst_of(body, arg)));
            }
        });
    }
    let (entry_call, Some(start)) = entry_call? else { return None };
    let step = steps.first().copied().flatten()?;
    if steps.iter().any(|candidate| *candidate != Some(step)) {
        return None;
    }
    let ty = body.value_type(iv);
    let mut value = start;
    let mut trips: u64 = 0;
    loop {
        if latch_exit.is_some() {
            trips += 1;
        }
        let holds = eval_icmp(ty, cc, value.wrapping_add(bias) & ty.mask(), limit);
        let stays = if then_in { holds } else { !holds };
        if !stays {
            break;
        }
        if latch_exit.is_none() {
            trips += 1;
        }
        if trips > TRIPS_MAX {
            return None;
        }
        value = value.wrapping_add(step) & ty.mask();
    }
    let trips = if armed(Canary::OptUnroll) && trips > 1 { trips - 1 } else { trips };
    exits.retain(|exit| !blocks.contains(exit));
    Some(Plan {
        header,
        blocks,
        exits,
        entry_call,
        exit_call,
        latch: latch_exit.map(|(latch, _)| latch),
        trips,
    })
}

fn apply(body: &mut Body, plan: &Plan) {
    let mut in_loop = vec![false; body.blocks.len()];
    for block in &plan.blocks {
        in_loop[block.index()] = true;
    }
    for exit in &plan.exits {
        in_loop[exit.index()] = true;
    }
    let mut ordered: Vec<Block> = body.layout.iter().copied().filter(|block| in_loop[block.index()]).collect();
    if let Some(at) = ordered.iter().position(|block| *block == plan.header) {
        ordered.swap(0, at);
    }
    let mut previous_back: Vec<BlockCall> = Vec::new();
    let mut first_header: Option<Block> = None;
    let mut inserted: Vec<Block> = Vec::new();
    let mut last_values: Vec<Option<Value>> = Vec::new();
    for trip in 0..plan.trips {
        let (copy_header, back, copy_latch, values) = clone_loop(body, &ordered, plan.header, plan.latch, &mut inserted);
        if trip + 1 == plan.trips {
            last_values = values;
        }
        if let Some(latch) = copy_latch {
            let term = body.terminator(latch).expect("latch terminator");
            if let InstData::Brif { then_dest, else_dest, .. } = body.insts[term.index()] {
                let stays = body.block_call(then_dest).block == copy_header;
                let (stay, leave) = if stays { (then_dest, else_dest) } else { (else_dest, then_dest) };
                let dest = if trip + 1 == plan.trips { leave } else { stay };
                body.insts[term.index()] = InstData::Jump { dest };
            }
        }
        if trip == 0 {
            first_header = Some(copy_header);
        }
        for call in previous_back {
            let args = body.block_call_args(call).to_vec();
            set_call(body, call, copy_header, &args);
        }
        previous_back = back;
    }
    for call in previous_back {
        let args = body.block_call_args(call).to_vec();
        set_call(body, call, plan.header, &args);
    }
    if let Some(first) = first_header {
        let args = body.block_call_args(plan.entry_call).to_vec();
        set_call(body, plan.entry_call, first, &args);
    }
    if plan.latch.is_none() {
        let term = body.terminator(plan.header).expect("header terminator");
        body.insts[term.index()] = InstData::Jump { dest: plan.exit_call };
    } else {
        let mut repl = crate::util::Repl::new(body);
        for (from, to) in last_values.iter().enumerate() {
            if let Some(to) = to
                && from != to.index()
            {
                repl.set(Value::new(from), *to);
            }
        }
        for block in body.layout.clone() {
            if in_loop[block.index()] {
                continue;
            }
            for index in 0..body.blocks[block.index()].insts.len() {
                let inst = body.blocks[block.index()].insts[index];
                repl.rewrite_inst(body, inst);
            }
        }
    }
    let at = body.layout.iter().position(|block| *block == plan.header).expect("header placed");
    body.layout.splice(at..at, inserted);
}

type Cloned = (Block, Vec<BlockCall>, Option<Block>, Vec<Option<Value>>);

fn clone_loop(body: &mut Body, blocks: &[Block], header: Block, latch: Option<Block>, inserted: &mut Vec<Block>) -> Cloned {
    let mut block_map: Vec<Option<Block>> = vec![None; body.blocks.len()];
    let mut value_map: Vec<Option<Value>> = vec![None; body.values.len()];
    for block in blocks {
        let copy = body.make_block();
        body.blocks[copy.index()].cold = body.blocks[block.index()].cold;
        block_map[block.index()] = Some(copy);
        inserted.push(copy);
        for param in body.blocks[block.index()].params.clone() {
            let ty = body.value_type(param);
            value_map[param.index()] = Some(body.append_block_param(copy, ty));
        }
    }
    let mut pending: Vec<(nanorust_ir::Inst, nanorust_ir::Inst)> = Vec::new();
    for block in blocks {
        let copy = block_map[block.index()].expect("mapped");
        for inst in body.blocks[block.index()].insts.clone() {
            let types: Vec<nanorust_ir::Type> = body.inst_results(inst).iter().map(|value| body.value_type(*value)).collect();
            let new = body.append_inst(copy, InstData::Unreachable, &types);
            let olds = body.inst_results(inst).to_vec();
            let news = body.inst_results(new).to_vec();
            for (old, fresh) in olds.iter().zip(news) {
                if old.index() >= value_map.len() {
                    value_map.resize(old.index() + 1, None);
                }
                value_map[old.index()] = Some(fresh);
            }
            pending.push((inst, new));
        }
    }
    let map = |value: Value| -> Value { value_map.get(value.index()).copied().flatten().unwrap_or(value) };
    let mut back: Vec<BlockCall> = Vec::new();
    for (old, new) in pending {
        let mut data = body.insts[old.index()];
        Body::map_direct_args(&mut data, map);
        let mut remap_call = |body: &mut Body, call: BlockCall| -> BlockCall {
            let data = body.block_call(call);
            let args: Vec<Value> = body.list(data.args).iter().map(|value| map(*value)).collect();
            let target = block_map.get(data.block.index()).copied().flatten().unwrap_or(data.block);
            let fresh = body.make_block_call(target, &args);
            if data.block == header {
                back.push(fresh);
            }
            fresh
        };
        data = match data {
            InstData::Call { callee, args } => {
                let values: Vec<Value> = body.list(args).iter().map(|value| map(*value)).collect();
                InstData::Call {
                    callee,
                    args: body.make_list(&values),
                }
            }
            InstData::Arm { op, args } => {
                let values: Vec<Value> = body.list(args).iter().map(|value| map(*value)).collect();
                InstData::Arm {
                    op,
                    args: body.make_list(&values),
                }
            }
            InstData::X86 { op, imm, args } => {
                let values: Vec<Value> = body.list(args).iter().map(|value| map(*value)).collect();
                InstData::X86 {
                    op,
                    imm,
                    args: body.make_list(&values),
                }
            }
            InstData::Return { args } => {
                let values: Vec<Value> = body.list(args).iter().map(|value| map(*value)).collect();
                InstData::Return {
                    args: body.make_list(&values),
                }
            }
            InstData::Jump { dest } => InstData::Jump {
                dest: remap_call(body, dest),
            },
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                let then_dest = remap_call(body, then_dest);
                let else_dest = remap_call(body, else_dest);
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                }
            }
            InstData::Switch { arg, table } => {
                let table_data = body.jump_tables[table.index()].clone();
                let cases = table_data.cases.iter().map(|(key, call)| (*key, remap_call(body, *call))).collect();
                let default = remap_call(body, table_data.default);
                InstData::Switch {
                    arg,
                    table: body.make_jump_table(cases, default),
                }
            }
            other => other,
        };
        body.insts[new.index()] = data;
    }
    let copy_header = block_map[header.index()].expect("header mapped");
    if let Some(latch) = latch {
        return (copy_header, back, block_map[latch.index()], value_map);
    }
    let term = body.terminator(copy_header).expect("copied header terminator");
    if let InstData::Brif { then_dest, else_dest, .. } = body.insts[term.index()] {
        let inside = |call: BlockCall| inserted.contains(&body.block_call(call).block);
        let stay = if inside(then_dest) { then_dest } else { else_dest };
        body.insts[term.index()] = InstData::Jump { dest: stay };
    }
    (copy_header, back, None, Vec::new())
}
