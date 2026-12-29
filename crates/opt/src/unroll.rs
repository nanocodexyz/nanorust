use crate::cfg::Cfg;
use crate::fold::eval_icmp;
use crate::util::{def_data, iconst_of, invert_cc, remove_unreachable, set_call};
use nanorust_index::{DenseBitSet, GrowableBitSet, IndexVec};
use nanorust_ir::{BinaryOp, Block, BlockCall, Body, CastOp, Inst, InstData, IntCC, Type, Value, ValueDef};
use nanorust_sim_core::{Canary, armed};

pub const TRIPS_MAX: u64 = 32;
pub const UNROLLED_INSTS_MAX: usize = 1536;
pub const ROUNDS_MAX: u32 = 8;
pub const EXITS_MAX: usize = 8;
pub const EARLY_UNROLLED_INSTS_MAX: usize = 160;
pub const UNROLLED_CALLS_MAX: usize = 64;
const RUNTIME_UNROLL_FACTOR: usize = 4;
const RUNTIME_BODY_INSTS_MAX: usize = 48;
const RUNTIME_BODY_INSTS_X4_MAX: usize = 32;
const RUNTIME_LOOPS_MAX: usize = 12;

struct Plan {
    header: Block,
    blocks: Vec<Block>,
    exits: Vec<Block>,
    entry_calls: Vec<BlockCall>,
    exit_call: BlockCall,
    latch: Option<Block>,
    stays_then: bool,
    trips: u64,
}

pub fn run_fixed(body: &mut Body) -> bool {
    run_fixed_with_limit(body, UNROLLED_INSTS_MAX, false)
}

pub fn run_fixed_size(body: &mut Body) -> bool {
    run_fixed_with_limit(body, 64, true)
}

fn run_fixed_with_limit(body: &mut Body, max_insts: usize, size_opt: bool) -> bool {
    remove_unreachable(body);
    let mut changed = false;
    if !size_opt && !armed(Canary::OptUnroll) && split_shared_tail(body) {
        remove_unreachable(body);
        changed = true;
    }
    let rounds = if size_opt { 2 } else { ROUNDS_MAX };
    for _ in 0..rounds {
        let cfg = crate::cfg::borrow_cfg(body);
        let Some(plan) = find(body, &cfg, max_insts, size_opt) else { break };
        apply(body, &plan);
        remove_unreachable(body);
        changed = true;
    }
    changed
}

pub fn run_with_module(module: &nanorust_ir::Module, body: &mut Body) -> bool {
    run_inner(Some(module), body)
}

fn run_inner(module: Option<&nanorust_ir::Module>, body: &mut Body) -> bool {
    let mut changed = run_fixed(body);
    if !armed(Canary::OptUnroll) && body.layout.len() <= 256 {
        let cfg = crate::cfg::borrow_cfg(body);
        if exact_inplace_unroll(body, &cfg) || runtime_unroll(module, body, &cfg) {
            drop(cfg);
            remove_unreachable(body);
            changed = true;
        }
    }
    changed
}

pub fn run_full(body: &mut Body, unrolled_max: usize) -> bool {
    remove_unreachable(body);
    let mut changed = false;
    for _ in 0..ROUNDS_MAX {
        let cfg = crate::cfg::borrow_cfg(body);
        let Some(plan) = find(body, &cfg, unrolled_max, false) else { break };
        apply(body, &plan);
        remove_unreachable(body);
        changed = true;
    }
    changed
}

struct RuntimePlan {
    header: Block,
    body_blk: Block,
    entry_call: BlockCall,
    exit_call: BlockCall,
    iv_index: usize,
    iv_ty: Type,
    limit: Value,
    step: u128,
    is_ne: bool,
    post_test: bool,
    cond_inst: Option<Inst>,
    factor: usize,
    latch_args: Vec<Value>,
}

type UnrollBuf = (Vec<u32>, Vec<bool>, Vec<Block>, Vec<Block>);

thread_local! {
    static UNROLL_SCRATCH: std::cell::RefCell<UnrollBuf> = const {
        std::cell::RefCell::new((Vec::new(), Vec::new(), Vec::new(), Vec::new()))
    };
}

fn is_inline_fma_call(module: Option<&nanorust_ir::Module>, data: InstData) -> bool {
    let Some(module) = module else {
        return false;
    };
    let InstData::Call {
        callee: nanorust_ir::Callee::Direct(fid),
        ..
    } = data
    else {
        return false;
    };
    let f = module.func(fid);
    f.body.is_none() && matches!(f.name.as_str(), "fma" | "fmaf") && f.sig.params.len() == 3 && f.sig.returns.len() == 1
}

struct ExactInplacePlan {
    header: Block,
    cond_inst: Inst,
    back_call: BlockCall,
    exit_call: BlockCall,
    enter_on_true: bool,
    latch_args: Vec<Value>,
    factor: usize,
}

fn exact_inplace_unroll(body: &mut Body, cfg: &Cfg) -> bool {
    let mut plans: Vec<ExactInplacePlan> = Vec::new();
    for &header in &cfg.rpo {
        if plans.len() >= 4 {
            break;
        }
        if header == body.entry() || body.blocks[header].catch || body.blocks[header].cold || cfg.edges_in[header] != 2 {
            continue;
        }
        let hdr_params = &body.blocks[header].params;
        if !(16..=32).contains(&hdr_params.len()) {
            continue;
        }
        let preds = cfg.preds(header);
        if preds.len() != 2 {
            continue;
        }
        let pre = if preds[0] == header && preds[1] != header {
            preds[1]
        } else if preds[1] == header && preds[0] != header {
            preds[0]
        } else {
            continue;
        };
        let Some(pre_term) = body.terminator(pre) else {
            continue;
        };
        if matches!(body.insts[pre_term], InstData::Invoke { .. }) {
            continue;
        }
        let mut entry_call = None;
        let mut entry_count = 0usize;
        crate::cfg::for_each_successor(body, pre_term, |call| {
            if body.block_call(call).block == header {
                entry_call = Some(call);
                entry_count += 1;
            }
        });
        let (Some(entry_call), 1) = (entry_call, entry_count) else {
            continue;
        };
        let Some(hdr_term) = body.terminator(header) else {
            continue;
        };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[hdr_term]
        else {
            continue;
        };
        let (enter_on_true, back_call, exit_call) =
            if body.block_call(then_dest).block == header && body.block_call(else_dest).block != header {
                (true, then_dest, else_dest)
            } else if body.block_call(else_dest).block == header && body.block_call(then_dest).block != header {
                (false, else_dest, then_dest)
            } else {
                continue;
            };
        let latch_args = body.block_call_args(back_call).to_vec();
        if latch_args.len() != hdr_params.len() {
            continue;
        }
        let insts = &body.blocks[header].insts;
        let body_len = insts.len().saturating_sub(1);
        if !(32..=220).contains(&body_len) {
            continue;
        }
        let mut loads = 0usize;
        let mut body_ok = true;
        for &inst in &insts[..body_len] {
            let d = body.insts[inst];
            match d {
                InstData::Load { flags, .. } if !flags.volatile => loads += 1,
                _ if crate::util::is_pure(&d) => {}
                _ => {
                    body_ok = false;
                    break;
                }
            }
        }
        if !body_ok || loads > 2 {
            continue;
        }
        let ValueDef::Result(cond_inst, 0) = body.values[body.resolve(cond)].def else {
            continue;
        };
        if !insts[..body_len].contains(&cond_inst) {
            continue;
        }
        let InstData::Icmp { cond: cc, args } = body.insts[cond_inst] else {
            continue;
        };
        let enter_cc = if enter_on_true { cc } else { invert_cc(cc) };
        let (cmp_next, limit) = match enter_cc {
            IntCC::Ult => (body.resolve(args[0]), body.resolve(args[1])),
            IntCC::Ugt => (body.resolve(args[1]), body.resolve(args[0])),
            IntCC::Ne => {
                let a0 = body.resolve(args[0]);
                let a1 = body.resolve(args[1]);
                if latch_args.iter().any(|&v| body.resolve(v) == a0) {
                    (a0, a1)
                } else if latch_args.iter().any(|&v| body.resolve(v) == a1) {
                    (a1, a0)
                } else {
                    continue;
                }
            }
            _ => continue,
        };
        let Some(iv_index) = latch_args.iter().position(|&v| body.resolve(v) == cmp_next) else {
            continue;
        };
        let iv = body.resolve(hdr_params[iv_index]);
        let step = match def_data(body, cmp_next) {
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            }) if body.resolve(a) == iv => iconst_of(body, b),
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            }) if body.resolve(b) == iv => iconst_of(body, a),
            _ => None,
        };
        let Some(step) = step.filter(|&s| (1..=64).contains(&s)) else {
            continue;
        };
        let entry_args = body.block_call_args(entry_call);
        let (Some(init_k), Some(lim_k)) = (entry_args.get(iv_index).and_then(|&v| iconst_of(body, v)), iconst_of(body, limit)) else {
            continue;
        };
        if lim_k <= init_k || !(lim_k - init_k).is_multiple_of(step) {
            continue;
        }
        if hdr_params.len() >= 20 && body_len >= 120 {
            let bitwise_ops = insts[..body_len]
                .iter()
                .filter(|&&i| {
                    matches!(
                        body.insts[i],
                        InstData::Binary {
                            op: BinaryOp::Bxor | BinaryOp::Rotl | BinaryOp::Rotr,
                            ..
                        }
                    )
                })
                .count();
            if bitwise_ops >= 40 {
                continue;
            }
        }
        let trips = (lim_k - init_k) / step;
        let factor = if trips >= 16 && trips.is_multiple_of(8) {
            8
        } else if trips >= 12 && trips.is_multiple_of(6) {
            6
        } else if trips >= 8 && trips.is_multiple_of(4) {
            4
        } else if trips >= 4 && trips.is_multiple_of(2) {
            2
        } else {
            continue;
        };
        plans.push(ExactInplacePlan {
            header,
            cond_inst,
            back_call,
            exit_call,
            enter_on_true,
            latch_args,
            factor,
        });
    }
    if plans.is_empty() {
        return false;
    }
    for plan in &plans {
        apply_exact_inplace(body, plan);
    }
    true
}

fn apply_exact_inplace(body: &mut Body, plan: &ExactInplacePlan) {
    let header = plan.header;
    let hdr_params = body.blocks[header].params.clone();
    let orig_insts = body.blocks[header].insts.clone();
    let orig_term = *orig_insts.last().expect("header terminator");
    let orig_body: Vec<Inst> = orig_insts[..orig_insts.len() - 1]
        .iter()
        .copied()
        .filter(|&i| i != plan.cond_inst)
        .collect();
    let cond_data = body.insts[plan.cond_inst];
    let cond_tys: Vec<Type> = body.inst_results(plan.cond_inst).iter().map(|&r| body.value_type(r)).collect();
    let body_snaps: Vec<(InstData, Vec<Type>, Vec<Value>)> = orig_body
        .iter()
        .map(|&inst| {
            let res: Vec<Value> = body.inst_results(inst).to_vec();
            let tys: Vec<Type> = res.iter().map(|&r| body.value_type(r)).collect();
            (body.insts[inst], tys, res)
        })
        .collect();
    let mut cur_map: std::collections::BTreeMap<u32, Value> = std::collections::BTreeMap::new();
    for &p in &hdr_params {
        cur_map.insert(body.resolve(p).0, p);
    }
    for (_, _, res) in &body_snaps {
        for &r in res {
            cur_map.insert(body.resolve(r).0, r);
        }
    }
    body.blocks[header].insts.clear();
    body.blocks[header].insts.extend_from_slice(&orig_body);
    let mut cur_latch: Vec<Value> = plan.latch_args.iter().map(|&v| body.resolve(v)).collect();

    for _copy in 1..plan.factor {
        let mut next_map: std::collections::BTreeMap<u32, Value> = std::collections::BTreeMap::new();
        for (pi, &p) in hdr_params.iter().enumerate() {
            next_map.insert(body.resolve(p).0, cur_latch[pi]);
        }
        for (data, tys, orig_res) in &body_snaps {
            let mut remapped = *data;
            remap_inst_data(&mut remapped, &next_map);
            let ni = body.append_inst(header, remapped, tys);
            let new_res = body.inst_results(ni).to_vec();
            for (&or, nr) in orig_res.iter().zip(new_res) {
                next_map.insert(body.resolve(or).0, nr);
            }
        }
        cur_latch = plan
            .latch_args
            .iter()
            .map(|&v| {
                let rv = body.resolve(v);
                next_map.get(&rv.0).copied().unwrap_or(rv)
            })
            .collect();
        cur_map = next_map;
    }

    let mut final_cond = cond_data;
    remap_inst_data(&mut final_cond, &cur_map);
    let new_cond_inst = body.append_inst(header, final_cond, &cond_tys);
    let new_cond = body.inst_results(new_cond_inst)[0];
    let exit_block = body.block_call(plan.exit_call).block;
    let exit_args: Vec<Value> = body
        .block_call_args(plan.exit_call)
        .iter()
        .map(|&v| {
            let rv = body.resolve(v);
            cur_map.get(&rv.0).copied().unwrap_or(rv)
        })
        .collect();
    let new_back = body.make_block_call(header, &cur_latch);
    let new_exit = body.make_block_call(exit_block, &exit_args);
    let (then_dest, else_dest) = if plan.enter_on_true {
        (new_back, new_exit)
    } else {
        (new_exit, new_back)
    };
    let _ = (orig_term, plan.back_call);
    body.append_inst(
        header,
        InstData::Brif {
            cond: new_cond,
            then_dest,
            else_dest,
        },
        &[],
    );

    let mut repl = crate::util::Repl::new(body);
    for (&from_raw, &to) in &cur_map {
        let from = Value(from_raw);
        if from != to {
            repl.set(from, to);
        }
    }
    let layout = body.layout.clone();
    for blk in layout {
        if blk == header {
            continue;
        }
        let b_insts = body.blocks[blk].insts.clone();
        for inst in b_insts {
            repl.rewrite_inst(body, inst);
        }
    }
}

fn remap_inst_data(data: &mut InstData, map: &std::collections::BTreeMap<u32, Value>) {
    Body::map_direct_args(data, |v| map.get(&v.0).copied().unwrap_or(v));
}

fn runtime_unroll(module: Option<&nanorust_ir::Module>, body: &mut Body, cfg: &Cfg) -> bool {
    UNROLL_SCRATCH.with(|cell| {
        let mut guard = cell.borrow_mut();
        let (defined_in, used_outside, _, _) = &mut *guard;
        let mut plans: Vec<RuntimePlan> = Vec::new();
        defined_in.clear();
        defined_in.resize(body.values.len(), u32::MAX);
        for &block in &body.layout {
            for &param in &body.blocks[block].params {
                defined_in[param.index()] = block.0;
            }
            for &inst in &body.blocks[block].insts {
                for &res in body.inst_results(inst) {
                    defined_in[res.index()] = block.0;
                }
            }
        }
        used_outside.clear();
        used_outside.resize(body.blocks.len(), false);
        for &header in &cfg.rpo {
            if plans.len() >= RUNTIME_LOOPS_MAX {
                break;
            }
            if header == body.entry() || body.blocks[header].catch || body.blocks[header].cold || cfg.edges_in[header] != 2 {
                continue;
            }
            let preds = cfg.preds(header);
            if preds.len() != 2 {
                continue;
            }
            let (pre, latch) = match (cfg.dominates(header, preds[0]), cfg.dominates(header, preds[1])) {
                (false, true) => (preds[0], preds[1]),
                (true, false) => (preds[1], preds[0]),
                _ => continue,
            };
            let post_test = latch == header;
            if !post_test
                && (body.blocks[latch].catch
                    || body.blocks[latch].cold
                    || cfg.edges_in[latch] != 1
                    || !body.blocks[latch].params.is_empty())
            {
                continue;
            }
            let Some(pre_term) = body.terminator(pre) else {
                continue;
            };
            if matches!(body.insts[pre_term], InstData::Invoke { .. }) {
                continue;
            }
            let mut entry_call = None;
            let mut entry_count = 0usize;
            crate::cfg::for_each_successor(body, pre_term, |call| {
                if body.block_call(call).block == header {
                    entry_call = Some(call);
                    entry_count += 1;
                }
            });
            let Some(entry_call) = entry_call else {
                continue;
            };
            if entry_count != 1 {
                continue;
            }
            let Some(hdr_term) = body.terminator(header) else {
                continue;
            };
            let InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } = body.insts[hdr_term]
            else {
                continue;
            };
            let (enter_on_true, exit_call, latch_dest) = if post_test {
                if body.block_call(then_dest).block == header && body.block_call(else_dest).block != header {
                    (true, else_dest, then_dest)
                } else if body.block_call(else_dest).block == header && body.block_call(then_dest).block != header {
                    (false, then_dest, else_dest)
                } else {
                    continue;
                }
            } else {
                let Some(latch_term) = body.terminator(latch) else {
                    continue;
                };
                let InstData::Jump { dest: back } = body.insts[latch_term] else {
                    continue;
                };
                if body.block_call(back).block != header {
                    continue;
                }
                if body.block_call(then_dest).block == latch && body.block_call(else_dest).block != latch {
                    (true, else_dest, back)
                } else if body.block_call(else_dest).block == latch && body.block_call(then_dest).block != latch {
                    (false, then_dest, back)
                } else {
                    continue;
                }
            };
            let exit_block = body.block_call(exit_call).block;
            if exit_block == header || exit_block == latch {
                continue;
            }
            let latch_insts = &body.blocks[latch].insts;
            if latch_insts.len() < 2 || latch_insts.len() - 1 > RUNTIME_BODY_INSTS_MAX {
                continue;
            }
            let body_ok = latch_insts[..latch_insts.len() - 1].iter().all(|&inst| {
                let data = body.insts[inst];
                is_inline_fma_call(module, data)
                    || matches!(
                        data,
                        InstData::Arm {
                            op: nanorust_ir::ArmOp::Fmla32 | nanorust_ir::ArmOp::Fmla64,
                            ..
                        }
                    )
                    || !matches!(
                        data,
                        InstData::Call { .. }
                            | InstData::TailCall { .. }
                            | InstData::Invoke { .. }
                            | InstData::AtomicLoad { .. }
                            | InstData::AtomicStore { .. }
                            | InstData::AtomicRmw { .. }
                            | InstData::AtomicCas { .. }
                            | InstData::Fence { .. }
                            | InstData::Trap
                            | InstData::Unreachable
                            | InstData::Memcpy { .. }
                            | InstData::Memmove { .. }
                            | InstData::Memset { .. }
                            | InstData::Arm { .. }
                            | InstData::X86 { .. }
                            | InstData::Kernel { .. }
                    )
            });
            if !body_ok {
                continue;
            }
            if post_test {
                let has_store = latch_insts[..latch_insts.len() - 1]
                    .iter()
                    .any(|&inst| matches!(body.insts[inst], InstData::Store { .. }));
                let has_work = latch_insts[..latch_insts.len() - 1].iter().any(|&inst| {
                    let data = body.insts[inst];
                    is_inline_fma_call(module, data)
                        || matches!(
                            data,
                            InstData::Load { .. }
                                | InstData::Vector { .. }
                                | InstData::Arm {
                                    op: nanorust_ir::ArmOp::Fmla32 | nanorust_ir::ArmOp::Fmla64,
                                    ..
                                }
                                | InstData::Binary {
                                    op: BinaryOp::Fadd | BinaryOp::Fsub | BinaryOp::Fmul | BinaryOp::Fdiv,
                                    ..
                                }
                        )
                });
                if has_store || !has_work {
                    continue;
                }
            }
            let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) else {
                continue;
            };
            let enter_cc = if enter_on_true { cc } else { invert_cc(cc) };
            let hdr_params = &body.blocks[header].params;
            let latch_args = body.block_call_args(latch_dest).to_vec();
            if hdr_params.len() != latch_args.len() {
                continue;
            }
            let (iv_index, limit, is_ne) = if post_test {
                let (cmp_next, lim, is_ne) = match enter_cc {
                    IntCC::Ult => (args[0], args[1], false),
                    IntCC::Ugt => (args[1], args[0], false),
                    IntCC::Ne => {
                        if latch_args.contains(&args[0]) {
                            (args[0], args[1], true)
                        } else if latch_args.contains(&args[1]) {
                            (args[1], args[0], true)
                        } else {
                            continue;
                        }
                    }
                    _ => continue,
                };
                let Some(idx) = latch_args.iter().position(|&v| v == cmp_next) else {
                    continue;
                };
                (idx, lim, is_ne)
            } else {
                let (iv, lim, is_ne) = match enter_cc {
                    IntCC::Ult => (args[0], args[1], false),
                    IntCC::Ugt => (args[1], args[0], false),
                    IntCC::Ne => {
                        if hdr_params.contains(&args[0]) {
                            (args[0], args[1], true)
                        } else if hdr_params.contains(&args[1]) {
                            (args[1], args[0], true)
                        } else {
                            continue;
                        }
                    }
                    _ => continue,
                };
                let Some(idx) = hdr_params.iter().position(|&p| p == iv) else {
                    continue;
                };
                (idx, lim, is_ne)
            };
            let iv = hdr_params[iv_index];
            let iv_ty = body.value_type(iv);
            if !matches!(iv_ty, Type::I32 | Type::I64 | Type::Ptr) {
                continue;
            }
            let limit_blk = defined_in.get(limit.index()).copied().unwrap_or(u32::MAX);
            if limit_blk == header.0 || limit_blk == latch.0 {
                continue;
            }
            if limit_blk != u32::MAX && !cfg.dominates(Block(limit_blk), header) {
                continue;
            }
            let step = match def_data(body, latch_args[iv_index]) {
                Some(InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [a, b],
                }) => {
                    if a == iv {
                        iconst_of(body, b)
                    } else if b == iv {
                        iconst_of(body, a)
                    } else {
                        None
                    }
                }
                _ => None,
            };
            let Some(step) = step.filter(|&s| (1..=64).contains(&s)) else {
                continue;
            };
            if post_test && is_ne && step != 1 {
                continue;
            }
            let body_len = latch_insts.len() - 1;
            let has_vector = latch_insts[..body_len]
                .iter()
                .any(|&i| body.inst_results(i).iter().any(|&v| body.value_type(v) == Type::V128));
            let has_store = latch_insts[..body_len]
                .iter()
                .any(|&i| matches!(body.insts[i], InstData::Store { .. }));
            if post_test && has_vector && has_store {
                continue;
            }
            let factor = if body_len <= 10 && !has_store && !has_vector {
                8
            } else if body_len <= RUNTIME_BODY_INSTS_X4_MAX {
                RUNTIME_UNROLL_FACTOR
            } else {
                2
            };
            let span = (factor as u128).saturating_mul(step);
            if let Some(lim) = iconst_of(body, limit)
                && lim < span
            {
                continue;
            }
            if !post_test {
                let hdr_insts = &body.blocks[header].insts;
                if !hdr_insts[..hdr_insts.len() - 1]
                    .iter()
                    .all(|&i| crate::util::is_pure(&body.insts[i]))
                {
                    continue;
                }
                let mut hdr_inst_res_used = false;
                for &inst in latch_insts {
                    body.for_each_arg(inst, |v| {
                        if defined_in.get(v.index()).copied() == Some(header.0) && !hdr_params.contains(&v) {
                            hdr_inst_res_used = true;
                        }
                    });
                }
                for &v in body.block_call_args(exit_call) {
                    if defined_in.get(v.index()).copied() == Some(header.0) && !hdr_params.contains(&v) {
                        hdr_inst_res_used = true;
                    }
                }
                if hdr_inst_res_used {
                    continue;
                }
            }
            let cond_inst = if post_test {
                match body.values[cond].def {
                    ValueDef::Result(ci, _) => {
                        let mut other_use = false;
                        for &inst in &latch_insts[..body_len] {
                            body.for_each_arg(inst, |v| {
                                if v == cond {
                                    other_use = true;
                                }
                            });
                        }
                        if body.block_call_args(exit_call).contains(&cond) || latch_args.contains(&cond) {
                            other_use = true;
                        }
                        if !other_use { Some(ci) } else { None }
                    }
                    _ => None,
                }
            } else {
                None
            };
            let mut escapes_loop = false;
            for &other in &body.layout {
                if other == header || other == latch {
                    continue;
                }
                for &inst in &body.blocks[other].insts {
                    body.for_each_arg(inst, |v| {
                        let d = defined_in.get(v.index()).copied().unwrap_or(u32::MAX);
                        if d == header.0 || d == latch.0 {
                            escapes_loop = true;
                        }
                    });
                }
            }
            if escapes_loop || used_outside[header.index()] {
                continue;
            }
            used_outside[header.index()] = true;
            plans.push(RuntimePlan {
                header,
                body_blk: latch,
                entry_call,
                exit_call,
                iv_index,
                iv_ty,
                limit,
                step,
                is_ne,
                post_test,
                cond_inst,
                factor,
                latch_args,
            });
        }
        if plans.is_empty() {
            return false;
        }
        for plan in &plans {
            apply_runtime(body, plan);
        }
        true
    })
}

fn apply_runtime(body: &mut Body, plan: &RuntimePlan) {
    let hdr_params = body.blocks[plan.header].params.clone();
    let param_types: Vec<Type> = hdr_params.iter().map(|&p| body.value_type(p)).collect();
    let init_args = body.block_call_args(plan.entry_call).to_vec();
    let exit_block = body.block_call(plan.exit_call).block;
    let exit_args = body.block_call_args(plan.exit_call).to_vec();
    let body_insts: Vec<Inst> = {
        let list = &body.blocks[plan.body_blk].insts;
        list[..list.len() - 1]
            .iter()
            .copied()
            .filter(|&i| Some(i) != plan.cond_inst)
            .collect()
    };
    let guard = body.make_block();
    let check4 = body.make_block();
    let main = body.make_block();
    let mut guard_params: Vec<Value> = Vec::with_capacity(param_types.len());
    let mut main_params: Vec<Value> = Vec::with_capacity(param_types.len());
    for &ty in &param_types {
        guard_params.push(body.append_block_param(guard, ty));
        main_params.push(body.append_block_param(main, ty));
    }
    let subst_params = |vals: &[Value], from: &[Value], to: &[Value]| -> Vec<Value> {
        vals.iter()
            .map(|&v| from.iter().position(|&p| p == v).map_or(v, |i| to[i]))
            .collect()
    };
    let c_any = body.append_inst(
        guard,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [guard_params[plan.iv_index], plan.limit],
        },
        &[Type::I8],
    );
    let c_any = body.inst_results(c_any)[0];
    let guard_else = if plan.is_ne || plan.post_test {
        body.make_block_call(plan.header, &guard_params)
    } else {
        let guard_exit_args = subst_params(&exit_args, &hdr_params, &guard_params);
        body.make_block_call(exit_block, &guard_exit_args)
    };
    let to_check4 = body.make_block_call(check4, &[]);
    body.append_inst(
        guard,
        InstData::Brif {
            cond: c_any,
            then_dest: to_check4,
            else_dest: guard_else,
        },
        &[],
    );
    let rem = body.append_inst(
        check4,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [plan.limit, guard_params[plan.iv_index]],
        },
        &[plan.iv_ty],
    );
    let rem = body.inst_results(rem)[0];
    let span = (plan.factor as u128) * plan.step;
    let span_val = body.append_inst(check4, InstData::Iconst { ty: plan.iv_ty, imm: span }, &[plan.iv_ty]);
    let span_val = body.inst_results(span_val)[0];
    let c_four = body.append_inst(
        check4,
        InstData::Icmp {
            cond: IntCC::Uge,
            args: [rem, span_val],
        },
        &[Type::I8],
    );
    let c_four = body.inst_results(c_four)[0];
    let limit4 = body.append_inst(
        check4,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [plan.limit, span_val],
        },
        &[plan.iv_ty],
    );
    let limit4 = body.inst_results(limit4)[0];
    let to_main = body.make_block_call(main, &guard_params);
    let to_epi_init = body.make_block_call(plan.header, &guard_params);
    body.append_inst(
        check4,
        InstData::Brif {
            cond: c_four,
            then_dest: to_main,
            else_dest: to_epi_init,
        },
        &[],
    );
    let mut cur = main_params;
    let mut map: Vec<(Value, Value)> = Vec::new();
    for _ in 0..plan.factor {
        map.clear();
        for (&p, &v) in hdr_params.iter().zip(&cur) {
            map.push((p, v));
        }
        for &inst in &body_insts {
            let mut data = body.insts[inst];
            if let InstData::Call { callee, args } = data {
                let mapped: Vec<Value> = body
                    .list(args)
                    .iter()
                    .map(|&v| map.iter().rev().find(|(from, _)| *from == v).map_or(v, |(_, to)| *to))
                    .collect();
                let new_list = body.make_list(&mapped);
                data = InstData::Call { callee, args: new_list };
            } else if let InstData::Arm { op, args } = data {
                let mapped: Vec<Value> = body
                    .list(args)
                    .iter()
                    .map(|&v| map.iter().rev().find(|(from, _)| *from == v).map_or(v, |(_, to)| *to))
                    .collect();
                let new_list = body.make_list(&mapped);
                data = InstData::Arm { op, args: new_list };
            } else {
                Body::map_direct_args(&mut data, |v| {
                    map.iter().rev().find(|(from, _)| *from == v).map_or(v, |(_, to)| *to)
                });
            }
            let res_types: Vec<Type> = body.inst_results(inst).iter().map(|&v| body.value_type(v)).collect();
            let fresh = body.append_inst(main, data, &res_types);
            let olds = body.inst_results(inst).to_vec();
            let news = body.inst_results(fresh).to_vec();
            for (old, new) in olds.into_iter().zip(news) {
                map.push((old, new));
            }
        }
        cur = plan
            .latch_args
            .iter()
            .map(|&v| map.iter().rev().find(|(from, _)| *from == v).map_or(v, |(_, to)| *to))
            .collect();
    }
    let c_more = body.append_inst(
        main,
        InstData::Icmp {
            cond: IntCC::Ule,
            args: [cur[plan.iv_index], limit4],
        },
        &[Type::I8],
    );
    let c_more = body.inst_results(c_more)[0];
    let main_back = body.make_block_call(main, &cur);
    let mut vexit_blk = None;
    if plan.post_test {
        let vexit = body.make_block();
        vexit_blk = Some(vexit);
        let to_vexit = body.make_block_call(vexit, &[]);
        body.append_inst(
            main,
            InstData::Brif {
                cond: c_more,
                then_dest: main_back,
                else_dest: to_vexit,
            },
            &[],
        );
        let c_tail = body.append_inst(
            vexit,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [cur[plan.iv_index], plan.limit],
            },
            &[Type::I8],
        );
        let c_tail = body.inst_results(c_tail)[0];
        let to_epi = body.make_block_call(plan.header, &cur);
        let cur_exit_args: Vec<Value> = exit_args
            .iter()
            .map(|&v| map.iter().rev().find(|(from, _)| *from == v).map_or(v, |(_, to)| *to))
            .collect();
        let to_done = body.make_block_call(exit_block, &cur_exit_args);
        body.append_inst(
            vexit,
            InstData::Brif {
                cond: c_tail,
                then_dest: to_epi,
                else_dest: to_done,
            },
            &[],
        );
    } else {
        let main_to_epi = body.make_block_call(plan.header, &cur);
        body.append_inst(
            main,
            InstData::Brif {
                cond: c_more,
                then_dest: main_back,
                else_dest: main_to_epi,
            },
            &[],
        );
    }
    set_call(body, plan.entry_call, guard, &init_args);
    let at = body.layout.iter().position(|&b| b == plan.header).expect("header in layout");
    if let Some(vexit) = vexit_blk {
        body.layout.insert(at, vexit);
    }
    body.layout.insert(at, main);
    body.layout.insert(at, check4);
    body.layout.insert(at, guard);
}

fn find(body: &Body, cfg: &Cfg, max_insts: usize, size_opt: bool) -> Option<Plan> {
    let mut plans: Vec<Plan> = Vec::new();
    for header in &cfg.rpo {
        let latches: Vec<Block> = cfg
            .preds(*header)
            .iter()
            .copied()
            .filter(|pred| cfg.dominates(*header, *pred))
            .collect();
        if latches.is_empty() || body.blocks[*header].catch {
            continue;
        }
        let mut in_loop = DenseBitSet::new_empty(body.blocks.len());
        in_loop.insert(*header);
        let mut blocks = vec![*header];
        let mut work = latches.clone();
        while let Some(block) = work.pop() {
            if !in_loop.insert(block) {
                continue;
            }
            blocks.push(block);
            work.extend(cfg.preds(block).iter().copied().filter(|pred| !in_loop.contains(*pred)));
        }
        let size: usize = blocks.iter().map(|block| body.blocks[*block].insts.len()).sum();
        if size > max_insts {
            continue;
        }
        let calls = blocks
            .iter()
            .flat_map(|block| &body.blocks[*block].insts)
            .filter(|inst| body.callee_of(**inst).is_some())
            .count();
        if let Some(plan) = plan_loop(body, cfg, *header, &latches, blocks, &in_loop) {
            let limit = if size_opt {
                max_insts
            } else if has_iv_branch(body, &plan) {
                max_insts * 2
            } else if size >= 64 && plan.trips > 4 {
                max_insts.min(512)
            } else {
                max_insts
            };
            let unrolled = size * plan.trips as usize;
            if unrolled <= limit && calls * plan.trips as usize <= UNROLLED_CALLS_MAX {
                plans.push(plan);
            }
        }
    }
    plans.sort_by_key(|plan| plan.blocks.len());
    plans.into_iter().next()
}

fn dead_end(body: &Body, block: Block) -> bool {
    !body.blocks[block].catch
        && body.blocks[block].params.is_empty()
        && body
            .terminator(block)
            .is_some_and(|term| matches!(body.insts[term], InstData::Trap | InstData::Unreachable))
}

fn latch_test(body: &Body, cfg: &Cfg, header: Block, latches: &[Block], in_loop: &DenseBitSet<Block>) -> Option<(Block, BlockCall)> {
    let (&first, rest) = latches.split_first()?;
    if latches.contains(&header) {
        return None;
    }
    if let [latch] = latches
        && armed(Canary::OptUnrollSkipsLatchPreds)
        && matches!(body.insts[body.terminator(*latch)?], InstData::Jump { .. })
        && let Some(test) = cfg
            .preds(*latch)
            .iter()
            .filter(|pred| **pred != header)
            .find_map(|pred| exit_call(body, *pred, in_loop).map(|exit| (*pred, exit)))
    {
        return Some(test);
    }
    let mut test = rest.iter().fold(first, |at, latch| cfg.lca(at, *latch));
    loop {
        if test == header {
            return None;
        }
        if let Some(exit) = exit_call(body, test, in_loop) {
            return Some((test, exit));
        }
        test = cfg.idom_of(test)?;
    }
}

fn exit_call(body: &Body, block: Block, in_loop: &DenseBitSet<Block>) -> Option<BlockCall> {
    let InstData::Brif { then_dest, else_dest, .. } = body.insts[body.terminator(block)?] else {
        return None;
    };
    let (then_in, else_in) = (
        in_loop.contains(body.block_call(then_dest).block),
        in_loop.contains(body.block_call(else_dest).block),
    );
    match (then_in, else_in) {
        (true, false) => Some(else_dest),
        (false, true) => Some(then_dest),
        _ => None,
    }
}

fn has_iv_branch(body: &Body, plan: &Plan) -> bool {
    for &block in &plan.blocks {
        if block == plan.header {
            continue;
        }
        let Some(term) = body.terminator(block) else {
            continue;
        };
        if let InstData::Brif { cond, .. } = body.insts[term]
            && let Some(InstData::Icmp { args, .. }) = def_data(body, cond)
        {
            let is_header_param = |v: Value| matches!(body.values[v].def, ValueDef::Param(b, _) if b == plan.header);
            if (is_header_param(args[0]) && iconst_of(body, args[1]).is_some())
                || (is_header_param(args[1]) && iconst_of(body, args[0]).is_some())
            {
                return true;
            }
        }
    }
    false
}

fn split_shared_tail(body: &mut Body) -> bool {
    let cfg = crate::cfg::borrow_cfg(body);
    struct SplitPlan {
        chain: Vec<Block>,
        h1: Block,
        h2: Block,
        p_inner: Block,
        inner_entry: Block,
        inner_on_then: bool,
        h1_stay_true: bool,
        exit_blk: Block,
        forwarded: Vec<Value>,
        inner_blocks: Vec<Block>,
        exit_forwarded: Vec<Value>,
        exit_blocks: Vec<Block>,
    }
    let mut candidate: Option<SplitPlan> = None;
    'outer: for &h1 in &body.layout {
        let preds = cfg.preds(h1);
        if preds.len() != 2 || body.blocks[h1].catch {
            continue;
        }
        let (p_outer, p_inner) = if cfg.dominates(h1, preds[1]) && !cfg.dominates(h1, preds[0]) {
            (preds[0], preds[1])
        } else if cfg.dominates(h1, preds[0]) && !cfg.dominates(h1, preds[1]) {
            (preds[1], preds[0])
        } else {
            continue;
        };
        let Some(pin_term) = body.terminator(p_inner) else { continue };
        let InstData::Jump { dest: pin_dest } = body.insts[pin_term] else {
            continue;
        };
        if body.block_call(pin_dest).block != h1 {
            continue;
        }
        let Some(h1_term) = body.terminator(h1) else { continue };
        let InstData::Brif {
            cond: h1_cond,
            then_dest: h1_then,
            else_dest: h1_else,
        } = body.insts[h1_term]
        else {
            continue;
        };
        let Some(InstData::Icmp {
            cond: h1_cc,
            args: h1_args,
        }) = def_data(body, h1_cond)
        else {
            continue;
        };
        let (h1_stay_true, h2) = {
            let t = body.block_call(h1_then).block;
            let e = body.block_call(h1_else).block;
            if cfg.preds(t) == [h1] && cfg.dominates(t, p_inner) {
                (true, t)
            } else if cfg.preds(e) == [h1] && cfg.dominates(e, p_inner) {
                (false, e)
            } else {
                continue;
            }
        };
        let h1_eff_cc = if h1_stay_true { h1_cc } else { invert_cc(h1_cc) };
        let (iv_h1, lim_m) = match h1_eff_cc {
            IntCC::Ult => match iconst_of(body, h1_args[1]) {
                Some(m) => (h1_args[0], m),
                None => continue,
            },
            IntCC::Ugt => match iconst_of(body, h1_args[0]) {
                Some(m) => (h1_args[1], m),
                None => continue,
            },
            _ => continue,
        };
        let ValueDef::Param(iv_blk, iv_idx) = body.values[iv_h1].def else {
            continue;
        };
        if iv_blk != h1 {
            continue;
        }
        let iv_ty = body.value_type(iv_h1);
        if !iv_ty.is_int() {
            continue;
        }
        let Some(h2_term) = body.terminator(h2) else { continue };
        let InstData::Brif {
            cond: h2_cond,
            then_dest: h2_then,
            else_dest: h2_else,
        } = body.insts[h2_term]
        else {
            continue;
        };
        let Some(InstData::Icmp {
            cond: h2_cc,
            args: h2_args,
        }) = def_data(body, h2_cond)
        else {
            continue;
        };
        let h2_then_blk = body.block_call(h2_then).block;
        let h2_else_blk = body.block_call(h2_else).block;
        let (outer_hdr, inner_entry, inner_on_then) = if cfg.dominates(h2_then_blk, h1) && cfg.dominates(h2_else_blk, p_inner) {
            (h2_then_blk, h2_else_blk, false)
        } else if cfg.dominates(h2_else_blk, h1) && cfg.dominates(h2_then_blk, p_inner) {
            (h2_else_blk, h2_then_blk, true)
        } else {
            continue;
        };
        if outer_hdr == h1 || inner_entry == h1 || inner_entry == h2 || outer_hdr == inner_entry || !cfg.dominates(outer_hdr, p_outer) {
            continue;
        }
        if cfg.preds(inner_entry) != [h2] {
            continue;
        }
        let inner_cc = if inner_on_then { h2_cc } else { invert_cc(h2_cc) };
        let (iv_h2, lim_k) = match inner_cc {
            IntCC::Uge => match iconst_of(body, h2_args[1]) {
                Some(k) => (h2_args[0], k),
                None => continue,
            },
            IntCC::Ule => match iconst_of(body, h2_args[0]) {
                Some(k) => (h2_args[1], k),
                None => continue,
            },
            _ => continue,
        };
        if iv_h2 != iv_h1 || lim_k == 0 || lim_k >= lim_m {
            continue;
        }
        let inner_call = if inner_on_then { h2_then } else { h2_else };
        let inner_args = body.block_call_args(inner_call);
        let pin_args = body.block_call_args(pin_dest);
        let Some(&next_iv) = pin_args.get(iv_idx as usize) else {
            continue;
        };
        let step_val = if let Some(pos) = body.blocks[inner_entry].params.iter().position(|&p| p == next_iv) {
            inner_args.get(pos).copied()
        } else {
            Some(next_iv)
        };
        let step_ok = step_val.is_some_and(|v| match def_data(body, v) {
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            }) => {
                let s = if a == iv_h1 {
                    iconst_of(body, b)
                } else if b == iv_h1 {
                    iconst_of(body, a)
                } else {
                    None
                };
                s.is_some_and(|st| st >= 1 && lim_m.checked_add(st).is_some_and(|sum| sum <= iv_ty.mask()))
            }
            _ => false,
        });
        if !step_ok {
            continue;
        }
        let chain = vec![h1, h2];
        let total_insts: usize = chain.iter().map(|b| body.blocks[*b].insts.len()).sum();
        if total_insts > 48 {
            continue;
        }
        let exit_call = if h1_stay_true { h1_else } else { h1_then };
        let exit_blk = body.block_call(exit_call).block;
        let can_forward_exit = exit_blk != h1
            && exit_blk != h2
            && !cfg.dominates(inner_entry, exit_blk)
            && !body.blocks[exit_blk].catch
            && cfg.preds(exit_blk) == [h1];
        let mut defined_in_h1 = GrowableBitSet::with_capacity(body.values.len());
        let mut defined_in_chain = GrowableBitSet::with_capacity(body.values.len());
        for &b in &chain {
            for &p in &body.blocks[b].params {
                defined_in_chain.insert(p);
                if b == h1 {
                    defined_in_h1.insert(p);
                }
            }
            for &i in &body.blocks[b].insts {
                for &r in body.inst_results(i) {
                    defined_in_chain.insert(r);
                    if b == h1 {
                        defined_in_h1.insert(r);
                    }
                }
            }
        }
        let mut inner_blocks: Vec<Block> = Vec::new();
        let mut forwarded: Vec<Value> = Vec::new();
        let mut exit_blocks: Vec<Block> = Vec::new();
        let mut exit_forwarded: Vec<Value> = Vec::new();
        for &b in &body.layout {
            if b == h1 || b == h2 {
                continue;
            }
            let in_inner = cfg.dominates(inner_entry, b);
            let in_exit = !in_inner && can_forward_exit && cfg.dominates(exit_blk, b);
            if in_inner {
                inner_blocks.push(b);
            } else if in_exit {
                exit_blocks.push(b);
            }
            for &i in &body.blocks[b].insts {
                let mut bad_leak = false;
                body.for_each_arg(i, |v| {
                    if defined_in_chain.contains(v) {
                        if in_inner {
                            if !forwarded.contains(&v) {
                                forwarded.push(v);
                            }
                        } else if in_exit && defined_in_h1.contains(v) {
                            if !exit_forwarded.contains(&v) {
                                exit_forwarded.push(v);
                            }
                        } else {
                            bad_leak = true;
                        }
                    }
                });
                if bad_leak {
                    continue 'outer;
                }
            }
        }
        candidate = Some(SplitPlan {
            chain,
            h1,
            h2,
            p_inner,
            inner_entry,
            inner_on_then,
            h1_stay_true,
            exit_blk,
            forwarded,
            inner_blocks,
            exit_forwarded,
            exit_blocks,
        });
        break;
    }
    drop(cfg);
    let Some(plan) = candidate else {
        return false;
    };
    let mut inserted: Vec<Block> = Vec::new();
    let (h1_clone, _, _, value_map) = clone_loop(body, &plan.chain, plan.h1, Some(plan.h2), &mut inserted);
    let h2_clone = inserted[1];
    let mut pairs: Vec<(Value, Value)> = Vec::with_capacity(plan.forwarded.len());
    let mut orig_extra: Vec<Value> = Vec::with_capacity(plan.forwarded.len());
    let mut clone_extra: Vec<Value> = Vec::with_capacity(plan.forwarded.len());
    for &v in &plan.forwarded {
        let ty = body.value_type(v);
        let fresh = body.append_block_param(plan.inner_entry, ty);
        pairs.push((v, fresh));
        orig_extra.push(v);
        clone_extra.push(value_map.get(v).copied().flatten().unwrap_or(v));
    }
    let mut repl = crate::util::borrow_repl(body);
    for (old, fresh) in pairs {
        repl.set(old, fresh);
    }
    if !plan.forwarded.is_empty() {
        for &b in &plan.inner_blocks {
            for inst in body.blocks[b].insts.clone() {
                repl.rewrite_inst(body, inst);
            }
        }
    }
    if !plan.exit_forwarded.is_empty() {
        let mut exit_pairs: Vec<(Value, Value)> = Vec::with_capacity(plan.exit_forwarded.len());
        let mut orig_exit_extra: Vec<Value> = Vec::with_capacity(plan.exit_forwarded.len());
        let mut clone_exit_extra: Vec<Value> = Vec::with_capacity(plan.exit_forwarded.len());
        for &v in &plan.exit_forwarded {
            let ty = body.value_type(v);
            let fresh = body.append_block_param(plan.exit_blk, ty);
            exit_pairs.push((v, fresh));
            orig_exit_extra.push(v);
            clone_exit_extra.push(value_map.get(v).copied().flatten().unwrap_or(v));
        }
        let mut exit_repl = crate::util::borrow_repl(body);
        for (old, fresh) in exit_pairs {
            exit_repl.set(old, fresh);
        }
        for &b in &plan.exit_blocks {
            for inst in body.blocks[b].insts.clone() {
                exit_repl.rewrite_inst(body, inst);
            }
        }
        if let Some(h1_term) = body.terminator(plan.h1)
            && let InstData::Brif { then_dest, else_dest, .. } = body.insts[h1_term]
        {
            let call = if plan.h1_stay_true { else_dest } else { then_dest };
            let mut args = body.block_call_args(call).to_vec();
            args.extend_from_slice(&orig_exit_extra);
            set_call(body, call, plan.exit_blk, &args);
        }
        if let Some(h1c_term) = body.terminator(h1_clone)
            && let InstData::Brif { then_dest, else_dest, .. } = body.insts[h1c_term]
        {
            let call = if plan.h1_stay_true { else_dest } else { then_dest };
            let mut args = body.block_call_args(call).to_vec();
            args.extend_from_slice(&clone_exit_extra);
            set_call(body, call, plan.exit_blk, &args);
        }
    }
    if let Some(h2_term) = body.terminator(plan.h2)
        && let InstData::Brif { then_dest, else_dest, .. } = body.insts[h2_term]
    {
        let call = if plan.inner_on_then { then_dest } else { else_dest };
        let mut args = body.block_call_args(call).to_vec();
        args.extend_from_slice(&orig_extra);
        set_call(body, call, plan.inner_entry, &args);
    }
    if let Some(h2c_term) = body.terminator(h2_clone)
        && let InstData::Brif { then_dest, else_dest, .. } = body.insts[h2c_term]
    {
        let keep = if plan.inner_on_then { then_dest } else { else_dest };
        let mut args = body.block_call_args(keep).to_vec();
        args.extend_from_slice(&clone_extra);
        set_call(body, keep, plan.inner_entry, &args);
        body.insts[h2c_term] = InstData::Jump { dest: keep };
    }
    if let Some(pin_term) = body.terminator(plan.p_inner)
        && let InstData::Jump { dest } = body.insts[pin_term]
    {
        let args = body.block_call_args(dest).to_vec();
        set_call(body, dest, h1_clone, &args);
    }
    let at = body.layout.iter().position(|&b| b == plan.h2).unwrap_or(body.layout.len() - 1) + 1;
    body.layout.splice(at..at, inserted);
    true
}

fn plan_loop(body: &Body, cfg: &Cfg, header: Block, latches: &[Block], blocks: Vec<Block>, in_loop: &DenseBitSet<Block>) -> Option<Plan> {
    let header_tests = body.terminator(header).is_some_and(|term| match body.insts[term] {
        InstData::Brif { then_dest, else_dest, .. } => {
            in_loop.contains(body.block_call(then_dest).block) != in_loop.contains(body.block_call(else_dest).block)
        }
        _ => false,
    });
    if header_tests {
        if let Some(plan) = plan_loop_with_exit(body, cfg, header, latches, blocks.clone(), in_loop, None) {
            return Some(plan);
        }
        if !latches.contains(&header)
            && let Some(le) = latch_test(body, cfg, header, latches, in_loop)
        {
            return plan_loop_with_exit(body, cfg, header, latches, blocks, in_loop, Some(le));
        }
        return None;
    }
    let latch_exit = latch_test(body, cfg, header, latches, in_loop);
    plan_loop_with_exit(body, cfg, header, latches, blocks, in_loop, latch_exit)
}

fn plan_loop_with_exit(
    body: &Body,
    cfg: &Cfg,
    header: Block,
    latches: &[Block],
    blocks: Vec<Block>,
    in_loop: &DenseBitSet<Block>,
    latch_exit: Option<(Block, BlockCall)>,
) -> Option<Plan> {
    let mut exits: Vec<Block> = Vec::new();
    let mut side_exits = 0usize;
    for block in &blocks {
        for inst in &body.blocks[*block].insts {
            if matches!(body.insts[*inst], InstData::Invoke { .. }) {
                return None;
            }
        }
        if *block == header && latch_exit.is_none() {
            continue;
        }
        let term = body.terminator(*block)?;
        crate::cfg::for_each_successor(body, term, |call| {
            let target = body.block_calls[call].block;
            if in_loop.contains(target) || latch_exit.is_some_and(|(latch, exit)| latch == *block && exit == call) {
                return;
            }
            if dead_end(body, target) && exits.len() < EXITS_MAX {
                if !exits.contains(&target) {
                    exits.push(target);
                }
                return;
            }
            side_exits += 1;
        });
        if body.blocks[*block].catch {
            return None;
        }
    }
    let test_block = latch_exit.map_or(header, |(latch, _)| latch);
    let term = body.terminator(test_block)?;
    let InstData::Brif {
        cond,
        then_dest,
        else_dest,
    } = body.insts[term]
    else {
        return None;
    };
    let then_in = in_loop.contains(body.block_call(then_dest).block);
    let else_in = in_loop.contains(body.block_call(else_dest).block);
    if then_in == else_in {
        return None;
    }
    let exit_call = if then_in { else_dest } else { then_dest };
    let (cc, lhs, rhs, ty) = match def_data(body, cond) {
        Some(InstData::Icmp { cond: cc, args }) => (cc, affine(body, args[0]), Some(affine(body, args[1])), body.value_type(args[0])),
        _ if body.value_type(cond).is_int() => {
            let ty = if armed(Canary::OptUnrollNarrowsRawTest) {
                Type::I8
            } else {
                body.value_type(cond)
            };
            (IntCC::Ne, affine(body, cond), None, ty)
        }
        _ => return None,
    };
    let defined = loop_values(body, &blocks);
    if side_exits > 0 && !armed(Canary::OptUnrollSideExitEscapes) && escapes(body, in_loop, &defined) {
        return None;
    }
    let header_param = |value: Value| matches!(body.values[value].def, ValueDef::Param(owner, _) if owner == header);
    let ((iv, bias), bound, cc) = match rhs {
        Some(rhs) if header_param(lhs.0) && !header_param(rhs.0) => (lhs, Some(rhs), cc),
        Some(rhs) if header_param(rhs.0) && !header_param(lhs.0) => (rhs, Some(lhs), crate::fold::swap_cond(cc)),
        None if header_param(lhs.0) => (lhs, None, cc),
        _ => return None,
    };
    let ValueDef::Param(_, index) = body.values[iv].def else {
        return None;
    };
    let (base, limit) = match bound {
        None => (None, 0),
        Some((bound, offset)) => match iconst_of(body, bound) {
            Some(imm) => (None, imm.wrapping_add(offset)),
            None if defined.contains(bound) => return None,
            None if matches!(cc, IntCC::Eq | IntCC::Ne) || armed(Canary::OptUnrollRelativeOrder) => (Some(bound), offset),
            None => return None,
        },
    };
    let outside: Vec<Block> = cfg.preds(header).iter().copied().filter(|pred| !in_loop.contains(*pred)).collect();
    if outside.is_empty() {
        return None;
    }
    let mut entry_calls: Vec<BlockCall> = Vec::new();
    let mut starts: Vec<Option<u128>> = Vec::new();
    let mut steps: Vec<Option<u128>> = Vec::new();
    let mut seen_edges = 0usize;
    for &pred in &outside {
        let pred_term = body.terminator(pred)?;
        crate::cfg::for_each_successor(body, pred_term, |call| {
            if body.block_calls[call].block != header {
                return;
            }
            seen_edges += 1;
            let (root, start) = affine(body, body.block_call_args(call)[index as usize]);
            entry_calls.push(call);
            starts.push(match base {
                Some(base) => (root == base).then_some(start),
                None => iconst_of(body, root).map(|imm| imm.wrapping_add(start)),
            });
        });
    }
    for &pred in latches {
        let pred_term = body.terminator(pred)?;
        crate::cfg::for_each_successor(body, pred_term, |call| {
            if body.block_calls[call].block != header {
                return;
            }
            seen_edges += 1;
            let (root, step) = affine(body, body.block_call_args(call)[index as usize]);
            steps.push((root == iv).then_some(step));
        });
    }
    if seen_edges != cfg.edges_in[header] as usize || entry_calls.is_empty() {
        return None;
    }
    let start = starts.first().copied().flatten()?;
    if starts.iter().any(|candidate| *candidate != Some(start)) {
        return None;
    }
    let step = steps.first().copied().flatten()?;
    if steps.iter().any(|candidate| *candidate != Some(step)) {
        return None;
    }
    let mut value = start;
    let mut trips: u64 = 0;
    loop {
        if latch_exit.is_some() {
            trips += 1;
        }
        let holds = eval_icmp(ty, cc, value.wrapping_add(bias) & ty.mask(), limit & ty.mask());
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
        entry_calls,
        exit_call,
        latch: latch_exit.map(|(latch, _)| latch),
        stays_then: then_in,
        trips,
    })
}

fn apply(body: &mut Body, plan: &Plan) {
    let mut in_loop = DenseBitSet::new_empty(body.blocks.len());
    for block in &plan.blocks {
        in_loop.insert(*block);
    }
    for exit in &plan.exits {
        in_loop.insert(*exit);
    }
    let mut ordered: Vec<Block> = body.layout.iter().copied().filter(|block| in_loop.contains(*block)).collect();
    if let Some(at) = ordered.iter().position(|block| *block == plan.header) {
        ordered.swap(0, at);
    }
    let mut previous_back: Vec<BlockCall> = Vec::new();
    let mut first_header: Option<Block> = None;
    let mut inserted: Vec<Block> = Vec::new();
    let mut last_values: IndexVec<Value, Option<Value>> = IndexVec::new();
    for trip in 0..plan.trips {
        let (copy_header, back, copy_latch, values) = clone_loop(body, &ordered, plan.header, plan.latch, &mut inserted);
        if trip + 1 == plan.trips {
            last_values = values;
        }
        if let Some(latch) = copy_latch {
            let term = body.terminator(latch).expect("latch terminator");
            if let InstData::Brif { then_dest, else_dest, .. } = body.insts[term] {
                let (stay, leave) = if plan.stays_then {
                    (then_dest, else_dest)
                } else {
                    (else_dest, then_dest)
                };
                let dest = if trip + 1 == plan.trips { leave } else { stay };
                body.insts[term] = InstData::Jump { dest };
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
        for &entry_call in &plan.entry_calls {
            let args = body.block_call_args(entry_call).to_vec();
            set_call(body, entry_call, first, &args);
        }
    }
    if plan.latch.is_none() {
        let term = body.terminator(plan.header).expect("header terminator");
        body.insts[term] = InstData::Jump { dest: plan.exit_call };
    } else {
        let mut repl = crate::util::borrow_repl(body);
        for (from, to) in last_values.iter_enumerated() {
            if let Some(to) = to
                && from != *to
            {
                repl.set(from, *to);
            }
        }
        for block in body.layout.clone() {
            if in_loop.contains(block) {
                continue;
            }
            for index in 0..body.blocks[block].insts.len() {
                let inst = body.blocks[block].insts[index];
                repl.rewrite_inst(body, inst);
            }
        }
    }
    let at = body.layout.iter().position(|block| *block == plan.header).expect("header placed");
    body.layout.splice(at..at, inserted);
}

type Cloned = (Block, Vec<BlockCall>, Option<Block>, IndexVec<Value, Option<Value>>);

fn clone_loop(body: &mut Body, blocks: &[Block], header: Block, latch: Option<Block>, inserted: &mut Vec<Block>) -> Cloned {
    let mut block_map: IndexVec<Block, Option<Block>> = IndexVec::from_elem_n(None, body.blocks.len());
    let mut value_map: IndexVec<Value, Option<Value>> = IndexVec::from_elem_n(None, body.values.len());
    for block in blocks {
        let copy = body.make_block();
        body.blocks[copy].cold = body.blocks[*block].cold;
        block_map[*block] = Some(copy);
        inserted.push(copy);
        for param in body.blocks[*block].params.clone() {
            let ty = body.value_type(param);
            value_map[param] = Some(body.append_block_param(copy, ty));
        }
    }
    let mut pending: Vec<(nanorust_ir::Inst, nanorust_ir::Inst)> = Vec::new();
    for block in blocks {
        let copy = block_map[*block].expect("mapped");
        for inst in body.blocks[*block].insts.clone() {
            let types: Vec<nanorust_ir::Type> = body.inst_results(inst).iter().map(|value| body.value_type(*value)).collect();
            let new = body.append_inst(copy, InstData::Unreachable, &types);
            let olds = body.inst_results(inst).to_vec();
            let news = body.inst_results(new).to_vec();
            for (old, fresh) in olds.iter().zip(news) {
                *value_map.ensure_contains_elem(*old, || None) = Some(fresh);
            }
            pending.push((inst, new));
        }
    }
    let map = |value: Value| -> Value { value_map.get(value).copied().flatten().unwrap_or(value) };
    let mut back: Vec<BlockCall> = Vec::new();
    for (old, new) in pending {
        let mut data = body.insts[old];
        Body::map_direct_args(&mut data, map);
        let mut remap_call = |body: &mut Body, call: BlockCall| -> BlockCall {
            let data = body.block_call(call);
            let args: Vec<Value> = body.list(data.args).iter().map(|value| map(*value)).collect();
            let target = block_map.get(data.block).copied().flatten().unwrap_or(data.block);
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
            InstData::TailCall { callee, args } => {
                let values: Vec<Value> = body.list(args).iter().map(|value| map(*value)).collect();
                InstData::TailCall {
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
            InstData::Kernel { kernel, args } => {
                let values: Vec<Value> = body.list(args).iter().map(|value| map(*value)).collect();
                InstData::Kernel {
                    kernel,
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
                let table_data = body.jump_tables[table].clone();
                let cases = table_data.cases.iter().map(|(key, call)| (*key, remap_call(body, *call))).collect();
                let default = remap_call(body, table_data.default);
                InstData::Switch {
                    arg,
                    table: body.make_jump_table(cases, default),
                }
            }
            other => other,
        };
        body.insts[new] = data;
    }
    let copy_header = block_map[header].expect("header mapped");
    if let Some(latch) = latch {
        return (copy_header, back, block_map[latch], value_map);
    }
    let term = body.terminator(copy_header).expect("copied header terminator");
    if let InstData::Brif { then_dest, else_dest, .. } = body.insts[term] {
        let inside = |call: BlockCall| inserted.contains(&body.block_call(call).block);
        let stay = if inside(then_dest) { then_dest } else { else_dest };
        body.insts[term] = InstData::Jump { dest: stay };
    }
    (copy_header, back, None, IndexVec::new())
}

fn affine(body: &Body, value: Value) -> (Value, u128) {
    let mut value = body.resolve(value);
    let mut offset: u128 = 0;
    loop {
        match def_data(body, value) {
            Some(InstData::Cast {
                op: CastOp::Bitcast, arg, ..
            }) if body.value_type(arg).is_int()
                && body.value_type(value).is_int()
                && body.value_type(arg).bits() == body.value_type(value).bits() =>
            {
                value = body.resolve(arg);
            }
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [lhs, rhs],
            }) => match (iconst_of(body, lhs), iconst_of(body, rhs)) {
                (_, Some(imm)) => {
                    offset = offset.wrapping_add(imm);
                    value = body.resolve(lhs);
                }
                (Some(imm), None) => {
                    offset = offset.wrapping_add(imm);
                    value = body.resolve(rhs);
                }
                (None, None) => break,
            },
            Some(InstData::Binary {
                op: BinaryOp::Isub,
                args: [lhs, rhs],
            }) => {
                let Some(imm) = iconst_of(body, rhs) else { break };
                offset = offset.wrapping_sub(imm);
                value = body.resolve(lhs);
            }
            _ => break,
        }
    }
    (value, offset)
}

fn loop_values(body: &Body, blocks: &[Block]) -> DenseBitSet<Value> {
    let mut defined = DenseBitSet::new_empty(body.values.len());
    for &block in blocks {
        for &param in &body.blocks[block].params {
            defined.insert(param);
        }
        for &inst in &body.blocks[block].insts {
            for &result in body.inst_results(inst) {
                defined.insert(result);
            }
        }
    }
    defined
}

fn escapes(body: &Body, in_loop: &DenseBitSet<Block>, defined: &DenseBitSet<Value>) -> bool {
    let mut escaped = false;
    for &block in &body.layout {
        if in_loop.contains(block) {
            continue;
        }
        for &inst in &body.blocks[block].insts {
            body.for_each_arg(inst, |value| escaped |= defined.contains(body.resolve(value)));
        }
    }
    escaped
}
