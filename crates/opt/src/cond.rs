use crate::cfg::Cfg;
use crate::fold::{eval_icmp, invert_cond, swap_cond};
use crate::util::{Repl, def_data, iconst, iconst_of, remove_unreachable};
use nanorust_ir::{Block, Body, Inst, InstData, IntCC, OverflowOp, Type, Value};
use nanorust_sim_core::{Canary, armed};

#[derive(Clone, Copy)]
struct Fact {
    a: Value,
    b: Value,
    cond: IntCC,
}

fn implies(known: IntCC, query: IntCC) -> Option<bool> {
    use IntCC::*;
    let holds = |k: IntCC, q: IntCC| -> bool {
        matches!(
            (k, q),
            (Eq, Eq | Sle | Sge | Ule | Uge)
                | (Ne, Ne)
                | (Slt, Slt | Sle | Ne)
                | (Sle, Sle)
                | (Sgt, Sgt | Sge | Ne)
                | (Sge, Sge)
                | (Ult, Ult | Ule | Ne)
                | (Ule, Ule)
                | (Ugt, Ugt | Uge | Ne)
                | (Uge, Uge)
        )
    };
    if holds(known, query) {
        return Some(true);
    }
    if holds(known, invert_cond(query)) {
        return Some(false);
    }
    None
}

struct Facts {
    list: Vec<Fact>,
    flags: Vec<(Value, bool)>,
    nonzero: Vec<Value>,
}

impl Facts {
    fn is_nonzero(&self, value: Value) -> bool {
        self.nonzero.iter().rev().any(|known| *known == value)
    }

    fn query(&self, body: &Body, cond: IntCC, a: Value, b: Value) -> Option<bool> {
        let a_imm = iconst_of(body, a);
        let b_imm = iconst_of(body, b);
        if b_imm == Some(0) && self.is_nonzero(a) {
            match cond {
                IntCC::Eq | IntCC::Ule => return Some(false),
                IntCC::Ne | IntCC::Ugt => return Some(true),
                _ => {}
            }
        }
        if a_imm == Some(0) && self.is_nonzero(b) {
            match cond {
                IntCC::Eq | IntCC::Uge => return Some(false),
                IntCC::Ne | IntCC::Ult => return Some(true),
                _ => {}
            }
        }
        for fact in self.list.iter().rev() {
            if fact.a == a && fact.b == b {
                if let Some(answer) = implies(fact.cond, cond) {
                    return Some(answer);
                }
            } else if fact.a == b
                && fact.b == a
                && let Some(answer) = implies(fact.cond, swap_cond(cond))
            {
                return Some(answer);
            }
            if let Some(imm) = b_imm {
                let ty = body.value_type(a);
                if fact.a == a
                    && let Some(k) = iconst_of(body, fact.b)
                {
                    if k == imm
                        && let Some(answer) = implies(fact.cond, cond)
                    {
                        return Some(answer);
                    }
                    if fact.cond == IntCC::Eq {
                        return Some(eval_icmp(ty, cond, k, imm));
                    }
                } else if fact.b == a
                    && let Some(k) = iconst_of(body, fact.a)
                {
                    let swapped = swap_cond(fact.cond);
                    if k == imm
                        && let Some(answer) = implies(swapped, cond)
                    {
                        return Some(answer);
                    }
                    if fact.cond == IntCC::Eq {
                        return Some(eval_icmp(ty, cond, k, imm));
                    }
                }
            } else if let Some(imm) = a_imm {
                let ty = body.value_type(b);
                let q = swap_cond(cond);
                if fact.a == b
                    && let Some(k) = iconst_of(body, fact.b)
                {
                    if k == imm
                        && let Some(answer) = implies(fact.cond, q)
                    {
                        return Some(answer);
                    }
                    if fact.cond == IntCC::Eq {
                        return Some(eval_icmp(ty, q, k, imm));
                    }
                } else if fact.b == b
                    && let Some(k) = iconst_of(body, fact.a)
                {
                    let swapped = swap_cond(fact.cond);
                    if k == imm
                        && let Some(answer) = implies(swapped, q)
                    {
                        return Some(answer);
                    }
                    if fact.cond == IntCC::Eq {
                        return Some(eval_icmp(ty, q, k, imm));
                    }
                }
            }
        }
        None
    }

    fn flag(&self, value: Value) -> Option<bool> {
        self.flags.iter().rev().find(|(known, _)| *known == value).map(|(_, truth)| *truth)
    }

    fn below_some(&self, value: Value, signed: bool) -> bool {
        let wanted = if signed { IntCC::Slt } else { IntCC::Ult };
        let reversed = if signed { IntCC::Sgt } else { IntCC::Ugt };
        self.list
            .iter()
            .any(|fact| (fact.a == value && fact.cond == wanted) || (fact.b == value && fact.cond == reversed))
    }

    fn above_some(&self, value: Value, signed: bool) -> bool {
        let wanted = if signed { IntCC::Sgt } else { IntCC::Ugt };
        let reversed = if signed { IntCC::Slt } else { IntCC::Ult };
        self.list
            .iter()
            .any(|fact| (fact.a == value && fact.cond == wanted) || (fact.b == value && fact.cond == reversed))
    }
}

fn learn(body: &Body, facts: &mut Facts, cond: Value, truth: bool) {
    facts.flags.push((cond, truth));
    if truth {
        facts.nonzero.push(cond);
    }
    if let Some(InstData::Icmp { cond: cc, args }) = def_data(body, cond) {
        let cc = if truth { cc } else { invert_cond(cc) };
        facts.list.push(Fact {
            a: args[0],
            b: args[1],
            cond: cc,
        });
        if matches!(cc, IntCC::Ne | IntCC::Ugt) && iconst_of(body, args[1]) == Some(0) {
            facts.nonzero.push(args[0]);
        } else if matches!(cc, IntCC::Ne | IntCC::Ult) && iconst_of(body, args[0]) == Some(0) {
            facts.nonzero.push(args[1]);
        }
    }
}

fn edge_fact(body: &Body, cfg: &Cfg, block: Block) -> Option<(Value, bool)> {
    if cfg.edges_in[block.index()] != 1 {
        return None;
    }
    let pred = cfg.preds(block)[0];
    let term = body.terminator(pred)?;
    match body.insts[term.index()] {
        InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } => {
            let then_block = body.block_call(then_dest).block;
            let else_block = body.block_call(else_dest).block;
            if then_block == else_block {
                return None;
            }
            Some((cond, then_block == block))
        }
        _ => None,
    }
}

pub fn run(body: &mut Body) -> bool {
    remove_unreachable(body);
    let cfg = Cfg::new(body);
    let mut facts = Facts {
        list: Vec::new(),
        flags: Vec::new(),
        nonzero: Vec::new(),
    };
    let mut marks: Vec<(usize, usize, usize)> = Vec::new();
    let mut repl = Repl::new(body);
    let mut changed = false;
    let mut scratch: Vec<Inst> = Vec::new();
    let mut stack: Vec<(Block, bool)> = vec![(body.entry(), false)];
    while let Some((block, leaving)) = stack.pop() {
        if leaving {
            let (list, flags, nonzero) = marks.pop().expect("scope mark");
            facts.list.truncate(list);
            facts.flags.truncate(flags);
            facts.nonzero.truncate(nonzero);
            continue;
        }
        marks.push((facts.list.len(), facts.flags.len(), facts.nonzero.len()));
        if let Some((cond, truth)) = edge_fact(body, &cfg, block) {
            let cond = repl.get(cond);
            learn(body, &mut facts, cond, truth);
        }
        let mut out = std::mem::take(&mut body.blocks[block.index()].insts);
        scratch.clear();
        scratch.extend_from_slice(&out);
        out.clear();
        for inst in scratch.iter().copied() {
            repl.rewrite_inst(body, inst);
            match body.insts[inst.index()] {
                InstData::StackAddr { .. } | InstData::DataAddr { .. } | InstData::FuncAddr { .. } => {
                    facts.nonzero.push(body.inst_results(inst)[0]);
                }
                InstData::Load {
                    addr, offset: 0, flags, ..
                } if !flags.volatile => {
                    facts.nonzero.push(addr);
                }
                InstData::Store { args, offset: 0, flags } if !flags.volatile => {
                    facts.nonzero.push(args[1]);
                }
                InstData::Icmp { cond, args } => {
                    if let Some(answer) = facts.query(body, cond, args[0], args[1]) {
                        let answer = if armed(Canary::OptCond) { !answer } else { answer };
                        let value = iconst(body, &mut out, Type::I8, u128::from(answer));
                        repl.set(body.inst_results(inst)[0], value);
                        changed = true;
                        continue;
                    }
                }
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    let truth = facts.flag(cond).or_else(|| facts.is_nonzero(cond).then_some(true));
                    if let Some(truth) = truth {
                        let truth = if armed(Canary::OptCond) { !truth } else { truth };
                        let dest = if truth { then_dest } else { else_dest };
                        body.insts[inst.index()] = InstData::Jump { dest };
                        changed = true;
                    }
                }
                InstData::Overflow { op, args } => {
                    let one = iconst_of(body, args[1]) == Some(1);
                    let safe = match op {
                        OverflowOp::Sadd => one && facts.below_some(args[0], true),
                        OverflowOp::Uadd => one && facts.below_some(args[0], false),
                        OverflowOp::Ssub => one && facts.above_some(args[0], true),
                        OverflowOp::Usub => {
                            facts.query(body, IntCC::Uge, args[0], args[1]) == Some(true) || (one && facts.above_some(args[0], false))
                        }
                        _ => false,
                    };
                    let safe = safe || (armed(Canary::OptCond) && one);
                    if safe {
                        let results = body.inst_results(inst).to_vec();
                        let ty = body.value_type(args[0]);
                        let binary = if matches!(op, OverflowOp::Sadd | OverflowOp::Uadd) {
                            nanorust_ir::BinaryOp::Iadd
                        } else {
                            nanorust_ir::BinaryOp::Isub
                        };
                        let sum = crate::util::new_value(body, &mut out, InstData::Binary { op: binary, args }, ty);
                        let zero = iconst(body, &mut out, Type::I8, 0);
                        repl.set(results[0], sum);
                        repl.set(results[1], zero);
                        changed = true;
                        continue;
                    }
                }
                _ => {}
            }
            out.push(inst);
        }
        body.blocks[block.index()].insts = out;
        stack.push((block, true));
        for child in cfg.children(block).iter().rev() {
            stack.push((*child, false));
        }
    }
    repl.apply(body);
    changed
}
