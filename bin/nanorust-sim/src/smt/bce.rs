use super::{Terms, Verdict, body_of, bv, declare, refinement, solve, violation};
use crate::ir::check::interpret;
use crate::ir::generate::arguments;
use crate::{Stats, Violation};
use nanorust_ir::{
    BinaryOp, Block, Body, CastOp, FunctionBuilder, InstData, IntCC, Linkage, Module, OverflowOp, Signature, Type, Value, Visibility,
    print_module, verify_module,
};
use nanorust_opt::Pass;
use nanorust_sim_core::{Canary, Prng, armed};
use std::collections::HashMap;
use std::fmt::Write;
use std::path::Path;

const SALT: u64 = 0x736d_745f_6263_6500;
const TYPES: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];

fn build_dominated_same(ty: Type) -> Module {
    let sig = Signature::new(&[ty, ty], &[ty]);
    let mut b = FunctionBuilder::new(&sig);
    let entry = b.entry_block();
    let i = b.block_params(entry)[0];
    let n = b.block_params(entry)[1];
    let b1 = b.create_block();
    let b2 = b.create_block();
    let trap_bb = b.create_block();
    b.switch_to_block(entry);
    let c1 = b.icmp(IntCC::Ult, i, n);
    b.brif(c1, b1, &[], trap_bb, &[]);
    b.switch_to_block(b1);
    let c2 = b.icmp(IntCC::Ult, i, n);
    b.brif(c2, b2, &[], trap_bb, &[]);
    b.switch_to_block(b2);
    let sum = b.binary(BinaryOp::Iadd, i, n);
    b.ret(&[sum]);
    b.switch_to_block(trap_bb);
    b.trap();
    b.seal_all_blocks();
    wrap_module(sig, b.finish())
}

fn build_masked_bound(ty: Type, prng: &mut Prng) -> Module {
    let bits = ty.bits();
    let shift = u32::try_from(prng.between(1, u64::from(bits - 1))).expect("shift");
    let mask = (1u128 << shift) - 1;
    let cap = (mask + 1).min(ty.mask());
    let sig = Signature::new(&[ty], &[ty]);
    let mut b = FunctionBuilder::new(&sig);
    let entry = b.entry_block();
    let i = b.block_params(entry)[0];
    let ok = b.create_block();
    let trap_bb = b.create_block();
    b.switch_to_block(entry);
    let m = b.iconst(ty, mask);
    let idx = b.binary(BinaryOp::Band, i, m);
    let lim = b.iconst(ty, cap);
    let cond = b.icmp(IntCC::Ult, idx, lim);
    b.brif(cond, ok, &[], trap_bb, &[]);
    b.switch_to_block(ok);
    b.ret(&[idx]);
    b.switch_to_block(trap_bb);
    b.trap();
    b.seal_all_blocks();
    wrap_module(sig, b.finish())
}

fn build_urem_bound(ty: Type, prng: &mut Prng) -> Module {
    let d = u128::from(prng.between(2, 16));
    let sig = Signature::new(&[ty], &[ty]);
    let mut b = FunctionBuilder::new(&sig);
    let entry = b.entry_block();
    let i = b.block_params(entry)[0];
    let ok = b.create_block();
    let trap_bb = b.create_block();
    b.switch_to_block(entry);
    let dv = b.iconst(ty, d);
    let idx = b.binary(BinaryOp::Urem, i, dv);
    let cond = b.icmp(IntCC::Ult, idx, dv);
    b.brif(cond, ok, &[], trap_bb, &[]);
    b.switch_to_block(ok);
    b.ret(&[idx]);
    b.switch_to_block(trap_bb);
    b.trap();
    b.seal_all_blocks();
    wrap_module(sig, b.finish())
}

fn build_zext_bound(prng: &mut Prng) -> Module {
    let wide = *prng.pick(&[Type::I16, Type::I32, Type::I64]);
    let cap = u128::from(prng.between(256, 512));
    let sig = Signature::new(&[Type::I8], &[wide]);
    let mut b = FunctionBuilder::new(&sig);
    let entry = b.entry_block();
    let x = b.block_params(entry)[0];
    let ok = b.create_block();
    let trap_bb = b.create_block();
    b.switch_to_block(entry);
    let zx = b.cast(CastOp::Zext, wide, x);
    let lim = b.iconst(wide, cap);
    let cond = b.icmp(IntCC::Ult, zx, lim);
    b.brif(cond, ok, &[], trap_bb, &[]);
    b.switch_to_block(ok);
    b.ret(&[zx]);
    b.switch_to_block(trap_bb);
    b.trap();
    b.seal_all_blocks();
    wrap_module(sig, b.finish())
}

fn build_signed_unsigned_bound(ty: Type) -> Module {
    let sig = Signature::new(&[ty, ty], &[ty]);
    let mut b = FunctionBuilder::new(&sig);
    let entry = b.entry_block();
    let i = b.block_params(entry)[0];
    let n = b.block_params(entry)[1];
    let b1 = b.create_block();
    let b2 = b.create_block();
    let b3 = b.create_block();
    let trap_bb = b.create_block();
    b.switch_to_block(entry);
    let zero = b.iconst(ty, 0);
    let nonneg = b.icmp(IntCC::Sge, i, zero);
    b.brif(nonneg, b1, &[], trap_bb, &[]);
    b.switch_to_block(b1);
    let slt = b.icmp(IntCC::Slt, i, n);
    b.brif(slt, b2, &[], trap_bb, &[]);
    b.switch_to_block(b2);
    let ult = b.icmp(IntCC::Ult, i, n);
    b.brif(ult, b3, &[], trap_bb, &[]);
    b.switch_to_block(b3);
    b.ret(&[i]);
    b.switch_to_block(trap_bb);
    b.trap();
    b.seal_all_blocks();
    wrap_module(sig, b.finish())
}

fn build_uadd_checked_bound(ty: Type, prng: &mut Prng) -> Module {
    let k = u128::from(prng.between(1, 7));
    let sig = Signature::new(&[ty, ty], &[ty]);
    let mut b = FunctionBuilder::new(&sig);
    let entry = b.entry_block();
    let i = b.block_params(entry)[0];
    let n = b.block_params(entry)[1];
    let b1 = b.create_block();
    let b2 = b.create_block();
    let b3 = b.create_block();
    let trap_bb = b.create_block();
    b.switch_to_block(entry);
    let kv = b.iconst(ty, k);
    let (sum, ov) = b.overflow(OverflowOp::Uadd, i, kv);
    let zero8 = b.iconst(Type::I8, 0);
    let no_ov = b.icmp(IntCC::Eq, ov, zero8);
    b.brif(no_ov, b1, &[], trap_bb, &[]);
    b.switch_to_block(b1);
    let c_sum = b.icmp(IntCC::Ult, sum, n);
    b.brif(c_sum, b2, &[], trap_bb, &[]);
    b.switch_to_block(b2);
    let c_i = b.icmp(IntCC::Ult, i, n);
    b.brif(c_i, b3, &[], trap_bb, &[]);
    b.switch_to_block(b3);
    b.ret(&[sum]);
    b.switch_to_block(trap_bb);
    b.trap();
    b.seal_all_blocks();
    wrap_module(sig, b.finish())
}

fn build_shift_bound(ty: Type, prng: &mut Prng) -> Module {
    let bits = ty.bits();
    let sh = u32::try_from(prng.between(1, u64::from(bits - 1))).expect("sh");
    let cap = (1u128 << (bits - sh)).min(ty.mask());
    let sig = Signature::new(&[ty], &[ty]);
    let mut b = FunctionBuilder::new(&sig);
    let entry = b.entry_block();
    let i = b.block_params(entry)[0];
    let ok = b.create_block();
    let trap_bb = b.create_block();
    b.switch_to_block(entry);
    let amt = b.iconst(Type::I8, u128::from(sh));
    let idx = b.binary(BinaryOp::Ushr, i, amt);
    let lim = b.iconst(ty, cap);
    let cond = b.icmp(IntCC::Ule, idx, lim);
    b.brif(cond, ok, &[], trap_bb, &[]);
    b.switch_to_block(ok);
    b.ret(&[idx]);
    b.switch_to_block(trap_bb);
    b.trap();
    b.seal_all_blocks();
    wrap_module(sig, b.finish())
}

fn wrap_module(sig: Signature, body: Body) -> Module {
    let mut module = Module::new();
    let f = module.declare_func("f", sig, Linkage::Export, Visibility::Default);
    module.funcs[f].body = Some(body);
    module
}

fn cfg_terms(body: &Body, prefix: &str, params: &[&str]) -> Result<Terms, String> {
    let mut defs = String::new();
    let mut sym_id = 0usize;
    let entry = body.entry();
    let init_args: Vec<String> = params.iter().map(|s| (*s).to_string()).collect();
    let empty: HashMap<usize, String> = HashMap::new();
    let (rets, trap) = translate_block(body, prefix, entry, &init_args, &empty, &mut defs, &mut sym_id, 0)?;
    Ok(Terms {
        defs,
        names: vec![None; body.values.len()],
        returns: rets,
        trap,
    })
}

#[allow(clippy::too_many_arguments)]
fn translate_block(
    body: &Body,
    prefix: &str,
    block: Block,
    block_args: &[String],
    inherited: &HashMap<usize, String>,
    defs: &mut String,
    sym_id: &mut usize,
    depth: u32,
) -> Result<(Vec<String>, String), String> {
    if depth > 16 {
        return Err("cfg depth".to_string());
    }
    let mut names: HashMap<usize, String> = inherited.clone();
    let bparams = body.block_params(block);
    if bparams.len() != block_args.len() {
        return Err("param count mismatch".to_string());
    }
    for (p, a) in bparams.iter().zip(block_args) {
        names.insert(p.index(), a.clone());
    }
    let mut traps: Vec<String> = Vec::new();
    let ret_types: Vec<Type> = body.blocks[body.entry()]
        .insts
        .iter()
        .find_map(|inst| match body.insts[*inst] {
            InstData::Return { args } => Some(body.list(args).iter().map(|v| body.value_type(*v)).collect()),
            _ => None,
        })
        .unwrap_or_else(|| {
            for &blk in &body.layout {
                for &inst in &body.blocks[blk].insts {
                    if let InstData::Return { args } = body.insts[inst] {
                        return body.list(args).iter().map(|v| body.value_type(*v)).collect();
                    }
                }
            }
            Vec::new()
        });
    let mut result_pair: Option<(Vec<String>, String)> = None;

    for &inst in &body.blocks[block].insts {
        let data = body.insts[inst];
        let results = body.inst_results(inst);
        let get_name = |v: Value, map: &HashMap<usize, String>| -> Result<String, String> {
            let rv = body.resolve(v);
            map.get(&rv.index())
                .cloned()
                .ok_or_else(|| format!("undefined value {}", rv.index()))
        };
        let bits_of = |v: Value| body.value_type(v).bits();
        let mut defined: Vec<String> = Vec::new();
        match data {
            InstData::Iconst { ty, imm } if ty.is_int() => defined.push(bv(imm & ty.mask(), ty.bits())),
            InstData::Unary { op, arg } => {
                let term = super::unary_term(op, &get_name(arg, &names)?, bits_of(arg)).ok_or_else(|| op.name().to_string())?;
                defined.push(term);
            }
            InstData::Binary { op, args } => {
                let term = super::binary_term(
                    op,
                    &get_name(args[0], &names)?,
                    &get_name(args[1], &names)?,
                    bits_of(args[0]),
                    bits_of(args[1]),
                    &mut traps,
                )
                .ok_or_else(|| op.name().to_string())?;
                defined.push(term);
            }
            InstData::Overflow { op, args } => {
                let (val, flg) = super::overflow_term(op, &get_name(args[0], &names)?, &get_name(args[1], &names)?, bits_of(args[0]));
                defined.push(val);
                defined.push(format!("(ite {flg} (_ bv1 8) (_ bv0 8))"));
            }
            InstData::Icmp { cond, args } => {
                let c = super::icmp_term(cond, &get_name(args[0], &names)?, &get_name(args[1], &names)?);
                defined.push(format!("(ite {c} (_ bv1 8) (_ bv0 8))"));
            }
            InstData::Select { args } => {
                let zero = bv(0, bits_of(args[0]));
                defined.push(format!(
                    "(ite (distinct {} {zero}) {} {})",
                    get_name(args[0], &names)?,
                    get_name(args[1], &names)?,
                    get_name(args[2], &names)?
                ));
            }
            InstData::Cast { op, to, arg } if to.is_int() && body.value_type(arg).is_int() => {
                let (from, to_b) = (bits_of(arg), to.bits());
                let a = get_name(arg, &names)?;
                defined.push(match op {
                    CastOp::Zext => super::zext(&a, from, to_b),
                    CastOp::Sext => super::sext(&a, from, to_b),
                    CastOp::Trunc => super::low(&a, to_b),
                    CastOp::Bitcast if from == to_b => a,
                    _ => return Err(op.name().to_string()),
                });
            }
            InstData::Return { args } => {
                let rets: Vec<String> = body.list(args).iter().map(|v| get_name(*v, &names)).collect::<Result<_, _>>()?;
                let trap = combine_traps(&traps);
                result_pair = Some((rets, trap));
                break;
            }
            InstData::Trap | InstData::Unreachable => {
                let dummy: Vec<String> = ret_types.iter().map(|ty| bv(0, ty.bits())).collect();
                result_pair = Some((dummy, "true".to_string()));
                break;
            }
            InstData::Jump { dest } => {
                let call = body.block_call(dest);
                let next_args: Vec<String> = body
                    .list(call.args)
                    .iter()
                    .map(|v| get_name(*v, &names))
                    .collect::<Result<_, _>>()?;
                let (rets, child_trap) = translate_block(body, prefix, call.block, &next_args, &names, defs, sym_id, depth + 1)?;
                let mut all_traps = traps;
                if child_trap != "false" {
                    all_traps.push(child_trap);
                }
                result_pair = Some((rets, combine_traps(&all_traps)));
                break;
            }
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                let cond_name = get_name(cond, &names)?;
                let cond_bool = format!("(distinct {cond_name} {})", bv(0, bits_of(cond)));
                let tc = body.block_call(then_dest);
                let ec = body.block_call(else_dest);
                let t_args: Vec<String> = body.list(tc.args).iter().map(|v| get_name(*v, &names)).collect::<Result<_, _>>()?;
                let e_args: Vec<String> = body.list(ec.args).iter().map(|v| get_name(*v, &names)).collect::<Result<_, _>>()?;
                let (t_rets, t_trap) = translate_block(body, prefix, tc.block, &t_args, &names, defs, sym_id, depth + 1)?;
                let (e_rets, e_trap) = translate_block(body, prefix, ec.block, &e_args, &names, defs, sym_id, depth + 1)?;
                let mut merged_rets = Vec::with_capacity(t_rets.len());
                for (tr, er) in t_rets.iter().zip(&e_rets) {
                    merged_rets.push(format!("(ite {cond_bool} {tr} {er})"));
                }
                let branch_trap = format!("(ite {cond_bool} {t_trap} {e_trap})");
                let mut all_traps = traps;
                all_traps.push(branch_trap);
                result_pair = Some((merged_rets, combine_traps(&all_traps)));
                break;
            }
            other => return Err(format!("unsupported cfg inst {other:?}")),
        }
        for (res, term) in results.iter().zip(defined) {
            let ty = body.value_type(*res);
            let sym = format!("{prefix}{}", *sym_id);
            *sym_id += 1;
            let _ = writeln!(defs, "(define-fun {sym} () {} {term})", super::sort(ty.bits()));
            names.insert(res.index(), sym);
        }
    }

    result_pair.ok_or_else(|| "block without terminator".to_string())
}

fn combine_traps(traps: &[String]) -> String {
    match traps.len() {
        0 => "false".to_string(),
        1 => traps[0].clone(),
        _ => format!("(or {})", traps.join(" ")),
    }
}

fn plant_bce_canary(module: &mut Module) {
    let body = module.funcs.raw[0].body.as_mut().expect("body");
    if armed(Canary::SmtBceDropsRequiredTrap) {
        for &blk in &body.layout {
            for &inst in &body.blocks[blk].insts {
                if let InstData::Brif { then_dest, .. } = body.insts[inst] {
                    body.insts[inst] = InstData::Jump { dest: then_dest };
                    return;
                }
            }
        }
    }
    if armed(Canary::SmtBceWidensUltToUle) {
        for &blk in &body.layout {
            for &inst in &body.blocks[blk].insts {
                if let InstData::Icmp { cond: IntCC::Ult, args } = body.insts[inst] {
                    body.insts[inst] = InstData::Icmp { cond: IntCC::Ule, args };
                    return;
                }
            }
        }
    }
    if armed(Canary::SmtBceIgnoresAddWrap) {
        let mut has_uadd = false;
        let mut target_brif = None;
        for &blk in &body.layout {
            for &inst in &body.blocks[blk].insts {
                if matches!(body.insts[inst], InstData::Overflow { op: OverflowOp::Uadd, .. }) {
                    has_uadd = true;
                }
                if target_brif.is_none()
                    && let InstData::Brif { then_dest, .. } = body.insts[inst]
                {
                    target_brif = Some((inst, then_dest));
                }
            }
        }
        if has_uadd && let Some((inst, then_dest)) = target_brif {
            body.insts[inst] = InstData::Jump { dest: then_dest };
            return;
        }
    }
    if armed(Canary::SmtBceSignedUnsignedMismatch) {
        for &blk in &body.layout {
            for &inst in &body.blocks[blk].insts {
                if let InstData::Icmp { cond: IntCC::Sge, args } = body.insts[inst] {
                    body.insts[inst] = InstData::Icmp { cond: IntCC::Uge, args };
                    return;
                }
            }
        }
    }
}

pub fn check(seed: u64, bitwuzla: Option<&Path>, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ SALT);
    let ty = *prng.pick(&TYPES);
    let cases: [(&str, Module); 7] = [
        ("bce-dominated-same", build_dominated_same(ty)),
        ("bce-masked", build_masked_bound(ty, &mut prng)),
        ("bce-urem", build_urem_bound(ty, &mut prng)),
        ("bce-zext", build_zext_bound(&mut prng)),
        ("bce-signed-unsigned", build_signed_unsigned_bound(ty)),
        ("bce-uadd-checked", build_uadd_checked_bound(ty, &mut prng)),
        ("bce-shift", build_shift_bound(ty, &mut prng)),
    ];
    let pnames = ["a", "b"];
    for (label, before) in cases {
        if let Err(err) = verify_module(&before) {
            return Err(violation(
                "Harness",
                seed,
                format!("{label}: generated module invalid: {err}"),
                Some(print_module(&before)),
            ));
        }
        let mut after = before.clone();
        nanorust_opt::run_pass(&mut after, Pass::Fold);
        nanorust_opt::run_pass(&mut after, Pass::Cond);
        nanorust_opt::run_pass(&mut after, Pass::Cfg);
        nanorust_opt::run_pass(&mut after, Pass::Fold);
        plant_bce_canary(&mut after);
        if let Err(err) = verify_module(&after) {
            return Err(violation(
                "SmtVerify",
                seed,
                format!(
                    "{label}: optimized module invalid: {err}
{}",
                    print_module(&after)
                ),
                Some(print_module(&before)),
            ));
        }
        let sig = &before.funcs.raw[0].sig;
        let names = &pnames[..sig.params.len()];
        let vars: Vec<(&str, u32)> = names.iter().copied().zip(sig.param_types().iter().map(|t| t.bits())).collect();
        let old = cfg_terms(body_of(&before), "bs", names)
            .map_err(|e| violation("SmtUnsupported", seed, format!("{label}: {e}"), Some(print_module(&before))))?;
        let new = cfg_terms(body_of(&after), "bt", names)
            .map_err(|e| violation("SmtUnsupported", seed, format!("{label}: {e}"), Some(print_module(&after))))?;

        let query = declare(&vars) + &refinement(&old, &new);
        stats.smt_queries += 1;
        match solve(bitwuzla, &query, names)
            .map_err(|e| violation("Harness", seed, format!("{label}: {e}"), Some(print_module(&before))))?
        {
            Verdict::Unsat => {
                let mut rev_differ = vec![old.trap.clone()];
                for (o, n) in old.returns.iter().zip(&new.returns) {
                    rev_differ.push(format!("(distinct {o} {n})"));
                }
                let trap_drop_query = format!(
                    "{}{}{}(assert (not {}))
(assert (or {}))
",
                    declare(&vars),
                    old.defs,
                    new.defs,
                    new.trap,
                    rev_differ.join(" ")
                );
                stats.smt_queries += 1;
                if let Verdict::Sat(model) = solve(bitwuzla, &trap_drop_query, names)
                    .map_err(|e| violation("Harness", seed, format!("{label}: {e}"), Some(print_module(&before))))?
                {
                    let args: Vec<u128> = names
                        .iter()
                        .zip(sig.param_types())
                        .map(|(nm, t)| model.iter().find(|(v, _)| v == nm).map_or(0, |(_, val)| *val) & t.mask())
                        .collect();
                    let call = [("f".to_string(), args)];
                    let want = interpret(&before, &call).remove(0).result;
                    let got = interpret(&after, &call).remove(0).result;
                    if want != got {
                        return Err(violation(
                            "SmtCounterexample",
                            seed,
                            format!("{label}: trap dropped at f({:x?}): before {want:x?}, after {got:x?}", call[0].1),
                            Some(print_module(&before)),
                        ));
                    }
                }
                stats.smt_proofs += 1;
                let entry = stats.smt_templates.entry(label.to_string()).or_default();
                entry.0 += 1;
                entry.1 += 1;
                entry.2 += 1;
            }
            Verdict::Sat(model) => {
                let args: Vec<u128> = names
                    .iter()
                    .zip(sig.param_types())
                    .map(|(nm, t)| model.iter().find(|(v, _)| v == nm).map_or(0, |(_, val)| *val) & t.mask())
                    .collect();
                let call = [("f".to_string(), args)];
                let want = interpret(&before, &call).remove(0).result;
                let got = interpret(&after, &call).remove(0).result;
                return Err(violation(
                    "SmtCounterexample",
                    seed,
                    format!(
                        "{label}: f({:x?}) is {want:x?}, after {got:x?}
{}",
                        call[0].1,
                        print_module(&after)
                    ),
                    Some(print_module(&before)),
                ));
            }
            Verdict::Unknown(reason) => {
                return Err(violation(
                    "SmtUnknown",
                    seed,
                    format!("{label}: {reason}"),
                    Some(print_module(&before)),
                ));
            }
        }
        let concrete_calls: Vec<(String, Vec<u128>)> = (0..2)
            .map(|_| ("f".to_string(), arguments(&mut prng, &sig.param_types())))
            .collect();
        let r_before = interpret(&before, &concrete_calls);
        let r_after = interpret(&after, &concrete_calls);
        for (rb, ra) in r_before.iter().zip(&r_after) {
            if rb.result != ra.result {
                return Err(violation(
                    "SmtCounterexample",
                    seed,
                    format!(
                        "{label}: concrete mismatch f({:x?}): before {:x?}, after {:x?}",
                        rb.args, rb.result, ra.result
                    ),
                    Some(print_module(&before)),
                ));
            }
        }
    }
    Ok(())
}
