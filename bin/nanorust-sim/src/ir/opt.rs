use super::check::{Call, calls_for, interpret};
use super::generate::generate;
use crate::{Stats, Violation};
use nanorust_ir::{Block, InstData, Module, Type, Value, print_module, verify_module};
use nanorust_opt::Pass;
use nanorust_sim_core::Check;
use std::sync::atomic::{AtomicBool, Ordering};

pub const INVOKE_NORMAL_SHARED_CANARY_NAME: &str = "opt-invoke-normal-shared";

static INVOKE_NORMAL_SHARED_CANARY: AtomicBool = AtomicBool::new(false);

pub fn arm_invoke_normal_shared(armed: bool) {
    INVOKE_NORMAL_SHARED_CANARY.store(armed, Ordering::Relaxed);
}

fn plant_invoke_normal_shared(module: &mut Module) {
    for function in module.funcs.iter_mut() {
        let Some(body) = &mut function.body else {
            continue;
        };
        let mut target_normal: Option<Block> = None;
        for &block in &body.layout {
            if let Some(term) = body.terminator(block)
                && let InstData::Invoke { normal, .. } = body.insts[term.index()]
            {
                target_normal = Some(body.block_calls[normal.index()].block);
                break;
            }
        }
        let Some(normal_block) = target_normal else {
            continue;
        };
        let param_types: Vec<Type> = body.blocks[normal_block.index()]
            .params
            .iter()
            .map(|value| body.values[value.index()].ty)
            .collect();
        let extra = body.make_block();
        let mut args: Vec<Value> = Vec::with_capacity(param_types.len());
        for ty in param_types {
            let data = if ty.is_float() {
                InstData::Fconst { ty, bits: 0 }
            } else {
                InstData::Iconst { ty, imm: 0 }
            };
            let inst = body.append_inst(extra, data, &[ty]);
            args.push(body.inst_results(inst)[0]);
        }
        let call = body.make_block_call(normal_block, &args);
        body.append_inst(extra, InstData::Jump { dest: call }, &[]);
        body.layout.push(extra);
        return;
    }
}

fn violation(kind: &str, seed: u64, detail: String, module: &Module) -> Violation {
    Violation {
        check: Check::Opt,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(print_module(module)),
    }
}

fn compare(
    seed: u64,
    name: &str,
    original: &Module,
    optimized: &Module,
    calls: &[(String, Vec<u128>)],
    expected: &[Call],
) -> Result<(), Violation> {
    if let Err(error) = verify_module(optimized) {
        return Err(violation(
            "OptVerify",
            seed,
            format!("{name}: optimized module fails verification: {error}\n{}", print_module(optimized)),
            original,
        ));
    }
    let got = interpret(optimized, calls);
    for (want, got) in expected.iter().zip(&got) {
        if want.result != got.result {
            return Err(violation(
                "OptMismatch",
                seed,
                format!(
                    "{name}: {}({:x?}): interp {:x?}, optimized {:x?}\n{}",
                    want.name,
                    want.args,
                    want.result,
                    got.result,
                    print_module(optimized)
                ),
                original,
            ));
        }
    }
    Ok(())
}

pub const PARALLEL_THREADS: usize = 3;

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let generated = generate(seed);
    let module = &generated.module;
    let calls = calls_for(seed, module, &generated.exports);
    let expected = interpret(module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Ok(());
    }
    for pass in Pass::ALL {
        let mut optimized = module.clone();
        nanorust_opt::run_pass(&mut optimized, *pass);
        compare(seed, pass.name(), module, &optimized, &calls, &expected)?;
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    if INVOKE_NORMAL_SHARED_CANARY.load(Ordering::Relaxed) {
        plant_invoke_normal_shared(&mut optimized);
    }
    compare(seed, "pipeline", module, &optimized, &calls, &expected)?;
    let mut threaded = module.clone();
    nanorust_opt::optimize_threads(&mut threaded, PARALLEL_THREADS);
    if threaded != optimized {
        return Err(violation(
            "OptThreadsDiffer",
            seed,
            format!(
                "optimizing on {PARALLEL_THREADS} threads differs from one thread
{}",
                print_module(&threaded)
            ),
            module,
        ));
    }
    let kept: std::collections::BTreeSet<&str> = calls.iter().map(|(name, _)| name.as_str()).collect();
    let mut pruned = module.clone();
    nanorust_ir::internalize_and_prune(&mut pruned, &|name: &str| kept.contains(name), &[]);
    compare(seed, "lto-prune", module, &pruned, &calls, &expected)?;
    let mut again = module.clone();
    nanorust_opt::optimize(&mut again);
    if again != optimized {
        return Err(violation(
            "OptNondeterministic",
            seed,
            "two optimizations of the module differ".to_string(),
            module,
        ));
    }
    stats.ir_modules += 1;
    stats.ir_calls += expected.len() as u64;
    Ok(())
}
