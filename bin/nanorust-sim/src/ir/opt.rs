use super::check::{Call, calls_for, interpret};
use super::generate::generate;
use crate::{Stats, Violation};
use nanorust_ir::{Module, print_module, verify_module};
use nanorust_opt::Pass;
use nanorust_sim_core::Check;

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
