use super::generate::{arguments, generate};
use crate::{Stats, Violation};
use nanorust_interp::{BasicHost, Interp, Trap};
use nanorust_ir::{Module, Type, parse_module, print_module, verify_module};
use nanorust_sim_core::{Check, Prng};

pub const FUEL: u64 = 2_000_000;
pub const CALLS_PER_EXPORT: u64 = 3;

fn violation(kind: &str, seed: u64, detail: String, module: &Module) -> Violation {
    Violation {
        check: Check::IrModules,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(print_module(module)),
    }
}

pub fn canonical_result(ty: Type, bits: u128) -> u128 {
    match ty {
        Type::F32 if f32::from_bits(bits as u32).is_nan() => 0x7fc0_0000,
        Type::F64 if f64::from_bits(bits as u64).is_nan() => 0x7ff8_0000_0000_0000,
        _ => bits & ty.mask(),
    }
}

pub struct Call {
    pub name: String,
    pub args: Vec<u128>,
    pub result: Result<Vec<u128>, Trap>,
}

pub fn interpret(module: &Module, calls: &[(String, Vec<u128>)]) -> Vec<Call> {
    let mut out = Vec::new();
    for (name, args) in calls {
        let result = Interp::new(module, BasicHost::default(), FUEL).and_then(|mut interp| interp.call_by_name(name, args));
        let func = module.func_by_name(name).expect("export exists");
        let returns = module.func(func).sig.return_types();
        let result = result.map(|values| {
            values
                .iter()
                .zip(&returns)
                .map(|(value, ty)| canonical_result(*ty, *value))
                .collect()
        });
        out.push(Call {
            name: name.clone(),
            args: args.clone(),
            result,
        });
    }
    out
}

pub fn calls_for(seed: u64, module: &Module, exports: &[nanorust_ir::FuncId]) -> Vec<(String, Vec<u128>)> {
    let mut prng = Prng::new(seed ^ 0x6172_6773);
    let mut calls = Vec::new();
    for export in exports {
        let function = module.func(*export);
        for _ in 0..CALLS_PER_EXPORT {
            calls.push((function.name.clone(), arguments(&mut prng, &function.sig.param_types())));
        }
    }
    calls
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let generated = generate(seed);
    let module = &generated.module;
    if generate(seed).module != *module {
        return Err(violation(
            "GeneratorNondeterministic",
            seed,
            "two generations differ".to_string(),
            module,
        ));
    }
    if let Err(error) = verify_module(module) {
        return Err(violation(
            "VerifierRejects",
            seed,
            format!("generated module fails verification: {error:?}"),
            module,
        ));
    }
    let text = print_module(module);
    let parsed = match parse_module(&text) {
        Ok(parsed) => parsed,
        Err(error) => {
            return Err(violation(
                "TextRoundTrip",
                seed,
                format!("printed module does not parse: {error:?}"),
                module,
            ));
        }
    };
    let again = print_module(&parsed);
    if again != text {
        let line = text.lines().zip(again.lines()).position(|(a, b)| a != b).unwrap_or(0);
        return Err(violation(
            "TextRoundTrip",
            seed,
            format!(
                "print(parse(print(m))) differs at line {}: {:?} vs {:?}",
                line + 1,
                text.lines().nth(line),
                again.lines().nth(line)
            ),
            module,
        ));
    }
    if let Err(error) = verify_module(&parsed) {
        return Err(violation(
            "TextRoundTrip",
            seed,
            format!("parsed module fails verification: {error:?}"),
            module,
        ));
    }
    let calls = calls_for(seed, module, &generated.exports);
    let first = interpret(module, &calls);
    let second = interpret(&parsed, &calls);
    for (left, right) in first.iter().zip(&second) {
        if let Err(trap) = &left.result {
            return Err(violation(
                "InterpTrap",
                seed,
                format!("{}({:x?}) trapped: {trap:?}", left.name, left.args),
                module,
            ));
        }
        if left.result != right.result {
            return Err(violation(
                "InterpNondeterministic",
                seed,
                format!(
                    "{}({:x?}): {:x?} vs parsed module {:x?}",
                    left.name, left.args, left.result, right.result
                ),
                module,
            ));
        }
    }
    stats.ir_modules += 1;
    stats.ir_calls += first.len() as u64;
    Ok(())
}
