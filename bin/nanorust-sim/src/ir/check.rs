use super::generate::{arguments, generate};
use super::native;
use crate::{Stats, Violation};
use nanorust_interp::{BasicHost, Interp, Trap};
use nanorust_ir::{
    Module, Type, decode_module, decode_module_threads, encode_module, encode_module_threads, parse_module, print_module, verify_module,
    verify_module_threads,
};
use nanorust_sim_core::{Check, Prng};

pub const FUEL: u64 = 2_000_000;
pub const CALLS_PER_EXPORT: u64 = 3;

fn violation(kind: &str, seed: u64, detail: String, module: &Module) -> Violation {
    let native = kind.starts_with("Native") || kind.starts_with("Backend");
    Violation {
        check: if native { Check::Native } else { Check::IrModules },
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
    let mut interp = Interp::new(module, BasicHost::default(), FUEL * (calls.len() as u64 + 1));
    for (name, args) in calls {
        let result = match &mut interp {
            Ok(interp) => interp.call_by_name(name, args),
            Err(trap) => Err(trap.clone()),
        };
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
    let mut broken = module.clone();
    for function in broken.funcs.iter_mut() {
        if let Some(body) = &mut function.body {
            body.layout.clear();
        }
    }
    let one = verify_module(&broken);
    let three = verify_module_threads(&broken, 3);
    if one != three {
        return Err(violation(
            "VerifyThreadsDiffer",
            seed,
            format!("verifying on 3 threads gives {three:?}, one thread {one:?}"),
            module,
        ));
    }
    let encoded = encode_module(module);
    if encode_module_threads(module, 3) != encoded {
        return Err(violation(
            "BinaryRoundTrip",
            seed,
            "encoding on 3 threads differs from one thread".to_string(),
            module,
        ));
    }
    for threads in [1, 3] {
        match decode_module_threads(&encoded, threads) {
            Ok(decoded) if decoded == *module => {}
            Ok(decoded) => {
                let (want, got) = (print_module(module), print_module(&decoded));
                let line = want.lines().zip(got.lines()).position(|(a, b)| a != b).unwrap_or(0);
                return Err(violation(
                    "BinaryRoundTrip",
                    seed,
                    format!(
                        "decode(encode(m)) on {threads} threads differs at line {}: {:?} vs {:?}",
                        line + 1,
                        want.lines().nth(line),
                        got.lines().nth(line)
                    ),
                    module,
                ));
            }
            Err(error) => {
                return Err(violation(
                    "BinaryRoundTrip",
                    seed,
                    format!("encoded module does not decode on {threads} threads: {error}"),
                    module,
                ));
            }
        }
    }
    if encoded.len() > 9 && decode_module(&encoded[..encoded.len() - 1]).is_ok() {
        return Err(violation(
            "BinaryRoundTrip",
            seed,
            "a truncated encoding decodes".to_string(),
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

pub enum NativeOutcome {
    Ran(usize),
    RanPartly(usize, String),
    Invalid(String),
    InterpTrap(String),
    Unsupported(String),
    BackendFailed(String),
    Harness(String),
    Crash(String),
    Mismatch(String),
}

impl NativeOutcome {
    pub fn class(&self) -> String {
        match self {
            NativeOutcome::Ran(_) | NativeOutcome::RanPartly(..) => "ok".to_string(),
            NativeOutcome::Invalid(_) => "invalid".to_string(),
            NativeOutcome::InterpTrap(_) => "trap".to_string(),
            NativeOutcome::Unsupported(_) => "unsupported".to_string(),
            NativeOutcome::BackendFailed(_) => "backend-failed".to_string(),
            NativeOutcome::Harness(_) => "harness".to_string(),
            NativeOutcome::Crash(detail) => format!("crash {}", detail.split('(').next().unwrap_or("")),
            NativeOutcome::Mismatch(detail) => format!("mismatch {}", detail.split('(').next().unwrap_or("")),
        }
    }

    pub fn detail(&self) -> String {
        match self {
            NativeOutcome::Ran(calls) => format!("{calls} calls agree"),
            NativeOutcome::RanPartly(calls, skipped) => format!("{calls} calls agree; {skipped}"),
            NativeOutcome::Invalid(detail)
            | NativeOutcome::InterpTrap(detail)
            | NativeOutcome::Unsupported(detail)
            | NativeOutcome::BackendFailed(detail)
            | NativeOutcome::Harness(detail)
            | NativeOutcome::Crash(detail)
            | NativeOutcome::Mismatch(detail) => detail.clone(),
        }
    }
}

pub fn native_outcome(module: &Module, calls: &[(String, Vec<u128>)], dir: &std::path::Path) -> NativeOutcome {
    if let Err(error) = verify_module(module) {
        return NativeOutcome::Invalid(format!("{error:?}"));
    }
    let expected = interpret(module, calls);
    if let Some(trapped) = expected.iter().find(|call| call.result.is_err()) {
        return NativeOutcome::InterpTrap(format!("{}({:x?}) trapped: {:?}", trapped.name, trapped.args, trapped.result));
    }
    let mut ran = 0;
    let mut skipped: Vec<String> = Vec::new();
    'targets: for target in native::targets() {
        let mut objects: Vec<(nanorust_backend::OptLevel, Vec<u8>)> = Vec::new();
        for opt in [
            nanorust_backend::OptLevel::None,
            nanorust_backend::OptLevel::Template,
            nanorust_backend::OptLevel::Speed,
        ] {
            let object = match native::compile_for(module, target, opt) {
                Ok(object) => object,
                Err(native::NativeError::Unsupported(what)) => {
                    skipped.push(if target == nanorust_object::Target::X86_64Linux {
                        what
                    } else {
                        format!("{}: {what}", target.name())
                    });
                    continue 'targets;
                }
                Err(native::NativeError::Failed(detail)) => {
                    return NativeOutcome::BackendFailed(format!("{} {opt:?}: {detail}", target.name()));
                }
            };
            let again = native::compile_for(module, target, opt);
            if !matches!(&again, Ok(bytes) if *bytes == object) {
                return NativeOutcome::BackendFailed(format!(
                    "{} {opt:?}: two compilations of the module give different objects",
                    target.name()
                ));
            }
            if objects.iter().all(|(_, existing)| *existing != object) {
                objects.push((opt, object));
            }
        }
        match native::compile_merged(module, target) {
            Ok(object) => {
                if objects.iter().all(|(_, existing)| *existing != object) {
                    objects.push((nanorust_backend::OptLevel::None, object));
                }
            }
            Err(native::NativeError::Unsupported(_)) => {}
            Err(native::NativeError::Failed(detail)) => {
                return NativeOutcome::BackendFailed(format!("{} merged sections: {detail}", target.name()));
            }
        }
        for (opt, object) in objects {
            let checked = compare_native(module, calls, &expected, dir, target, opt, &object);
            match checked {
                NativeOutcome::Ran(count) => ran += count,
                other => return other,
            }
        }
    }
    match (ran, skipped.is_empty()) {
        (_, true) => NativeOutcome::Ran(ran),
        (0, false) => NativeOutcome::Unsupported(skipped.join("; ")),
        (_, false) => NativeOutcome::RanPartly(ran, skipped.join("; ")),
    }
}

fn compare_native(
    module: &Module,
    calls: &[(String, Vec<u128>)],
    expected: &[Call],
    dir: &std::path::Path,
    target: nanorust_object::Target,
    opt: nanorust_backend::OptLevel,
    object: &[u8],
) -> NativeOutcome {
    let result = native::run_on(target, dir, module, object, calls);
    let _ = std::fs::remove_dir_all(dir);
    let (outcome, values) = match result {
        Ok(ran) => ran,
        Err(native::NativeError::Unsupported(what)) | Err(native::NativeError::Failed(what)) => return NativeOutcome::Harness(what),
    };
    for (index, call) in expected.iter().enumerate() {
        let func = module.func_by_name(&call.name).expect("export");
        let ty = module.func(func).sig.return_types()[0];
        let want = call.result.as_ref().expect("no trap")[0];
        let Some(got) = values.get(index) else {
            return NativeOutcome::Crash(format!(
                "{}({:x?}) on {} at {opt:?} produced no result: {} {}",
                call.name,
                call.args,
                target.name(),
                outcome.status,
                outcome.stderr.lines().next().unwrap_or("")
            ));
        };
        let got = canonical_result(ty, *got);
        if got != want {
            return NativeOutcome::Mismatch(format!(
                "{}({:x?}) -> {ty}: interp {want:#x}, {} {opt:?} {got:#x}",
                call.name,
                call.args,
                target.name()
            ));
        }
    }
    NativeOutcome::Ran(expected.len())
}

pub fn nir_text(module: &Module, calls: &[(String, Vec<u128>)], seed: u64) -> String {
    let mut out = format!("; nanorust-sim native reproducer from seed {seed}: cargo run --release -p nanorust-sim -- --nir FILE\n");
    for (name, args) in calls {
        let args: Vec<String> = args.iter().map(|arg| format!("{arg:#x}")).collect();
        out.push_str(&format!("; call {name} {}\n", args.join(" ")));
    }
    out.push_str(&print_module(module));
    out
}

pub type Calls = Vec<(String, Vec<u128>)>;

pub fn parse_nir(text: &str) -> Result<(Module, Calls), String> {
    let mut calls = Vec::new();
    for line in text.lines() {
        let Some(rest) = line.strip_prefix("; call ") else { continue };
        let mut words = rest.split_whitespace();
        let name = words.next().ok_or("call without a name")?.to_string();
        let args = words
            .map(|word| u128::from_str_radix(word.trim_start_matches("0x"), 16).map_err(|_| format!("bad argument {word}")))
            .collect::<Result<Vec<_>, _>>()?;
        calls.push((name, args));
    }
    let module = parse_module(text).map_err(|error| format!("parse: {error:?}"))?;
    for (name, args) in &calls {
        let func = module.func_by_name(name).ok_or_else(|| format!("no function {name}"))?;
        if module.func(func).sig.params.len() != args.len() {
            return Err(format!("{name} takes {} arguments", module.func(func).sig.params.len()));
        }
    }
    Ok((module, calls))
}

pub fn check_native(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let generated = generate(seed);
    let module = &generated.module;
    let calls = calls_for(seed, module, &generated.exports);
    let text = nir_text(module, &calls, seed);
    let (class, detail) = super::reduce::classify(&text, &settings.work, &format!("seed-{seed}"));
    let kind = match class.split_whitespace().next().unwrap_or("") {
        "ok" => {
            if let Some((_, skipped)) = detail.split_once("; ") {
                *stats.unsupported.entry(skipped.to_string()).or_insert(0) += 1;
            }
            stats.native_calls += detail
                .split_whitespace()
                .next()
                .and_then(|count| count.parse::<u64>().ok())
                .unwrap_or(0);
            return Ok(());
        }
        "unsupported" => {
            *stats.unsupported.entry(format!("x86_64: {detail}")).or_insert(0) += 1;
            return Ok(());
        }
        "mismatch" => "NativeMismatch",
        "crash" => "NativeCrash",
        "panic" => "NativePanic",
        "backend-failed" => "BackendFailed",
        "trap" => "InterpTrap",
        "invalid" => "NativeInvalidModule",
        "harness" => "NativeHarness",
        _ => "NativeDied",
    };
    let mut found = violation(kind, seed, format!("{class}: {detail}"), module);
    let reducible = matches!(
        kind,
        "NativeMismatch" | "NativeCrash" | "NativePanic" | "BackendFailed" | "NativeDied"
    );
    found.reproducer = Some(if settings.reduce && reducible {
        let (reduced, tests) = super::reduce::reduce_nir(&text, &settings.work.join(format!("reduce-{seed}")), settings.reduce_budget * 4);
        found.detail.push_str(&format!(
            " (reduced from {} to {} lines in {tests} tests)",
            text.lines().count(),
            reduced.lines().count()
        ));
        reduced
    } else {
        text
    });
    Err(found)
}

pub fn run_nir_file(path: &std::path::Path, work: &std::path::Path, machine: bool) -> bool {
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) => {
            println!("class harness");
            println!("detail {}: {error}", path.display());
            return false;
        }
    };
    let (module, calls) = match parse_nir(&text) {
        Ok(parsed) => parsed,
        Err(error) => {
            println!("class invalid");
            println!("detail {error}");
            return false;
        }
    };
    let outcome = native_outcome(&module, &calls, &work.join("nir"));
    if machine {
        println!("class {}", outcome.class());
        println!("detail {}", outcome.detail().replace('\n', " "));
    } else {
        println!("{}: {}", outcome.class(), outcome.detail());
    }
    matches!(outcome, NativeOutcome::Ran(_) | NativeOutcome::RanPartly(..))
}
