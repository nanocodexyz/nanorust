use super::generate::{arguments, generate};
use super::native;
use crate::{Stats, Violation};
use nanorust_interp::{BasicHost, Interp, Trap};
use nanorust_ir::{
    FuncId, Module, Type, decode_module, decode_module_threads, encode_module, encode_module_threads, parse_module, print_module,
    verify_module, verify_module_threads,
};
use nanorust_sim_core::{Check, Prng};

pub const FUEL: u64 = 2_000_000;
pub const CALLS_PER_EXPORT: u64 = 3;
pub const LSE_SALT: u64 = 0x15e0_ca5a_5eed_0001;
pub const LSE_PER_MILLE: u64 = 500;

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
    RanPartly { calls: usize, skipped: String, host_ran: bool },
    Invalid(String),
    InterpTrap(String),
    Unsupported(String),
    BackendFailed(String),
    Harness(String),
    Crash(String),
    Mismatch(String),
}

impl NativeOutcome {
    pub fn accepted_calls(&self) -> Option<usize> {
        match self {
            NativeOutcome::Ran(calls) => Some(*calls),
            NativeOutcome::RanPartly { calls, host_ran, .. } if !native::host_is_aarch64() || *host_ran => Some(*calls),
            _ => None,
        }
    }

    pub fn class(&self) -> String {
        match self {
            NativeOutcome::Ran(_) | NativeOutcome::RanPartly { .. } => "ok".to_string(),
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
            NativeOutcome::RanPartly { calls, skipped, .. } => format!("{calls} calls agree; {skipped}"),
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
    let mut host_ran = false;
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
                    skipped.push(if target == native::host() {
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
                NativeOutcome::Ran(count) => {
                    if target == native::host() {
                        host_ran = true;
                    }
                    ran += count;
                }
                other => return other,
            }
        }
    }
    match (ran, skipped.is_empty()) {
        (_, true) => NativeOutcome::Ran(ran),
        (0, false) => NativeOutcome::Unsupported(skipped.join("; ")),
        (_, false) => NativeOutcome::RanPartly {
            calls: ran,
            skipped: skipped.join("; "),
            host_ran,
        },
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

fn regalloc_edge_cycle_module(seed: u64) -> Module {
    let k0 = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) | 1) as i64;
    let k1 = ((seed.wrapping_mul(0xbf58_476d_1ce4_e5b9)) ^ 0x55aa_55aa_33cc_33cc) as i64;
    let text = format!(
        r#"func f0 "helper_clobber" export default c (i64, i64, i64, i64) -> (i64) {{
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 {k0}
    v5 = iconst.i64 {k1}
    v6 = imul.i64 v0, v4
    v7 = iadd.i64 v6, v1
    v8 = bxor.i64 v7, v2
    v9 = iconst.i64 7
    v10 = ushr.i64 v8, v9
    v11 = iconst.i64 255
    v12 = band.i64 v10, v11
    v13 = isub.i64 v3, v5
    v14 = iadd.i64 v8, v12
    v15 = bxor.i64 v14, v13
    return v15
}}
func f1 "cycle_stress" export default c (i64, i64, i64, i64, i64, i64, i64, i64) -> (i64) {{
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64):
    v8 = iconst.i64 {k0}
    v9 = iconst.i64 {k1}
    v10 = iadd.i64 v0, v8
    v11 = bxor.i64 v1, v9
    v12 = fconst.f64 0x3ff8000000000000
    v13 = fconst.f64 0x4004000000000000
    v14 = iconst.i64 6
    jump block1(v14, v0, v1, v2, v3, v4, v5, v6, v7, v10, v11, v12, v13)
block1(v15: i64, v16: i64, v17: i64, v18: i64, v19: i64, v20: i64, v21: i64, v22: i64, v23: i64, v24: i64, v25: i64, v26: f64, v27: f64):
    v28 = iconst.i64 0
    v29 = icmp sgt v15, v28
    brif v29, block2, block5
block2:
    v30 = bxor.i64 v16, v15
    v31 = iconst.i64 1
    v32 = band.i64 v30, v31
    v33 = icmp eq v32, v28
    brif v33, block3, block4
block3:
    v34 = call f0(v16, v19, v22, v25)
    v35 = fadd.f64 v26, v27
    jump block6(v17, v18, v19, v20, v21, v22, v23, v24, v25, v34, v27, v35)
block4:
    v36 = iconst.i64 5
    v37 = ushr.i64 v18, v36
    v38 = iconst.i64 255
    v39 = band.i64 v37, v38
    v40 = iconst.i64 -4081
    v41 = band.i64 v20, v40
    v42 = iconst.i64 4
    v43 = band.i64 v19, v38
    v44 = ishl.i64 v43, v42
    v45 = bor.i64 v41, v44
    v46 = imul.i64 v21, v22
    v47 = iadd.i64 v46, v23
    v48 = icmp slt v17, v19
    v49 = iadd.i64 v24, v31
    v50 = ineg.i64 v25
    v51 = select.i64 v48, v49, v50
    v52 = bxor.i64 v39, v45
    v53 = iadd.i64 v52, v47
    v54 = bxor.i64 v53, v51
    jump block6(v17, v16, v19, v18, v21, v20, v23, v22, v25, v54, v26, v27)
block6(v55: i64, v56: i64, v57: i64, v58: i64, v59: i64, v60: i64, v61: i64, v62: i64, v63: i64, v64: i64, v65: f64, v66: f64):
    v67 = iconst.i64 1
    v68 = isub.i64 v15, v67
    jump block1(v68, v57, v58, v59, v60, v61, v62, v63, v64, v55, v56, v66, v65)
block5:
    v69 = bitcast.i64 v26
    v70 = bitcast.i64 v27
    v71 = iadd.i64 v16, v17
    v72 = bxor.i64 v71, v18
    v73 = iadd.i64 v72, v19
    v74 = bxor.i64 v73, v20
    v75 = iadd.i64 v74, v21
    v76 = bxor.i64 v75, v22
    v77 = iadd.i64 v76, v23
    v78 = bxor.i64 v77, v24
    v79 = iadd.i64 v78, v25
    v80 = bxor.i64 v79, v69
    v81 = iadd.i64 v80, v70
    return v81
}}
"#
    );
    parse_module(&text).expect("valid regalloc edge cycle stress module")
}

fn check_regalloc_edge_cycles(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let module = regalloc_edge_cycle_module(seed);
    let s = seed as u128;
    let calls: Vec<(String, Vec<u128>)> = vec![
        (
            "cycle_stress".to_string(),
            vec![s + 1, s + 2, s + 3, s + 4, s + 5, s + 6, s + 7, s + 8],
        ),
        (
            "cycle_stress".to_string(),
            vec![s ^ 0x1111, s + 99, s * 7 + 3, 0xffff_ffff_ffff_ff01, s + 42, 13, 29, 71],
        ),
    ];
    let dir = settings.work.join(format!("regalloc-cycle-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let native_violation = |kind: &str, detail: String, m: &Module| Violation {
        check: Check::Native,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(print_module(m)),
    };
    for a64_opt in [nanorust_backend::OptLevel::None, nanorust_backend::OptLevel::Speed] {
        nanorust_backend::compile_module(&module, nanorust_object::Target::Aarch64Linux, a64_opt)
            .map_err(|error| native_violation("Aarch64RegallocCycleFailed", format!("aarch64 {a64_opt:?}: {error}"), &module))?;
    }
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(native_violation(
            "RegallocCycleTrap",
            "regalloc edge cycle stress trapped in interpreter".to_string(),
            &module,
        ));
    }
    if nanorust_sim_core::armed(nanorust_sim_core::Canary::RegallocEdgeMoveCycle) {
        let mut compile_mod = module.clone();
        if let Some(body) = compile_mod.funcs[FuncId(1)].body.as_mut() {
            let mut target_range = None;
            for block_call in &body.block_calls {
                let range = block_call.args.range();
                if range.len() == 13 {
                    target_range = Some(range);
                    break;
                }
            }
            if let Some(range) = target_range {
                let first_val = body.pool[range.start + 1];
                body.pool[range.start + 2] = first_val;
            }
        }
        let target = native::host();
        let object = native::compile_for(&compile_mod, target, nanorust_backend::OptLevel::Speed).map_err(|error| {
            let detail = match error {
                native::NativeError::Unsupported(what) | native::NativeError::Failed(what) => what,
            };
            native_violation("BackendFailed", detail, &compile_mod)
        })?;
        match compare_native(
            &compile_mod,
            &calls,
            &expected,
            &dir,
            target,
            nanorust_backend::OptLevel::Speed,
            &object,
        ) {
            NativeOutcome::Ran(count) => stats.native_calls += count as u64,
            other => {
                return Err(native_violation(
                    "RegallocEdgeMoveCycleMismatch",
                    format!("{}: {}", other.class(), other.detail()),
                    &compile_mod,
                ));
            }
        }
        return Ok(());
    }
    let outcome = native_outcome(&module, &calls, &dir);
    match outcome.accepted_calls() {
        Some(count) => {
            stats.native_calls += count as u64;
            Ok(())
        }
        None => Err(native_violation(
            "RegallocEdgeCycleFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        )),
    }
}

fn check_regalloc_remat_split(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let k1 = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) & 0xffff) as i64 + 13;
    let k2 = ((seed.wrapping_mul(0xbf58_476d_1ce4_e5b9)) & 0xffff) as i64 + 37;
    let k3 = ((seed.wrapping_add(19)).wrapping_mul(0x2545_f491_4f6c_dd1d) & 0xffff) as i64 + 71;
    let text = format!(
        r#"data d0 "remat_global" local default align 8 const bytes "0b16212c37424d58"
func f0 "clobber_helper" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 {k1}
    v3 = imul.i64 v0, v2
    v4 = bxor.i64 v3, v1
    v5 = iconst.i64 5
    v6 = ushr.i64 v4, v5
    v7 = iadd.i64 v4, v6
    return v7
}}
func f1 "remat_split_stress" export default c (i64, i64, i64, i64) -> (i64) {{
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 {k1}
    v5 = iconst.i64 {k2}
    v6 = iconst.i64 {k3}
    v7 = data_addr d0 + 0
    v8 = load.i64 [v7 + 0] align 8
    v9 = iadd.i64 v0, v4
    v10 = isub.i64 v1, v5
    v11 = bxor.i64 v2, v6
    v12 = iadd.i64 v3, v8
    v13 = imul.i64 v9, v10
    v14 = bxor.i64 v11, v12
    v15 = iadd.i64 v13, v14
    v16 = call f0(v9, v10)
    v17 = iadd.i64 v16, v4
    v18 = bxor.i64 v17, v5
    v19 = iadd.i64 v18, v6
    v20 = call f0(v11, v12)
    v21 = iadd.i64 v19, v20
    v22 = bxor.i64 v21, v15
    v23 = iadd.i64 v22, v13
    v24 = bxor.i64 v23, v14
    v25 = iadd.i64 v24, v8
    v26 = iadd.i64 v25, v0
    v27 = bxor.i64 v26, v1
    v28 = iadd.i64 v27, v2
    v29 = bxor.i64 v28, v3
    return v29
}}
"#
    );
    let module = nanorust_ir::parse_module(&text).expect("valid remat split stress module");
    nanorust_ir::verify_module(&module).expect("remat split stress verifies");
    let calls: Vec<(String, Vec<u128>)> = vec![
        (
            "remat_split_stress".to_string(),
            vec![seed as u128 + 1, seed as u128 + 3, seed as u128 + 7, seed as u128 + 11],
        ),
        (
            "remat_split_stress".to_string(),
            vec![seed as u128 * 3 + 5, seed as u128 * 5 + 9, seed as u128 + 17, seed as u128 + 29],
        ),
    ];
    let dir = settings.work.join(format!("remat-split-{seed}"));
    let native_violation = |kind: &str, detail: String, m: &Module| Violation {
        check: Check::Native,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(print_module(m)),
    };
    for a64_opt in [nanorust_backend::OptLevel::None, nanorust_backend::OptLevel::Speed] {
        nanorust_backend::compile_module(&module, nanorust_object::Target::Aarch64Linux, a64_opt)
            .map_err(|error| native_violation("Aarch64RematSplitFailed", format!("aarch64 {a64_opt:?}: {error}"), &module))?;
    }
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(native_violation(
            "RematSplitTrap",
            "remat split stress trapped in interpreter".to_string(),
            &module,
        ));
    }
    if nanorust_sim_core::armed(nanorust_sim_core::Canary::RegallocRematLiveRangeSplit) {
        let mut compile_mod = module.clone();
        if let Some(body) = compile_mod.funcs[FuncId(1)].body.as_mut() {
            for inst in &mut body.insts {
                if let nanorust_ir::InstData::Iconst { imm, .. } = inst
                    && *imm == k2 as u128
                {
                    *imm = (k2 as u128).wrapping_add(1);
                    break;
                }
            }
        }
        let target = native::host();
        let object = native::compile_for(&compile_mod, target, nanorust_backend::OptLevel::Speed).map_err(|error| {
            let detail = match error {
                native::NativeError::Unsupported(what) | native::NativeError::Failed(what) => what,
            };
            native_violation("BackendFailed", detail, &compile_mod)
        })?;
        match compare_native(
            &compile_mod,
            &calls,
            &expected,
            &dir,
            target,
            nanorust_backend::OptLevel::Speed,
            &object,
        ) {
            NativeOutcome::Ran(count) => stats.native_calls += count as u64,
            other => {
                return Err(native_violation(
                    "RegallocRematLiveRangeSplitMismatch",
                    format!("{}: {}", other.class(), other.detail()),
                    &compile_mod,
                ));
            }
        }
        return Ok(());
    }
    let outcome = native_outcome(&module, &calls, &dir);
    match outcome.accepted_calls() {
        Some(count) => {
            stats.native_calls += count as u64;
            Ok(())
        }
        None => Err(native_violation(
            "RegallocRematSplitFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        )),
    }
}

fn check_aarch64_shared_add(seed: u64) -> Result<(), Violation> {
    let text = r#"func f0 "a64_shared_reg_add" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iadd.i64 v0, v1
    v3 = load.i64 [v2 + 0] align 8
    v4 = iadd.i64 v3, v2
    return v4
}
func f1 "a64_shared_imm_add" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 8
    v2 = iadd.i64 v0, v1
    v3 = load.i64 [v2 + 0] align 8
    v4 = iadd.i64 v3, v2
    return v4
}
"#;
    let module = parse_module(text).expect("valid aarch64 shared add module");
    for opt in [nanorust_backend::OptLevel::None, nanorust_backend::OptLevel::Speed] {
        let compiled =
            nanorust_backend::generate_functions_threads(&module, nanorust_object::Target::Aarch64Linux, opt, 1).map_err(|error| {
                Violation {
                    check: Check::Native,
                    kind: "Aarch64SharedAddFailed".to_string(),
                    seed,
                    detail: format!("aarch64 {opt:?}: {error}"),
                    reproducer: Some(print_module(&module)),
                }
            })?;
        for (idx, func) in compiled.iter().enumerate() {
            let Some(func) = func else { continue };
            let name = &module.funcs[FuncId::new(idx)].name;
            let words: Vec<u32> = func
                .code
                .as_chunks::<4>()
                .0
                .iter()
                .map(|&chunk| u32::from_le_bytes(chunk))
                .collect();
            let first_ldr = words
                .iter()
                .position(|&w| (w & 0xffc0_0000) == 0xf940_0000 || (w & 0xffe0_0c00) == 0xf860_0800);
            let Some(ldr_pos) = first_ldr else {
                return Err(Violation {
                    check: Check::Native,
                    kind: "Aarch64SharedAddMissingLoad".to_string(),
                    seed,
                    detail: format!("aarch64 {opt:?} {name} emitted no 64-bit load"),
                    reproducer: Some(print_module(&module)),
                });
            };
            let has_add_before_ldr = words[..ldr_pos].iter().any(|&w| {
                let is_add_reg = (w & 0xff20_0000) == 0x8b00_0000;
                let is_add_imm = (w & 0xff80_0000) == 0x9100_0000 && (w & 0x1f) != 31 && ((w >> 5) & 0x1f) != 31;
                is_add_reg || is_add_imm
            });
            if !has_add_before_ldr {
                return Err(Violation {
                    check: Check::Native,
                    kind: "Aarch64AbsorbedSharedAdd".to_string(),
                    seed,
                    detail: format!("aarch64 {opt:?} {name} absorbed shared iadd before load"),
                    reproducer: Some(print_module(&module)),
                });
            }
        }
    }
    Ok(())
}

pub fn check_native(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    check_aarch64_shared_add(seed)?;
    check_regalloc_edge_cycles(seed, settings, stats)?;
    check_regalloc_remat_split(seed, settings, stats)?;
    super::workloads::check_invoke_unwind_live_values(seed, settings, stats)?;
    super::workloads::check_pow2_udiv_urem(seed, settings, stats)?;
    super::workloads::check_carry_chains(seed, settings, stats)?;
    super::workloads::check_kernels(seed, settings, stats)?;
    super::workloads::check_wide_memops(seed, settings, stats)?;
    super::workloads::check_nullable_noalias(seed, settings, stats)?;
    super::workloads::check_debug_non_rpo_liveness(seed, settings, stats)?;
    super::workloads::check_brif_chains(seed, settings, stats)?;
    super::workloads::check_unsigned_reduces(seed, settings, stats)?;
    super::workloads::check_select_flags(seed, settings, stats)?;
    crate::link_gc::check_parallel_link_small_sections(seed, stats)?;
    let mut generated = generate(seed);
    host_lse(seed, &mut generated.module);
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
    outcome.accepted_calls().is_some()
}

fn host_lse(seed: u64, module: &mut Module) {
    if !host_has_lse() {
        return;
    }
    let mut prng = Prng::new(seed ^ LSE_SALT);
    for function in module.funcs.iter_mut() {
        if prng.chance(LSE_PER_MILLE) {
            function.target_features |= nanorust_ir::features::LSE;
        }
    }
}

#[cfg(target_arch = "aarch64")]
fn host_has_lse() -> bool {
    std::arch::is_aarch64_feature_detected!("lse")
}

#[cfg(not(target_arch = "aarch64"))]
fn host_has_lse() -> bool {
    false
}
