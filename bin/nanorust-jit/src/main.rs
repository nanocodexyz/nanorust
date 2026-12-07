mod bench;
mod cases;

use cases::{GeneratedCase, generate_op_coverage_cases, generate_random_module};
use nanorust_interp::{BasicHost, Interp};
use nanorust_ir::{Module, Type, decode_module, parse_module};
use nanorust_jit::{Engine, Tier};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::process::ExitCode;

const INTERP_FUEL: u64 = 50_000_000;

fn canonicalize(ty: Type, value: u128) -> u128 {
    match ty {
        Type::F32 => {
            let f = f32::from_bits(value as u32);
            if f.is_nan() {
                u128::from(0x7fc0_0000u32)
            } else {
                u128::from(value as u32)
            }
        }
        Type::F64 => {
            let f = f64::from_bits(value as u64);
            if f.is_nan() {
                u128::from(0x7ff8_0000_0000_0000u64)
            } else {
                u128::from(value as u64)
            }
        }
        _ => value & ty.mask(),
    }
}

fn results_match(types: &[Type], a: &[u128], b: &[u128]) -> bool {
    if a.len() != b.len() || a.len() != types.len() {
        return false;
    }
    for ((&ty, &va), &vb) in types.iter().zip(a).zip(b) {
        if canonicalize(ty, va) != canonicalize(ty, vb) {
            return false;
        }
    }
    true
}

fn parse_u128_arg(raw: &str) -> Result<u128, String> {
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16).map_err(|e| format!("invalid hex arg {raw}: {e}"))
    } else if let Some(neg) = raw.strip_prefix('-') {
        let mag = neg.parse::<u128>().map_err(|e| format!("invalid int arg {raw}: {e}"))?;
        Ok(0u128.wrapping_sub(mag))
    } else {
        raw.parse::<u128>().map_err(|e| format!("invalid int arg {raw}: {e}"))
    }
}

fn load_module(path: &str) -> Result<Module, String> {
    let bytes = fs::read(path).map_err(|e| format!("failed to read {path}: {e}"))?;
    if let Ok(module) = decode_module(&bytes) {
        return Ok(module);
    }
    let text = String::from_utf8(bytes).map_err(|e| format!("file {path} is neither valid binary IR nor UTF-8 text: {e}"))?;
    parse_module(&text).map_err(|e| format!("failed to parse IR {path}: {e}"))
}

fn verify_case(case: &GeneratedCase) -> Result<(usize, usize, BTreeMap<String, usize>), String> {
    let mut tmpl_ok = 0usize;
    let mut tmpl_fail = 0usize;
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, func) in case.module.funcs.iter().enumerate() {
        if func.body.is_none() {
            continue;
        }
        match nanorust_template::compile_function(&case.module, nanorust_ir::FuncId::new(idx)) {
            Ok(_) => tmpl_ok += 1,
            Err(error) => {
                tmpl_fail += 1;
                *reasons.entry(error.what.to_string()).or_insert(0) += 1;
            }
        }
    }

    let ret_types: Vec<Type> = case.module.funcs[case.entry.index()].sig.returns.iter().map(|r| r.ty).collect();
    let mut interp =
        Interp::new(&case.module, BasicHost::default(), INTERP_FUEL).map_err(|e| format!("{}: interp init failed: {e:?}", case.name))?;
    let engine = Engine::new(case.module.clone()).map_err(|e| format!("{}: jit init failed: {e}", case.name))?;

    for (call_idx, args) in case.calls.iter().enumerate() {
        let interp_out = interp
            .call(case.entry, args)
            .map_err(|e| format!("{}: interp call {call_idx} failed: {e:?}", case.name))?;
        let jit_out = engine
            .call(case.entry, args)
            .map_err(|e| format!("{}: jit call {call_idx} failed: {e}", case.name))?;
        if !results_match(&ret_types, &interp_out, &jit_out) {
            return Err(format!(
                "{}: mismatch on call {call_idx} args={args:?}: interp={interp_out:x?} jit={jit_out:x?}",
                case.name
            ));
        }
    }

    engine
        .tier_up(case.entry)
        .map_err(|e| format!("{}: tier_up failed: {e}", case.name))?;
    assert_eq!(engine.tier(case.entry), Tier::Optimized);

    let mut interp_opt = Interp::new(&case.module, BasicHost::default(), INTERP_FUEL)
        .map_err(|e| format!("{}: interp opt init failed: {e:?}", case.name))?;
    let engine_opt = Engine::new(case.module.clone()).map_err(|e| format!("{}: jit opt init failed: {e}", case.name))?;
    engine_opt
        .tier_up(case.entry)
        .map_err(|e| format!("{}: tier_up fresh failed: {e}", case.name))?;
    for (call_idx, args) in case.calls.iter().enumerate() {
        let interp_out = interp_opt
            .call(case.entry, args)
            .map_err(|e| format!("{}: interp opt call {call_idx} failed: {e:?}", case.name))?;
        let opt_out = engine_opt
            .call(case.entry, args)
            .map_err(|e| format!("{}: jit opt call {call_idx} failed: {e}", case.name))?;
        if !results_match(&ret_types, &interp_out, &opt_out) {
            return Err(format!(
                "{}: optimized tier mismatch on call {call_idx}: interp={interp_out:x?} opt={opt_out:x?}",
                case.name
            ));
        }
    }

    if let Some((patch_fn, patch_body)) = &case.patch_target {
        let mut patched_module = case.module.clone();
        patched_module.funcs[patch_fn.index()].body = Some(patch_body.clone());
        let mut interp_patched = Interp::new(&patched_module, BasicHost::default(), INTERP_FUEL)
            .map_err(|e| format!("{}: interp patched init failed: {e:?}", case.name))?;
        let engine_patched = Engine::new(case.module.clone()).map_err(|e| format!("{}: jit patched init failed: {e}", case.name))?;
        let _ = engine_patched
            .compile_now(*patch_fn)
            .map_err(|e| format!("{}: compile_now failed: {e}", case.name))?;
        engine_patched
            .patch_function(*patch_fn, patch_body.clone())
            .map_err(|e| format!("{}: patch_function failed: {e}", case.name))?;
        for (call_idx, args) in case.calls.iter().enumerate() {
            let interp_out = interp_patched
                .call(case.entry, args)
                .map_err(|e| format!("{}: interp patched call {call_idx} failed: {e:?}", case.name))?;
            let jit_out = engine_patched
                .call(case.entry, args)
                .map_err(|e| format!("{}: jit patched call {call_idx} failed: {e}", case.name))?;
            if !results_match(&ret_types, &interp_out, &jit_out) {
                return Err(format!(
                    "{}: hot-patched mismatch on call {call_idx}: interp={interp_out:x?} jit={jit_out:x?}",
                    case.name
                ));
            }
        }
    }

    Ok((tmpl_ok, tmpl_fail, reasons))
}

fn cmd_run(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err("usage: nanorust-jit run <file.nir|file.nirb> [--fn <name>] [--arg <val>]* [--compare-interp] [--tier-up]".to_string());
    }
    let path = &args[0];
    let mut fn_name: Option<String> = None;
    let mut call_args: Vec<u128> = Vec::new();
    let mut compare_interp = false;
    let mut tier_up = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--fn" => {
                i += 1;
                fn_name = Some(args.get(i).ok_or("--fn requires a name")?.clone());
            }
            "--arg" => {
                i += 1;
                let raw = args.get(i).ok_or("--arg requires a value")?;
                call_args.push(parse_u128_arg(raw)?);
            }
            "--compare-interp" => compare_interp = true,
            "--tier-up" => tier_up = true,
            other => return Err(format!("unknown option: {other}")),
        }
        i += 1;
    }
    let module = load_module(path)?;
    let engine = Engine::new(module.clone()).map_err(|e| format!("jit init failed: {e}"))?;
    let target_name = fn_name.unwrap_or_else(|| {
        if module.func_by_name("main").is_some() {
            "main".to_string()
        } else {
            module
                .funcs
                .iter()
                .find(|f| f.body.is_some())
                .map_or_else(|| "main".to_string(), |f| f.name.clone())
        }
    });
    let func_id = engine
        .func_id(&target_name)
        .ok_or_else(|| format!("function {target_name} not found"))?;
    if tier_up {
        engine.tier_up(func_id).map_err(|e| format!("tier_up failed: {e}"))?;
    }
    let out = engine.call(func_id, &call_args).map_err(|e| format!("jit call failed: {e}"))?;
    if compare_interp {
        let mut interp = Interp::new(&module, BasicHost::default(), INTERP_FUEL).map_err(|e| format!("interp init failed: {e:?}"))?;
        let interp_out = interp.call(func_id, &call_args).map_err(|e| format!("interp call failed: {e:?}"))?;
        let ret_types: Vec<Type> = module.funcs[func_id.index()].sig.returns.iter().map(|r| r.ty).collect();
        if !results_match(&ret_types, &interp_out, &out) {
            return Err(format!("interp mismatch: interp={interp_out:x?} jit={out:x?}"));
        }
    }
    let stats = engine.stats();
    println!(
        "fn={target_name} result={out:x?} tier={:?} compiled={}/{} template_hits={} full_fallbacks={} arena_bytes={}",
        engine.tier(func_id),
        stats.compiled_functions,
        stats.defined_functions,
        stats.template_hits,
        stats.full_fallbacks,
        stats.arena_used_bytes,
    );
    Ok(())
}

fn cmd_verify(args: &[String]) -> Result<(), String> {
    let mut seed_start = 0u64;
    let mut seed_end = 50u64;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--seeds" => {
                i += 1;
                let spec = args.get(i).ok_or("--seeds requires start..end")?;
                let (a, b) = spec.split_once("..").ok_or("--seeds expects start..end")?;
                seed_start = a.parse().map_err(|e| format!("bad seed start: {e}"))?;
                seed_end = b.parse().map_err(|e| format!("bad seed end: {e}"))?;
            }
            other => return Err(format!("unknown option: {other}")),
        }
        i += 1;
    }
    let mut cases = generate_op_coverage_cases();
    for seed in seed_start..seed_end {
        cases.push(generate_random_module(seed));
    }
    let mut total_calls = 0usize;
    let mut total_tmpl_ok = 0usize;
    let mut total_tmpl_fail = 0usize;
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    for case in &cases {
        let (ok, fail, case_reasons) = verify_case(case)?;
        total_calls += case.calls.len();
        total_tmpl_ok += ok;
        total_tmpl_fail += fail;
        for (k, v) in case_reasons {
            *reasons.entry(k).or_insert(0) += v;
        }
    }
    let total_funcs = total_tmpl_ok + total_tmpl_fail;
    let pct = if total_funcs == 0 {
        100.0
    } else {
        (total_tmpl_ok as f64 * 100.0) / total_funcs as f64
    };
    println!(
        "VERIFY_OK cases={} calls={} template_hits={}/{} ({:.2}%) fallbacks={}",
        cases.len(),
        total_calls,
        total_tmpl_ok,
        total_funcs,
        pct,
        total_tmpl_fail,
    );
    for (reason, count) in &reasons {
        println!("  template_unsupported {count}x: {reason}");
    }
    Ok(())
}

fn cmd_bench(args: &[String]) -> Result<(), String> {
    let mut total_functions = 200usize;
    let mut patch_iters = 100usize;
    let mut loop_iters = 5_000_000u64;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--functions" => {
                i += 1;
                total_functions = args.get(i).ok_or("--functions requires N")?.parse().map_err(|e| format!("{e}"))?;
            }
            "--patches" => {
                i += 1;
                patch_iters = args.get(i).ok_or("--patches requires N")?.parse().map_err(|e| format!("{e}"))?;
            }
            "--iters" => {
                i += 1;
                loop_iters = args.get(i).ok_or("--iters requires N")?.parse().map_err(|e| format!("{e}"))?;
            }
            other => return Err(format!("unknown option: {other}")),
        }
        i += 1;
    }
    bench::run_benchmarks(total_functions, patch_iters, loop_iters)
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let result = match args.first().map(String::as_str) {
        Some("run") => cmd_run(&args[1..]),
        Some("verify") => cmd_verify(&args[1..]),
        Some("bench") => cmd_bench(&args[1..]),
        _ => Err("usage: nanorust-jit <run|verify|bench> ...".to_string()),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("error: {message}");
            ExitCode::FAILURE
        }
    }
}
