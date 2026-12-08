use nanorust_backend::{OptLevel, Target, compile_module};
use nanorust_interp::{BasicHost, Interp};
use nanorust_ir::{BinaryOp, Body, CastOp, FuncId, FunctionBuilder, IntCC, Linkage, MemFlags, Module, Signature, Type, Visibility};
use nanorust_jit::{ARENA_BYTES_DEFAULT, ElfModule, Engine, JitConfig, Tier};
use std::collections::BTreeMap;
use std::process::Command;
use std::time::Instant;

const BENCH_INTERP_FUEL: u64 = 10_000_000;

fn add_defined_func(module: &mut Module, name: &str, sig: Signature, linkage: Linkage, body: Body) -> FuncId {
    let id = module.declare_func(name, sig, linkage, Visibility::Default);
    module.funcs[id.index()].body = Some(body);
    id
}

fn build_cold_module(total_functions: usize) -> (Module, FuncId) {
    let mut module = Module::new();
    let helper_sig = Signature::new(&[Type::I64], &[Type::I64]);
    let mut helpers = Vec::with_capacity(total_functions);
    for idx in 0..total_functions {
        let mut b = FunctionBuilder::new(&helper_sig);
        let x = b.block_params(b.entry_block())[0];
        let mut acc = x;
        for step in 0..16u128 {
            let k = b.iconst(Type::I64, (idx as u128 + 1) * 31 + step * 17 + 7);
            acc = b.binary(BinaryOp::Iadd, acc, k);
            let m = b.iconst(Type::I64, 0x9e37_79b9_7f4a_7c15);
            acc = b.binary(BinaryOp::Bxor, acc, m);
            let s = b.iconst(Type::I64, (step + 5) & 31);
            acc = b.binary(BinaryOp::Rotl, acc, s);
        }
        b.ret(&[acc]);
        b.seal_all_blocks();
        let fid = add_defined_func(&mut module, &format!("fn_{idx}"), helper_sig.clone(), Linkage::Local, b.finish());
        helpers.push(fid);
    }
    let main_sig = Signature::new(&[], &[Type::I32]);
    let mut b = FunctionBuilder::new(&main_sig);
    let mut acc = b.iconst(Type::I64, 42);
    let active = total_functions.min(5);
    for &helper in helpers.iter().take(active) {
        acc = b.call(helper, &[acc], &[Type::I64])[0];
    }
    let mask = b.iconst(Type::I64, 0x7f);
    let masked = b.binary(BinaryOp::Band, acc, mask);
    let code = b.cast(CastOp::Trunc, Type::I32, masked);
    b.ret(&[code]);
    b.seal_all_blocks();
    let entry = add_defined_func(&mut module, "main", main_sig, Linkage::Export, b.finish());
    (module, entry)
}

fn build_patch_body(sig: &Signature, constant: u64) -> Body {
    let mut b = FunctionBuilder::new(sig);
    let x = b.block_params(b.entry_block())[0];
    let k = b.iconst(Type::I64, u128::from(constant));
    let sum = b.binary(BinaryOp::Iadd, x, k);
    let mul = b.iconst(Type::I64, 3);
    let out = b.binary(BinaryOp::Imul, sum, mul);
    b.ret(&[out]);
    b.seal_all_blocks();
    b.finish()
}

fn build_compute_loop_module() -> (Module, FuncId) {
    let mut module = Module::new();
    let sig = Signature::new(&[Type::I64, Type::I64], &[Type::I64]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let n = b.block_params(entry_bb)[0];
    let seed = b.block_params(entry_bb)[1];

    let s0 = b.create_slot(8, 8);
    let s1 = b.create_slot(8, 8);
    let s2 = b.create_slot(8, 8);
    let s3 = b.create_slot(8, 8);
    let i_slot = b.create_slot(8, 8);
    let p0 = b.stack_addr(s0, 0);
    let p1 = b.stack_addr(s1, 0);
    let p2 = b.stack_addr(s2, 0);
    let p3 = b.stack_addr(s3, 0);
    let pi = b.stack_addr(i_slot, 0);
    let zero = b.iconst(Type::I64, 0);
    let c1 = b.iconst(Type::I64, 1);
    let c2 = b.iconst(Type::I64, 2);
    let c3 = b.iconst(Type::I64, 3);
    let init1 = b.binary(BinaryOp::Iadd, seed, c1);
    let init2 = b.binary(BinaryOp::Iadd, seed, c2);
    let init3 = b.binary(BinaryOp::Iadd, seed, c3);
    b.store(MemFlags::aligned(8), seed, p0, 0);
    b.store(MemFlags::aligned(8), init1, p1, 0);
    b.store(MemFlags::aligned(8), init2, p2, 0);
    b.store(MemFlags::aligned(8), init3, p3, 0);
    b.store(MemFlags::aligned(8), zero, pi, 0);

    let loop_bb = b.create_block();
    let body_bb = b.create_block();
    let exit_bb = b.create_block();
    b.jump(loop_bb, &[]);

    b.switch_to_block(loop_bb);
    let i = b.load(Type::I64, MemFlags::aligned(8), pi, 0);
    let cond = b.icmp(IntCC::Ult, i, n);
    b.brif(cond, body_bb, &[], exit_bb, &[]);

    b.switch_to_block(body_bb);
    let a0 = b.load(Type::I64, MemFlags::aligned(8), p0, 0);
    let a1 = b.load(Type::I64, MemFlags::aligned(8), p1, 0);
    let a2 = b.load(Type::I64, MemFlags::aligned(8), p2, 0);
    let a3 = b.load(Type::I64, MemFlags::aligned(8), p3, 0);
    let k1 = b.iconst(Type::I64, 0x9e37_79b9_7f4a_7c15);
    let k2 = b.iconst(Type::I64, 0xbf58_476d_1ce4_e5b9);
    let inv_a = b.binary(BinaryOp::Bxor, seed, k1);
    let inv_b = b.binary(BinaryOp::Imul, inv_a, k2);
    let inv_c = b.binary(BinaryOp::Iadd, inv_b, k1);
    let sh = b.iconst(Type::I64, 7);
    let inv_d = b.binary(BinaryOp::Rotl, inv_c, sh);
    let n0 = b.binary(BinaryOp::Iadd, a0, inv_d);
    let n0b = b.binary(BinaryOp::Bxor, n0, i);
    let n1 = b.binary(BinaryOp::Iadd, a1, inv_c);
    let n1b = b.binary(BinaryOp::Isub, n1, i);
    let n2 = b.binary(BinaryOp::Bxor, a2, inv_b);
    let n2b = b.binary(BinaryOp::Iadd, n2, i);
    let n3 = b.binary(BinaryOp::Iadd, a3, inv_a);
    let n3b = b.binary(BinaryOp::Bxor, n3, i);
    b.store(MemFlags::aligned(8), n0b, p0, 0);
    b.store(MemFlags::aligned(8), n1b, p1, 0);
    b.store(MemFlags::aligned(8), n2b, p2, 0);
    b.store(MemFlags::aligned(8), n3b, p3, 0);
    let one = b.iconst(Type::I64, 1);
    let next_i = b.binary(BinaryOp::Iadd, i, one);
    b.store(MemFlags::aligned(8), next_i, pi, 0);
    b.jump(loop_bb, &[]);

    b.switch_to_block(exit_bb);
    let f0 = b.load(Type::I64, MemFlags::aligned(8), p0, 0);
    let f1 = b.load(Type::I64, MemFlags::aligned(8), p1, 0);
    let f2 = b.load(Type::I64, MemFlags::aligned(8), p2, 0);
    let f3 = b.load(Type::I64, MemFlags::aligned(8), p3, 0);
    let t0 = b.binary(BinaryOp::Bxor, f0, f1);
    let t1 = b.binary(BinaryOp::Iadd, f2, f3);
    let final_acc = b.binary(BinaryOp::Bxor, t0, t1);
    b.ret(&[final_acc]);
    b.seal_all_blocks();

    let func = add_defined_func(&mut module, "compute_loop", sig, Linkage::Export, b.finish());
    (module, func)
}

pub fn run_benchmarks(total_functions: usize, patch_iters: usize, loop_iters: u64) -> Result<(), String> {
    let (cold_module, cold_entry) = build_cold_module(total_functions);

    let jit_start = Instant::now();
    let engine = Engine::new(cold_module.clone()).map_err(|e| format!("jit init failed: {e}"))?;
    let jit_res = engine.call(cold_entry, &[]).map_err(|e| format!("jit call failed: {e}"))?;
    let jit_elapsed = jit_start.elapsed();
    let jit_stats = engine.stats();

    let tmp_dir = std::env::temp_dir().join(format!("nanorust-jit-bench-{}", std::process::id()));
    std::fs::create_dir_all(&tmp_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let obj_path = tmp_dir.join("bench.o");
    let bin_path = tmp_dir.join("bench_bin");

    let aot_start = Instant::now();
    let obj_bytes =
        compile_module(&cold_module, Target::X86_64Linux, OptLevel::Template).map_err(|e| format!("aot compile failed: {e}"))?;
    let aot_compile_elapsed = aot_start.elapsed();
    std::fs::write(&obj_path, &obj_bytes).map_err(|e| format!("write obj failed: {e}"))?;
    let link_status = Command::new("cc")
        .arg(&obj_path)
        .arg("-o")
        .arg(&bin_path)
        .status()
        .map_err(|e| format!("cc link failed: {e}"))?;
    if !link_status.success() {
        return Err(format!("cc link exited with {link_status}"));
    }
    let run_status = Command::new(&bin_path).status().map_err(|e| format!("run failed: {e}"))?;
    let aot_total_elapsed = aot_start.elapsed();
    let aot_code = run_status.code().unwrap_or(-1) as u128;
    let _ = std::fs::remove_dir_all(&tmp_dir);

    assert_eq!(jit_res[0], aot_code, "cold bench JIT vs AOT mismatch");
    let cold_speedup = aot_total_elapsed.as_secs_f64() / jit_elapsed.as_secs_f64().max(1e-9);
    println!(
        "BENCH_COLD functions={total_functions} jit_compiled={}/{} jit_us={:.1} aot_compile_us={:.1} aot_total_us={:.1} speedup={:.2}x result={}",
        jit_stats.compiled_functions,
        jit_stats.defined_functions,
        jit_elapsed.as_secs_f64() * 1e6,
        aot_compile_elapsed.as_secs_f64() * 1e6,
        aot_total_elapsed.as_secs_f64() * 1e6,
        cold_speedup,
        jit_res[0],
    );

    let target_fn = FuncId::new(0);
    let target_sig = cold_module.funcs[0].sig.clone();
    let _ = engine.call(target_fn, &[10]).map_err(|e| format!("warm call failed: {e}"))?;
    let mut patch_times_ns = Vec::with_capacity(patch_iters);
    for step in 0..patch_iters {
        let k = (step as u64) + 100;
        let new_body = build_patch_body(&target_sig, k);
        let t0 = Instant::now();
        engine
            .patch_function(target_fn, new_body)
            .map_err(|e| format!("patch failed: {e}"))?;
        let elapsed_ns = t0.elapsed().as_nanos() as u64;
        patch_times_ns.push(elapsed_ns);
        let out = engine.call(target_fn, &[10]).map_err(|e| format!("patched call failed: {e}"))?;
        let expected = u128::from((10u64.wrapping_add(k)).wrapping_mul(3));
        assert_eq!(out[0], expected, "hot-patch value mismatch at step {step}");
    }
    patch_times_ns.sort_unstable();
    let p50_us = patch_times_ns[patch_times_ns.len() / 2] as f64 / 1000.0;
    let p95_us = patch_times_ns[(patch_times_ns.len() * 95) / 100] as f64 / 1000.0;
    let p99_us = patch_times_ns[(patch_times_ns.len() * 99) / 100] as f64 / 1000.0;
    let min_us = patch_times_ns[0] as f64 / 1000.0;
    let max_us = *patch_times_ns.last().expect("non-empty") as f64 / 1000.0;
    println!(
        "BENCH_HOTPATCH patches={patch_iters} min_us={min_us:.1} p50_us={p50_us:.1} p95_us={p95_us:.1} p99_us={p99_us:.1} max_us={max_us:.1}"
    );

    let (loop_module, loop_fn) = build_compute_loop_module();
    let mut interp =
        Interp::new(&loop_module, BasicHost::default(), BENCH_INTERP_FUEL).map_err(|e| format!("interp init failed: {e:?}"))?;
    let interp_small = interp
        .call(loop_fn, &[1000, 0x1234])
        .map_err(|e| format!("interp call failed: {e:?}"))?;

    let loop_engine = Engine::new(loop_module).map_err(|e| format!("loop jit init failed: {e}"))?;
    let jit_small = loop_engine
        .call(loop_fn, &[1000, 0x1234])
        .map_err(|e| format!("loop jit small failed: {e}"))?;
    assert_eq!(jit_small, interp_small, "compute loop JIT vs interp mismatch");
    assert_eq!(loop_engine.tier(loop_fn), nanorust_jit::Tier::Template);

    let raw_ptr = loop_engine.entry_ptr(loop_fn).map_err(|e| format!("entry_ptr failed: {e}"))?;
    let native_fn: extern "C" fn(u64, u64) -> u64 = unsafe { std::mem::transmute(raw_ptr) };

    let t_tmpl = Instant::now();
    let tmpl_res = native_fn(loop_iters, 0x1234);
    let tmpl_elapsed = t_tmpl.elapsed();

    let t_tier = Instant::now();
    loop_engine.tier_up(loop_fn).map_err(|e| format!("tier_up failed: {e}"))?;
    let tier_compile_elapsed = t_tier.elapsed();
    assert_eq!(loop_engine.tier(loop_fn), nanorust_jit::Tier::Optimized);

    let t_opt = Instant::now();
    let opt_res = native_fn(loop_iters, 0x1234);
    let opt_elapsed = t_opt.elapsed();

    assert_eq!(tmpl_res, opt_res, "compute loop template vs optimized mismatch");
    let tier_speedup = tmpl_elapsed.as_secs_f64() / opt_elapsed.as_secs_f64().max(1e-9);
    println!(
        "BENCH_TIERUP iters={loop_iters} template_ms={:.3} tier_up_compile_us={:.1} optimized_ms={:.3} speedup={:.2}x result=0x{:016x}",
        tmpl_elapsed.as_secs_f64() * 1e3,
        tier_compile_elapsed.as_secs_f64() * 1e6,
        opt_elapsed.as_secs_f64() * 1e3,
        tier_speedup,
        opt_res,
    );

    let (auto_module, auto_fn) = build_compute_loop_module();
    let auto_threshold = 32u64;
    let auto_cfg = JitConfig {
        arena_bytes: ARENA_BYTES_DEFAULT,
        auto_tier_up_threshold: Some(auto_threshold),
    };
    let auto_engine = Engine::with_config(auto_module, BTreeMap::new(), auto_cfg).map_err(|e| format!("auto init failed: {e}"))?;
    let auto_ptr = auto_engine.entry_ptr(auto_fn).map_err(|e| format!("auto entry_ptr: {e}"))?;
    let auto_native: extern "C" fn(u64, u64) -> u64 = unsafe { std::mem::transmute(auto_ptr) };
    let t_auto_tmpl = Instant::now();
    let auto_tmpl_res = auto_native(loop_iters, 0x1234);
    let auto_tmpl_elapsed = t_auto_tmpl.elapsed();
    for _ in 1..auto_threshold - 1 {
        let _ = auto_native(16, 0x1234);
    }
    assert_eq!(auto_engine.tier(auto_fn), Tier::Template);
    let t_trigger = Instant::now();
    let _ = auto_native(16, 0x1234);
    let trigger_elapsed = t_trigger.elapsed();
    auto_engine.wait_for_tier_up(auto_fn);
    let bg_total_elapsed = t_trigger.elapsed();
    assert_eq!(auto_engine.tier(auto_fn), Tier::Optimized);
    let t_auto_opt = Instant::now();
    let auto_opt_res = auto_native(loop_iters, 0x1234);
    let auto_opt_elapsed = t_auto_opt.elapsed();
    assert_eq!(auto_tmpl_res, auto_opt_res, "auto tier-up mismatch");
    let auto_speedup = auto_tmpl_elapsed.as_secs_f64() / auto_opt_elapsed.as_secs_f64().max(1e-9);
    println!(
        "BENCH_AUTO_TIERUP threshold={auto_threshold} caller_trigger_us={:.1} bg_ready_us={:.1} template_ms={:.3} optimized_ms={:.3} speedup={:.2}x auto_tier_ups={} result=0x{:016x}",
        trigger_elapsed.as_secs_f64() * 1e6,
        bg_total_elapsed.as_secs_f64() * 1e6,
        auto_tmpl_elapsed.as_secs_f64() * 1e3,
        auto_opt_elapsed.as_secs_f64() * 1e3,
        auto_speedup,
        auto_engine.stats().auto_tier_ups,
        auto_opt_res,
    );

    let t_elf_load = Instant::now();
    let elf_mod = ElfModule::load(&obj_bytes).map_err(|e| format!("elf load bench failed: {e}"))?;
    let elf_res = elf_mod.call_i64("main", &[]).map_err(|e| format!("elf call main failed: {e}"))?;
    let elf_elapsed = t_elf_load.elapsed();
    assert_eq!(elf_res as u128, aot_code, "elf bench vs AOT mismatch");
    let link_only_us = (aot_total_elapsed.as_secs_f64() - aot_compile_elapsed.as_secs_f64()).max(1e-9) * 1e6;
    let elf_us = elf_elapsed.as_secs_f64() * 1e6;
    let elf_speedup = link_only_us / elf_us.max(1e-3);
    let elf_stats = elf_mod.stats();
    println!(
        "BENCH_ELF_LOAD functions={total_functions} elf_load_exec_us={elf_us:.1} cc_link_exec_us={link_only_us:.1} speedup={elf_speedup:.2}x relocs={} code_bytes={} result={elf_res}",
        elf_stats.relocs_applied, elf_stats.code_bytes,
    );

    let (tpl_module, _) = build_cold_module(1000);
    nanorust_template::prewarm_hot_stencils();
    let rounds = 5usize;
    let mut x86_bytes = 0usize;
    let t_x86 = Instant::now();
    for _ in 0..rounds {
        for idx in 0..tpl_module.funcs.len() {
            let fid = FuncId::new(idx);
            let n = nanorust_template::compile_function_borrowed(&tpl_module, fid, |code, _| code.len())
                .map_err(|e| format!("x86 template bench failed: {e:?}"))?;
            x86_bytes += n;
        }
    }
    let x86_s = t_x86.elapsed().as_secs_f64().max(1e-9);
    let x86_mbs = (x86_bytes as f64) / (1024.0 * 1024.0) / x86_s;

    let mut a64_bytes = 0usize;
    let t_a64 = Instant::now();
    for _ in 0..rounds {
        for idx in 0..tpl_module.funcs.len() {
            let fid = FuncId::new(idx);
            let n = nanorust_template::a64::compile_function_borrowed(&tpl_module, fid, |code, _| code.len())
                .map_err(|e| format!("a64 template bench failed: {e:?}"))?;
            a64_bytes += n;
        }
    }
    let a64_s = t_a64.elapsed().as_secs_f64().max(1e-9);
    let a64_mbs = (a64_bytes as f64) / (1024.0 * 1024.0) / a64_s;
    println!(
        "BENCH_TEMPLATE funcs={} x86_bytes={} x86_mbs={:.1} a64_bytes={} a64_mbs={:.1}",
        tpl_module.funcs.len() * rounds,
        x86_bytes,
        x86_mbs,
        a64_bytes,
        a64_mbs,
    );
    Ok(())
}
