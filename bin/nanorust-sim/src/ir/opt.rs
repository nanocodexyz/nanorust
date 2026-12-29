use super::check::{Call, calls_for, interpret};
use super::generate::generate;
use crate::{Stats, Violation};
use nanorust_ir::{
    BinaryOp, Block, FuncId, InstData, Module, Type, Value, VectorOp, encode_module, parse_module, print_module, verify_module,
};
use nanorust_opt::Pass;
use nanorust_sim_core::{Canary, Check};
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
                && let InstData::Invoke { normal, .. } = body.insts[term]
            {
                target_normal = Some(body.block_calls[normal].block);
                break;
            }
        }
        let Some(normal_block) = target_normal else {
            continue;
        };
        let param_types: Vec<Type> = body.blocks[normal_block]
            .params
            .iter()
            .map(|value| body.values[*value].ty)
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

pub const PARALLEL_THREADS: usize = 4;
pub const LPT_FUNCTIONS_COUNT: usize = 8;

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
    check_sroa_alias_bounds(seed, stats)?;
    check_copy_fact_call_arg(seed, stats)?;
    check_loop_unroll_vector_thread(seed, stats)?;
    check_idiom_opts(seed, stats)?;
    check_table_dispatch_inline(seed, stats)?;
    check_pruned_site_inline(seed, stats)?;
    check_memcmp_branch(seed, stats)?;
    check_edge_decided_select(seed, stats)?;
    check_packed_cursor(seed, stats)?;
    check_hash_loop_inline(seed, stats)?;
    check_chunk_site_inline(seed, stats)?;
    check_dead_edge_fold(seed, stats)?;
    check_const_lane_fold(seed, stats)?;
    check_byte_loop_before_unroll(seed, stats)?;
    check_sroa_float_word(seed, stats)?;
    check_vector_min_max(seed, stats)?;
    check_specialized_site_inline(seed, stats)?;
    check_byte_scan_peel(seed, stats)?;
    check_coalesce_sibling(seed, stats)?;
    check_unroll_pre_latch(seed, stats)?;
    check_shift_select_fold(seed, stats)?;
    check_lpt_parallel_determinism(seed, module, stats)?;
    stats.ir_modules += 1;
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

fn sroa_alias_bounds_module(seed: u64) -> Module {
    let k0 = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ 0x517c_c1b7_2722_0a95) as i64;
    let k1 = ((seed.wrapping_mul(0xbf58_476d_1ce4_e5b9)) ^ 0x94d0_49bb_1331_11eb) as i64;
    let k2 = ((seed.wrapping_add(17)).wrapping_mul(0x2545_f491_4f6c_dd1d)) as i64;
    let text = format!(
        r#"func f0 "sroa_enum_alias" export default c (i64, i64, i64, i64) -> (i64) {{
    ss0 = slot 32 align 8
    ss1 = slot 16 align 8
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = stack_addr ss0 + 0
    v5 = stack_addr ss1 + 0
    v6 = trunc.i32 v0
    v7 = iconst.i32 1
    v8 = band.i32 v6, v7
    v9 = iconst.i32 7
    store v8, [v4 + 0] align 4
    store v9, [v4 + 4] align 4
    v10 = iconst.i64 {k0}
    v11 = iconst.i64 {k1}
    v12 = iconst.i64 {k2}
    store v10, [v4 + 8] align 8
    store v11, [v4 + 16] align 8
    store v12, [v4 + 24] align 8
    store v2, [v5 + 0] align 8
    store v3, [v5 + 8] align 8
    v13 = iconst.i32 0
    v14 = icmp eq v8, v13
    brif v14, block1, block2
block1:
    v15 = iadd.i64 v2, v10
    v16 = iconst.i32 3
    store v16, [v4 + 4] align 4
    store v15, [v4 + 8] align 8
    jump block3
block2:
    v17 = bxor.i64 v3, v11
    v18 = isub.i64 v12, v2
    v19 = iconst.i32 5
    store v19, [v4 + 4] align 4
    store v17, [v4 + 16] align 8
    store v18, [v4 + 24] align 8
    jump block3
block3:
    v20 = stack_addr ss0 + 8
    v21 = stack_addr ss0 + 16
    v22 = iconst.i64 1
    v23 = band.i64 v1, v22
    v24 = iconst.i64 0
    v25 = icmp ne v23, v24
    v26 = select.ptr v25, v20, v21
    v27 = bxor.i64 v2, v3
    store v27, [v26 + 0] align 8
    v28 = load.i32 [v4 + 0] align 4
    v29 = load.i32 [v4 + 4] align 4
    v30 = load.i64 [v4 + 8] align 8
    v31 = load.i64 [v4 + 16] align 8
    v32 = load.i64 [v4 + 24] align 8
    v33 = load.i64 [v5 + 0] align 8
    v34 = load.i64 [v5 + 8] align 8
    v35 = zext.i64 v28
    v36 = zext.i64 v29
    v37 = iadd.i64 v30, v31
    v38 = bxor.i64 v37, v32
    v39 = iadd.i64 v38, v33
    v40 = bxor.i64 v39, v34
    v41 = iadd.i64 v40, v35
    v42 = bxor.i64 v41, v36
    return v42
}}
func f1 "loop_bounds_alias" export default c (i64, i64, i64) -> (i64) {{
    ss0 = slot 64 align 8
block0(v0: i64, v1: i64, v2: i64):
    v3 = stack_addr ss0 + 0
    v4 = iconst.i64 {k0}
    v5 = iconst.i64 {k1}
    v6 = iconst.i64 {k2}
    v7 = iadd.i64 v2, v4
    v8 = bxor.i64 v2, v5
    v9 = isub.i64 v2, v6
    v10 = iadd.i64 v7, v8
    store v7, [v3 + 0] align 8
    store v8, [v3 + 8] align 8
    store v9, [v3 + 16] align 8
    store v10, [v3 + 24] align 8
    store v4, [v3 + 32] align 8
    store v5, [v3 + 40] align 8
    store v6, [v3 + 48] align 8
    store v2, [v3 + 56] align 8
    v11 = iconst.i64 7
    v12 = band.i64 v0, v11
    v13 = iconst.i64 0
    jump block1(v13, v2)
block1(v14: i64, v15: i64):
    v16 = icmp ult v14, v12
    brif v16, block2, block5
block2:
    v17 = iconst.i64 3
    v18 = ishl.i64 v14, v17
    v52 = bitcast.i64 v3
    v53 = iadd.i64 v52, v18
    v19 = bitcast.ptr v53
    v20 = load.i64 [v19 + 0] align 8
    v21 = iconst.i64 1
    v22 = iadd.i64 v14, v21
    v23 = iconst.i64 8
    v24 = icmp ult v22, v23
    brif v24, block3, block4(v20)
block3:
    v25 = ishl.i64 v22, v17
    v54 = iadd.i64 v52, v25
    v26 = bitcast.ptr v54
    v27 = bxor.i64 v20, v15
    store v27, [v26 + 0] align 8
    v28 = iadd.i64 v14, v1
    v29 = band.i64 v28, v11
    v30 = ishl.i64 v29, v17
    v55 = iadd.i64 v52, v30
    v31 = bitcast.ptr v55
    v32 = load.i64 [v31 + 0] align 8
    jump block4(v32)
block4(v33: i64):
    v34 = iadd.i64 v15, v33
    v35 = bxor.i64 v34, v20
    store v35, [v19 + 0] align 8
    jump block1(v22, v35)
block5:
    v36 = load.i64 [v3 + 0] align 8
    v37 = load.i64 [v3 + 8] align 8
    v38 = load.i64 [v3 + 16] align 8
    v39 = load.i64 [v3 + 24] align 8
    v40 = load.i64 [v3 + 32] align 8
    v41 = load.i64 [v3 + 40] align 8
    v42 = load.i64 [v3 + 48] align 8
    v43 = load.i64 [v3 + 56] align 8
    v44 = iadd.i64 v36, v37
    v45 = bxor.i64 v44, v38
    v46 = iadd.i64 v45, v39
    v47 = bxor.i64 v46, v40
    v48 = iadd.i64 v47, v41
    v49 = bxor.i64 v48, v42
    v50 = iadd.i64 v49, v43
    v51 = bxor.i64 v50, v15
    return v51
}}
"#
    );
    parse_module(&text).expect("valid sroa alias bounds stress module")
}

fn plant_sroa_alias_drop(module: &mut Module) {
    let Some(body) = module.funcs[FuncId(0)].body.as_mut() else {
        return;
    };
    for &block in &body.layout {
        let mut drop_pos = None;
        for (pos, &inst) in body.blocks[block].insts.iter().enumerate() {
            if let InstData::Store { args: [_, addr], .. } = body.insts[inst] {
                let resolved = body.resolve(addr);
                if let nanorust_ir::ValueDef::Result(def, _) = body.values[resolved].def
                    && matches!(body.insts[def], InstData::Select { .. })
                {
                    drop_pos = Some(pos);
                    break;
                }
            }
        }
        if let Some(pos) = drop_pos {
            body.blocks[block].insts.remove(pos);
            return;
        }
    }
}

fn check_sroa_alias_bounds(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = sroa_alias_bounds_module(seed);
    verify_module(&module).expect("sroa stress module verifies");
    let calls: Vec<(String, Vec<u128>)> = vec![
        ("sroa_enum_alias".to_string(), vec![0, 0, seed as u128 + 11, seed as u128 * 3 + 7]),
        ("sroa_enum_alias".to_string(), vec![0, 1, seed as u128 + 19, seed as u128 * 5 + 13]),
        ("sroa_enum_alias".to_string(), vec![1, 0, seed as u128 + 29, seed as u128 * 7 + 23]),
        ("sroa_enum_alias".to_string(), vec![1, 1, seed as u128 + 37, seed as u128 * 11 + 31]),
        ("loop_bounds_alias".to_string(), vec![0, 1, seed as u128 + 5]),
        ("loop_bounds_alias".to_string(), vec![1, 2, seed as u128 + 13]),
        ("loop_bounds_alias".to_string(), vec![7, 3, seed as u128 + 41]),
        ("loop_bounds_alias".to_string(), vec![6, 1, seed as u128 + 97]),
    ];
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation(
            "SroaStressTrap",
            seed,
            "sroa alias bounds stress module trapped".to_string(),
            &module,
        ));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    if nanorust_sim_core::armed(Canary::OptSroaAliasBounds) {
        plant_sroa_alias_drop(&mut optimized);
    }
    compare(seed, "sroa-alias-bounds", &module, &optimized, &calls, &expected)?;
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

fn check_copy_fact_call_arg(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let size = 1024 + (seed % 4) * 512;
    let offset = 8 * (seed % 16);
    let text = format!(
        r#"func f0 "fill_sret" local default c (ptr sret, i64) -> () inline_never {{
block0(v0: ptr, v1: i64):
    store v1, [v0 + {offset}] align 8
    return
}}
func f1 "copy_then_refill" export default c (i64, i64) -> (i64) {{
    ss0 = slot {size} align 8
    ss1 = slot {size} align 8
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    v3 = stack_addr ss1 + 0
    v4 = iconst.ptr {size}
    call f0(v2, v0)
    memcpy v3, v2, v4
    call f0(v2, v1)
    v5 = load.i64 [v3 + {offset}] align 8
    v6 = load.i64 [v2 + {offset}] align 8
    v7 = iconst.i64 3
    v8 = imul.i64 v5, v7
    v9 = iadd.i64 v8, v6
    return v9
}}
"#
    );
    let module = parse_module(&text).expect("copy fact call arg module parses");
    verify_module(&module).expect("copy fact call arg module verifies");
    let calls: Vec<(String, Vec<u128>)> = vec![
        ("copy_then_refill".to_string(), vec![seed as u128 + 1, seed as u128 * 7 + 5]),
        ("copy_then_refill".to_string(), vec![seed as u128 * 3 + 11, seed as u128 + 2]),
    ];
    let expected = interpret(&module, &calls);
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "copy-fact-call-arg", &module, &optimized, &calls, &expected)?;
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

fn check_loop_unroll_vector_thread(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let k1 = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) & 0x7fff) as i64 + 3;
    let k2 = ((seed.wrapping_mul(0xbf58_476d_1ce4_e5b9)) & 0x7fff) as i64 + 7;
    let text = format!(
        r#"func f0 "unroll_vec_acc" export default c (i64, i64, i64) -> (i64) {{
block0(v0: i64, v1: i64, v2: i64):
    v3 = iconst.i64 0
    v4 = iconst.i64 {k1}
    v5 = iconst.i64 {k2}
    jump block1(v3, v1, v2, v4, v5)
block1(v6: i64, v7: i64, v8: i64, v9: i64, v10: i64):
    v11 = icmp slt v6, v0
    brif v11, block2, block3
block2:
    v12 = iadd.i64 v7, v6
    v13 = iadd.i64 v8, v12
    v14 = bxor.i64 v9, v13
    v15 = imul.i64 v10, v4
    v16 = iadd.i64 v15, v14
    v17 = iconst.i64 1
    v18 = iadd.i64 v6, v17
    jump block1(v18, v12, v13, v14, v16)
block3:
    v19 = iadd.i64 v7, v8
    v20 = bxor.i64 v19, v9
    v21 = iadd.i64 v20, v10
    return v21
}}
func f1 "jump_thread_correl" export default c (i64, i64, i64) -> (i64) {{
block0(v0: i64, v1: i64, v2: i64):
    v3 = iconst.i64 0
    v4 = icmp eq v0, v3
    brif v4, block1, block2
block1:
    v5 = iadd.i64 v1, v2
    jump block3(v5)
block2:
    v6 = isub.i64 v1, v2
    jump block3(v6)
block3(v7: i64):
    v8 = iconst.i64 0
    v9 = icmp eq v0, v8
    brif v9, block4, block5
block4:
    v10 = iconst.i64 {k1}
    v11 = iadd.i64 v7, v10
    return v11
block5:
    v12 = iconst.i64 {k2}
    v13 = bxor.i64 v7, v12
    return v13
}}
"#
    );
    let module = parse_module(&text).expect("valid loop unroll vector thread module");
    verify_module(&module).expect("loop unroll stress verifies");
    let calls: Vec<(String, Vec<u128>)> = vec![
        ("unroll_vec_acc".to_string(), vec![0, seed as u128 + 1, seed as u128 + 5]),
        ("unroll_vec_acc".to_string(), vec![4, seed as u128 + 2, seed as u128 + 9]),
        ("unroll_vec_acc".to_string(), vec![13, seed as u128 + 3, seed as u128 + 17]),
        ("jump_thread_correl".to_string(), vec![0, seed as u128 + 11, seed as u128 + 23]),
        ("jump_thread_correl".to_string(), vec![1, seed as u128 + 19, seed as u128 + 31]),
    ];
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation(
            "LoopUnrollStressTrap",
            seed,
            "loop unroll vector thread stress trapped".to_string(),
            &module,
        ));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    if nanorust_sim_core::armed(Canary::OptLoopUnrollVectorThread)
        && let Some(body) = optimized.funcs[FuncId(1)].body.as_mut()
    {
        for inst in &mut body.insts {
            if let InstData::Iconst { imm, .. } = inst
                && *imm == k1 as u128
            {
                *imm = (k1 as u128).wrapping_add(1);
                break;
            }
        }
    }
    compare(seed, "loop-unroll-vector-thread", &module, &optimized, &calls, &expected)?;
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

fn check_idiom_opts(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut big_body = String::from(
        "block0(v0: i64, v1: i64):
    v2 = iconst.i64 3
",
    );
    let mut prev = String::from("v0");
    let mut vid = 3u32;
    for _ in 0..160 {
        let a = format!("v{vid}");
        vid += 1;
        let b = format!("v{vid}");
        vid += 1;
        big_body.push_str(&format!(
            "    {a} = imul.i64 {prev}, v2
    {b} = bxor.i64 {a}, v1
"
        ));
        prev = b;
    }
    big_body.push_str(&format!(
        "    return {prev}
"
    ));
    let text = format!(
        r#"func f0 "cold_path" local default c () -> () cold {{
block0:
    return
}}
func f1 "big_always" local default c (i64, i64) -> (i64) inline_always {{
{big_body}}}
func f2 "fill_and_sum" export default c (i64, i8) -> (i64) {{
    ss0 = slot 128 align 8
block0(v0: i64, v1: i8):
    v2 = stack_addr ss0 + 0
    v3 = iconst.i64 127
    v4 = band.i64 v0, v3
    v5 = iconst.i64 0
    v6 = iconst.i64 1
    jump block1(v5)
block1(v7: i64):
    v8 = icmp ugt v4, v7
    brif v8, block2, block3
block2:
    v9 = bitcast.ptr v7
    v10 = iadd.ptr v2, v9
    store v1, [v10 + 0] align 1
    v11 = iadd.i64 v7, v6
    jump block1(v11)
block3:
    v12 = iconst.i64 0
    v13 = icmp eq v4, v12
    brif v13, block4, block5
block4:
    call f0()
    v14 = call f1(v0, v4)
    return v14
block5:
    v15 = iconst.i64 3
    v16 = ushr.i64 v4, v15
    v17 = icmp eq v16, v12
    brif v17, block8(v12), block6
block6:
    v18 = iconst.ptr 3
    jump block7(v12, v12)
block7(v19: i64, v20: i64):
    v21 = bitcast.ptr v20
    v22 = ishl.ptr v21, v18
    v23 = iadd.ptr v2, v22
    v24 = load.i64 [v23 + 0] align 8
    v25 = iadd.i64 v19, v24
    v26 = iadd.i64 v20, v6
    v27 = icmp eq v26, v16
    brif v27, block8(v25), block7(v25, v26)
block8(v28: i64):
    v29 = call f1(v28, v4)
    return v29
}}
"#
    );
    let module = parse_module(&text).expect("valid idiom opt module");
    verify_module(&module).expect("idiom opt module verifies");
    let fill_byte = (seed & 0xff) as u128;
    let calls = vec![
        ("fill_and_sum".to_string(), vec![0, fill_byte]),
        ("fill_and_sum".to_string(), vec![8, fill_byte]),
        ("fill_and_sum".to_string(), vec![24, fill_byte]),
        ("fill_and_sum".to_string(), vec![32, fill_byte]),
        ("fill_and_sum".to_string(), vec![72, fill_byte]),
    ];
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation("IdiomOptTrap", seed, "idiom opt stress trapped".to_string(), &module));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "idiom-opts", &module, &optimized, &calls, &expected)?;
    let entry = optimized.funcs[FuncId(2)].body.as_ref().expect("entry body");
    let mut saw_memset = false;
    let mut saw_vadd = false;
    let mut saw_call = false;
    for &block in &entry.layout {
        for &inst in &entry.blocks[block].insts {
            match entry.insts[inst] {
                InstData::Memset { .. } => saw_memset = true,
                InstData::Vector {
                    op: nanorust_ir::VectorOp::Add,
                    lanes: nanorust_ir::Lanes::I64x2,
                    ..
                } => saw_vadd = true,
                InstData::Call { .. } => saw_call = true,
                _ => {}
            }
        }
    }
    if !saw_memset || !saw_vadd || saw_call {
        return Err(violation(
            "IdiomOptMissingTransform",
            seed,
            format!("expected memset={saw_memset}, vadd={saw_vadd}, no_call={}", !saw_call),
            &optimized,
        ));
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub const TABLE_DISPATCH_MODULE: &str = r#"sig0 = c (i64, i64) -> (i64)
data d0 "table" local default align 8 const bytes "00000000000000000000000000000000" relocs [0: f0 + 0, 8: f1 + 0]
func f0 "op_stop" local default c (i64, i64) -> (i64) inline {
block0(v0: i64, v1: i64):
    return v0
}
func f1 "op_add" local default c (i64, i64) -> (i64) inline {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 3
    v3 = imul.i64 v1, v2
    v4 = iadd.i64 v0, v3
    return v4
}
func f2 "dispatch_inner" local default c (i64, i64, i64) -> (i64) inline_always cold {
block0(v0: i64, v1: i64, v2: i64):
    v3 = iconst.i64 2
    v4 = icmp ult v2, v3
    brif v4, block1, block2
block1:
    v5 = data_addr d0 + 0
    v6 = iconst.i64 3
    v7 = ishl.i64 v2, v6
    v8 = bitcast.ptr v7
    v9 = iadd.ptr v5, v8
    v10 = load.i64 [v9 + 0] align 1
    v11 = bitcast.ptr v10
    jump block3(v11)
block2:
    v12 = func_addr f0
    jump block3(v12)
block3(v13: ptr):
    v14 = func_addr f0
    v15 = select.ptr v13, v13, v14
    v16 = call sig0 v15(v0, v1)
    return v16
}
func f3 "dispatch_add" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    v3 = icmp eq v1, v2
    brif v3, block2, block1
block1:
    v4 = iconst.i64 1
    v5 = call f2(v0, v1, v4)
    return v5
block2:
    return v0
}
"#;

pub fn table_dispatch_module() -> String {
    const PAD_ROUNDS: usize = 100;
    let mut text = String::from(TABLE_DISPATCH_MODULE);
    text.push_str(
        "func f4 \"dispatch_add_large\" export default c (i64, i64) -> (i64) {\nblock0(v0: i64, v1: i64):\n    v2 = iconst.i64 0\n    v3 = icmp eq v1, v2\n    brif v3, block2, block1\nblock1:\n    v4 = iconst.i64 1\n    v5 = call f2(v0, v1, v4)\n    return v5\nblock2:\n    v6 = iconst.i64 7\n    v7 = iconst.i64 -7046029254386353131\n",
    );
    let mut last = 0;
    for round in 0..PAD_ROUNDS {
        let shifted = 8 + round * 3;
        text.push_str(&format!(
            "    v{shifted} = ushr.i64 v{last}, v6\n    v{} = bxor.i64 v{last}, v{shifted}\n    v{} = imul.i64 v{}, v7\n",
            shifted + 1,
            shifted + 2,
            shifted + 1
        ));
        last = shifted + 2;
    }
    text.push_str(&format!("    return v{last}\n}}\n"));
    text
}

fn check_table_dispatch_inline(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(&table_dispatch_module()).expect("valid table dispatch module");
    verify_module(&module).expect("table dispatch module verifies");
    let left = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let right = u128::from(seed ^ 0x5bd1_e995);
    let calls: Vec<(String, Vec<u128>)> = ["dispatch_add", "dispatch_add_large"]
        .iter()
        .flat_map(|name| {
            [vec![left, right], vec![left, 0], vec![right, 1]]
                .into_iter()
                .map(|args| (name.to_string(), args))
        })
        .collect();
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation(
            "TableDispatchTrap",
            seed,
            "table dispatch module trapped".to_string(),
            &module,
        ));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "table-dispatch", &module, &optimized, &calls, &expected)?;
    for name in ["dispatch_add", "dispatch_add_large"] {
        let entry = optimized
            .funcs
            .iter()
            .find(|function| function.name == name)
            .and_then(|function| function.body.as_ref())
            .expect("table dispatch caller keeps its body");
        let calls_left = entry
            .layout
            .iter()
            .flat_map(|&block| entry.blocks[block].insts.iter())
            .filter(|&&inst| matches!(entry.insts[inst], InstData::Call { .. } | InstData::Invoke { .. }))
            .count();
        let cold_blocks = entry.layout.iter().filter(|&&block| entry.blocks[block].cold).count();
        if calls_left != 0 || cold_blocks != 0 {
            return Err(violation(
                "TableDispatchNotInlined",
                seed,
                format!("{name} keeps {calls_left} calls and {cold_blocks} cold blocks"),
                &optimized,
            ));
        }
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub fn pruned_site_module() -> String {
    const SLOW_INSTS: usize = 60;
    let mut text = String::from(
        "func f0 \"push_like\" local default c (i64, i64) -> (i64) inline {\nblock0(v0: i64, v1: i64):\n    v2 = iconst.i64 8\n    v3 = icmp ule v0, v2\n    brif v3, block1, block2\nblock1:\n    v4 = iadd.i64 v1, v0\n    return v4\nblock2:\n    jump block3(v1, v0)\nblock3(v5: i64, v6: i64):\n    v7 = iconst.i64 -7046029254386353131\n    v8 = imul.i64 v5, v7\n    v9 = bxor.i64 v8, v6\n    v10 = iconst.i64 1\n    v11 = isub.i64 v6, v10\n    brif v11, block3(v9, v11), block4(v9)\nblock4(v12: i64):\n",
    );
    for step in 0..SLOW_INSTS {
        let op = ["iadd", "bxor", "imul"][step % 3];
        text.push_str(&format!("    v{} = {op}.i64 v{}, v0\n", 13 + step, 12 + step));
    }
    text.push_str(&format!("    return v{}\n}}\n", 12 + SLOW_INSTS));
    for site in 1..=9 {
        text.push_str(&format!(
            "func f{site} \"site_{site}\" export default c (i64, i64) -> (i64) {{\nblock0(v0: i64, v1: i64):\n    jump block1(v0, v1)\nblock1(v2: i64, v3: i64):\n    v4 = iconst.i64 {site}\n    v5 = call f0(v4, v2)\n    v6 = iconst.i64 1\n    v7 = isub.i64 v3, v6\n    brif v7, block1(v5, v7), block2(v5)\nblock2(v8: i64):\n    return v8\n}}\n"
        ));
    }
    text
}

fn check_pruned_site_inline(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(&pruned_site_module()).expect("valid pruned site module");
    verify_module(&module).expect("pruned site module verifies");
    let input = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let calls: Vec<(String, Vec<u128>)> = (1..=9u128)
        .map(|site| (format!("site_{site}"), vec![input ^ site, 1 + site % 3]))
        .collect();
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation("PrunedSiteTrap", seed, "pruned site module trapped".to_string(), &module));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "pruned-site", &module, &optimized, &calls, &expected)?;
    let kept: Vec<String> = (1..=8)
        .map(|site| format!("site_{site}"))
        .filter(|name| {
            let body = optimized
                .funcs
                .iter()
                .find(|function| &function.name == name)
                .and_then(|function| function.body.as_ref())
                .expect("pruned site caller keeps its body");
            body.layout
                .iter()
                .flat_map(|&block| body.blocks[block].insts.iter())
                .any(|&inst| matches!(body.insts[inst], InstData::Call { .. } | InstData::Invoke { .. }))
        })
        .collect();
    if !kept.is_empty() {
        return Err(violation(
            "PrunedSiteNotInlined",
            seed,
            format!("{} keep their calls to push_like", kept.join(", ")),
            &optimized,
        ));
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub const MEMCMP_BRANCH_MODULE: &str = r#"func f0 "memcmp" import default c (ptr, ptr, ptr) -> (i32)
data d0 "zero_words" local default align 8 const bytes "00000000000000000000000000000000000000000000000000000000000000000000000000000000"
func f1 "words_are_nonzero" export default c (i64, i64, i64, i64, i64) -> (i64) {
    ss0 = slot 40 align 8
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64):
    v5 = stack_addr ss0 + 0
    store v0, [v5 + 0] align 8
    store v1, [v5 + 8] align 8
    store v2, [v5 + 16] align 8
    store v3, [v5 + 24] align 8
    store v4, [v5 + 32] align 8
    v6 = data_addr d0 + 0
    v7 = iconst.ptr 40
    v8 = call f0(v5, v6, v7)
    brif v8, block1, block2
block1:
    v9 = iconst.i64 1
    return v9
block2:
    v10 = iconst.i64 0
    return v10
}
"#;

fn check_memcmp_branch(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(MEMCMP_BRANCH_MODULE).expect("valid memcmp branch module");
    verify_module(&module).expect("memcmp branch module verifies");
    let limb = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let calls = vec![
        ("words_are_nonzero".to_string(), vec![0, 0, 0, 0, 0]),
        ("words_are_nonzero".to_string(), vec![limb, 0, 0, 0, 0]),
        ("words_are_nonzero".to_string(), vec![0, 0, 0, 0, limb]),
        ("words_are_nonzero".to_string(), vec![limb, limb, limb, limb, limb]),
    ];
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation(
            "MemcmpBranchTrap",
            seed,
            "memcmp branch module trapped".to_string(),
            &module,
        ));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "memcmp-branch", &module, &optimized, &calls, &expected)?;
    let entry = optimized
        .funcs
        .iter()
        .find(|function| function.name == "words_are_nonzero")
        .and_then(|function| function.body.as_ref())
        .expect("words_are_nonzero keeps its body");
    let calls_left = entry
        .layout
        .iter()
        .flat_map(|&block| entry.blocks[block].insts.iter())
        .filter(|&&inst| matches!(entry.insts[inst], InstData::Call { .. } | InstData::Invoke { .. }))
        .count();
    if calls_left != 0 {
        return Err(violation(
            "MemcmpBranchNotExpanded",
            seed,
            format!("words_are_nonzero keeps {calls_left} memcmp calls"),
            &optimized,
        ));
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub const EDGE_SELECT_MODULE: &str = r#"func f0 "gas_check" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 3
    v2 = icmp ult v0, v1
    v3 = iconst.i64 32
    v4 = iconst.i64 0
    v5 = select.i64 v2, v3, v4
    v6 = icmp uge v0, v1
    brif v6, block1, block2(v5)
block1:
    v7 = isub.i64 v0, v1
    jump block2(v7)
block2(v8: i64):
    return v8
}
func f1 "gas_check_long" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 3
    v2 = icmp ult v0, v1
    v3 = iconst.i64 32
    v4 = iconst.i64 0
    v5 = select.i64 v2, v3, v4
    v6 = icmp uge v0, v1
    brif v6, block1, block2(v5)
block1:
    v7 = isub.i64 v0, v1
    v8 = imul.i64 v7, v0
    v9 = bxor.i64 v8, v0
    v10 = iadd.i64 v9, v0
    v11 = imul.i64 v10, v0
    v12 = bxor.i64 v11, v0
    v13 = iadd.i64 v12, v0
    v14 = imul.i64 v13, v0
    v15 = bxor.i64 v14, v0
    v16 = iadd.i64 v15, v0
    v17 = imul.i64 v16, v0
    v18 = bxor.i64 v17, v0
    v19 = iadd.i64 v18, v0
    jump block2(v19)
block2(v20: i64):
    return v20
}
"#;

fn check_edge_decided_select(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(EDGE_SELECT_MODULE).expect("valid edge select module");
    verify_module(&module).expect("edge select module verifies");
    let inputs = [0, 3, u128::from(seed % 6), u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15))];
    let calls: Vec<(String, Vec<u128>)> = ["gas_check", "gas_check_long"]
        .iter()
        .flat_map(|name| inputs.iter().map(|&input| (name.to_string(), vec![input])))
        .collect();
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation("EdgeSelectTrap", seed, "edge select module trapped".to_string(), &module));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "edge-select", &module, &optimized, &calls, &expected)?;
    for name in ["gas_check", "gas_check_long"] {
        let entry = optimized
            .funcs
            .iter()
            .find(|function| function.name == name)
            .and_then(|function| function.body.as_ref())
            .expect("edge select function keeps its body");
        let compares = entry
            .layout
            .iter()
            .flat_map(|&block| entry.blocks[block].insts.iter())
            .filter(|&&inst| matches!(entry.insts[inst], InstData::Icmp { .. }))
            .count();
        if compares != 1 {
            return Err(violation(
                "EdgeSelectKept",
                seed,
                format!("{name} keeps {compares} compares, the select its branch decides was not folded"),
                &optimized,
            ));
        }
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub const PACKED_CURSOR_MODULE: &str = r#"func f0 "advance" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i32 11
    v2 = ushr.i64 v0, v1
    v3 = bitcast.ptr v2
    v4 = iconst.ptr 2
    v5 = iadd.ptr v3, v4
    brif v5, block1, block2
block1:
    v6 = bitcast.i64 v5
    v7 = isub.i64 v6, v2
    v8 = ishl.i64 v7, v1
    v9 = iadd.i64 v0, v8
    return v9
block2:
    v10 = iconst.i64 2047
    v11 = band.i64 v0, v10
    return v11
}
func f1 "advance_wrapping" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = bitcast.ptr v0
    v2 = iconst.ptr 2
    v3 = iadd.ptr v1, v2
    brif v3, block1, block2
block1:
    v4 = bitcast.i64 v3
    v5 = isub.i64 v4, v0
    return v5
block2:
    v6 = iconst.i64 7
    return v6
}
func f2 "advance_select" export default c (i64, i64) -> (i64) {
block0(v0: i64, v11: i64):
    v12 = iconst.i64 3
    v13 = icmp uge v11, v12
    brif v13, block1, block2
block1:
    v1 = iconst.i32 11
    v2 = ushr.i64 v0, v1
    v3 = bitcast.ptr v2
    v4 = iconst.ptr 2
    v5 = iadd.ptr v3, v4
    v6 = iconst.i64 4097
    v7 = iadd.i64 v0, v6
    v8 = iconst.i64 2047
    v9 = band.i64 v0, v8
    v10 = select.i64 v5, v7, v9
    return v10
block2:
    return v11
}
"#;

fn check_packed_cursor(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(PACKED_CURSOR_MODULE).expect("valid packed cursor module");
    verify_module(&module).expect("packed cursor module verifies");
    let inputs = [
        0,
        2047,
        u128::from(u64::MAX - 1),
        u128::from(u64::MAX),
        u128::from(seed),
        u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)),
    ];
    let calls: Vec<(String, Vec<u128>)> = ["advance", "advance_wrapping"]
        .iter()
        .flat_map(|name| inputs.iter().map(|&input| (name.to_string(), vec![input])))
        .chain(inputs.iter().map(|&input| ("advance_select".to_string(), vec![input, input % 7])))
        .collect();
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation(
            "PackedCursorTrap",
            seed,
            "packed cursor module trapped".to_string(),
            &module,
        ));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "packed-cursor", &module, &optimized, &calls, &expected)?;
    for (name, select_form) in [("advance", false), ("advance_select", true)] {
        let entry = optimized
            .funcs
            .iter()
            .find(|function| function.name == name)
            .and_then(|function| function.body.as_ref())
            .expect("packed cursor function keeps its body");
        let insts: Vec<&InstData> = entry
            .layout
            .iter()
            .flat_map(|&block| entry.blocks[block].insts.iter())
            .map(|&inst| &entry.insts[inst])
            .collect();
        if insts.iter().any(|data| match data {
            InstData::Select { .. } => select_form,
            InstData::Brif { .. } => !select_form,
            _ => false,
        }) {
            return Err(violation(
                "PackedCursorNullCheck",
                seed,
                format!("{name} keeps the null check of a pointer whose range excludes zero"),
                &optimized,
            ));
        }
        if insts.iter().any(|data| matches!(data, InstData::Binary { op: BinaryOp::Isub, .. })) {
            return Err(violation(
                "PackedCursorDelta",
                seed,
                format!("{name} keeps the difference of a pointer and the integer it was cast from"),
                &optimized,
            ));
        }
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub const HASH_LOOP_MODULE: &str = r#"data d0 "hash_seed" local default align 8 const bytes "157c4a7fb979379e"
func f0 "hash_key" local default c (i64, i64, i64, i64, i64) -> (i64) {
    ss0 = slot 32 align 8
block0(v5: i64, v200: i64, v201: i64, v202: i64, v203: i64):
    v1 = stack_addr ss0 + 0
    store v200, [v1 + 0] align 8
    store v201, [v1 + 8] align 8
    store v202, [v1 + 16] align 8
    store v203, [v1 + 24] align 8
    v2 = iconst.i32 64
    v3 = iconst.i128 0
    v4 = iconst.i8 0
    v6 = data_addr d0 + 0
    v7 = iconst.i64 4
    v8 = iconst.i64 8
    v9 = iconst.i64 32
    v10 = iconst.i64 2
    v11 = iconst.ptr 8
    v12 = iconst.i64 -8
    v13 = iconst.i8 64
    v14 = iconst.i64 64
    v15 = iconst.i64 128
    v16 = iconst.ptr 4
    v17 = iconst.i64 -4
    v18 = iconst.i8 32
    v19 = iconst.ptr 2
    v20 = iconst.i64 -2
    v21 = iconst.i8 16
    v22 = iconst.i64 16
    v23 = iconst.i8 8
    jump block1(v1, v9, v3, v5, v4)
block1(v24: ptr, v25: i64, v26: i128, v27: i64, v28: i8):
    v29 = icmp uge v25, v8
    brif v29, block4, block7
block2(v30: ptr, v31: i64, v32: i128, v33: i64, v34: i8):
    v35 = icmp uge v31, v10
    brif v35, block11, block3(v30, v31, v32, v33, v34)
block3(v36: ptr, v37: i64, v38: i128, v39: i64, v40: i8):
    brif v37, block14, block17(v38, v39, v40)
block4:
    v41 = iadd.ptr v24, v11
    v42 = iadd.i64 v25, v12
    v43 = load.i64 [v24 + 0] align 1
    v44 = zext.i64 v28
    v45 = iadd.i64 v44, v14
    v46 = icmp ugt v45, v15
    brif v46, block5, block6
block5:
    v47 = trunc.i64 v26
    v48 = ushr.i128 v26, v2
    v49 = trunc.i64 v48
    v50 = bxor.i64 v47, v27
    v51 = load.i64 [v6 + 0] align 8
    v52 = bxor.i64 v49, v51
    v53 = zext.i128 v50
    v54 = zext.i128 v52
    v55 = imul.i128 v53, v54
    v56 = trunc.i64 v55
    v57 = ushr.i128 v55, v2
    v58 = trunc.i64 v57
    v59 = bxor.i64 v56, v58
    v60 = zext.i128 v43
    jump block1(v41, v42, v60, v59, v13)
block6:
    v61 = zext.i128 v43
    v62 = ishl.i128 v61, v28
    v63 = bor.i128 v62, v26
    v64 = iadd.i8 v28, v13
    jump block1(v41, v42, v63, v27, v64)
block7:
    v65 = icmp uge v25, v7
    brif v65, block8, block2(v24, v25, v26, v27, v28)
block8:
    v66 = iadd.ptr v24, v16
    v67 = iadd.i64 v25, v17
    v68 = load.i32 [v24 + 0] align 1
    v69 = zext.i64 v28
    v70 = iadd.i64 v69, v9
    v71 = icmp ugt v70, v15
    brif v71, block9, block10
block9:
    v72 = trunc.i64 v26
    v73 = ushr.i128 v26, v2
    v74 = trunc.i64 v73
    v75 = bxor.i64 v72, v27
    v76 = load.i64 [v6 + 0] align 8
    v77 = bxor.i64 v74, v76
    v78 = zext.i128 v75
    v79 = zext.i128 v77
    v80 = imul.i128 v78, v79
    v81 = trunc.i64 v80
    v82 = ushr.i128 v80, v2
    v83 = trunc.i64 v82
    v84 = bxor.i64 v81, v83
    v85 = zext.i128 v68
    jump block2(v66, v67, v85, v84, v18)
block10:
    v86 = zext.i128 v68
    v87 = ishl.i128 v86, v28
    v88 = bor.i128 v87, v26
    v89 = iadd.i8 v28, v18
    jump block2(v66, v67, v88, v27, v89)
block11:
    v90 = iadd.ptr v30, v19
    v91 = iadd.i64 v31, v20
    v92 = load.i16 [v30 + 0] align 1
    v93 = zext.i64 v34
    v94 = iadd.i64 v93, v22
    v95 = icmp ugt v94, v15
    brif v95, block12, block13
block12:
    v96 = trunc.i64 v32
    v97 = ushr.i128 v32, v2
    v98 = trunc.i64 v97
    v99 = bxor.i64 v96, v33
    v100 = load.i64 [v6 + 0] align 8
    v101 = bxor.i64 v98, v100
    v102 = zext.i128 v99
    v103 = zext.i128 v101
    v104 = imul.i128 v102, v103
    v105 = trunc.i64 v104
    v106 = ushr.i128 v104, v2
    v107 = trunc.i64 v106
    v108 = bxor.i64 v105, v107
    v109 = zext.i128 v92
    jump block3(v90, v91, v109, v108, v21)
block13:
    v110 = zext.i128 v92
    v111 = ishl.i128 v110, v34
    v112 = bor.i128 v111, v32
    v113 = iadd.i8 v34, v21
    jump block3(v90, v91, v112, v33, v113)
block14:
    v114 = load.i8 [v36 + 0] align 1
    v115 = zext.i64 v40
    v116 = iadd.i64 v115, v8
    v117 = icmp ugt v116, v15
    brif v117, block15, block16
block15:
    v118 = trunc.i64 v38
    v119 = ushr.i128 v38, v2
    v120 = trunc.i64 v119
    v121 = bxor.i64 v118, v39
    v122 = load.i64 [v6 + 0] align 8
    v123 = bxor.i64 v120, v122
    v124 = zext.i128 v121
    v125 = zext.i128 v123
    v126 = imul.i128 v124, v125
    v127 = trunc.i64 v126
    v128 = ushr.i128 v126, v2
    v129 = trunc.i64 v128
    v130 = bxor.i64 v127, v129
    v131 = zext.i128 v114
    jump block17(v131, v130, v23)
block16:
    v132 = zext.i128 v114
    v133 = ishl.i128 v132, v40
    v134 = bor.i128 v133, v38
    v135 = iadd.i8 v40, v23
    jump block17(v134, v39, v135)
block17(v136: i128, v137: i64, v138: i8):
    brif v138, block18, block19(v137)
block18:
    v139 = trunc.i64 v136
    v140 = ushr.i128 v136, v2
    v141 = trunc.i64 v140
    v142 = bxor.i64 v139, v137
    v143 = load.i64 [v6 + 0] align 8
    v144 = bxor.i64 v141, v143
    v145 = zext.i128 v142
    v146 = zext.i128 v144
    v147 = imul.i128 v145, v146
    v148 = trunc.i64 v147
    v149 = ushr.i128 v147, v2
    v150 = trunc.i64 v149
    v151 = bxor.i64 v148, v150
    jump block19(v151)
block19(v152: i64):
    return v152
}
func f1 "site_1" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 1
    v5 = call f0(v4, v0, v1, v2, v3)
    return v5
}
func f2 "site_2" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 2
    v5 = call f0(v4, v0, v1, v2, v3)
    return v5
}
func f3 "site_3" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 3
    v5 = call f0(v4, v0, v1, v2, v3)
    return v5
}
func f4 "site_4" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 4
    v5 = call f0(v4, v0, v1, v2, v3)
    return v5
}
func f5 "site_5" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 5
    v5 = call f0(v4, v0, v1, v2, v3)
    return v5
}
func f6 "site_6" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 6
    v5 = call f0(v4, v0, v1, v2, v3)
    return v5
}
func f7 "site_7" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 7
    v5 = call f0(v4, v0, v1, v2, v3)
    return v5
}
func f8 "site_8" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 8
    v5 = call f0(v4, v0, v1, v2, v3)
    return v5
}
func f9 "site_9" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 9
    v5 = call f0(v4, v0, v1, v2, v3)
    return v5
}
"#;

fn check_hash_loop_inline(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(HASH_LOOP_MODULE).expect("valid hash loop module");
    verify_module(&module).expect("hash loop module verifies");
    let key = [
        u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)),
        u128::from(seed ^ 0x5bd1_e995),
        u128::from(u64::MAX - seed),
        u128::from(seed.rotate_left(17)),
    ];
    let calls: Vec<(String, Vec<u128>)> = (1..=9u128)
        .map(|site| (format!("site_{site}"), vec![key[0] ^ site, key[1], key[2], key[3]]))
        .collect();
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation("HashLoopTrap", seed, "hash loop module trapped".to_string(), &module));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "hash-loop", &module, &optimized, &calls, &expected)?;
    let kept: Vec<String> = (1..=9)
        .map(|site| format!("site_{site}"))
        .filter(|name| {
            let body = optimized
                .funcs
                .iter()
                .find(|function| &function.name == name)
                .and_then(|function| function.body.as_ref())
                .expect("hash loop caller keeps its body");
            body.layout
                .iter()
                .flat_map(|&block| body.blocks[block].insts.iter())
                .any(|&inst| matches!(body.insts[inst], InstData::Call { .. } | InstData::Invoke { .. }))
        })
        .collect();
    if !kept.is_empty() {
        return Err(violation(
            "HashLoopNotInlined",
            seed,
            format!("{} keep their calls to hash_key", kept.join(", ")),
            &optimized,
        ));
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub const CHUNK_SITE_LOOPS: &str = r#"func f10 "escaping_side_exit" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = iconst.i64 4
    v6 = icmp eq v3, v5
    brif v6, block4, block2
block2:
    v7 = band.i64 v4, v1
    brif v7, block4, block3
block3:
    v8 = iconst.i64 1
    v9 = iadd.i64 v3, v8
    v10 = imul.i64 v4, v0
    jump block1(v9, v10)
block4:
    return v4
}
func f11 "relative_ult" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 32
    v2 = iadd.i64 v0, v1
    v3 = iconst.i64 0
    jump block1(v0, v3)
block1(v4: i64, v5: i64):
    v6 = icmp ult v4, v2
    brif v6, block2, block3
block2:
    v7 = iconst.i64 8
    v8 = iadd.i64 v4, v7
    v9 = iconst.i64 1
    v10 = iadd.i64 v5, v9
    jump block1(v8, v10)
block3:
    return v5
}
func f12 "base_offset_eq" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 5
    v2 = iadd.i64 v0, v1
    v3 = iconst.i64 13
    v4 = iadd.i64 v0, v3
    v5 = icmp eq v2, v4
    v6 = zext.i64 v5
    v7 = iconst.i64 16
    v8 = iadd.i64 v2, v7
    v9 = iconst.i64 21
    v10 = iadd.i64 v0, v9
    v11 = icmp eq v8, v10
    v12 = zext.i64 v11
    v13 = iconst.i64 2
    v14 = imul.i64 v12, v13
    v15 = iadd.i64 v6, v14
    return v15
}
"#;

pub const CHUNK_SITE_LENGTHS: [u32; 8] = [8, 16, 24, 32, 8, 16, 24, 32];

pub fn chunk_site_module() -> String {
    const SLOW_INSTS: usize = 100;
    let mut text = String::from(
        "func f0 \"push_chunks\" local default c (ptr, ptr, i64) -> (i64) inline {\nblock0(v0: ptr, v1: ptr, v2: i64):\n    v3 = iconst.i64 3\n    v4 = ushr.i64 v2, v3\n    v5 = ishl.i64 v4, v3\n    v6 = bitcast.ptr v5\n    v7 = iadd.ptr v1, v6\n    v8 = bitcast.i64 v1\n    v9 = iconst.i64 0\n    jump block1(v8, v9)\nblock1(v10: i64, v11: i64):\n    v12 = bitcast.ptr v10\n    v13 = icmp eq v7, v12\n    brif v13, block4, block2\nblock2:\n    v14 = iconst.ptr 8\n    v15 = iadd.ptr v12, v14\n    v16 = bitcast.i64 v15\n    brif v10, block3, block4\nblock3:\n    v17 = load.i64 [v12 + 0] align 1\n    v18 = bswap.i64 v17\n    v19 = bitcast.ptr v11\n    v20 = iadd.ptr v0, v19\n    store v18, [v20 + 0] align 8\n    v21 = iconst.i64 8\n    v22 = iadd.i64 v11, v21\n    jump block1(v16, v22)\nblock4:\n    v23 = isub.i64 v2, v5\n    brif v23, block5, block6(v4)\nblock5:\n",
    );
    for step in 0..SLOW_INSTS {
        let op = ["iadd", "bxor", "imul"][step % 3];
        text.push_str(&format!("    v{} = {op}.i64 v{}, v2\n", 24 + step, 23 + step));
    }
    text.push_str(&format!(
        "    jump block6(v{})\nblock6(v{}: i64):\n    return v{}\n}}\n",
        23 + SLOW_INSTS,
        24 + SLOW_INSTS,
        24 + SLOW_INSTS
    ));
    for (index, length) in CHUNK_SITE_LENGTHS.iter().enumerate() {
        let site = index + 1;
        text.push_str(&format!(
            "func f{site} \"site_{site}\" export default c (i64) -> (i64) {{\n    ss0 = slot 32 align 8\n    ss1 = slot 32 align 8\nblock0(v0: i64):\n    v1 = stack_addr ss0 + 0\n    v2 = stack_addr ss1 + 0\n    v3 = iconst.i64 -7046029254386353131\n    v4 = imul.i64 v0, v3\n    store v0, [v1 + 0] align 8\n    store v4, [v1 + 8] align 8\n    store v0, [v1 + 16] align 8\n    store v4, [v1 + 24] align 8\n    v5 = iconst.i64 0\n    store v5, [v2 + 0] align 8\n    store v5, [v2 + 8] align 8\n    store v5, [v2 + 16] align 8\n    store v5, [v2 + 24] align 8\n    v6 = iconst.i64 {length}\n    v7 = call f0(v2, v1, v6)\n    v8 = load.i64 [v2 + 0] align 8\n    v9 = load.i64 [v2 + 8] align 8\n    v10 = load.i64 [v2 + 16] align 8\n    v11 = load.i64 [v2 + 24] align 8\n    v12 = bxor.i64 v8, v9\n    v13 = bxor.i64 v10, v11\n    v14 = iadd.i64 v12, v13\n    v15 = iadd.i64 v14, v7\n    return v15\n}}\n"
        ));
    }
    text.push_str(&format!(
        "func f{} \"site_var\" export default c (i64) -> (i64) {{\n    ss0 = slot 32 align 8\n    ss1 = slot 32 align 8\nblock0(v0: i64):\n    v1 = stack_addr ss0 + 0\n    v2 = stack_addr ss1 + 0\n    store v0, [v1 + 0] align 8\n    store v0, [v1 + 8] align 8\n    store v0, [v1 + 16] align 8\n    store v0, [v1 + 24] align 8\n    v3 = iconst.i64 31\n    v4 = band.i64 v0, v3\n    v5 = call f0(v2, v1, v4)\n    v6 = load.i64 [v2 + 0] align 8\n    v7 = iadd.i64 v6, v5\n    return v7\n}}\n",
        CHUNK_SITE_LENGTHS.len() + 1
    ));
    text.push_str(CHUNK_SITE_LOOPS);
    text
}

fn check_chunk_site_inline(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(&chunk_site_module()).expect("valid chunk site module");
    verify_module(&module).expect("chunk site module verifies");
    let input = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let mut calls: Vec<(String, Vec<u128>)> = (1..=8u128).map(|site| (format!("site_{site}"), vec![input ^ site])).collect();
    calls.push(("site_var".to_string(), vec![input]));
    calls.push(("escaping_side_exit".to_string(), vec![input | 1, 1 << (seed % 64)]));
    calls.push(("relative_ult".to_string(), vec![u128::from(u64::MAX - 15)]));
    calls.push(("relative_ult".to_string(), vec![input & 0xffff]));
    calls.push(("base_offset_eq".to_string(), vec![input]));
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation("ChunkSiteTrap", seed, "chunk site module trapped".to_string(), &module));
    }
    for (name, pass) in [("chunk-site-unroll", Pass::Unroll), ("chunk-site-fold", Pass::Fold)] {
        let mut single = module.clone();
        nanorust_opt::run_pass(&mut single, pass);
        compare(seed, name, &module, &single, &calls, &expected)?;
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "chunk-site", &module, &optimized, &calls, &expected)?;
    let mut kept = Vec::new();
    for (index, &length) in CHUNK_SITE_LENGTHS.iter().enumerate() {
        let name = format!("site_{}", index + 1);
        let body = optimized
            .funcs
            .iter()
            .find(|function| function.name == name)
            .and_then(|function| function.body.as_ref())
            .expect("chunk site caller keeps its body");
        let insts: Vec<&InstData> = body
            .layout
            .iter()
            .flat_map(|&block| body.blocks[block].insts.iter())
            .map(|&inst| &body.insts[inst])
            .collect();
        let calls = insts
            .iter()
            .filter(|data| matches!(data, InstData::Call { .. } | InstData::Invoke { .. }))
            .count();
        let selects = if length == 8 {
            insts.iter().filter(|data| matches!(data, InstData::Select { .. })).count()
        } else {
            0
        };
        if calls != 0 || selects != 0 {
            kept.push(format!("{name} keeps {calls} calls and {selects} selects"));
        }
    }
    if !kept.is_empty() {
        return Err(violation("ChunkSiteNotInlined", seed, kept.join(", "), &optimized));
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub const DEAD_EDGE_MODULE: &str = r#"func f0 "die" local default c () -> () {
block0:
    trap
}
func f1 "pick_call" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 10
    v2 = icmp ult v0, v1
    brif v2, block1, block2
block1:
    return v0
block2:
    call f0()
    unreachable
}
func f2 "pick_trap" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 10
    v2 = icmp ult v0, v1
    brif v2, block1, block2
block1:
    return v0
block2:
    trap
}
func f3 "pick_dead" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 10
    v2 = icmp ult v0, v1
    brif v2, block1, block2
block1:
    v3 = iconst.i64 3
    v4 = imul.i64 v0, v3
    return v4
block2:
    unreachable
}
"#;

pub const CONST_LANE_MODULE: &str = r#"func f0 "low_after_insert" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 7
    v2 = splat.i64x2 v1
    v3 = iconst.i64 9
    v4 = insert_lane.i64x2 v2, v3, 1
    v5 = extract_lane.i64x2 v4, 0
    v6 = iadd.i64 v0, v5
    return v6
}
func f1 "splat_lane" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i8 18
    v2 = splat.i8x16 v1
    v3 = iconst.i8 52
    v4 = insert_lane.i8x16 v2, v3, 5
    v5 = extract_lane.i32x4 v4, 1
    v6 = zext.i64 v5
    v7 = bxor.i64 v0, v6
    return v7
}
"#;

fn check_const_lane_fold(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(CONST_LANE_MODULE).expect("valid const lane module");
    verify_module(&module).expect("const lane module verifies");
    let inputs = [0, 1, u128::from(seed), u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15))];
    let calls: Vec<(String, Vec<u128>)> = ["low_after_insert", "splat_lane"]
        .iter()
        .flat_map(|name| inputs.iter().map(|&input| (name.to_string(), vec![input])))
        .collect();
    let expected = interpret(&module, &calls);
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "const-lane", &module, &optimized, &calls, &expected)?;
    for function in &optimized.funcs {
        let Some(body) = &function.body else { continue };
        let lanes = body
            .layout
            .iter()
            .flat_map(|&block| body.blocks[block].insts.iter())
            .filter(|&&inst| {
                matches!(
                    body.insts[inst],
                    InstData::Splat { .. } | InstData::InsertLane { .. } | InstData::ExtractLane { .. }
                )
            })
            .count();
        if lanes != 0 {
            return Err(violation(
                "ConstLaneKept",
                seed,
                format!("{} keeps {lanes} lane operations on constants", function.name),
                &optimized,
            ));
        }
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

fn check_dead_edge_fold(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(DEAD_EDGE_MODULE).expect("valid dead edge module");
    verify_module(&module).expect("dead edge module verifies");
    let inputs = [3, 20, u128::from(seed % 20), u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15))];
    let calls: Vec<(String, Vec<u128>)> = ["pick_call", "pick_trap"]
        .iter()
        .flat_map(|name| inputs.iter().map(|&input| (name.to_string(), vec![input])))
        .chain([3, u128::from(seed % 10)].map(|input| ("pick_dead".to_string(), vec![input])))
        .collect();
    let expected = interpret(&module, &calls);
    if expected.iter().filter(|call| call.result.is_err()).count() < 2 {
        return Err(violation(
            "DeadEdgeNoTrap",
            seed,
            "dead edge module did not reach its trapping paths".to_string(),
            &module,
        ));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "dead-edge", &module, &optimized, &calls, &expected)?;
    let entry = optimized
        .funcs
        .iter()
        .find(|function| function.name == "pick_dead")
        .and_then(|function| function.body.as_ref())
        .expect("pick_dead keeps its body");
    let branches = entry
        .layout
        .iter()
        .flat_map(|&block| entry.blocks[block].insts.iter())
        .filter(|&&inst| matches!(entry.insts[inst], InstData::Brif { .. }))
        .count();
    if branches != 0 {
        return Err(violation(
            "DeadEdgeKept",
            seed,
            format!("pick_dead keeps {branches} branches, its edge to unreachable was not folded"),
            &optimized,
        ));
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

fn lpt_parallel_module(seed: u64) -> Module {
    let mut text = String::new();
    for idx in 0..LPT_FUNCTIONS_COUNT {
        let k = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(idx as u64 * 131)) & 0x7fff) as i64 + 5;
        let rounds = (idx + 1) * 3;
        let _ = std::fmt::Write::write_fmt(
            &mut text,
            format_args!(
                r#"func f{idx} "lpt_fn_{idx}" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 {k}
    v3 = iconst.i64 0
    v4 = iconst.i64 {rounds}
    jump block1(v3, v0, v1, v2)
block1(v5: i64, v6: i64, v7: i64, v8: i64):
    v9 = icmp slt v5, v4
    brif v9, block2, block3
block2:
    v10 = iadd.i64 v6, v7
    v11 = bxor.i64 v10, v8
    v12 = imul.i64 v11, v2
    v13 = iadd.i64 v12, v5
    v14 = iconst.i64 1
    v15 = iadd.i64 v5, v14
    jump block1(v15, v7, v13, v11)
block3:
    v16 = iadd.i64 v6, v7
    v17 = bxor.i64 v16, v8
    return v17
}}
"#
            ),
        );
    }
    let module = parse_module(&text).expect("valid LPT parallel stress module");
    verify_module(&module).expect("LPT parallel stress module verifies");
    module
}

fn plant_opt_parallel_order_drift(module: &mut Module) {
    if module.funcs.len() >= 2 {
        module.funcs.raw.swap(0, 1);
    }
}

fn verify_lpt_module_pair(seed: u64, label: &str, module: &Module, require_object: bool) -> Result<(), Violation> {
    let mut opt1 = module.clone();
    nanorust_opt::optimize_threads(&mut opt1, 1);
    let mut opt4 = module.clone();
    nanorust_opt::optimize_threads(&mut opt4, PARALLEL_THREADS);
    if nanorust_sim_core::armed(Canary::OptParallelOrderDrift) {
        plant_opt_parallel_order_drift(&mut opt4);
    }
    let ir1 = encode_module(&opt1);
    let ir4 = encode_module(&opt4);
    if opt1 != opt4 || ir1 != ir4 {
        return Err(violation(
            "OptParallelOrderDrift",
            seed,
            format!(
                "{label}: 1-thread IR ({}B) != {PARALLEL_THREADS}-thread IR ({}B)",
                ir1.len(),
                ir4.len()
            ),
            &opt4,
        ));
    }
    let empty = std::collections::BTreeMap::new();
    let o1 = nanorust_backend::compile_module_threads(
        &opt1,
        nanorust_backend::Target::X86_64Linux,
        nanorust_backend::OptLevel::Speed,
        &empty,
        1,
    );
    let o4 = nanorust_backend::compile_module_threads(
        &opt4,
        nanorust_backend::Target::X86_64Linux,
        nanorust_backend::OptLevel::Speed,
        &empty,
        PARALLEL_THREADS,
    );
    match (o1, o4) {
        (Ok(b1), Ok(b4)) => {
            if b1 != b4 {
                return Err(violation(
                    "OptParallelObjectDrift",
                    seed,
                    format!(
                        "{label}: 1-thread obj ({}B) != {PARALLEL_THREADS}-thread obj ({}B)",
                        b1.len(),
                        b4.len()
                    ),
                    &opt4,
                ));
            }
        }
        (Err(nanorust_backend::BackendError::Unsupported { .. }), Err(nanorust_backend::BackendError::Unsupported { .. }))
            if !require_object => {}
        (r1, r4) => {
            return Err(violation(
                "OptParallelCodegenError",
                seed,
                format!("{label}: 1-thread={:?} {PARALLEL_THREADS}-thread={:?}", r1.err(), r4.err()),
                &opt4,
            ));
        }
    }
    Ok(())
}

fn check_lpt_parallel_determinism(seed: u64, module: &Module, stats: &mut Stats) -> Result<(), Violation> {
    verify_lpt_module_pair(seed, "generated", module, false)?;
    let stress = lpt_parallel_module(seed);
    verify_lpt_module_pair(seed, "lpt-stress", &stress, true)?;
    stats.ir_modules += 1;
    Ok(())
}

pub const BYTE_LOOP_MODULE: &str = r#"func f0 "all_zero_24" export default c (ptr noalias(24)) -> (i8) {
block0(v0: ptr):
    v1 = iconst.ptr 24
    v2 = iconst.ptr 1
    v3 = iadd.ptr v0, v1
    v4 = iconst.i8 1
    v5 = iconst.i8 0
    jump block1(v0)
block1(v6: ptr):
    v7 = icmp eq v3, v6
    brif v7, block3(v4), block2
block2:
    v8 = iadd.ptr v6, v2
    v9 = load.i8 [v6 + 0] align 1
    brif v9, block3(v5), block1(v8)
block3(v10: i8):
    return v10
}
"#;

fn check_byte_loop_before_unroll(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(BYTE_LOOP_MODULE).expect("valid byte loop module");
    verify_module(&module).expect("byte loop module verifies");
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    verify_module(&optimized).map_err(|error| violation("ByteLoopVerify", seed, error.to_string(), &optimized))?;
    let body = optimized
        .funcs
        .iter()
        .find(|function| function.name == "all_zero_24")
        .and_then(|function| function.body.as_ref())
        .expect("all_zero_24 keeps its body");
    let byte_loads = body
        .layout
        .iter()
        .flat_map(|&block| body.blocks[block].insts.iter())
        .filter(|&&inst| matches!(body.insts[inst], InstData::Load { ty: Type::I8, .. }))
        .count();
    if byte_loads != 0 {
        return Err(violation(
            "ByteLoopUnrolledBeforeWidening",
            seed,
            format!("all_zero_24 keeps {byte_loads} byte loads"),
            &optimized,
        ));
    }
    stats.ir_modules += 1;
    Ok(())
}

pub const SROA_FLOAT_WORD_MODULE: &str = r#"func f0 "float_word" export default c (i32, i32, i64) -> (i64) {
    ss0 = slot 8 align 8
block0(v0: i32, v1: i32, v2: i64):
    v3 = stack_addr ss0 + 0
    store v0, [v3 + 0] align 4
    store v1, [v3 + 4] align 4
    v4 = load.f64 [v3 + 0] align 8
    v5 = bitcast.i64 v4
    v6 = bitcast.f64 v2
    store v6, [v3 + 0] align 8
    v7 = load.i32 [v3 + 4] align 4
    v8 = zext.i64 v7
    v9 = bxor.i64 v5, v8
    return v9
}
"#;

fn check_sroa_float_word(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(SROA_FLOAT_WORD_MODULE).expect("valid sroa float word module");
    verify_module(&module).expect("sroa float word module verifies");
    let r = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let inputs: [[u128; 3]; 2] = [
        [0x1234_5678, 0x9abc_def0, 0x0123_4567_89ab_cdef],
        [
            u128::from(r as u32),
            u128::from((r >> 32) as u32),
            u128::from(r.rotate_left(17) & 0x7fef_ffff_ffff_ffff),
        ],
    ];
    let calls: Vec<(String, Vec<u128>)> = inputs.iter().map(|args| ("float_word".to_string(), args.to_vec())).collect();
    let expected = interpret(&module, &calls);
    let mut sroa = module.clone();
    nanorust_opt::run_pass(&mut sroa, Pass::Sroa);
    compare(seed, "sroa-float-word", &module, &sroa, &calls, &expected)?;
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "sroa-float-word-pipeline", &module, &optimized, &calls, &expected)?;
    stats.ir_modules += 1;
    Ok(())
}

pub const VECTOR_MIN_MAX_MODULE: &str = r#"func f0 "umin_u8" export default c (v128, v128) -> (v128) {
block0(v0: v128, v1: v128):
    v2 = iconst.i8 128
    v3 = splat.i8x16 v2
    v4 = vxor.i8x16 v0, v3
    v5 = vxor.i8x16 v1, v3
    v6 = vcmpgt_s.i8x16 v4, v5
    v7 = iconst.i64 18446744073709551615
    v8 = splat.i64x2 v7
    v9 = vxor.i64x2 v6, v8
    v10 = vand.i64x2 v9, v0
    v11 = vandnot.i64x2 v9, v1
    v12 = vor.i64x2 v10, v11
    return v12
}
func f1 "umax_u64" export default c (v128, v128) -> (v128) {
block0(v0: v128, v1: v128):
    v2 = iconst.i64 9223372036854775808
    v3 = splat.i64x2 v2
    v4 = vxor.i64x2 v0, v3
    v5 = vxor.i64x2 v3, v1
    v6 = vcmpgt_s.i64x2 v4, v5
    v7 = vand.i64x2 v6, v0
    v8 = vandnot.i64x2 v6, v1
    v9 = vor.i64x2 v7, v8
    return v9
}
"#;

fn check_vector_min_max(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(VECTOR_MIN_MAX_MODULE).expect("valid vector min max module");
    verify_module(&module).expect("vector min max module verifies");
    let r = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let mixed = u128::from(r) | (u128::from(r.rotate_left(29)) << 64);
    let low = 0x80ff_7f01_00fe_8081_7f80_0102_ff00_8001u128;
    let high = 0x7f01_80fe_ff00_7f80_8000_fffe_0102_7fffu128;
    let pairs = [[low, high], [high, low], [mixed, low], [mixed, !mixed]];
    let calls: Vec<(String, Vec<u128>)> = ["umin_u8", "umax_u64"]
        .iter()
        .flat_map(|name| pairs.iter().map(|pair| (name.to_string(), pair.to_vec())))
        .collect();
    let expected = interpret(&module, &calls);
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "vector-min-max", &module, &optimized, &calls, &expected)?;
    for function in &optimized.funcs {
        let Some(body) = function.body.as_ref() else { continue };
        let compares = body
            .layout
            .iter()
            .flat_map(|&block| body.blocks[block].insts.iter())
            .filter(|&&inst| matches!(body.insts[inst], InstData::Vector { op: VectorOp::CmpGtS, .. }))
            .count();
        if compares != 0 {
            return Err(violation(
                "VectorMinMaxNotFolded",
                seed,
                format!("{} keeps {compares} vector compares", function.name),
                &optimized,
            ));
        }
    }
    stats.ir_modules += 1;
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub fn specialized_site_module() -> String {
    const TAIL_INSTS: usize = 120;
    let mut text = String::from(
        "func f0 \"count_like\" local default c (i64, i64) -> (i64) inline {\nblock0(v0: i64, v1: i64):\n    v2 = iconst.i64 0\n    jump block1(v1, v2)\nblock1(v3: i64, v4: i64):\n    v5 = icmp ult v4, v0\n    brif v5, block2, block3(v3, v4)\nblock2:\n    v6 = iconst.i64 -7046029254386353131\n    v7 = imul.i64 v3, v6\n    v8 = bxor.i64 v7, v4\n    v9 = iconst.i64 1\n    v10 = iadd.i64 v4, v9\n    jump block1(v8, v10)\nblock3(v11: i64, v12: i64):\n    v13 = iconst.i64 8\n    v14 = icmp ugt v12, v13\n    brif v14, block4, block5\nblock5:\n    return v11\nblock4:\n",
    );
    let mut last = 11;
    for step in 0..TAIL_INSTS {
        let op = ["iadd", "bxor", "imul"][step % 3];
        text.push_str(&format!("    v{} = {op}.i64 v{last}, v12\n", 15 + step));
        last = 15 + step;
    }
    text.push_str(&format!("    return v{last}\n}}\n"));
    for site in 1..=9 {
        text.push_str(&format!(
            "func f{site} \"site_{site}\" export default c (i64, i64) -> (i64) {{\nblock0(v0: i64, v1: i64):\n    jump block1(v0, v1)\nblock1(v2: i64, v3: i64):\n    v4 = iconst.i64 {site}\n    v5 = call f0(v4, v2)\n    v6 = iconst.i64 1\n    v7 = isub.i64 v3, v6\n    brif v7, block1(v5, v7), block2(v5)\nblock2(v8: i64):\n    return v8\n}}\n"
        ));
    }
    text
}

fn check_specialized_site_inline(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(&specialized_site_module()).expect("valid specialized site module");
    verify_module(&module).expect("specialized site module verifies");
    let input = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let calls: Vec<(String, Vec<u128>)> = (1..=9u128)
        .map(|site| (format!("site_{site}"), vec![input ^ site, 1 + site % 3]))
        .collect();
    let expected = interpret(&module, &calls);
    if expected.iter().any(|call| call.result.is_err()) {
        return Err(violation(
            "SpecializedSiteTrap",
            seed,
            "specialized site module trapped".to_string(),
            &module,
        ));
    }
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "specialized-site", &module, &optimized, &calls, &expected)?;
    let kept: Vec<String> = (1..=8)
        .map(|site| format!("site_{site}"))
        .filter(|name| {
            let body = optimized
                .funcs
                .iter()
                .find(|function| &function.name == name)
                .and_then(|function| function.body.as_ref())
                .expect("specialized site caller keeps its body");
            body.layout
                .iter()
                .flat_map(|&block| body.blocks[block].insts.iter())
                .any(|&inst| matches!(body.insts[inst], InstData::Call { .. } | InstData::Invoke { .. }))
        })
        .collect();
    if !kept.is_empty() {
        return Err(violation(
            "SpecializedSiteNotInlined",
            seed,
            format!("{} keep their calls to count_like", kept.join(", ")),
            &optimized,
        ));
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub const BYTE_SCAN_MODULE: &str = r#"func f0 "scan_quote" export default c (ptr noalias(64), i64, i64) -> (i64) {
block0(v0: ptr, v1: i64, v2: i64):
    jump block1(v2)
block1(v3: i64):
    v4 = icmp ult v3, v1
    brif v4, block2, block3(v3)
block2:
    v5 = bitcast.ptr v3
    v6 = iadd.ptr v0, v5
    v7 = load.i8 [v6 + 0] align 1
    v8 = iconst.i8 34
    v9 = icmp eq v7, v8
    brif v9, block3(v3), block4
block4:
    v10 = iconst.i64 1
    v11 = iadd.i64 v3, v10
    jump block1(v11)
block3(v12: i64):
    return v12
}
"#;

fn check_byte_scan_peel(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(BYTE_SCAN_MODULE).expect("valid byte scan module");
    verify_module(&module).expect("byte scan module verifies");
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    verify_module(&optimized).map_err(|error| violation("ByteScanVerify", seed, error.to_string(), &optimized))?;
    let body = optimized
        .funcs
        .iter()
        .find(|function| function.name == "scan_quote")
        .and_then(|function| function.body.as_ref())
        .expect("scan_quote keeps its body");
    let holds = |block: Block, test: fn(&InstData) -> bool| body.blocks[block].insts.iter().any(|&inst| test(&body.insts[inst]));
    let movemask = |data: &InstData| matches!(data, InstData::Movemask { .. });
    let byte_load = |data: &InstData| matches!(data, InstData::Load { ty: Type::I8, .. });
    if !body.layout.iter().any(|&block| holds(block, movemask)) {
        return Err(violation(
            "ByteScanNotVectorized",
            seed,
            "scan_quote has no movemask".to_string(),
            &optimized,
        ));
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut work = vec![body.layout[0]];
    while let Some(block) = work.pop() {
        if !seen.insert(block) || holds(block, byte_load) {
            continue;
        }
        if holds(block, movemask) {
            return Err(violation(
                "ByteScanSkipsPeel",
                seed,
                "scan_quote reaches the vector compare without a byte load".to_string(),
                &optimized,
            ));
        }
        body.for_each_successor_block(block, |next| work.push(next));
    }
    stats.ir_modules += 1;
    Ok(())
}

pub const COALESCE_SIBLING_MODULE: &str = r#"func f0 "fill_sibling" local default c (ptr sret, i64, i8) -> () inline_never {
    ss0 = slot 1024 align 8
block0(v0: ptr, v1: i64, v2: i8):
    brif v2, block1, block2
block1:
    v3 = stack_addr ss0 + 0
    v4 = trunc.i8 v1
    v5 = iconst.i64 1024
    memset v3, v4, v5
    store v1, [v3 + 0] align 8
    v13 = iconst.i64 7
    v14 = imul.i64 v1, v13
    store v14, [v3 + 136] align 8
    store v14, [v3 + 512] align 8
    store v1, [v3 + 1016] align 8
    jump block4
block4:
    v6 = iconst.ptr 8
    v7 = iadd.ptr v0, v6
    v8 = iconst.ptr 1024
    memcpy v7, v3, v8
    v9 = iconst.i64 0
    store v9, [v0 + 0] align 8
    jump block3
block2:
    v10 = load.i64 [v0 + 520] align 8
    v11 = iconst.i64 1
    v12 = iadd.i64 v10, v11
    store v12, [v0 + 0] align 8
    jump block3
block3:
    return
}
func f1 "fill_shared" local default c (ptr sret, i64, i8) -> () inline_never {
    ss0 = slot 1024 align 8
block0(v0: ptr, v1: i64, v2: i8):
    v3 = stack_addr ss0 + 0
    v4 = trunc.i8 v1
    v5 = iconst.i64 1024
    memset v3, v4, v5
    store v1, [v3 + 0] align 8
    v13 = iconst.i64 7
    v14 = imul.i64 v1, v13
    store v14, [v3 + 136] align 8
    store v14, [v3 + 512] align 8
    store v1, [v3 + 1016] align 8
    jump block4
block4:
    brif v2, block1, block2
block1:
    v6 = iconst.ptr 8
    v7 = iadd.ptr v0, v6
    v8 = iconst.ptr 1024
    memcpy v7, v3, v8
    v9 = iconst.i64 0
    store v9, [v0 + 0] align 8
    jump block3
block2:
    v10 = load.i64 [v0 + 144] align 8
    v11 = iconst.i64 1
    v12 = iadd.i64 v10, v11
    store v12, [v0 + 0] align 8
    jump block3
block3:
    return
}
func f2 "run_sibling" export default c (i64, i64) -> (i64) {
    ss0 = slot 1040 align 8
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    v3 = iconst.i64 0
    v4 = iconst.i64 1
    v5 = iconst.i64 8
    v6 = iconst.i64 130
    v7 = iconst.i64 72340172838076673
    v8 = iconst.i64 -7046029254386353131
    jump block1(v3)
block1(v9: i64):
    v10 = iadd.i64 v9, v6
    v11 = imul.i64 v10, v7
    v12 = imul.i64 v9, v5
    v13 = bitcast.ptr v12
    v14 = iadd.ptr v2, v13
    store v11, [v14 + 0] align 8
    v15 = iadd.i64 v9, v4
    v16 = icmp ult v15, v6
    brif v16, block1(v15), block2
block2:
    v17 = trunc.i8 v1
    call f0(v2, v0, v17)
    jump block3(v3, v3)
block3(v18: i64, v19: i64):
    v20 = imul.i64 v18, v5
    v21 = bitcast.ptr v20
    v22 = iadd.ptr v2, v21
    v23 = load.i64 [v22 + 0] align 8
    v24 = imul.i64 v19, v8
    v25 = bxor.i64 v24, v23
    v26 = iadd.i64 v18, v4
    v27 = icmp ult v26, v6
    brif v27, block3(v26, v25), block4
block4:
    return v25
}
func f3 "run_shared" export default c (i64, i64) -> (i64) {
    ss0 = slot 1040 align 8
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    v3 = iconst.i64 0
    v4 = iconst.i64 1
    v5 = iconst.i64 8
    v6 = iconst.i64 130
    v7 = iconst.i64 72340172838076673
    v8 = iconst.i64 -7046029254386353131
    jump block1(v3)
block1(v9: i64):
    v10 = iadd.i64 v9, v6
    v11 = imul.i64 v10, v7
    v12 = imul.i64 v9, v5
    v13 = bitcast.ptr v12
    v14 = iadd.ptr v2, v13
    store v11, [v14 + 0] align 8
    v15 = iadd.i64 v9, v4
    v16 = icmp ult v15, v6
    brif v16, block1(v15), block2
block2:
    v17 = trunc.i8 v1
    call f1(v2, v0, v17)
    jump block3(v3, v3)
block3(v18: i64, v19: i64):
    v20 = imul.i64 v18, v5
    v21 = bitcast.ptr v20
    v22 = iadd.ptr v2, v21
    v23 = load.i64 [v22 + 0] align 8
    v24 = imul.i64 v19, v8
    v25 = bxor.i64 v24, v23
    v26 = iadd.i64 v18, v4
    v27 = icmp ult v26, v6
    brif v27, block3(v26, v25), block4
block4:
    return v25
}
"#;

fn check_coalesce_sibling(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(COALESCE_SIBLING_MODULE).expect("valid coalesce sibling module");
    verify_module(&module).expect("coalesce sibling module verifies");
    let r = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let calls: Vec<(String, Vec<u128>)> = ["run_sibling", "run_shared"]
        .iter()
        .flat_map(|name| [0u128, 1].map(|flag| (name.to_string(), vec![u128::from(r | 1), flag])))
        .collect();
    let expected = interpret(&module, &calls);
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "coalesce-sibling", &module, &optimized, &calls, &expected)?;
    let body = optimized
        .funcs
        .iter()
        .find(|function| function.name == "fill_sibling")
        .and_then(|function| function.body.as_ref())
        .expect("fill_sibling keeps its body");
    let copies = body
        .layout
        .iter()
        .flat_map(|&block| body.blocks[block].insts.iter())
        .filter(|&&inst| matches!(body.insts[inst], InstData::Memcpy { .. }))
        .count();
    if copies != 0 {
        return Err(violation(
            "CoalesceSiblingKeepsCopy",
            seed,
            format!("fill_sibling keeps {copies} memcpy"),
            &optimized,
        ));
    }
    stats.ir_modules += 1;
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub const UNROLL_PRE_LATCH_MODULE: &str = r#"func f0 "mix" local default c (i64, i64) -> (i64) inline_never {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 2654435761
    v3 = imul.i64 v0, v2
    v4 = bxor.i64 v3, v1
    return v4
}
func f1 "pre_latch" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 3
    v2 = iconst.i64 0
    jump block1(v1, v2)
block1(v3: i64, v4: i64):
    v5 = ushr.i64 v0, v3
    v6 = iconst.i64 1
    v7 = band.i64 v5, v6
    brif v7, block2, block3(v4)
block2:
    v8 = call f0(v4, v3)
    jump block3(v8)
block3(v9: i64):
    v10 = iconst.i64 31
    v11 = imul.i64 v9, v10
    v12 = iadd.i64 v11, v3
    brif v3, block4, block5
block4:
    v13 = iconst.i64 -1
    v14 = iadd.i64 v3, v13
    jump block1(v14, v12)
block5:
    return v12
}
func f2 "latch_preds" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 0
    jump block1(v1, v1)
block1(v3: i64, v4: i64):
    v5 = ushr.i64 v0, v3
    v6 = iconst.i64 1
    v7 = band.i64 v5, v6
    v8 = iconst.i64 6
    v9 = icmp ult v3, v8
    v10 = zext.i64 v9
    v11 = band.i64 v7, v10
    brif v11, block2, block3
block2:
    v12 = call f0(v4, v3)
    jump block4(v12)
block3:
    v13 = iconst.i64 1
    v14 = iadd.i64 v3, v13
    v15 = iconst.i64 4
    v16 = icmp ult v14, v15
    v17 = iconst.i64 31
    v18 = imul.i64 v4, v17
    v19 = iadd.i64 v18, v3
    brif v16, block4(v19), block5
block4(v20: i64):
    v21 = iconst.i64 1
    v22 = iadd.i64 v3, v21
    jump block1(v22, v20)
block5:
    return v19
}
func f3 "raw_step" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 768
    v2 = iconst.i64 0
    jump block1(v1, v2)
block1(v3: i64, v4: i64):
    v5 = band.i64 v0, v3
    brif v5, block2, block3(v4)
block2:
    v6 = call f0(v4, v3)
    jump block3(v6)
block3(v7: i64):
    v8 = iconst.i64 31
    v9 = imul.i64 v7, v8
    v10 = iadd.i64 v9, v3
    brif v3, block4, block5
block4:
    v11 = iconst.i64 -256
    v12 = iadd.i64 v3, v11
    jump block1(v12, v10)
block5:
    return v10
}
func f4 "two_latches" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 0
    v2 = iconst.i64 1
    jump block1(v1, v1, v2, v1)
block1(v3: i64, v4: i64, v5: i64, v6: i64):
    v7 = ushr.i64 v0, v4
    v8 = bxor.i64 v7, v3
    v9 = iconst.i64 1
    v10 = band.i64 v7, v9
    brif v10, block2, block3(v8)
block2:
    v11 = call f0(v8, v4)
    jump block3(v11)
block3(v12: i64):
    v13 = iconst.i64 31
    v14 = imul.i64 v6, v13
    v15 = iadd.i64 v14, v12
    v16 = iconst.i64 4
    v17 = icmp ult v5, v16
    brif v17, block4, block6
block4:
    v18 = iconst.i64 1
    v19 = iadd.i64 v5, v18
    v20 = ushr.i64 v0, v5
    v21 = iconst.i64 2
    v22 = band.i64 v20, v21
    brif v22, block5, block1(v1, v5, v19, v15)
block5:
    v23 = call f0(v20, v5)
    jump block1(v23, v5, v19, v15)
block6:
    return v15
}
"#;

fn check_unroll_pre_latch(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(UNROLL_PRE_LATCH_MODULE).expect("valid unroll pre-latch module");
    verify_module(&module).expect("unroll pre-latch module verifies");
    let r = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let calls: Vec<(String, Vec<u128>)> = ["pre_latch", "latch_preds", "raw_step", "two_latches"]
        .iter()
        .flat_map(|name| [r, r | 8, r & !8, r | 0x300, 0, u64::MAX].map(|x| (name.to_string(), vec![u128::from(x)])))
        .collect();
    let expected = interpret(&module, &calls);
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "unroll-pre-latch", &module, &optimized, &calls, &expected)?;
    for name in ["pre_latch", "raw_step", "two_latches"] {
        let body = optimized
            .funcs
            .iter()
            .find(|function| function.name == name)
            .and_then(|function| function.body.as_ref())
            .expect("unrolled function keeps its body");
        let cyclic = body.layout.iter().any(|&start| {
            let mut seen = std::collections::BTreeSet::new();
            let mut work = Vec::new();
            body.for_each_successor_block(start, |next| work.push(next));
            while let Some(block) = work.pop() {
                if block == start {
                    return true;
                }
                if seen.insert(block) {
                    body.for_each_successor_block(block, |next| work.push(next));
                }
            }
            false
        });
        if cyclic {
            return Err(violation(
                "UnrollPreLatchKeepsLoop",
                seed,
                format!("{name} keeps its loop"),
                &optimized,
            ));
        }
    }
    stats.ir_modules += 1;
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub const SHIFT_SELECT_MODULE: &str = r#"func f0 "funnel_hi" export default c (i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64):
    v3 = iconst.i64 63
    v4 = band.i64 v2, v3
    v5 = trunc.i32 v4
    v6 = zext.i128 v0
    v7 = iconst.i32 64
    v8 = ishl.i128 v6, v7
    v9 = zext.i128 v1
    v10 = bor.i128 v8, v9
    v11 = ishl.i128 v10, v5
    v12 = ushr.i128 v11, v7
    v13 = trunc.i64 v12
    return v13
}
func f1 "funnel_wide" export default c (i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64):
    v3 = iconst.i64 127
    v4 = band.i64 v2, v3
    v5 = trunc.i32 v4
    v6 = zext.i128 v0
    v7 = iconst.i32 64
    v8 = ishl.i128 v6, v7
    v9 = zext.i128 v1
    v10 = bor.i128 v8, v9
    v11 = ishl.i128 v10, v5
    v12 = ushr.i128 v11, v7
    v13 = trunc.i64 v12
    return v13
}
func f2 "mask_select" export default c (i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64):
    v3 = iconst.i64 1
    v4 = band.i64 v2, v3
    v5 = iconst.i64 0
    v6 = icmp ne v4, v5
    v7 = zext.i64 v6
    v8 = isub.i64 v5, v7
    v9 = band.i64 v8, v0
    v10 = bnot.i64 v8
    v11 = band.i64 v10, v1
    v12 = bor.i64 v9, v11
    return v12
}
func f3 "mask_wide" export default c (i64, i64, i8) -> (i64) {
block0(v0: i64, v1: i64, v2: i8):
    v3 = zext.i64 v2
    v4 = iconst.i64 0
    v5 = isub.i64 v4, v3
    v6 = band.i64 v5, v0
    v7 = bnot.i64 v5
    v8 = band.i64 v7, v1
    v9 = bor.i64 v6, v8
    return v9
}
"#;

fn check_shift_select_fold(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(SHIFT_SELECT_MODULE).expect("valid shift select module");
    verify_module(&module).expect("shift select module verifies");
    let r = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let words = [r, r.rotate_left(17) | 1, u64::MAX, 0x8000_0000_0000_0001];
    let amounts = [0, 1, 2, 63, 64, 65, 127, r];
    let mut calls: Vec<(String, Vec<u128>)> = Vec::new();
    for name in ["funnel_hi", "funnel_wide", "mask_select", "mask_wide"] {
        for s in amounts {
            for w in words {
                calls.push((name.to_string(), vec![u128::from(w), u128::from(w.rotate_right(29)), u128::from(s)]));
            }
        }
    }
    let expected = interpret(&module, &calls);
    let mut optimized = module.clone();
    nanorust_opt::optimize(&mut optimized);
    compare(seed, "shift-select", &module, &optimized, &calls, &expected)?;
    for name in ["funnel_hi", "mask_select"] {
        let body = optimized
            .funcs
            .iter()
            .find(|function| function.name == name)
            .and_then(|function| function.body.as_ref())
            .expect("folded function keeps its body");
        let insts = || body.layout.iter().flat_map(|&block| body.blocks[block].insts.iter().copied());
        let wide = insts().any(|inst| body.inst_results(inst).iter().any(|&value| body.value_type(value) == Type::I128));
        let masks = insts().any(|inst| {
            matches!(
                body.insts[inst],
                InstData::Binary { op: BinaryOp::Isub, .. } | InstData::Unary { .. }
            )
        });
        if wide || (name == "mask_select" && masks) {
            return Err(violation(
                "ShiftSelectKept",
                seed,
                format!("{name} keeps its wide shift or mask arithmetic"),
                &optimized,
            ));
        }
    }
    stats.ir_modules += 1;
    stats.ir_calls += expected.len() as u64;
    Ok(())
}
