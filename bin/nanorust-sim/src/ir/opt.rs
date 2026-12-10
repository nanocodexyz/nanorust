use super::check::{Call, calls_for, interpret};
use super::generate::generate;
use crate::{Stats, Violation};
use nanorust_ir::{BinaryOp, Block, InstData, Module, Type, Value, parse_module, print_module, verify_module};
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
    check_sroa_alias_bounds(seed, stats)?;
    check_copy_fact_call_arg(seed, stats)?;
    check_loop_unroll_vector_thread(seed, stats)?;
    check_idiom_opts(seed, stats)?;
    check_table_dispatch_inline(seed, stats)?;
    check_pruned_site_inline(seed, stats)?;
    check_memcmp_branch(seed, stats)?;
    check_edge_decided_select(seed, stats)?;
    check_packed_cursor(seed, stats)?;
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
    let Some(body) = module.funcs[0].body.as_mut() else {
        return;
    };
    for &block in &body.layout {
        let mut drop_pos = None;
        for (pos, &inst) in body.blocks[block.index()].insts.iter().enumerate() {
            if let InstData::Store { args: [_, addr], .. } = body.insts[inst.index()] {
                let resolved = body.resolve(addr);
                if let nanorust_ir::ValueDef::Result(def, _) = body.values[resolved.index()].def
                    && matches!(body.insts[def.index()], InstData::Select { .. })
                {
                    drop_pos = Some(pos);
                    break;
                }
            }
        }
        if let Some(pos) = drop_pos {
            body.blocks[block.index()].insts.remove(pos);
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
        && let Some(body) = optimized.funcs[1].body.as_mut()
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
    let entry = optimized.funcs[2].body.as_ref().expect("entry body");
    let mut saw_memset = false;
    let mut saw_vadd = false;
    let mut saw_call = false;
    for &block in &entry.layout {
        for &inst in &entry.blocks[block.index()].insts {
            match entry.insts[inst.index()] {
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

fn check_table_dispatch_inline(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(TABLE_DISPATCH_MODULE).expect("valid table dispatch module");
    verify_module(&module).expect("table dispatch module verifies");
    let left = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let right = u128::from(seed ^ 0x5bd1_e995);
    let calls = vec![
        ("dispatch_add".to_string(), vec![left, right]),
        ("dispatch_add".to_string(), vec![left, 0]),
        ("dispatch_add".to_string(), vec![right, 1]),
    ];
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
    let entry = optimized
        .funcs
        .iter()
        .find(|function| function.name == "dispatch_add")
        .and_then(|function| function.body.as_ref())
        .expect("dispatch_add keeps its body");
    let calls_left = entry
        .layout
        .iter()
        .flat_map(|&block| entry.blocks[block.index()].insts.iter())
        .filter(|&&inst| matches!(entry.insts[inst.index()], InstData::Call { .. } | InstData::Invoke { .. }))
        .count();
    let cold_blocks = entry.layout.iter().filter(|&&block| entry.blocks[block.index()].cold).count();
    if calls_left != 0 || cold_blocks != 0 {
        return Err(violation(
            "TableDispatchNotInlined",
            seed,
            format!("dispatch_add keeps {calls_left} calls and {cold_blocks} cold blocks"),
            &optimized,
        ));
    }
    stats.ir_calls += expected.len() as u64;
    Ok(())
}

pub fn pruned_site_module() -> String {
    const SLOW_INSTS: usize = 100;
    let mut text = String::from(
        "func f0 \"push_like\" local default c (i64, i64) -> (i64) inline {\nblock0(v0: i64, v1: i64):\n    v2 = iconst.i64 8\n    v3 = icmp ule v0, v2\n    brif v3, block1, block2\nblock1:\n    v4 = iadd.i64 v1, v0\n    return v4\nblock2:\n",
    );
    for step in 0..SLOW_INSTS {
        let op = ["iadd", "bxor", "imul"][step % 3];
        let source = if step == 0 { 1 } else { 4 + step };
        text.push_str(&format!("    v{} = {op}.i64 v{source}, v0\n", 5 + step));
    }
    text.push_str(&format!("    return v{}\n}}\n", 4 + SLOW_INSTS));
    for site in 1..=9 {
        text.push_str(&format!(
            "func f{site} \"site_{site}\" export default c (i64) -> (i64) {{\nblock0(v0: i64):\n    v1 = iconst.i64 {site}\n    v2 = call f0(v1, v0)\n    return v2\n}}\n"
        ));
    }
    text
}

fn check_pruned_site_inline(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(&pruned_site_module()).expect("valid pruned site module");
    verify_module(&module).expect("pruned site module verifies");
    let input = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let calls: Vec<(String, Vec<u128>)> = (1..=9u128).map(|site| (format!("site_{site}"), vec![input ^ site])).collect();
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
                .flat_map(|&block| body.blocks[block.index()].insts.iter())
                .any(|&inst| matches!(body.insts[inst.index()], InstData::Call { .. } | InstData::Invoke { .. }))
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
data d0 "zero_word" local default align 8 const bytes "0000000000000000000000000000000000000000000000000000000000000000"
func f1 "word_is_nonzero" export default c (i64, i64, i64, i64) -> (i64) {
    ss0 = slot 32 align 8
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = stack_addr ss0 + 0
    store v0, [v4 + 0] align 8
    store v1, [v4 + 8] align 8
    store v2, [v4 + 16] align 8
    store v3, [v4 + 24] align 8
    v5 = data_addr d0 + 0
    v6 = iconst.ptr 32
    v7 = call f0(v4, v5, v6)
    brif v7, block1, block2
block1:
    v8 = iconst.i64 1
    return v8
block2:
    v9 = iconst.i64 0
    return v9
}
"#;

fn check_memcmp_branch(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(MEMCMP_BRANCH_MODULE).expect("valid memcmp branch module");
    verify_module(&module).expect("memcmp branch module verifies");
    let limb = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let calls = vec![
        ("word_is_nonzero".to_string(), vec![0, 0, 0, 0]),
        ("word_is_nonzero".to_string(), vec![limb, 0, 0, 0]),
        ("word_is_nonzero".to_string(), vec![0, 0, 0, limb]),
        ("word_is_nonzero".to_string(), vec![limb, limb, limb, limb]),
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
        .find(|function| function.name == "word_is_nonzero")
        .and_then(|function| function.body.as_ref())
        .expect("word_is_nonzero keeps its body");
    let calls_left = entry
        .layout
        .iter()
        .flat_map(|&block| entry.blocks[block.index()].insts.iter())
        .filter(|&&inst| matches!(entry.insts[inst.index()], InstData::Call { .. } | InstData::Invoke { .. }))
        .count();
    if calls_left != 0 {
        return Err(violation(
            "MemcmpBranchNotExpanded",
            seed,
            format!("word_is_nonzero keeps {calls_left} memcmp calls"),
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
            .flat_map(|&block| entry.blocks[block.index()].insts.iter())
            .filter(|&&inst| matches!(entry.insts[inst.index()], InstData::Icmp { .. }))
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
            .flat_map(|&block| entry.blocks[block.index()].insts.iter())
            .map(|&inst| &entry.insts[inst.index()])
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
