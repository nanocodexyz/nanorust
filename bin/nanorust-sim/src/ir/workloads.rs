use crate::ir::check::{NativeOutcome, native_outcome};
use crate::ir::native;
use crate::toolchain::run_command;
use crate::{Stats, Violation};
use nanorust_backend::OptLevel;
use nanorust_ir::{Kernel, Module, Type, parse_module, print_module, verify_module};
use nanorust_object::Target;
use nanorust_sim_core::Check;
use std::process::Command;
use std::time::Duration;

const KERNEL_TAKEN: u64 = 0x5a;
const KERNEL_NOT_TAKEN: u64 = 0xa5;

fn native_violation(seed: u64, kind: &str, detail: String, module: &Module) -> Violation {
    Violation {
        check: Check::Native,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(print_module(module)),
    }
}

fn invoke_unwind_module(seed: u64) -> (Module, [u64; 4], u64, u64) {
    let m0 = (seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1) as i64;
    let m1 = (seed.wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ 0x1357_9bdf_2468_ace0) as i64;
    let m2 = (seed.wrapping_mul(0x94d0_49bb_1331_11eb) | 3) as i64;
    let salt_norm = (seed.wrapping_mul(0x517c_c1b7_2722_0a95) ^ 0x1111_2222_3333_4444) as i64;
    let salt_catch = (seed.wrapping_mul(0x632b_e59b_d9b4_e019) ^ 0xaaaa_bbbb_cccc_dddd) as i64;
    let f0_bits: u64 = 0x3ff0_0000_0000_0000u64 | (seed.wrapping_mul(0x9e37_79b9) & 0x000f_ffff_ffff_ffffu64);
    let f1_bits: u64 = 0x4000_0000_0000_0000u64 | (seed.wrapping_mul(0xbf58_476d) & 0x000f_ffff_ffff_ffffu64);
    let text = format!(
        r#"func f0 "sim_maybe_throw" import default c (i64, i64) -> (i64)
func f1 "unwind_live" export default c (i64, i64, i64, i64) -> (i64) {{
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 {m0}
    v5 = iconst.i64 {m1}
    v6 = iconst.i64 {m2}
    v7 = iadd.i64 v1, v4
    v8 = bxor.i64 v2, v5
    v9 = isub.i64 v3, v6
    v10 = iadd.i64 v7, v8
    v11 = bxor.i64 v8, v9
    v12 = iadd.i64 v9, v1
    v13 = bxor.i64 v10, v2
    v14 = iadd.i64 v11, v3
    v15 = bxor.i64 v12, v4
    v16 = iadd.i64 v13, v5
    v17 = fconst.f64 0x{f0_bits:016x}
    v18 = fconst.f64 0x{f1_bits:016x}
    v19 = invoke f0(v0, v7), block1, block2
block1:
    v20 = bitcast.i64 v17
    v21 = bitcast.i64 v18
    v22 = iconst.i64 {salt_norm}
    v23 = iadd.i64 v7, v8
    v24 = bxor.i64 v23, v9
    v25 = iadd.i64 v24, v10
    v26 = bxor.i64 v25, v11
    v27 = iadd.i64 v26, v12
    v28 = bxor.i64 v27, v13
    v29 = iadd.i64 v28, v14
    v30 = bxor.i64 v29, v15
    v31 = iadd.i64 v30, v16
    v32 = bxor.i64 v31, v20
    v33 = iadd.i64 v32, v21
    v34 = bxor.i64 v33, v19
    v35 = iadd.i64 v34, v22
    return v35
block2(v36: ptr) cold catch:
    v37 = iconst.ptr 0
    v38 = icmp ne v36, v37
    v39 = iconst.i64 1
    v40 = iconst.i64 0
    v41 = select.i64 v38, v39, v40
    v42 = bitcast.i64 v17
    v43 = bitcast.i64 v18
    v44 = iconst.i64 {salt_catch}
    v45 = iadd.i64 v7, v8
    v46 = bxor.i64 v45, v9
    v47 = iadd.i64 v46, v10
    v48 = bxor.i64 v47, v11
    v49 = iadd.i64 v48, v12
    v50 = bxor.i64 v49, v13
    v51 = iadd.i64 v50, v14
    v52 = bxor.i64 v51, v15
    v53 = iadd.i64 v52, v16
    v54 = bxor.i64 v53, v42
    v55 = iadd.i64 v54, v43
    v56 = bxor.i64 v55, v41
    v57 = iadd.i64 v56, v44
    return v57
}}
"#
    );
    let module = parse_module(&text).expect("valid invoke unwind module");
    verify_module(&module).expect("invoke unwind module verifies");
    let a = seed.wrapping_mul(0x1020_3040_5060_7081).wrapping_add(17);
    let b = seed.wrapping_mul(0x8070_6050_4030_2011).wrapping_add(31);
    let c = seed.wrapping_mul(0x55aa_33cc_0f0f_f0f0).wrapping_add(53);
    let v7 = a.wrapping_add(m0 as u64);
    let v8 = b ^ (m1 as u64);
    let v9 = c.wrapping_sub(m2 as u64);
    let v10 = v7.wrapping_add(v8);
    let v11 = v8 ^ v9;
    let v12 = v9.wrapping_add(a);
    let v13 = v10 ^ b;
    let v14 = v11.wrapping_add(c);
    let v15 = v12 ^ (m0 as u64);
    let v16 = v13.wrapping_add(m1 as u64);
    let mut acc = v7.wrapping_add(v8);
    acc ^= v9;
    acc = acc.wrapping_add(v10);
    acc ^= v11;
    acc = acc.wrapping_add(v12);
    acc ^= v13;
    acc = acc.wrapping_add(v14);
    acc ^= v15;
    acc = acc.wrapping_add(v16);
    acc ^= f0_bits;
    acc = acc.wrapping_add(f1_bits);
    let ret_norm = v7 ^ 0x55aa_55aa_55aa_55aau64;
    let expect_norm = (acc ^ ret_norm).wrapping_add(salt_norm as u64);
    let expect_catch = (acc ^ 1u64).wrapping_add(salt_catch as u64);
    (module, [0, a, b, c], expect_norm, expect_catch)
}

fn invoke_unwind_speed_module(seed: u64) -> (Module, [u64; 4], u64, u64) {
    let m0 = (seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1) as i64;
    let m1 = (seed.wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ 0x1357_9bdf_2468_ace0) as i64;
    let m2 = (seed.wrapping_mul(0x94d0_49bb_1331_11eb) | 3) as i64;
    let salt_norm = (seed.wrapping_mul(0x517c_c1b7_2722_0a95) ^ 0x1111_2222_3333_4444) as i64;
    let salt_catch = (seed.wrapping_mul(0x632b_e59b_d9b4_e019) ^ 0xaaaa_bbbb_cccc_dddd) as i64;
    let text = format!(
        r#"func f0 "sim_maybe_throw" import default c (i64, i64) -> (i64)
func f1 "unwind_live" export default c (i64, i64, i64, i64) -> (i64) {{
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = iconst.i64 {m0}
    v5 = iconst.i64 {m1}
    v6 = iconst.i64 {m2}
    v7 = iadd.i64 v1, v4
    v8 = bxor.i64 v2, v5
    v9 = isub.i64 v3, v6
    v10 = iadd.i64 v7, v8
    v11 = bxor.i64 v8, v9
    v12 = iadd.i64 v9, v1
    v13 = invoke f0(v0, v7), block1, block2
block1:
    v14 = iconst.i64 {salt_norm}
    v15 = iadd.i64 v7, v8
    v16 = bxor.i64 v15, v9
    v17 = iadd.i64 v16, v10
    v18 = bxor.i64 v17, v11
    v19 = iadd.i64 v18, v12
    v20 = bxor.i64 v19, v13
    v21 = iadd.i64 v20, v14
    return v21
block2(v22: ptr) cold catch:
    v23 = iconst.ptr 0
    v24 = icmp ne v22, v23
    v25 = iconst.i64 1
    v26 = iconst.i64 0
    v27 = select.i64 v24, v25, v26
    v28 = iconst.i64 {salt_catch}
    v29 = iadd.i64 v7, v8
    v30 = bxor.i64 v29, v9
    v31 = iadd.i64 v30, v10
    v32 = bxor.i64 v31, v11
    v33 = iadd.i64 v32, v12
    v34 = bxor.i64 v33, v27
    v35 = iadd.i64 v34, v28
    return v35
}}
"#
    );
    let module = parse_module(&text).expect("valid invoke unwind speed module");
    verify_module(&module).expect("invoke unwind speed module verifies");
    let a = seed.wrapping_mul(0x1020_3040_5060_7081).wrapping_add(17);
    let b = seed.wrapping_mul(0x8070_6050_4030_2011).wrapping_add(31);
    let c = seed.wrapping_mul(0x55aa_33cc_0f0f_f0f0).wrapping_add(53);
    let v7 = a.wrapping_add(m0 as u64);
    let v8 = b ^ (m1 as u64);
    let v9 = c.wrapping_sub(m2 as u64);
    let v10 = v7.wrapping_add(v8);
    let v11 = v8 ^ v9;
    let v12 = v9.wrapping_add(a);
    let mut acc = v7.wrapping_add(v8);
    acc ^= v9;
    acc = acc.wrapping_add(v10);
    acc ^= v11;
    acc = acc.wrapping_add(v12);
    let ret_norm = v7 ^ 0x55aa_55aa_55aa_55aau64;
    let expect_norm = (acc ^ ret_norm).wrapping_add(salt_norm as u64);
    let expect_catch = (acc ^ 1u64).wrapping_add(salt_catch as u64);
    (module, [0, a, b, c], expect_norm, expect_catch)
}

fn unwind_harness_c(args: [u64; 4]) -> String {
    let a = args[1];
    let b = args[2];
    let c = args[3];
    format!(
        r#"#include <stdint.h>
#include <stdio.h>
#include <unwind.h>

extern uint64_t unwind_live(uint64_t flag, uint64_t a, uint64_t b, uint64_t c);

static uint64_t read_uleb(const uint8_t **p) {{
    uint64_t res = 0;
    unsigned shift = 0;
    for (;;) {{
        uint8_t byte = *(*p)++;
        res |= (uint64_t)(byte & 0x7f) << shift;
        if ((byte & 0x80) == 0) {{
            return res;
        }}
        shift += 7;
    }}
}}

_Unwind_Reason_Code rust_eh_personality(
    int version,
    _Unwind_Action actions,
    uint64_t exception_class,
    struct _Unwind_Exception *exc,
    struct _Unwind_Context *ctx
) {{
    (void)exception_class;
    if (version != 1) {{
        return _URC_FATAL_PHASE1_ERROR;
    }}
    const uint8_t *lsda = (const uint8_t *)_Unwind_GetLanguageSpecificData(ctx);
    if (!lsda) {{
        return _URC_CONTINUE_UNWIND;
    }}
    uintptr_t region_start = _Unwind_GetRegionStart(ctx);
    uintptr_t ip = _Unwind_GetIP(ctx);
    if (ip <= region_start) {{
        return _URC_CONTINUE_UNWIND;
    }}
    uintptr_t ip_offset = (ip - 1) - region_start;
    const uint8_t *p = lsda;
    uint8_t lp_start_enc = *p++;
    if (lp_start_enc != 0xff) {{
        return _URC_FATAL_PHASE1_ERROR;
    }}
    uint8_t ttype_enc = *p++;
    if (ttype_enc != 0xff) {{
        (void)read_uleb(&p);
    }}
    uint8_t cs_enc = *p++;
    if (cs_enc != 0x01) {{
        return _URC_FATAL_PHASE1_ERROR;
    }}
    uint64_t cs_table_len = read_uleb(&p);
    const uint8_t *cs_end = p + cs_table_len;
    while (p < cs_end) {{
        uint64_t cs_start = read_uleb(&p);
        uint64_t cs_len = read_uleb(&p);
        uint64_t cs_lpad = read_uleb(&p);
        uint64_t cs_action = read_uleb(&p);
        if (ip_offset >= cs_start && ip_offset < cs_start + cs_len) {{
            if (cs_lpad == 0) {{
                return _URC_CONTINUE_UNWIND;
            }}
            if (actions & _UA_SEARCH_PHASE) {{
                return cs_action != 0 ? _URC_HANDLER_FOUND : _URC_CONTINUE_UNWIND;
            }}
            if (actions & _UA_CLEANUP_PHASE) {{
                _Unwind_SetGR(ctx, 0, (uintptr_t)exc);
                _Unwind_SetGR(ctx, 1, 0);
                _Unwind_SetIP(ctx, region_start + (uintptr_t)cs_lpad);
                return _URC_INSTALL_CONTEXT;
            }}
            return _URC_CONTINUE_UNWIND;
        }}
    }}
    return _URC_CONTINUE_UNWIND;
}}

static void sim_exc_cleanup(_Unwind_Reason_Code reason, struct _Unwind_Exception *exc) {{
    (void)reason;
    (void)exc;
}}

static struct _Unwind_Exception g_sim_exc;

__attribute__((noinline))
uint64_t sim_maybe_throw(uint64_t flag, uint64_t arg) {{
    volatile uint64_t v_flag = flag;
    volatile uint64_t v_arg = arg;
#if defined(__x86_64__)
    __asm__ volatile(
        "movabs $0xdeadbeef00000001, %%rax\n\t"
        "movabs $0xdeadbeef00000002, %%rcx\n\t"
        "movabs $0xdeadbeef00000003, %%rdx\n\t"
        "movabs $0xdeadbeef00000004, %%rsi\n\t"
        "movabs $0xdeadbeef00000005, %%rdi\n\t"
        "movabs $0xdeadbeef00000006, %%r8\n\t"
        "movabs $0xdeadbeef00000007, %%r9\n\t"
        "movabs $0xdeadbeef00000008, %%r10\n\t"
        "movabs $0xdeadbeef00000009, %%r11\n\t"
        "movq %%rax, %%xmm0\n\t"
        "movq %%rcx, %%xmm1\n\t"
        "movq %%rdx, %%xmm2\n\t"
        "movq %%rsi, %%xmm3\n\t"
        "movq %%rdi, %%xmm4\n\t"
        "movq %%r8, %%xmm5\n\t"
        "movq %%r9, %%xmm6\n\t"
        "movq %%r10, %%xmm7\n\t"
        "movq %%r11, %%xmm8\n\t"
        "movq %%rax, %%xmm9\n\t"
        "movq %%rcx, %%xmm10\n\t"
        "movq %%rdx, %%xmm11\n\t"
        "movq %%rsi, %%xmm12\n\t"
        "movq %%rdi, %%xmm13\n\t"
        "movq %%r8, %%xmm14\n\t"
        "movq %%r9, %%xmm15\n\t"
        :
        :
        : "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11",
          "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
          "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
          "cc", "memory"
    );
#endif
    if (v_flag == 0) {{
        return v_arg ^ 0x55aa55aa55aa55aaULL;
    }}
    g_sim_exc.exception_class = 0x4e52535453494d00ULL;
    g_sim_exc.exception_cleanup = sim_exc_cleanup;
    _Unwind_RaiseException(&g_sim_exc);
    return 0;
}}

int main(void) {{
    setvbuf(stdout, NULL, _IONBF, 0);
    uint64_t r0 = unwind_live(0ULL, 0x{a:x}ULL, 0x{b:x}ULL, 0x{c:x}ULL);
    uint64_t r1 = unwind_live(1ULL, 0x{a:x}ULL, 0x{b:x}ULL, 0x{c:x}ULL);
    printf("%llx\n%llx\n", (unsigned long long)r0, (unsigned long long)r1);
    return 0;
}}
"#
    )
}

pub fn check_invoke_unwind_live_values(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let (module, args, expect_norm, expect_catch) = invoke_unwind_module(seed);
    for a64_opt in [OptLevel::None, OptLevel::Speed] {
        nanorust_backend::compile_module(&module, Target::Aarch64Linux, a64_opt)
            .map_err(|error| native_violation(seed, "Aarch64InvokeUnwindFailed", format!("aarch64 {a64_opt:?}: {error}"), &module))?;
    }
    let dir = settings.work.join(format!("invoke-unwind-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|error| native_violation(seed, "WorkDirFailed", error.to_string(), &module))?;
    let harness_path = dir.join("harness.c");
    std::fs::write(&harness_path, unwind_harness_c(args))
        .map_err(|error| native_violation(seed, "HarnessWriteFailed", error.to_string(), &module))?;
    let (speed_module, speed_args, speed_norm, speed_catch) = invoke_unwind_speed_module(seed);
    for a64_opt in [OptLevel::None, OptLevel::Speed] {
        nanorust_backend::compile_module(&speed_module, Target::Aarch64Linux, a64_opt).map_err(|error| {
            native_violation(
                seed,
                "Aarch64InvokeUnwindFailed",
                format!("aarch64 {a64_opt:?}: {error}"),
                &speed_module,
            )
        })?;
    }
    let cases: [(&Module, [u64; 4], u64, u64, OptLevel); 4] = [
        (&module, args, expect_norm, expect_catch, OptLevel::None),
        (&module, args, expect_norm, expect_catch, OptLevel::Template),
        (&module, args, expect_norm, expect_catch, OptLevel::Speed),
        (&speed_module, speed_args, speed_norm, speed_catch, OptLevel::Speed),
    ];
    for (case_module, case_args, case_norm, case_catch, opt) in cases {
        std::fs::write(&harness_path, unwind_harness_c(case_args))
            .map_err(|error| native_violation(seed, "HarnessWriteFailed", error.to_string(), case_module))?;
        let object = native::compile_for(case_module, native::host(), opt).map_err(|error| {
            let detail = match error {
                native::NativeError::Unsupported(what) | native::NativeError::Failed(what) => what,
            };
            native_violation(seed, "InvokeUnwindCompileFailed", format!("{opt:?}: {detail}"), case_module)
        })?;
        let obj_path = dir.join("module.o");
        let bin_path = dir.join("run");
        std::fs::write(&obj_path, &object).map_err(|error| native_violation(seed, "ObjectWriteFailed", error.to_string(), case_module))?;
        let mut link = Command::new("cc");
        link.arg("-O1")
            .arg("-fexceptions")
            .arg("-funwind-tables")
            .arg(&harness_path)
            .arg(&obj_path)
            .arg("-o")
            .arg(&bin_path);
        let link_out = run_command(&mut link, Duration::from_secs(native::HARNESS_TIMEOUT_SECONDS))
            .map_err(|error| native_violation(seed, "InvokeUnwindLinkError", error.to_string(), case_module))?;
        if link_out.status != "exit 0" {
            return Err(native_violation(
                seed,
                "InvokeUnwindLinkFailed",
                format!("{opt:?}: link exited {}: {}", link_out.status, link_out.stderr),
                case_module,
            ));
        }
        let mut run = Command::new(&bin_path);
        let run_out = run_command(&mut run, Duration::from_secs(native::NATIVE_RUN_TIMEOUT_SECONDS))
            .map_err(|error| native_violation(seed, "InvokeUnwindRunError", error.to_string(), case_module))?;
        if run_out.status != "exit 0" {
            return Err(native_violation(
                seed,
                "InvokeUnwindCrashed",
                format!("{opt:?}: status={} stderr={}", run_out.status, run_out.stderr),
                case_module,
            ));
        }
        let got: Vec<u64> = run_out
            .stdout
            .lines()
            .filter_map(|line| u64::from_str_radix(line.trim(), 16).ok())
            .collect();
        if got.len() != 2 || got[0] != case_norm || got[1] != case_catch {
            return Err(native_violation(
                seed,
                "InvokeUnwindMismatch",
                format!("{opt:?}: expected norm=0x{case_norm:x} catch=0x{case_catch:x}, got={got:x?}"),
                case_module,
            ));
        }
        stats.native_calls += 2;
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

fn pow2_udiv_urem_module(seed: u64) -> Module {
    let s8 = ((seed % 7) + 1) as u32;
    let d8 = 1u64 << s8;
    let s16 = ((seed.wrapping_mul(3) % 15) + 1) as u32;
    let d16 = 1u64 << s16;
    let s32 = ((seed.wrapping_mul(7) % 31) + 1) as u32;
    let d32 = 1u64 << s32;
    let s64 = ((seed.wrapping_mul(11) % 63) + 1) as u32;
    let d64 = 1u64 << s64;
    let s64_b = ((seed.wrapping_mul(17) % 62) + 2) as u32;
    let d64_b = 1u64 << s64_b;
    let text = format!(
        r#"func f0 "pow2_i8" export default c (i8, i8) -> (i64) {{
block0(v0: i8, v1: i8):
    v2 = iconst.i8 1
    v3 = udiv.i8 v0, v2
    v4 = urem.i8 v0, v2
    v5 = iconst.i8 2
    v6 = udiv.i8 v0, v5
    v7 = urem.i8 v0, v5
    v8 = iconst.i8 {d8}
    v9 = udiv.i8 v0, v8
    v10 = urem.i8 v0, v8
    v11 = iconst.i8 128
    v12 = udiv.i8 v0, v11
    v13 = urem.i8 v0, v11
    v14 = udiv.i8 v0, v1
    v15 = urem.i8 v0, v1
    v16 = iadd.i8 v3, v4
    v17 = bxor.i8 v16, v6
    v18 = iadd.i8 v17, v7
    v19 = bxor.i8 v18, v9
    v20 = iadd.i8 v19, v10
    v21 = bxor.i8 v20, v12
    v22 = iadd.i8 v21, v13
    v23 = bxor.i8 v22, v14
    v24 = iadd.i8 v23, v15
    v25 = zext.i64 v24
    return v25
}}
func f1 "pow2_i16" export default c (i16, i16) -> (i64) {{
block0(v0: i16, v1: i16):
    v2 = iconst.i16 1
    v3 = udiv.i16 v0, v2
    v4 = urem.i16 v0, v2
    v5 = iconst.i16 {d16}
    v6 = udiv.i16 v0, v5
    v7 = urem.i16 v0, v5
    v8 = iconst.i16 32768
    v9 = udiv.i16 v0, v8
    v10 = urem.i16 v0, v8
    v11 = udiv.i16 v0, v1
    v12 = urem.i16 v0, v1
    v13 = iadd.i16 v3, v4
    v14 = bxor.i16 v13, v6
    v15 = iadd.i16 v14, v7
    v16 = bxor.i16 v15, v9
    v17 = iadd.i16 v16, v10
    v18 = bxor.i16 v17, v11
    v19 = iadd.i16 v18, v12
    v20 = zext.i64 v19
    return v20
}}
func f2 "pow2_i32" export default c (i32, i32) -> (i64) {{
block0(v0: i32, v1: i32):
    v2 = iconst.i32 1
    v3 = udiv.i32 v0, v2
    v4 = urem.i32 v0, v2
    v5 = iconst.i32 8
    v6 = udiv.i32 v0, v5
    v7 = urem.i32 v0, v5
    v8 = iconst.i32 {d32}
    v9 = udiv.i32 v0, v8
    v10 = urem.i32 v0, v8
    v11 = iconst.i32 2147483648
    v12 = udiv.i32 v0, v11
    v13 = urem.i32 v0, v11
    v14 = udiv.i32 v0, v1
    v15 = urem.i32 v0, v1
    v16 = imul.i32 v9, v8
    v17 = iadd.i32 v16, v10
    v18 = iadd.i32 v3, v4
    v19 = bxor.i32 v18, v6
    v20 = iadd.i32 v19, v7
    v21 = bxor.i32 v20, v17
    v22 = iadd.i32 v21, v12
    v23 = bxor.i32 v22, v13
    v24 = iadd.i32 v23, v14
    v25 = bxor.i32 v24, v15
    v26 = zext.i64 v25
    return v26
}}
func f3 "pow2_i64" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 1
    v3 = udiv.i64 v0, v2
    v4 = urem.i64 v0, v2
    v5 = iconst.i64 4
    v6 = udiv.i64 v0, v5
    v7 = urem.i64 v0, v5
    v8 = iconst.i64 {d64}
    v9 = udiv.i64 v0, v8
    v10 = urem.i64 v0, v8
    v11 = iconst.i64 {d64_b}
    v12 = udiv.i64 v0, v11
    v13 = urem.i64 v0, v11
    v14 = iconst.i64 -9223372036854775808
    v15 = udiv.i64 v0, v14
    v16 = urem.i64 v0, v14
    v17 = udiv.i64 v0, v1
    v18 = urem.i64 v0, v1
    v19 = imul.i64 v9, v8
    v20 = iadd.i64 v19, v10
    v21 = iadd.i64 v3, v4
    v22 = bxor.i64 v21, v6
    v23 = iadd.i64 v22, v7
    v24 = bxor.i64 v23, v20
    v25 = iadd.i64 v24, v12
    v26 = bxor.i64 v25, v13
    v27 = iadd.i64 v26, v15
    v28 = bxor.i64 v27, v16
    v29 = iadd.i64 v28, v17
    v30 = bxor.i64 v29, v18
    return v30
}}
"#
    );
    let module = parse_module(&text).expect("valid pow2 udiv/urem module");
    verify_module(&module).expect("pow2 udiv/urem module verifies");
    module
}

pub fn check_pow2_udiv_urem(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let module = pow2_udiv_urem_module(seed);
    for a64_opt in [OptLevel::None, OptLevel::Speed] {
        nanorust_backend::compile_module(&module, Target::Aarch64Linux, a64_opt)
            .map_err(|error| native_violation(seed, "Aarch64Pow2DivRemFailed", format!("aarch64 {a64_opt:?}: {error}"), &module))?;
    }
    let r = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let calls: Vec<(String, Vec<u128>)> = vec![
        ("pow2_i8".to_string(), vec![0, 1]),
        ("pow2_i8".to_string(), vec![0xff, 128]),
        ("pow2_i8".to_string(), vec![(r & 0xff) as u128, 1u128 << (seed % 8)]),
        ("pow2_i16".to_string(), vec![0, 1]),
        ("pow2_i16".to_string(), vec![0xffff, 32768]),
        ("pow2_i16".to_string(), vec![(r & 0xffff) as u128, 1u128 << (seed % 16)]),
        ("pow2_i32".to_string(), vec![0, 1]),
        ("pow2_i32".to_string(), vec![0xffff_ffff, 0x8000_0000]),
        ("pow2_i32".to_string(), vec![(r & 0xffff_ffff) as u128, 1u128 << (seed % 32)]),
        ("pow2_i64".to_string(), vec![0, 1]),
        ("pow2_i64".to_string(), vec![u64::MAX as u128, (1u64 << 63) as u128]),
        ("pow2_i64".to_string(), vec![((1u64 << 63) - 1) as u128, (1u64 << 63) as u128]),
        ("pow2_i64".to_string(), vec![r as u128, 1u128 << (seed % 64)]),
    ];
    let dir = settings.work.join(format!("pow2-divrem-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let outcome = native_outcome(&module, &calls, &dir);
    let res = match outcome.accepted_calls() {
        Some(count) => {
            stats.native_calls += count as u64;
            Ok(())
        }
        None => Err(native_violation(
            seed,
            "Pow2DivRemFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        )),
    };
    let _ = std::fs::remove_dir_all(&dir);
    res
}

fn nullable_noalias_module(seed: u64) -> Module {
    let k0 = (seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1) as i64;
    let k1 = (seed.wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ 0x2468_ace0_1357_9bdf) as i64;
    let text = format!(
        r#"func f0 "loop_opt_ref" local default c (ptr noalias(8), i64, i64) -> (i64) {{
block0(v0: ptr, v1: i64, v2: i64):
    v3 = iconst.i64 0
    jump block1(v3, v2)
block1(v4: i64, v5: i64):
    v6 = icmp slt v4, v1
    brif v6, block2, block5
block2:
    v7 = iconst.ptr 0
    v8 = icmp ne v0, v7
    brif v8, block3, block4
block3:
    v9 = load.i64 [v0 + 0] align 8
    v10 = iadd.i64 v5, v9
    v11 = bxor.i64 v10, v4
    jump block6(v11)
block4:
    v12 = iconst.i64 {k0}
    v13 = bxor.i64 v5, v12
    v14 = iadd.i64 v13, v4
    jump block6(v14)
block6(v15: i64):
    v16 = iconst.i64 1
    v17 = iadd.i64 v4, v16
    jump block1(v17, v15)
block5:
    return v5
}}
func f1 "branch_opt_ref" local default c (i64, ptr noalias(8), ptr noalias, i64) -> (i64) {{
block0(v0: i64, v1: ptr, v2: ptr, v3: i64):
    v4 = iconst.i64 0
    v5 = icmp ne v0, v4
    brif v5, block1, block5
block1:
    v6 = iconst.ptr 0
    v7 = icmp ne v1, v6
    brif v7, block2, block3
block2:
    v8 = load.i64 [v1 + 0] align 8
    v9 = iadd.i64 v3, v8
    jump block4(v9)
block3:
    v10 = iconst.i64 {k1}
    v11 = bxor.i64 v3, v10
    jump block4(v11)
block4(v12: i64):
    v13 = icmp ne v2, v6
    brif v13, block6, block7
block6:
    v14 = load.i64 [v2 + 0] align 8
    v15 = bxor.i64 v12, v14
    return v15
block7:
    v16 = iadd.i64 v12, v0
    return v16
block5:
    v17 = bxor.i64 v3, v0
    return v17
}}
func f2 "swap_opt_ref" local default c (ptr noalias(8), ptr noalias(8), i64) -> (i64) {{
block0(v0: ptr, v1: ptr, v2: i64):
    v3 = iconst.i64 0
    jump block1(v3, v0, v1, v3)
block1(v4: i64, v5: ptr, v6: ptr, v7: i64):
    v8 = icmp slt v4, v2
    brif v8, block2, block5
block2:
    v9 = iconst.ptr 0
    v10 = icmp ne v5, v9
    brif v10, block3, block4
block3:
    v11 = load.i64 [v5 + 0] align 8
    v12 = iadd.i64 v7, v11
    jump block6(v12)
block4:
    v13 = iconst.i64 {k0}
    v14 = bxor.i64 v7, v13
    jump block6(v14)
block6(v15: i64):
    v16 = iconst.i64 1
    v17 = iadd.i64 v4, v16
    jump block1(v17, v6, v5, v15)
block5:
    return v7
}}
func f3 "noalias_entry" export default c (i64, i64, i64, i64) -> (i64) {{
    ss0 = slot 8 align 8
    ss1 = slot 8 align 8
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = stack_addr.ptr ss0 + 0
    v5 = stack_addr.ptr ss1 + 0
    store v1, [v4 + 0] align 8
    store v2, [v5 + 0] align 8
    v6 = iconst.ptr 0
    v7 = call f0(v6, v0, v3)
    v8 = call f0(v4, v0, v7)
    v9 = iconst.i64 0
    v10 = iconst.i64 1
    v11 = call f1(v9, v6, v6, v8)
    v12 = call f1(v10, v6, v6, v11)
    v13 = call f1(v10, v4, v6, v12)
    v14 = call f1(v10, v6, v5, v13)
    v15 = call f1(v10, v4, v5, v14)
    v16 = call f2(v6, v4, v0)
    v17 = call f2(v5, v6, v0)
    v18 = call f2(v6, v6, v0)
    v19 = bxor.i64 v15, v16
    v20 = iadd.i64 v19, v17
    v21 = bxor.i64 v20, v18
    return v21
}}
"#
    );
    let module = parse_module(&text).expect("valid nullable noalias module");
    verify_module(&module).expect("nullable noalias module verifies");
    module
}

pub fn check_nullable_noalias(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let module = nullable_noalias_module(seed);
    for a64_opt in [OptLevel::None, OptLevel::Speed] {
        nanorust_backend::compile_module(&module, Target::Aarch64Linux, a64_opt).map_err(|error| {
            native_violation(
                seed,
                "Aarch64NullableNoAliasFailed",
                format!("aarch64 {a64_opt:?}: {error}"),
                &module,
            )
        })?;
    }
    let s = seed as u128;
    let calls: Vec<(String, Vec<u128>)> = vec![
        ("noalias_entry".to_string(), vec![0, s + 11, s + 29, s ^ 0x55aa]),
        ("noalias_entry".to_string(), vec![1, s * 3 + 7, s * 5 + 13, s + 99]),
        ("noalias_entry".to_string(), vec![6, s ^ 0x1234_5678, s + 0x9abc, s * 17 + 3]),
    ];
    let dir = settings.work.join(format!("nullable-noalias-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let outcome = native_outcome(&module, &calls, &dir);
    let res = match outcome.accepted_calls() {
        Some(count) => {
            stats.native_calls += count as u64;
            Ok(())
        }
        None => Err(native_violation(
            seed,
            "NullableNoAliasFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        )),
    };
    let _ = std::fs::remove_dir_all(&dir);
    res
}

fn debug_non_rpo_liveness_module(seed: u64) -> Module {
    let k1 = (seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x1357_2468) | 1;
    let k2 = (seed.wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ 0x2468_1357) | 1;
    let text = format!(
        r#"func f0 "non_rpo_enclosed" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    jump block2
block1:
    v2 = iconst.i64 {k1}
    v3 = bxor.i64 v0, v2
    v4 = iadd.i64 v3, v1
    v5 = imul.i64 v4, v3
    v6 = bxor.i64 v5, v4
    jump block3(v6)
block2:
    v7 = iconst.i64 {k2}
    v8 = iadd.i64 v0, v7
    v9 = imul.i64 v8, v1
    jump block4
block3(v10: i64):
    v11 = iadd.i64 v9, v10
    v12 = bxor.i64 v11, v8
    return v12
block4:
    jump block1
}}
func f1 "non_rpo_branch" export default c (i64, i64, i64) -> (i64) {{
block0(v0: i64, v1: i64, v2: i64):
    jump block2
block1:
    v3 = iconst.i64 1
    v4 = icmp eq v2, v3
    v5 = zext.i64 v4
    v6 = iadd.i64 v5, v0
    v7 = bxor.i64 v6, v1
    jump block3(v7)
block2:
    v8 = imul.i64 v0, v1
    v9 = iadd.i64 v8, v2
    v10 = iconst.i64 0
    v11 = icmp ne v2, v10
    brif v11, block4, block3(v8)
block3(v12: i64):
    v13 = iadd.i64 v9, v12
    v14 = iadd.i64 v13, v8
    return v14
block4:
    jump block1
}}
"#
    );
    let module = parse_module(&text).expect("valid debug non-rpo liveness module");
    verify_module(&module).expect("debug non-rpo liveness module verifies");
    module
}

pub fn check_debug_non_rpo_liveness(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let module = debug_non_rpo_liveness_module(seed);
    for a64_opt in [OptLevel::None, OptLevel::Speed] {
        nanorust_backend::compile_module(&module, Target::Aarch64Linux, a64_opt)
            .map_err(|error| native_violation(seed, "Aarch64DebugNonRpoFailed", format!("aarch64 {a64_opt:?}: {error}"), &module))?;
    }
    let s = seed as u128;
    let calls: Vec<(String, Vec<u128>)> = vec![
        ("non_rpo_enclosed".to_string(), vec![s + 17, s * 3 + 5]),
        ("non_rpo_enclosed".to_string(), vec![s ^ 0x55aa, s + 99]),
        ("non_rpo_branch".to_string(), vec![s + 11, s + 23, 0]),
        ("non_rpo_branch".to_string(), vec![s + 11, s + 23, 1]),
        ("non_rpo_branch".to_string(), vec![s * 7 + 3, s ^ 0x1234, 2]),
    ];
    let dir = settings.work.join(format!("debug-non-rpo-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let outcome = native_outcome(&module, &calls, &dir);
    let res = match outcome.accepted_calls() {
        Some(count) => {
            stats.native_calls += count as u64;
            Ok(())
        }
        None => Err(native_violation(
            seed,
            "DebugNonRpoLivenessFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        )),
    };
    let _ = std::fs::remove_dir_all(&dir);
    res
}

pub const CARRY_CHAIN_MODULE: &str = r#"func f0 "add192" export default c (i64, i64, i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
    v6, v7 = uadd_overflow.i64 v0, v3
    v8, v9 = uadd_overflow.i64 v1, v4
    v10 = zext.i64 v7
    v11, v12 = uadd_overflow.i64 v8, v10
    v13 = bor.i8 v9, v12
    v14 = iadd.i64 v2, v5
    v15 = zext.i64 v13
    v16 = iadd.i64 v14, v15
    v17 = iconst.i64 3
    v18 = imul.i64 v11, v17
    v19 = iconst.i64 5
    v20 = imul.i64 v16, v19
    v21 = bxor.i64 v6, v18
    v22 = bxor.i64 v21, v20
    return v22
}
func f1 "sub192" export default c (i64, i64, i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
    v6, v7 = usub_overflow.i64 v0, v3
    v8, v9 = usub_overflow.i64 v1, v4
    v10 = zext.i64 v7
    v11, v12 = usub_overflow.i64 v8, v10
    v13 = bor.i8 v9, v12
    v14 = isub.i64 v2, v5
    v15 = zext.i64 v13
    v16 = isub.i64 v14, v15
    v17 = iconst.i64 3
    v18 = imul.i64 v11, v17
    v19 = iconst.i64 5
    v20 = imul.i64 v16, v19
    v21 = bxor.i64 v6, v18
    v22 = bxor.i64 v21, v20
    return v22
}
func f2 "add192_clobber" export default c (i64, i64, i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
    v6, v7 = uadd_overflow.i64 v0, v3
    v30 = icmp ult v1, v5
    v31 = select.i64 v30, v5, v1
    v8, v9 = uadd_overflow.i64 v31, v4
    v10 = zext.i64 v7
    v11, v12 = uadd_overflow.i64 v8, v10
    v13 = bor.i8 v9, v12
    v14 = iadd.i64 v2, v5
    v15 = zext.i64 v13
    v16 = iadd.i64 v14, v15
    v17 = iconst.i64 3
    v18 = imul.i64 v11, v17
    v19 = iconst.i64 5
    v20 = imul.i64 v16, v19
    v21 = bxor.i64 v6, v18
    v22 = bxor.i64 v21, v20
    return v22
}
func f3 "sub192_clobber" export default c (i64, i64, i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
    v6, v7 = usub_overflow.i64 v0, v3
    v30 = icmp ult v1, v5
    v31 = select.i64 v30, v5, v1
    v8, v9 = usub_overflow.i64 v31, v4
    v10 = zext.i64 v7
    v11, v12 = usub_overflow.i64 v8, v10
    v13 = bor.i8 v9, v12
    v14 = isub.i64 v2, v5
    v15 = zext.i64 v13
    v16 = isub.i64 v14, v15
    v17 = iconst.i64 3
    v18 = imul.i64 v11, v17
    v19 = iconst.i64 5
    v20 = imul.i64 v16, v19
    v21 = bxor.i64 v6, v18
    v22 = bxor.i64 v21, v20
    return v22
}
"#;

pub fn check_carry_chains(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(CARRY_CHAIN_MODULE).expect("valid carry chain module");
    verify_module(&module).expect("carry chain module verifies");
    let r = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let q = u128::from((seed ^ 0x5bd1_e995).wrapping_mul(0xbf58_476d_1ce4_e5b9));
    let max = u128::from(u64::MAX);
    let inputs: [[u128; 6]; 6] = [
        [0, 0, 0, 0, 0, 0],
        [max, max, max, 1, 0, 0],
        [0, 0, 0, 1, 0, 0],
        [max, 0, 7, 1, max, 3],
        [r, q, r ^ q, q, r, q.wrapping_add(r) & max],
        [r | 1, 5, q, r, 9, q & 0xffff],
    ];
    let calls: Vec<(String, Vec<u128>)> = ["add192", "sub192", "add192_clobber", "sub192_clobber"]
        .iter()
        .flat_map(|name| inputs.iter().map(|args| (name.to_string(), args.to_vec())))
        .collect();
    let dir = settings.work.join(format!("carry-chains-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let outcome = native_outcome(&module, &calls, &dir);
    let res = match outcome.accepted_calls() {
        Some(count) => {
            stats.native_calls += count as u64;
            Ok(())
        }
        None => Err(native_violation(
            seed,
            "CarryChainFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        )),
    };
    let _ = std::fs::remove_dir_all(&dir);
    res
}

fn kernel_function_name(kernel: Kernel, result: usize) -> String {
    format!("{}_r{result}", kernel.name().replace('.', "_"))
}

pub fn kernel_module() -> String {
    let mut text = String::new();
    let mut id = 0;
    for kernel in Kernel::ALL {
        let info = kernel.info();
        let params: Vec<String> = info.operands.iter().map(|ty| ty.to_string()).collect();
        let args: Vec<String> = (0..info.operands.len()).map(|index| format!("v{index}")).collect();
        let block: Vec<String> = info
            .operands
            .iter()
            .enumerate()
            .map(|(index, ty)| format!("v{index}: {ty}"))
            .collect();
        let first = info.operands.len();
        let results: Vec<String> = (0..info.results.len()).map(|index| format!("v{}", first + index)).collect();
        let head = |id: usize, name: &str, ty: Type| {
            format!(
                "func f{id} \"{name}\" export default c ({}) -> ({ty}) {{\nblock0({}):\n",
                params.join(", "),
                block.join(", ")
            )
        };
        let call = format!("    {} = kernel.{kernel} {}\n", results.join(", "), args.join(", "));
        for (index, ty) in info.results.iter().enumerate() {
            text.push_str(&head(id, &kernel_function_name(*kernel, index), *ty));
            text.push_str(&call);
            text.push_str(&format!("    return {}\n}}\n", results[index]));
            id += 1;
        }
        if info.results != [Type::I8] {
            continue;
        }
        let flag = &results[0];
        let (taken, other) = (format!("v{}", first + 1), format!("v{}", first + 2));
        text.push_str(&head(id, &kernel_branch_name(*kernel), Type::I64));
        text.push_str(&call);
        text.push_str(&format!(
            "    brif {flag}, block1, block2\nblock1:\n    {taken} = iconst.i64 {KERNEL_TAKEN}\n    return {taken}\nblock2:\n    {other} = iconst.i64 {KERNEL_NOT_TAKEN}\n    return {other}\n}}\n"
        ));
        id += 1;
        let picked = format!("v{}", first + 3);
        text.push_str(&head(id, &kernel_select_name(*kernel), Type::I64));
        text.push_str(&format!(
            "    {taken} = iconst.i64 {KERNEL_TAKEN}\n    {other} = iconst.i64 {KERNEL_NOT_TAKEN}\n"
        ));
        text.push_str(&call);
        text.push_str(&format!(
            "    {picked} = select.i64 {flag}, {taken}, {other}\n    return {picked}\n}}\n"
        ));
        id += 1;
    }
    text
}

fn kernel_branch_name(kernel: Kernel) -> String {
    format!("{}_br", kernel.name().replace('.', "_"))
}

fn kernel_select_name(kernel: Kernel) -> String {
    format!("{}_sel", kernel.name().replace('.', "_"))
}

fn kernel_function_names(kernel: Kernel) -> Vec<String> {
    let info = kernel.info();
    let mut names: Vec<String> = (0..info.results.len()).map(|result| kernel_function_name(kernel, result)).collect();
    if info.results == [Type::I8] {
        names.push(kernel_branch_name(kernel));
        names.push(kernel_select_name(kernel));
    }
    names
}

fn kernel_inputs(kernel: Kernel, seed: u64) -> Vec<Vec<u128>> {
    let r = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let q = (seed ^ 0x5bd1_e995).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let max = u64::MAX;
    let sign = 1u64 << 63;
    let word = [r, q, r ^ q, q | 1];
    let mut top = word;
    top[3] = top[3].wrapping_add(1);
    let pairs: [([u64; 4], [u64; 4]); 9] = [
        ([max, max, max, 0], [1, 0, 0, 0]),
        ([0, 0, 0, 0], [1, 0, 0, 0]),
        ([max, max, max, max], [max, max, max, max]),
        ([0, 0, 0, sign], [0, 0, 0, 0]),
        ([0, 0, 0, 0], [0, 0, 0, sign]),
        (word, word),
        (word, top),
        ([max, 0, max, 0], [max, 1, 0, max]),
        (word, [q, r, q.rotate_left(17), r ^ max]),
    ];
    let words: [[u64; 4]; 3] = [[0, 0, 0, 1], word, [r | 1, max, 0, q | sign]];
    let wide = |limbs: &[u64]| limbs.iter().map(|limb| u128::from(*limb)).collect::<Vec<u128>>();
    let info = kernel.info();
    if kernel == Kernel::U256DivRem {
        let mixed = r ^ q;
        let divisions: [([u64; 4], [u64; 4]); 24] = [
            (word, [0, 0, 0, 0]),
            ([1, 0, 0, 0], [2, 0, 0, 0]),
            ([max, 0, 0, 0], [7, 0, 0, 0]),
            (word, [1, 0, 0, 0]),
            (word, [0, 1, 0, 0]),
            (word, [0, 1 << 32, 0, 0]),
            ([max, max, max, max], [0, 0, 0, sign]),
            ([r, q, 0, 0], [q | 1, 0, 0, 0]),
            ([r, q, mixed, 0], [r | 3, 0, 0, 0]),
            (word, [max, 0, 0, 0]),
            (word, [r | 3, 1, 0, 0]),
            ([r, q, mixed, 0], [r, q | 3, 0, 0]),
            ([r, q, 0, 0], [r | 3, 1, 0, 0]),
            (word, [r, q, 5, 0]),
            ([r, q, mixed | 1, 0], [r, q, 1, 0]),
            ([max, max, max, max], [max, max, max, max]),
            ([max, max, max, max], [3, 0, 0, 1]),
            ([max, max, max, max], [max, 0, 0, 0]),
            (word, top),
            ([0xb3eb_2c02_a0f7_d36a, 0, 0, 0x27f0_3eb1_53d0_9d2b], [0x800_0000, 1, 0, 1]),
            ([0xbb46_a71b_d6b2_d7e6, 1, sign, 0x6341_22a5_ed46_1931], [sign, 0, sign, 0]),
            ([0, 0, 0, sign - 1], [0x4_0000_0000, 0, sign - 1, 0]),
            ([max, 0, 0, sign - 1], [0x0e31_7d74_b7d6_f52a, 0, sign - 1, 0]),
            ([q, r, mixed, max], [mixed | sign, 0, 0, 0]),
        ];
        let mut inputs: Vec<Vec<u128>> = divisions
            .iter()
            .map(|(a, b)| wide(&[a.as_slice(), b.as_slice()].concat()))
            .collect();
        let mut state = seed ^ 0x517c_c1b7_2722_0a95;
        for _ in 0..8 {
            let mut next = || {
                state = state.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(0xbf58_476d_1ce4_e5b9);
                let x = state;
                state = state ^ (state >> 31);
                [x, state.rotate_left(13), x ^ state.rotate_left(29), state.rotate_left(47)]
            };
            let a = next();
            let b = next();
            inputs.push(wide(&[a.as_slice(), b.as_slice()].concat()));
        }
        return inputs;
    }
    if kernel.is_shift() {
        let mut amounts = super::generate::KERNEL_SHIFT_EDGES.to_vec();
        amounts.push(r % 512);
        let mut inputs = Vec::new();
        for limbs in &words[1..] {
            for amount in &amounts {
                let mut input = wide(limbs);
                input.push(u128::from(*amount));
                inputs.push(input);
            }
        }
        return inputs;
    }
    if info.operands.len() == 12 {
        let zero = [0u64; 4];
        let one = [1u64, 0, 0, 0];
        let all = [max, max, max, max];
        let mixed = r ^ q;
        let moduli = [zero, one, all, word, top, [q | 1, r, mixed, 0], [r, max, 1, q]];
        let mut inputs = Vec::new();
        for (a, b) in &pairs {
            for m in &moduli {
                inputs.push(wide(&[a.as_slice(), b.as_slice(), m.as_slice()].concat()));
            }
        }
        let mut state = seed ^ 0x9e37_79b9_7f4a_7c15;
        for _ in 0..16 {
            let mut next = || {
                state = state.wrapping_mul(0xbf58_476d_1ce4_e5b9).wrapping_add(0x94d0_49bb_1331_11eb);
                let x = state;
                state = state ^ (state >> 29);
                [x ^ (state << 13), state, x.rotate_left(17), state.rotate_left(41)]
            };
            let a = next();
            let b = next();
            let m = next();
            inputs.push(wide(&[a.as_slice(), b.as_slice(), m.as_slice()].concat()));
        }
        inputs.push(wide(
            &[
                [max, max, max, 0].as_slice(),
                [max, max, max, 0].as_slice(),
                [0, max, max, 1].as_slice(),
            ]
            .concat(),
        ));
        return inputs;
    }
    if info.operands.len() == 8 {
        let mut inputs: Vec<Vec<u128>> = pairs.iter().map(|(a, b)| wide(&[a.as_slice(), b.as_slice()].concat())).collect();
        if kernel == Kernel::U256Exp {
            let mut state = seed ^ 0x2545_f491_4f6c_dd1d;
            for _ in 0..4 {
                let mut next = || {
                    state = state.wrapping_mul(0xbf58_476d_1ce4_e5b9).wrapping_add(0x94d0_49bb_1331_11eb);
                    let x = state;
                    state = state ^ (state >> 33);
                    [x, state.rotate_left(7), x ^ state.rotate_left(19), state.rotate_left(53)]
                };
                let a = next();
                let b = next();
                inputs.push(wide(&[a.as_slice(), b.as_slice()].concat()));
            }
        }
        return inputs;
    }
    let mut inputs: Vec<Vec<u128>> = words.iter().map(|limbs| wide(limbs)).collect();
    inputs.push(vec![0; 4]);
    inputs.push(wide(&[1, 0, 0, 0]));
    inputs.push(wide(&[0, sign, 0, 0]));
    inputs
}

fn known_kernel_cases() -> Vec<(Kernel, Vec<u128>, Vec<u128>)> {
    let w = |limbs: [u64; 4]| limbs.map(u128::from);
    let operands = |parts: &[[u128; 4]]| parts.iter().flat_map(|part| part.iter().copied()).collect::<Vec<_>>();
    let max = w([u64::MAX; 4]);
    let one = [1u128, 0, 0, 0];
    let zero = [0u128; 4];
    let cases: [(Kernel, Vec<[u128; 4]>, Vec<u128>); 16] = [
        (
            Kernel::U256AddMod,
            vec![w([5, 0, 0, 0]), w([7, 0, 0, 0]), w([6, 0, 0, 0])],
            vec![0, 0, 0, 0],
        ),
        (Kernel::U256AddMod, vec![max, one, w([7, 0, 0, 0])], vec![2, 0, 0, 0]),
        (
            Kernel::U256AddMod,
            vec![max, max, w([u64::MAX - 1, u64::MAX, u64::MAX, u64::MAX])],
            vec![2, 0, 0, 0],
        ),
        (Kernel::U256AddMod, vec![max, one, one], vec![0, 0, 0, 0]),
        (
            Kernel::U256MulMod,
            vec![w([0, 0, 1, 0]), w([0, 0, 1, 0]), w([u64::MAX, u64::MAX, u64::MAX, u64::MAX])],
            vec![1, 0, 0, 0],
        ),
        (
            Kernel::U256MulMod,
            vec![w([10, 0, 0, 0]), w([10, 0, 0, 0]), w([7, 0, 0, 0])],
            vec![2, 0, 0, 0],
        ),
        (Kernel::U256MulMod, vec![max, max, w([0, 0, 0, 1 << 63])], vec![1, 0, 0, 0]),
        (Kernel::U256MulMod, vec![max, max, max], vec![0, 0, 0, 0]),
        (Kernel::U256Exp, vec![w([2, 0, 0, 0]), w([255, 0, 0, 0])], vec![0, 0, 0, 1 << 63]),
        (Kernel::U256Exp, vec![w([3, 0, 0, 0]), w([5, 0, 0, 0])], vec![243, 0, 0, 0]),
        (Kernel::U256Exp, vec![zero, zero], vec![1, 0, 0, 0]),
        (Kernel::U256Exp, vec![max, w([2, 0, 0, 0])], vec![1, 0, 0, 0]),
        (Kernel::U256Exp, vec![max, w([3, 0, 0, 0])], vec![u64::MAX as u128; 4]),
        (
            Kernel::U256DivRem,
            vec![w([10, 0, 0, 0]), w([3, 0, 0, 0])],
            vec![3, 0, 0, 0, 1, 0, 0, 0],
        ),
        (
            Kernel::U256DivRem,
            vec![w([0, 0, 0, 1]), w([3, 0, 0, 0])],
            vec![6148914691236517205, 6148914691236517205, 6148914691236517205, 0, 1, 0, 0, 0],
        ),
        (
            Kernel::U256DivRem,
            vec![max, w([2, 0, 0, 0])],
            vec![u64::MAX as u128, u64::MAX as u128, u64::MAX as u128, (1u128 << 63) - 1, 1, 0, 0, 0],
        ),
    ];
    cases
        .into_iter()
        .map(|(kernel, parts, expected)| (kernel, operands(&parts), expected))
        .collect()
}

fn check_known_kernel_answers(cases: &[(Kernel, Vec<u128>, Vec<u128>)]) -> Result<(), String> {
    for (kernel, operands, expected) in cases {
        let got = kernel.eval(operands);
        if got != *expected {
            return Err(format!("{kernel} operands={operands:?} expected={expected:?} got={got:?}"));
        }
    }
    Ok(())
}

pub fn check_kernels(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(&kernel_module()).expect("valid kernel module");
    let known = known_kernel_cases();
    if let Err(detail) = check_known_kernel_answers(&known) {
        return Err(native_violation(seed, "KernelKnownAnswerFailed", detail, &module));
    }
    verify_module(&module).expect("kernel module verifies");
    let mut known_calls = Vec::new();
    let mut known_expected = Vec::new();
    for (kernel, operands, expected) in &known {
        for (index, want) in expected.iter().enumerate() {
            known_calls.push((kernel_function_name(*kernel, index), operands.clone()));
            known_expected.push(crate::ir::check::canonical_result(kernel.info().results[index], *want));
        }
    }
    let interpreted = crate::ir::check::interpret(&module, &known_calls);
    for ((call, want), got) in known_calls.iter().zip(&known_expected).zip(&interpreted) {
        match &got.result {
            Ok(values) if values.first() == Some(want) => {}
            Ok(values) => {
                return Err(native_violation(
                    seed,
                    "KernelKnownAnswerFailed",
                    format!("{} operands={:?} expected={want:#x} interp={values:x?}", call.0, call.1),
                    &module,
                ));
            }
            Err(trap) => {
                return Err(native_violation(
                    seed,
                    "KernelKnownAnswerFailed",
                    format!("{} operands={:?} trapped in interpreter: {trap:?}", call.0, call.1),
                    &module,
                ));
            }
        }
    }
    let mut calls = known_calls;
    for kernel in Kernel::ALL {
        let inputs = kernel_inputs(*kernel, seed);
        for name in kernel_function_names(*kernel) {
            for input in &inputs {
                calls.push((name.clone(), input.clone()));
            }
        }
    }
    let dir = settings.work.join(format!("kernels-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let require_native = native::host_is_aarch64();
    let outcome = native_outcome(&module, &calls, &dir);
    let res = if let Some(count) = outcome.accepted_calls() {
        stats.native_calls += count as u64;
        Ok(())
    } else if matches!(&outcome, NativeOutcome::Unsupported(_)) && !require_native {
        Ok(())
    } else {
        Err(native_violation(
            seed,
            "KernelWorkloadFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        ))
    };
    let _ = std::fs::remove_dir_all(&dir);
    res
}

const WIDE_MEMOPS_BUF_BYTES: u64 = 1056;

const WIDE_COPY_LENS: [u64; 12] = [17, 63, 65, 72, 96, 100, 127, 168, 200, 255, 256, 257];

const WIDE_MOVE_LENS: [u64; 7] = [65, 96, 168, 200, 255, 256, 257];

const WIDE_MOVE_PLACES: [(u64, u64); 4] = [(11, 3), (43, 3), (3, 11), (3, 43)];

const WIDE_SET_LENS: [u64; 8] = [65, 100, 168, 256, 300, 511, 512, 513];

fn wide_memops_function(text: &mut String, id: usize, name: &str, op: &str) {
    let words = WIDE_MEMOPS_BUF_BYTES;
    text.push_str(&format!(
        r#"func f{id} "{name}" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = data_addr d0 + 0
    v3 = iconst.i64 0
    jump block1(v3)
block1(v4: i64):
    v5 = bitcast.ptr v4
    v6 = iadd.ptr v2, v5
    v7 = iconst.i64 1
    v8 = iadd.i64 v4, v7
    v9 = imul.i64 v8, v0
    v10 = bxor.i64 v9, v1
    store v10, [v6 + 0] align 8
    v11 = iconst.i64 8
    v12 = iadd.i64 v4, v11
    v13 = iconst.i64 {words}
    v14 = icmp ult v12, v13
    brif v14, block1(v12), block2
block2:
{op}    v20 = iconst.i64 0
    v21 = iconst.i64 0
    jump block3(v20, v21)
block3(v22: i64, v23: i64):
    v24 = bitcast.ptr v22
    v25 = iadd.ptr v2, v24
    v26 = load.i64 [v25 + 0] align 8
    v27 = iconst.i64 1099511628211
    v28 = imul.i64 v23, v27
    v29 = bxor.i64 v28, v26
    v30 = iconst.i64 8
    v31 = iadd.i64 v22, v30
    v32 = iconst.i64 {words}
    v33 = icmp ult v31, v32
    brif v33, block3(v31, v29), block4
block4:
    return v29
}}
"#
    ));
}

pub fn wide_memops_module() -> (Module, Vec<String>) {
    let mut text = format!("data d0 \"wide_memops_buf\" local default align 16 mut zeros {WIDE_MEMOPS_BUF_BYTES}\n");
    let mut names = Vec::new();
    for len in WIDE_COPY_LENS {
        let name = format!("wide_copy_{len}");
        let op =
            format!("    v15 = data_addr d0 + 525\n    v16 = data_addr d0 + 3\n    v17 = iconst.i64 {len}\n    memcpy v15, v16, v17\n");
        wide_memops_function(&mut text, names.len(), &name, &op);
        names.push(name);
    }
    for (dst, src) in WIDE_MOVE_PLACES {
        for len in WIDE_MOVE_LENS {
            let name = format!("wide_move_{dst}_{src}_{len}");
            let op = format!(
                "    v15 = data_addr d0 + {dst}\n    v16 = data_addr d0 + {src}\n    v17 = iconst.i64 {len}\n    memmove v15, v16, v17\n"
            );
            wide_memops_function(&mut text, names.len(), &name, &op);
            names.push(name);
        }
    }
    for (kind, byte) in [("zero", "iconst.i8 0"), ("const", "iconst.i8 167"), ("var", "trunc.i8 v1")] {
        for len in WIDE_SET_LENS {
            let name = format!("wide_set_{kind}_{len}");
            let op = format!("    v15 = data_addr d0 + 7\n    v16 = {byte}\n    v17 = iconst.i64 {len}\n    memset v15, v16, v17\n");
            wide_memops_function(&mut text, names.len(), &name, &op);
            names.push(name);
        }
    }
    let module = parse_module(&text).expect("valid wide memops module");
    verify_module(&module).expect("wide memops module verifies");
    (module, names)
}

pub fn check_wide_memops(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let (module, names) = wide_memops_module();
    let inputs = [
        vec![
            u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1),
            u128::from(seed ^ 0x0f1e_2d3c_4b5a_6978),
        ],
        vec![0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210],
    ];
    let mut calls = Vec::new();
    for name in &names {
        for input in &inputs {
            calls.push((name.clone(), input.clone()));
        }
    }
    let dir = settings.work.join(format!("wide-memops-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let outcome = native_outcome(&module, &calls, &dir);
    let res = if let Some(count) = outcome.accepted_calls() {
        stats.native_calls += count as u64;
        Ok(())
    } else if matches!(&outcome, NativeOutcome::Unsupported(_)) {
        Ok(())
    } else {
        Err(native_violation(
            seed,
            "WideMemopsFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        ))
    };
    let _ = std::fs::remove_dir_all(&dir);
    res
}

pub const BRIF_CHAIN_MODULE: &str = r#"func f0 "any_nonzero_12" export default c (i64, i64, i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
    v6 = imul.i64 v0, v1
    v7 = imul.i64 v1, v2
    v8 = imul.i64 v2, v3
    v9 = imul.i64 v3, v4
    v10 = imul.i64 v4, v5
    v11 = imul.i64 v5, v0
    v12 = iconst.i64 7
    v13 = iconst.i64 9
    brif v0, block12(v12), block1
block1:
    brif v1, block12(v12), block2
block2:
    brif v2, block12(v12), block3
block3:
    brif v3, block12(v12), block4
block4:
    brif v4, block12(v12), block5
block5:
    brif v5, block12(v12), block6
block6:
    brif v6, block12(v12), block7
block7:
    brif v7, block12(v12), block8
block8:
    brif v8, block12(v12), block9
block9:
    brif v9, block12(v12), block10
block10:
    brif v10, block12(v12), block11
block11:
    brif v11, block12(v12), block13
block12(v14: i64):
    return v14
block13:
    v15 = iadd.i64 v0, v13
    return v15
}
func f1 "side_entry" export default c (i64, i64, i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
    v6 = imul.i64 v0, v1
    v7 = imul.i64 v1, v2
    v8 = imul.i64 v2, v3
    v9 = imul.i64 v3, v4
    v10 = imul.i64 v4, v5
    v11 = imul.i64 v5, v0
    v12 = iconst.i64 7
    v13 = iconst.i64 9
    v14 = iconst.i64 3
    v15 = band.i64 v5, v14
    brif v15, block1, block6
block1:
    brif v0, block13(v12), block2
block2:
    brif v1, block13(v12), block3
block3:
    brif v2, block13(v12), block4
block4:
    brif v3, block13(v12), block5
block5:
    brif v4, block13(v12), block6
block6:
    brif v6, block13(v12), block7
block7:
    brif v7, block13(v12), block8
block8:
    brif v8, block13(v12), block9
block9:
    brif v9, block13(v12), block10
block10:
    brif v10, block13(v12), block11
block11:
    brif v11, block13(v12), block12
block12:
    v16 = iadd.i64 v0, v13
    return v16
block13(v17: i64):
    return v17
}
"#;

pub fn check_brif_chains(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(BRIF_CHAIN_MODULE).expect("valid brif chain module");
    verify_module(&module).expect("brif chain module verifies");
    let r = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let inputs: [[u128; 6]; 6] = [
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1],
        [0, 0, 0, 0, 0, 4],
        [1, 0, 0, 0, 0, 0],
        [0, 0, 0, 3, 5, 0],
        [0, r, 0, 0, r >> 7, (r & 0xff) << 2],
    ];
    let calls: Vec<(String, Vec<u128>)> = ["any_nonzero_12", "side_entry"]
        .iter()
        .flat_map(|name| inputs.iter().map(|args| (name.to_string(), args.to_vec())))
        .collect();
    let dir = settings.work.join(format!("brif-chains-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let outcome = native_outcome(&module, &calls, &dir);
    let res = match outcome.accepted_calls() {
        Some(count) => {
            stats.native_calls += count as u64;
            Ok(())
        }
        None => Err(native_violation(
            seed,
            "BrifChainFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        )),
    };
    let _ = std::fs::remove_dir_all(&dir);
    res
}

pub const UNSIGNED_REDUCE_MODULE: &str = r#"func f0 "max_u8" export default c (i64, i64) -> (i8) {
    ss0 = slot 16 align 16
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    store v0, [v2 + 0] align 8
    store v1, [v2 + 8] align 8
    v3 = load.v128 [v2 + 0] align 16
    v4 = vreduce_max_u.i8x16 v3
    return v4
}
func f1 "min_u8" export default c (i64, i64) -> (i8) {
    ss0 = slot 16 align 16
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    store v0, [v2 + 0] align 8
    store v1, [v2 + 8] align 8
    v3 = load.v128 [v2 + 0] align 16
    v4 = vreduce_min_u.i8x16 v3
    return v4
}
func f2 "max_u16" export default c (i64, i64) -> (i16) {
    ss0 = slot 16 align 16
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    store v0, [v2 + 0] align 8
    store v1, [v2 + 8] align 8
    v3 = load.v128 [v2 + 0] align 16
    v4 = vreduce_max_u.i16x8 v3
    return v4
}
func f3 "min_u16" export default c (i64, i64) -> (i16) {
    ss0 = slot 16 align 16
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    store v0, [v2 + 0] align 8
    store v1, [v2 + 8] align 8
    v3 = load.v128 [v2 + 0] align 16
    v4 = vreduce_min_u.i16x8 v3
    return v4
}
func f4 "max_u32" export default c (i64, i64) -> (i32) {
    ss0 = slot 16 align 16
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    store v0, [v2 + 0] align 8
    store v1, [v2 + 8] align 8
    v3 = load.v128 [v2 + 0] align 16
    v4 = vreduce_max_u.i32x4 v3
    return v4
}
func f5 "min_u32" export default c (i64, i64) -> (i32) {
    ss0 = slot 16 align 16
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    store v0, [v2 + 0] align 8
    store v1, [v2 + 8] align 8
    v3 = load.v128 [v2 + 0] align 16
    v4 = vreduce_min_u.i32x4 v3
    return v4
}
"#;

pub fn check_unsigned_reduces(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(UNSIGNED_REDUCE_MODULE).expect("valid unsigned reduce module");
    verify_module(&module).expect("unsigned reduce module verifies");
    let r = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let inputs: [[u128; 2]; 4] = [
        [0x8000_0000_0000_0002, 0x7fff_ffff_0000_0001],
        [0x0003_0004_0005_0f00, 0x8000_0001_7fff_0002],
        [0x0101_7f02_80ff_0310, 0x7f7f_0180_0201_7e05],
        [u128::from(r), u128::from(r.rotate_left(31) | 0x8080_8080_8080_8080)],
    ];
    let calls: Vec<(String, Vec<u128>)> = ["max_u8", "min_u8", "max_u16", "min_u16", "max_u32", "min_u32"]
        .iter()
        .flat_map(|name| inputs.iter().map(|args| (name.to_string(), args.to_vec())))
        .collect();
    let dir = settings.work.join(format!("unsigned-reduces-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let outcome = native_outcome(&module, &calls, &dir);
    let res = match outcome.accepted_calls() {
        Some(count) => {
            stats.native_calls += count as u64;
            Ok(())
        }
        None => Err(native_violation(
            seed,
            "UnsignedReduceFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        )),
    };
    let _ = std::fs::remove_dir_all(&dir);
    res
}

pub const SELECT_FLAGS_MODULE: &str = r#"func f0 "select_pair" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = icmp ult v0, v1
    v5 = select.i64 v4, v2, v3
    v6 = select.i64 v4, v3, v2
    v7 = iconst.i64 8
    v8 = ishl.i64 v6, v7
    v9 = iadd.i64 v5, v8
    return v9
}
func f1 "select_bool" export default c (i8, i64, i64) -> (i64) {
block0(v0: i8, v1: i64, v2: i64):
    v3 = select.i64 v0, v1, v2
    v4 = select.i64 v0, v2, v1
    v5 = iconst.i64 8
    v6 = ishl.i64 v4, v5
    v7 = iadd.i64 v3, v6
    return v7
}
"#;

pub fn check_select_flags(seed: u64, settings: &crate::programs::Settings, stats: &mut Stats) -> Result<(), Violation> {
    let module = parse_module(SELECT_FLAGS_MODULE).expect("valid select flags module");
    verify_module(&module).expect("select flags module verifies");
    let r = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) & 0xff);
    let calls: Vec<(String, Vec<u128>)> = vec![
        ("select_pair".to_string(), vec![1, 2, 0x10, 0x20]),
        ("select_pair".to_string(), vec![2, 1, 0x10, 0x20]),
        ("select_pair".to_string(), vec![r, r ^ 1, 0x30, r]),
        ("select_bool".to_string(), vec![1, 0x10, 0x20]),
        ("select_bool".to_string(), vec![0, 0x10, 0x20]),
        ("select_bool".to_string(), vec![r & 1, r, 0x40]),
    ];
    let dir = settings.work.join(format!("select-flags-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let outcome = native_outcome(&module, &calls, &dir);
    let res = match outcome.accepted_calls() {
        Some(count) => {
            stats.native_calls += count as u64;
            Ok(())
        }
        None => Err(native_violation(
            seed,
            "SelectFlagsFailed",
            format!("{}: {}", outcome.class(), outcome.detail()),
            &module,
        )),
    };
    let _ = std::fs::remove_dir_all(&dir);
    res
}
