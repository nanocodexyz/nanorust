// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust-ir "%t.dir" | %FileCheck "%s"

// CHECK: C54_DIRECT_DETERMINISM_OK
// CHECK: C54_DIRECT_PARITY_OK
// CHECK: C54_DIRECT_FLOAT_AND_LARGE_FRAME_OK

#if 0
# PY_START
import os
import pathlib
import subprocess
import sys

nanorust_ir = sys.argv[2]
root = pathlib.Path(sys.argv[3])

nir = r"""
func f0 "leaf_tiny" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iadd.i64 v0, v1
    v3 = iconst.i64 19
    v4 = bxor.i64 v2, v3
    return v4
}

func f1 "helper_mix" export default c (i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64):
    v3 = imul.i64 v0, v1
    v4 = iadd.i64 v3, v2
    return v4
}

func f2 "direct_rax_lookahead_and_reuse" export default c (i64, i64) -> (i64) {
    ss0 = slot 8 align 8
    ss1 = slot 8 align 8
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    store v0, [v2 + 0] align 8
    v3 = stack_addr ss1 + 0
    store v1, [v3 + 0] align 8
    v4 = load.i64 [v2 + 0] align 8
    v5 = iconst.i64 7
    v6 = iadd.i64 v4, v5
    v7 = stack_addr ss0 + 0
    store v6, [v7 + 0] align 8
    v8 = load.i64 [v7 + 0] align 8
    v9 = iconst.i64 3
    v10 = imul.i64 v8, v9
    v11 = call f1(v10, v1, v4)
    v12 = call f1(v11, v8, v0)
    v13 = stack_addr ss1 + 0
    store v12, [v13 + 0] align 8
    v14 = load.i64 [v13 + 0] align 8
    v15 = iconst.i64 0
    jump block1(v15, v14)
block1(v16: i64, v17: i64):
    v18 = iconst.i64 24
    v19 = icmp ult v16, v18
    brif v19, block2, block3
block2:
    v20 = load.i64 [v2 + 0] align 8
    v21 = iconst.i64 5
    v22 = iadd.i64 v17, v21
    v23 = bxor.i64 v22, v20
    v24 = iadd.i64 v23, v16
    v25 = call f1(v24, v16, v20)
    v26 = iconst.i64 1
    v27 = iadd.i64 v16, v26
    jump block1(v27, v25)
block3:
    return v17
}

func f3 "direct_float_ops" export default c (f64, f32, i64, i32) -> (f64) {
block0(v0: f64, v1: f32, v2: i64, v3: i32):
    v4 = fpromote.f64 v1
    v5 = fadd.f64 v0, v4
    v6 = fcvt_from_sint.f64 v2
    v7 = fcvt_from_uint.f32 v3
    v8 = fpromote.f64 v7
    v9 = fmul.f64 v5, v6
    v10 = fsub.f64 v9, v8
    v11 = fabs.f64 v10
    v12 = sqrt.f64 v11
    v13 = fneg.f64 v12
    v14 = fcmp olt v13, v0
    brif v14, block1, block2
block1:
    v15 = fdemote.f32 v12
    v16 = fpromote.f64 v15
    return v16
block2:
    return v13
}

func f4 "direct_large_frame" export default c (i64) -> (i64) {
    ss0 = slot 4608 align 16
block0(v0: i64):
    v1 = stack_addr ss0 + 0
    v2 = iconst.ptr 4096
    v3 = iadd.ptr v1, v2
    store v0, [v3 + 0] align 8
    v4 = load.i64 [v3 + 0] align 8
    v5 = iconst.i64 11
    v6 = iadd.i64 v4, v5
    store v6, [v1 + 0] align 8
    v7 = load.i64 [v1 + 0] align 8
    v8 = bxor.i64 v7, v4
    return v8
}

func f5 "debug_brif_pending_edge_arg" export default c (i64, i64) -> (i64) {
    ss0 = slot 32 align 32
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    store v0, [v2 + 0] align 8
    v3 = iconst.i64 0
    jump block1(v3)
block1(v4: i64):
    v5 = iconst.i64 16
    v6 = icmp ult v4, v5
    brif v6, block2, block4
block2:
    v7 = load.i64 [v2 + 0] align 8
    v8 = iadd.i64 v7, v4
    v9 = icmp eq v8, v1
    v10 = iconst.i64 1
    v11 = iadd.i64 v4, v10
    brif v9, block3, block1(v11)
block3:
    return v4
block4:
    v12 = iconst.i64 999
    return v12
}
"""

nir_path = root / "c54_direct.nir"
nir_path.write_text(nir)

def compile_obj(name, opt_flag):
    obj = root / f"{name}.o"
    env = dict(os.environ)
    env.pop("NANORUST_TIER", None)
    cmd = [nanorust_ir, "codegen"]
    if opt_flag:
        cmd.append("--opt")
    cmd += ["x86_64-unknown-linux-gnu", str(nir_path), str(obj)]
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    assert r.returncode == 0, f"codegen {name} failed: {r.stderr}"
    return obj

o0_t1 = compile_obj("o0_t1", False)
o0_t2 = compile_obj("o0_t2", False)
o3_t1 = compile_obj("o3_t1", True)

b1, b2 = o0_t1.read_bytes(), o0_t2.read_bytes()
assert b1 == b2, f"O0 determinism mismatch: {len(b1)} {len(b2)}"
print("C54_DIRECT_DETERMINISM_OK")

harness = root / "harness.c"
harness.write_text(r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t leaf_tiny(uint64_t, uint64_t);
extern uint64_t direct_rax_lookahead_and_reuse(uint64_t, uint64_t);
extern double direct_float_ops(double, float, int64_t, uint32_t);
extern uint64_t direct_large_frame(uint64_t);
extern uint64_t debug_brif_pending_edge_arg(uint64_t, uint64_t);
static uint64_t fbits(double d) {
    uint64_t u;
    memcpy(&u, &d, sizeof(u));
    return u;
}
int main(void) {
    uint64_t a = leaf_tiny(12345, 67890);
    uint64_t b = direct_rax_lookahead_and_reuse(42, 99);
    double c1 = direct_float_ops(12.5, 3.25f, -7, 4000000000u);
    double c2 = direct_float_ops(-100.0, 1.5f, 5, 17u);
    uint64_t d = direct_large_frame(0x123456789abcdef0ULL);
    uint64_t e1 = debug_brif_pending_edge_arg(100, 107);
    uint64_t e2 = debug_brif_pending_edge_arg(100, 500);
    printf("%016llx %016llx %016llx %016llx %016llx %016llx %016llx\n",
           (unsigned long long)a, (unsigned long long)b,
           (unsigned long long)fbits(c1), (unsigned long long)fbits(c2),
           (unsigned long long)d, (unsigned long long)e1, (unsigned long long)e2);
    return 0;
}
""")

outs = {}
for name, obj in [("o0", o0_t1), ("o3", o3_t1)]:
    exe = root / f"run_{name}"
    r = subprocess.run(["cc", "-O2", str(harness), str(obj), "-o", str(exe)], capture_output=True, text=True)
    assert r.returncode == 0, f"link {name} failed: {r.stderr}"
    run = subprocess.run([str(exe)], capture_output=True, text=True)
    assert run.returncode == 0, f"exec {name} failed: {run.stderr}"
    outs[name] = run.stdout.strip()

assert outs["o0"] == outs["o3"], f"O0 vs O3 mismatch: {outs}"
print("C54_DIRECT_PARITY_OK")
print("C54_DIRECT_FLOAT_AND_LARGE_FRAME_OK")
# PY_END
#endif
