// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust-ir "%t.dir" | %FileCheck "%s"

// CHECK: DIRECT_EMITTER_PARITY_OK

#if 0
# PY_START
import os
import pathlib
import subprocess
import sys

nanorust_ir = sys.argv[2]
root = pathlib.Path(sys.argv[3])

nir = r"""
func f0 "bit_and_div_ops" export default c (i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64):
    v3 = bswap.i64 v0
    v4 = clz.i64 v0
    v5 = ctz.i64 v0
    v6 = ishl.i64 v0, v2
    v7 = ushr.i64 v0, v2
    v8 = sshr.i64 v0, v2
    v9 = iconst.i64 1
    v10 = bor.i64 v1, v9
    v11 = udiv.i64 v0, v10
    v12 = urem.i64 v0, v10
    v13 = sdiv.i64 v0, v10
    v14 = srem.i64 v0, v10
    v15 = bxor.i64 v3, v4
    v16 = bxor.i64 v15, v5
    v17 = bxor.i64 v16, v6
    v18 = bxor.i64 v17, v7
    v19 = bxor.i64 v18, v8
    v20 = bxor.i64 v19, v11
    v21 = bxor.i64 v20, v12
    v22 = bxor.i64 v21, v13
    v23 = bxor.i64 v22, v14
    return v23
}

func f1 "i128_and_float_ops" export default c (i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = zext.i128 v0
    v5 = zext.i128 v1
    v6 = iconst.i128 64
    v7 = ishl.i128 v5, v6
    v8 = bor.i128 v4, v7
    v9 = zext.i128 v2
    v10 = zext.i128 v3
    v11 = ishl.i128 v10, v6
    v12 = bor.i128 v9, v11
    v13 = iadd.i128 v8, v12
    v14 = iconst.i128 19
    v15 = ushr.i128 v13, v14
    v16 = sshr.i128 v13, v14
    v17 = bxor.i128 v15, v16
    v18 = icmp eq v8, v12
    v19 = icmp slt v8, v12
    v20 = icmp ult v8, v12
    v21 = icmp sge v8, v12
    v22 = icmp ugt v8, v12
    v23 = trunc.i64 v17
    v24 = ushr.i128 v17, v6
    v25 = trunc.i64 v24
    v26 = bxor.i64 v23, v25
    v27 = zext.i64 v18
    v28 = zext.i64 v19
    v29 = zext.i64 v20
    v30 = zext.i64 v21
    v31 = zext.i64 v22
    v32 = iadd.i64 v27, v28
    v33 = iadd.i64 v32, v29
    v34 = iadd.i64 v33, v30
    v35 = iadd.i64 v34, v31
    v36 = fconst.f64 0x4023800000000000
    v37 = fconst.f64 0x4004000000000000
    v38 = fadd.f64 v36, v37
    v39 = fsub.f64 v36, v37
    v40 = fmul.f64 v38, v39
    v41 = fdiv.f64 v40, v37
    v42 = bitcast.i64 v41
    v43 = bxor.i64 v26, v35
    v44 = bxor.i64 v43, v42
    return v44
}

func f2 "atomics_and_probe" export default c (i64) -> (i64) {
    ss0 = slot 8 align 8
    ss1 = slot 6144 align 16
block0(v0: i64):
    v1 = stack_addr ss0 + 0
    v2 = stack_addr ss1 + 0
    atomic_store seq_cst v0, v1
    fence seq_cst
    v3 = iconst.i64 17
    v4 = atomic_rmw.i64 add seq_cst v1, v3
    v5 = iconst.i64 5
    v6 = atomic_rmw.i64 sub seq_cst v1, v5
    v7 = iadd.i64 v0, v3
    v8 = isub.i64 v7, v5
    v9 = iconst.i64 999
    v10, v11 = atomic_cas.i64 seq_cst acquire v1, v8, v9
    v12 = atomic_load.i64 seq_cst v1
    store v12, [v2 + 0] align 8
    store v10, [v2 + 4096] align 8
    v13 = load.i64 [v2 + 0] align 8
    v14 = load.i64 [v2 + 4096] align 8
    v15 = zext.i64 v11
    v16 = bxor.i64 v4, v6
    v17 = bxor.i64 v16, v13
    v18 = bxor.i64 v17, v14
    v19 = iadd.i64 v18, v15
    return v19
}

func f3 "many_args_switch_non_rpo" export default c (i64, i64, i64, i64, i64, i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64):
    jump block1
block3:
    v8 = iadd.i64 v1, v2
    v9 = iadd.i64 v3, v4
    v10 = iadd.i64 v5, v8
    v11 = bxor.i64 v10, v9
    jump block2(v11)
block1:
    switch v0, [0: block2(v0), 1: block2(v6), 2: block2(v7)], block3
block2(v12: i64):
    v13 = iadd.i64 v12, v6
    v14 = bxor.i64 v13, v7
    return v14
}
"""

nir_path = root / "direct.nir"
nir_path.write_text(nir)

obj_o0 = root / "o0.o"
obj_o3 = root / "o3.o"
env = dict(os.environ)
env.pop("NANORUST_TIER", None)
for args in [
    [nanorust_ir, "codegen", "x86_64-unknown-linux-gnu", str(nir_path), str(obj_o0)],
    [nanorust_ir, "codegen", "--opt", "x86_64-unknown-linux-gnu", str(nir_path), str(obj_o3)],
]:
    r = subprocess.run(args, env=env, capture_output=True, text=True)
    assert r.returncode == 0, f"codegen failed: {r.stderr}"

harness = root / "harness.c"
harness.write_text(r"""
#include <stdint.h>
#include <stdio.h>
extern uint64_t bit_and_div_ops(uint64_t, uint64_t, uint64_t);
extern uint64_t i128_and_float_ops(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t atomics_and_probe(uint64_t);
extern uint64_t many_args_switch_non_rpo(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
int main(void) {
    uint64_t a = bit_and_div_ops(0x8000000000000001ULL, 0x1234ULL, 5) ^ bit_and_div_ops(0, 7, 13);
    uint64_t b = i128_and_float_ops(0xdeadbeefULL, 0xcafebabeULL, 0x12345678ULL, 0xcafebabeULL)
               ^ i128_and_float_ops(0x1111ULL, 0xffffffffffffffffULL, 0x2222ULL, 0);
    uint64_t c = atomics_and_probe(0x4433221188776655ULL);
    uint64_t d = 0;
    for (uint64_t k = 0; k < 5; k++) {
        d ^= many_args_switch_non_rpo(k, 11, 22, 33, 44, 55, 66, 77);
    }
    printf("%016llx %016llx %016llx %016llx\n",
           (unsigned long long)a, (unsigned long long)b,
           (unsigned long long)c, (unsigned long long)d);
    return 0;
}
""")

outs = []
for name, obj in [("o0", obj_o0), ("o3", obj_o3)]:
    exe = root / f"run_{name}"
    r = subprocess.run(["cc", "-O2", str(harness), str(obj), "-o", str(exe)], capture_output=True, text=True)
    assert r.returncode == 0, f"link {name} failed: {r.stderr}"
    run = subprocess.run([str(exe)], capture_output=True, text=True)
    assert run.returncode == 0, f"exec {name} failed: {run.stderr}"
    outs.append(run.stdout.strip())

assert outs[0] == outs[1], f"O0 vs O3 mismatch: {outs}"
print("DIRECT_EMITTER_PARITY_OK")
# PY_END
#endif
