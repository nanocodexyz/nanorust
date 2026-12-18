// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust-ir "%t.dir" | %FileCheck "%s"

// CHECK: C53_DIRECT_EMITTER_OPS_OK

#if 0
# PY_START
import os
import pathlib
import subprocess
import sys

nanorust_ir = sys.argv[2]
root = pathlib.Path(sys.argv[3])

nir = r"""
func f0 "shift128_var_ops" export default c (i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64):
    v3 = zext.i128 v0
    v4 = zext.i128 v1
    v5 = iconst.i128 64
    v6 = ishl.i128 v4, v5
    v7 = bor.i128 v3, v6
    v8 = zext.i128 v2
    v9 = ishl.i128 v7, v8
    v10 = ushr.i128 v7, v8
    v11 = sshr.i128 v7, v8
    v12 = bxor.i128 v9, v10
    v13 = bxor.i128 v12, v11
    v14 = trunc.i64 v13
    v15 = ushr.i128 v13, v5
    v16 = trunc.i64 v15
    v17 = bxor.i64 v14, v16
    return v17
}

func f1 "popcnt_and_mulhi_ops" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = popcnt.i64 v0
    v3 = trunc.i32 v0
    v4 = popcnt.i32 v3
    v5 = zext.i64 v4
    v6 = trunc.i16 v0
    v7 = popcnt.i16 v6
    v8 = zext.i64 v7
    v9 = trunc.i8 v0
    v10 = popcnt.i8 v9
    v11 = zext.i64 v10
    v12 = umulhi.i64 v0, v1
    v13 = smulhi.i64 v0, v1
    v14 = trunc.i32 v1
    v15 = umulhi.i32 v3, v14
    v16 = smulhi.i32 v3, v14
    v17 = zext.i64 v15
    v18 = sext.i64 v16
    v19 = trunc.i16 v1
    v20 = umulhi.i16 v6, v19
    v21 = smulhi.i16 v6, v19
    v22 = zext.i64 v20
    v23 = sext.i64 v21
    v24 = trunc.i8 v1
    v25 = umulhi.i8 v9, v24
    v26 = smulhi.i8 v9, v24
    v27 = zext.i64 v25
    v28 = sext.i64 v26
    v29 = bxor.i64 v2, v5
    v30 = bxor.i64 v29, v8
    v31 = bxor.i64 v30, v11
    v32 = bxor.i64 v31, v12
    v33 = bxor.i64 v32, v13
    v34 = bxor.i64 v33, v17
    v35 = bxor.i64 v34, v18
    v36 = bxor.i64 v35, v22
    v37 = bxor.i64 v36, v23
    v38 = bxor.i64 v37, v27
    v39 = bxor.i64 v38, v28
    return v39
}

func f2 "non_rpo_block_local_reuse" export default c (i64, i64, i64) -> (i64) {
    ss0 = slot 16 align 8
block0(v0: i64, v1: i64, v2: i64):
    v3 = stack_addr ss0 + 0
    store v0, [v3 + 0] align 8
    store v1, [v3 + 8] align 8
    v4 = iconst.i64 0
    jump block1(v4, v0, v1)
block2(v10: i64, v11: i64, v12: i64):
    v13 = load.i64 [v3 + 0] align 8
    v14 = load.i64 [v3 + 8] align 8
    v15 = iadd.i64 v11, v13
    v16 = bxor.i64 v12, v14
    v17 = iadd.i64 v15, v16
    v18 = imul.i64 v15, v16
    v19 = isub.i64 v17, v18
    v20 = bxor.i64 v19, v15
    v21 = iadd.i64 v20, v16
    v22 = bxor.i64 v21, v17
    v23 = iadd.i64 v22, v18
    v24 = bxor.i64 v23, v19
    v25 = iadd.i64 v24, v20
    v26 = bxor.i64 v25, v21
    v27 = iadd.i64 v26, v22
    v28 = bxor.i64 v27, v23
    v29 = iadd.i64 v28, v24
    v30 = bxor.i64 v29, v25
    v31 = iadd.i64 v30, v10
    store v31, [v3 + 0] align 8
    v32 = iconst.i64 1
    v33 = iadd.i64 v10, v32
    jump block1(v33, v31, v30)
block1(v5: i64, v6: i64, v7: i64):
    v8 = icmp ult v5, v2
    brif v8, block2(v5, v6, v7), block3(v6, v7)
block3(v40: i64, v41: i64):
    v42 = bxor.i64 v40, v41
    v43 = iconst.i64 777
    v44, v45 = atomic_cas.i64 seq_cst acquire v3, v40, v43
    v46 = zext.i64 v45
    v47 = bxor.i64 v42, v44
    v48 = iadd.i64 v47, v46
    return v48
}
"""

nir_path = root / "c53_ops.nir"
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
extern uint64_t shift128_var_ops(uint64_t, uint64_t, uint64_t);
extern uint64_t popcnt_and_mulhi_ops(uint64_t, uint64_t);
extern uint64_t non_rpo_block_local_reuse(uint64_t, uint64_t, uint64_t);
int main(void) {
    uint64_t s = 0;
    const uint64_t shifts[] = {0, 1, 7, 31, 63, 64, 65, 95, 127};
    for (size_t i = 0; i < sizeof(shifts)/sizeof(shifts[0]); i++) {
        s ^= shift128_var_ops(0x0123456789abcdefULL, 0xfedcba9876543210ULL, shifts[i]);
        s ^= shift128_var_ops(0xffffffffffffffffULL, 0x7fffffffffffffffULL, shifts[i]);
        s ^= shift128_var_ops(0, 0x8000000000000000ULL, shifts[i]);
    }
    uint64_t p = popcnt_and_mulhi_ops(0, 0)
               ^ popcnt_and_mulhi_ops(0x5555555555555555ULL, 0xaaaaaaaaaaaaaaaaULL)
               ^ popcnt_and_mulhi_ops(0xffffffffffffffffULL, 0x8000000000000001ULL)
               ^ popcnt_and_mulhi_ops(0x123456789abcdef0ULL, 0xf0edcba987654321ULL);
    uint64_t r = non_rpo_block_local_reuse(0x1122334455667788ULL, 0x99aabbccddeeff00ULL, 16);
    printf("%016llx %016llx %016llx\n",
           (unsigned long long)s, (unsigned long long)p, (unsigned long long)r);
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
print("C53_DIRECT_EMITTER_OPS_OK")
# PY_END
#endif
