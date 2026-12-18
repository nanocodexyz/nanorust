// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust-ir %llvm-objdump "%t.dir" | %FileCheck "%s"

// CHECK: C53_CLASSIFIER_SPLIT_OK
// CHECK: C53_HOT_KERNEL_PARITY_OK
// CHECK: C53_HOT_KERNEL_O3_SPEED_OK

#if 0
# PY_START
import os
import pathlib
import re
import subprocess
import sys

nanorust_ir = sys.argv[2]
objdump = sys.argv[3]
root = pathlib.Path(sys.argv[4])

nir = r"""
func f0 "opaque_io_step" import default c (i64) -> (i64)

func f1 "straight_line_init" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iadd.i64 v0, v1
    v3 = bxor.i64 v2, v1
    return v3
}

func f2 "core::fmt::Debug::fmt" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v1
    brif v5, block2, block3
block2:
    v6 = iconst.i64 13
    v7 = rotl.i64 v4, v6
    v8 = bxor.i64 v7, v3
    v9 = iconst.i64 1
    v10 = iadd.i64 v3, v9
    jump block1(v10, v8)
block3:
    return v4
}

func f3 "drop_in_place_vec" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v1
    brif v5, block2, block3
block2:
    v6 = iconst.i64 7
    v7 = imul.i64 v4, v6
    v8 = iadd.i64 v7, v3
    v9 = iconst.i64 1
    v10 = iadd.i64 v3, v9
    jump block1(v10, v8)
block3:
    return v4
}

func f4 "panic_bounds_check_loop" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v1
    brif v5, block2, block3
block2:
    v6 = bxor.i64 v4, v3
    v7 = iconst.i64 1
    v8 = iadd.i64 v3, v7
    jump block1(v8, v6)
block3:
    return v4
}

func f5 "opaque_call_init_loop" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v1
    brif v5, block2, block3
block2:
    v6 = call f0(v4)
    v7 = iconst.i64 1
    v8 = iadd.i64 v3, v7
    jump block1(v8, v6)
block3:
    return v4
}

func f6 "sponge_mix_helper" local default c (i64, i64) -> (i64) inline_always {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 17
    v3 = rotl.i64 v0, v2
    v4 = iconst.i64 11400714819323198485
    v5 = imul.i64 v1, v4
    v6 = bxor.i64 v3, v5
    v7 = iconst.i64 29
    v8 = ushr.i64 v6, v7
    v9 = bxor.i64 v6, v8
    return v9
}

func f7 "sponge_crypto_loop" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v1
    brif v5, block2, block3
block2:
    v6 = call f6(v4, v3)
    v7 = iconst.i64 1
    v8 = iadd.i64 v3, v7
    jump block1(v8, v6)
block3:
    return v4
}

func f8 "vm_dispatch_loop" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v1
    brif v5, block2, block11
block2:
    v6 = iconst.i64 7
    v7 = band.i64 v4, v6
    switch v7, [0: block3, 1: block4, 2: block5, 3: block6, 4: block7, 5: block8, 6: block9, 7: block10], block3
block3:
    v10 = iconst.i64 3
    v11 = iadd.i64 v4, v10
    jump block12(v11)
block4:
    v12 = iconst.i64 5
    v13 = imul.i64 v4, v12
    jump block12(v13)
block5:
    v14 = iconst.i64 11
    v15 = bxor.i64 v4, v14
    jump block12(v15)
block6:
    v16 = iconst.i64 7
    v17 = rotl.i64 v4, v16
    jump block12(v17)
block7:
    v18 = iconst.i64 19
    v19 = iadd.i64 v4, v18
    jump block12(v19)
block8:
    v20 = iconst.i64 13
    v21 = bxor.i64 v4, v20
    jump block12(v21)
block9:
    v22 = iconst.i64 9
    v23 = imul.i64 v4, v22
    jump block12(v23)
block10:
    v24 = iconst.i64 23
    v25 = iadd.i64 v4, v24
    jump block12(v25)
block12(v26: i64):
    v27 = iconst.i64 1
    v28 = iadd.i64 v3, v27
    jump block1(v28, v26)
block11:
    return v4
}

func f9 "nested_array_sum" export default c (ptr, i64, i64) -> (i64) {
block0(v0: ptr, v1: i64, v2: i64):
    v3 = iconst.i64 0
    v4 = iconst.i64 0
    v22 = iconst.ptr 8
    jump block1(v3, v4)
block1(v5: i64, v6: i64):
    v7 = icmp ult v5, v1
    brif v7, block2, block6
block2:
    v8 = iconst.i64 0
    jump block3(v8, v6, v0)
block3(v9: i64, v10: i64, v14: ptr):
    v11 = icmp ult v9, v2
    brif v11, block4, block5
block4:
    v15 = load.i64 [v14 + 0] align 8
    v16 = iadd.i64 v10, v15
    v17 = bxor.i64 v16, v5
    v18 = iconst.i64 1
    v19 = iadd.i64 v9, v18
    v23 = iadd.ptr v14, v22
    jump block3(v19, v17, v23)
block5:
    v20 = iconst.i64 1
    v21 = iadd.i64 v5, v20
    jump block1(v21, v10)
block6:
    return v6
}
"""

nir_path = root / "c53_cls.nir"
nir_path.write_text(nir)

def compile_obj(name, opt_flag, tier=None):
    obj = root / f"{name}.o"
    env = dict(os.environ)
    env["NANORUST_STATS"] = "1"
    if tier is not None:
        env["NANORUST_TIER"] = tier
    else:
        env.pop("NANORUST_TIER", None)
    cmd = [nanorust_ir, "codegen"]
    if opt_flag:
        cmd.append("--opt")
    cmd += ["x86_64-unknown-linux-gnu", str(nir_path), str(obj)]
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    assert r.returncode == 0, f"codegen {name} failed: {r.stderr}"
    return obj, r.stderr

obj_o0, _ = compile_obj("o0", False)
obj_auto, auto_stats = compile_obj("auto", False, tier="auto")
obj_o3, _ = compile_obj("o3", True)

m = re.search(r"opt=Auto .* fast_funcs=(\d+) hot_funcs=(\d+)", auto_stats)
assert m, f"missing Auto stats: {auto_stats}"
fast_n, hot_n = int(m.group(1)), int(m.group(2))
assert fast_n == 5 and hot_n == 4, f"expected 5 fast and 4 hot, got fast={fast_n} hot={hot_n}: {auto_stats}"
print("C53_CLASSIFIER_SPLIT_OK")

harness = root / "harness.c"
harness.write_text(r"""
#include <stdint.h>
#include <stdio.h>
#include <time.h>
uint64_t opaque_io_step(uint64_t x) { return x * 3 + 1; }
extern uint64_t straight_line_init(uint64_t, uint64_t);
extern uint64_t drop_in_place_vec(uint64_t, uint64_t);
extern uint64_t panic_bounds_check_loop(uint64_t, uint64_t);
extern uint64_t opaque_call_init_loop(uint64_t, uint64_t);
extern uint64_t sponge_crypto_loop(uint64_t, uint64_t);
extern uint64_t vm_dispatch_loop(uint64_t, uint64_t);
extern uint64_t nested_array_sum(const uint64_t *, uint64_t, uint64_t);
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
int main(void) {
    uint64_t arr[64];
    for (uint64_t i = 0; i < 64; i++) arr[i] = i * 0x9e3779b97f4a7c15ULL + 7;
    uint64_t a = straight_line_init(17, 29);
    uint64_t b = drop_in_place_vec(a, 12);
    uint64_t c = panic_bounds_check_loop(b, 12);
    uint64_t d = opaque_call_init_loop(c, 8);
    uint64_t t0 = now_ns();
    uint64_t e = sponge_crypto_loop(d, 2000000);
    uint64_t f = vm_dispatch_loop(e, 500000);
    uint64_t g = nested_array_sum(arr, 40000, 64);
    uint64_t dt = now_ns() - t0;
    printf("%016llx %016llx %016llx %016llx %llu\n",
           (unsigned long long)d, (unsigned long long)e,
           (unsigned long long)f, (unsigned long long)g,
           (unsigned long long)dt);
    return 0;
}
""")

results = {}
for name, obj in [("o0", obj_o0), ("auto", obj_auto), ("o3", obj_o3)]:
    exe = root / f"run_{name}"
    r = subprocess.run(["cc", "-O2", str(harness), str(obj), "-o", str(exe)], capture_output=True, text=True)
    assert r.returncode == 0, f"link {name} failed: {r.stderr}"
    run = subprocess.run([str(exe)], capture_output=True, text=True)
    assert run.returncode == 0, f"exec {name} failed: {run.stderr}"
    parts = run.stdout.strip().split()
    results[name] = (" ".join(parts[:4]), int(parts[4]))

assert results["o0"][0] == results["auto"][0] == results["o3"][0], f"parity mismatch: {results}"
print("C53_HOT_KERNEL_PARITY_OK")

def disasm_fn(obj, sym):
    r = subprocess.run([objdump, "-d", f"--disassemble-symbols={sym}", str(obj)], capture_output=True, text=True)
    assert r.returncode == 0, f"objdump failed: {r.stderr}"
    return r.stdout

d_o0 = disasm_fn(obj_o0, "sponge_crypto_loop")
d_auto = disasm_fn(obj_auto, "sponge_crypto_loop")
d_o3 = disasm_fn(obj_o3, "sponge_crypto_loop")
assert "callq" in d_o0 or "call" in d_o0, f"expected un-inlined call in O0: {d_o0}"
assert "call" not in d_auto.split("<sponge_crypto_loop>:")[1], f"expected inlined -O3 kernel in Auto: {d_auto}"
assert d_auto.split("<sponge_crypto_loop>:")[1] == d_o3.split("<sponge_crypto_loop>:")[1], f"Auto vs O3 codegen mismatch:\n{d_auto}\nvs\n{d_o3}"
print("C53_HOT_KERNEL_O3_SPEED_OK")
# PY_END
#endif
