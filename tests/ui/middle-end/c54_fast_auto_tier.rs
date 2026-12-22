// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust-ir %llvm-objdump "%t.dir" | %FileCheck "%s"

// CHECK: C54_THREE_TIER_SPLIT_OK
// CHECK: C54_AUTO_DETERMINISM_OK
// CHECK: C54_HOT_KERNELS_O3_PARITY_OK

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

big_switch_blocks = []
cases = []
for i in range(16):
    cases.append(f"{i}: block{i + 3}")
    lines = [f"block{i + 3}:"]
    cur = "v4"
    for k in range(12):
        nv = f"v{100 + i * 20 + k}"
        lines.append(f"    {nv} = call f0({cur})")
        cur = nv
    lines.append(f"    jump block20({cur})")
    big_switch_blocks.append("\n".join(lines))

big_switch_fn = f"""
func f1 "giant_parser_switch_in_loop" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v1
    brif v5, block2, block21
block2:
    v6 = iconst.i64 15
    v7 = band.i64 v4, v6
    switch v7, [{", ".join(cases)}], block3
{chr(10).join(big_switch_blocks)}
block20(v90: i64):
    v91 = iconst.i64 1
    v92 = iadd.i64 v3, v91
    jump block1(v92, v90)
block21:
    return v4
}}
"""

nir = r"""
func f0 "opaque_parser_step" import default c (i64) -> (i64)
""" + big_switch_fn + r"""
func f2 "warm_medium_loop" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v1
    brif v5, block2, block3
block2:
    v6 = call f0(v4)
    v7 = iconst.i64 3
    v8 = iadd.i64 v6, v7
    v9 = bxor.i64 v8, v3
    v10 = imul.i64 v9, v7
    v11 = iadd.i64 v10, v4
    v12 = bxor.i64 v11, v6
    v13 = iconst.i64 1
    v14 = iadd.i64 v3, v13
    jump block1(v14, v12)
block3:
    return v4
}

func f3 "sponge_10M" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v1
    brif v5, block2, block3
block2:
    v6 = iconst.i64 17
    v7 = rotl.i64 v4, v6
    v8 = iconst.i64 11400714819323198485
    v9 = imul.i64 v3, v8
    v10 = bxor.i64 v7, v9
    v11 = iconst.i64 29
    v12 = ushr.i64 v10, v11
    v13 = bxor.i64 v10, v12
    v14 = iconst.i64 1
    v15 = iadd.i64 v3, v14
    jump block1(v15, v13)
block3:
    return v4
}

func f4 "keccak_arr_12_8M" export default c (ptr, i64) -> (i64) {
block0(v0: ptr, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2)
block1(v3: i64):
    v4 = icmp ult v3, v1
    brif v4, block2, block6
block2:
    v5 = iconst.i64 0
    jump block3(v5)
block3(v6: i64):
    v7 = iconst.i64 24
    v8 = icmp ult v6, v7
    brif v8, block4, block5
block4:
    v9 = load.i64 [v0 + 0] align 8
    v10 = load.i64 [v0 + 8] align 8
    v11 = load.i64 [v0 + 16] align 8
    v12 = load.i64 [v0 + 24] align 8
    v13 = iconst.i64 7
    v14 = rotl.i64 v9, v13
    v15 = bxor.i64 v14, v10
    v16 = iconst.i64 13
    v17 = rotl.i64 v11, v16
    v18 = bxor.i64 v17, v12
    v19 = bxor.i64 v15, v18
    store.i64 v19, [v0 + 0] align 8
    store.i64 v15, [v0 + 8] align 8
    store.i64 v18, [v0 + 16] align 8
    v20 = iconst.i64 1
    v21 = iadd.i64 v6, v20
    jump block3(v21)
block5:
    v22 = iconst.i64 1
    v23 = iadd.i64 v3, v22
    jump block1(v23)
block6:
    v24 = load.i64 [v0 + 0] align 8
    return v24
}

func f5 "vm_run_hot" export default c (i64, i64) -> (i64) {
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
    v21 = isub.i64 v4, v20
    jump block12(v21)
block9:
    v22 = iconst.i64 23
    v23 = bxor.i64 v4, v22
    jump block12(v23)
block10:
    v24 = iconst.i64 1
    v25 = iadd.i64 v4, v24
    jump block12(v25)
block12(v26: i64):
    v27 = iconst.i64 1
    v28 = iadd.i64 v3, v27
    jump block1(v28, v26)
block11:
    return v4
}
"""

nir_path = root / "c54_auto.nir"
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

obj_o0, _ = compile_obj("o0", False, None)
obj_auto_t1, auto_stats = compile_obj("auto_t1", False, "auto")
obj_auto_t2, _ = compile_obj("auto_t2", False, "auto")
obj_o3, _ = compile_obj("o3", True, None)

m = re.search(r"opt=Auto .* fast_funcs=(\d+) hot_funcs=(\d+) warm_funcs=(\d+)", auto_stats)
assert m, f"missing 3-tier Auto stats: {auto_stats}"
fast_n, hot_n, warm_n = int(m.group(1)), int(m.group(2)), int(m.group(3))
assert fast_n == 1 and warm_n == 1 and hot_n == 3, f"expected fast=1 warm=1 hot=3, got fast={fast_n} warm={warm_n} hot={hot_n}: {auto_stats}"
print("C54_THREE_TIER_SPLIT_OK")

assert obj_auto_t1.read_bytes() == obj_auto_t2.read_bytes(), "Auto-Tier determinism mismatch"
print("C54_AUTO_DETERMINISM_OK")

def disasm_fn(obj, sym):
    r = subprocess.run([objdump, "-d", f"--disassemble-symbols={sym}", str(obj)], capture_output=True, text=True)
    assert r.returncode == 0, f"objdump failed: {r.stderr}"
    return r.stdout.split(f"<{sym}>:", 1)[1]

for sym in ("sponge_10M", "keccak_arr_12_8M", "vm_run_hot"):
    da = disasm_fn(obj_auto_t1, sym)
    d3 = disasm_fn(obj_o3, sym)
    assert da == d3, f"Auto vs O3 codegen mismatch for {sym}"

harness = root / "harness.c"
harness.write_text(r"""
#include <stdint.h>
#include <stdio.h>
uint64_t opaque_parser_step(uint64_t x) { return x * 3 + 1; }
extern uint64_t giant_parser_switch_in_loop(uint64_t, uint64_t);
extern uint64_t warm_medium_loop(uint64_t, uint64_t);
extern uint64_t sponge_10M(uint64_t, uint64_t);
extern uint64_t keccak_arr_12_8M(uint64_t *, uint64_t);
extern uint64_t vm_run_hot(uint64_t, uint64_t);
int main(void) {
    uint64_t st[4] = {1, 2, 3, 4};
    uint64_t a = giant_parser_switch_in_loop(7, 8);
    uint64_t b = warm_medium_loop(a, 100);
    uint64_t c = sponge_10M(b, 500000);
    uint64_t d = keccak_arr_12_8M(st, 20000);
    uint64_t e = vm_run_hot(c ^ d, 300000);
    printf("%016llx %016llx %016llx %016llx %016llx\n",
           (unsigned long long)a, (unsigned long long)b,
           (unsigned long long)c, (unsigned long long)d,
           (unsigned long long)e);
    return 0;
}
""")

outs = {}
for name, obj in [("o0", obj_o0), ("auto", obj_auto_t1), ("o3", obj_o3)]:
    exe = root / f"run_{name}"
    r = subprocess.run(["cc", "-O2", str(harness), str(obj), "-o", str(exe)], capture_output=True, text=True)
    assert r.returncode == 0, f"link {name} failed: {r.stderr}"
    run = subprocess.run([str(exe)], capture_output=True, text=True)
    assert run.returncode == 0, f"exec {name} failed: {run.stderr}"
    outs[name] = run.stdout.strip()

assert outs["o0"] == outs["auto"] == outs["o3"], f"output parity mismatch: {outs}"
print("C54_HOT_KERNELS_O3_PARITY_OK")
# PY_END
#endif
