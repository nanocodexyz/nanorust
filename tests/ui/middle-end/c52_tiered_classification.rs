// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust-ir %llvm-objdump "%t.dir" | %FileCheck "%s"

// CHECK: AUTO_TIER_SPLIT_OK
// CHECK: AUTO_TIER_RUNTIME_PARITY_OK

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
func f0 "straight_line_setup" export default c (i64, i64, i64) -> (i64) {
block0(v0: i64, v1: i64, v2: i64):
    v3 = iadd.i64 v0, v1
    v4 = bxor.i64 v1, v2
    v5 = iconst.i64 3
    v6 = imul.i64 v3, v5
    v7 = isub.i64 v6, v4
    v8 = iconst.i64 5
    v9 = ushr.i64 v0, v8
    v10 = bxor.i64 v7, v9
    return v10
}

func f1 "cold_error_path" export default c (i64) -> (i64) cold {
block0(v0: i64):
    v1 = iconst.i64 0
    v2 = iconst.i64 4
    jump block1(v1, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v2
    brif v5, block2, block3
block2:
    v6 = iconst.i64 17
    v7 = imul.i64 v3, v6
    v8 = iadd.i64 v4, v7
    v9 = iconst.i64 1
    v10 = iadd.i64 v3, v9
    jump block1(v10, v8)
block3:
    return v4
}

func f2 "drop_in_place_glue" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 42
    v2 = iadd.i64 v0, v1
    return v2
}

func f3 "hot_mix_step" local default c (i64, i64) -> (i64) inline_always {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 13
    v3 = rotl.i64 v0, v2
    v4 = iconst.i64 11400714819323198485
    v5 = imul.i64 v1, v4
    v6 = bxor.i64 v3, v5
    v7 = iconst.i64 13787848793156543929
    v8 = imul.i64 v6, v7
    v9 = iconst.i64 27
    v10 = ushr.i64 v8, v9
    v11 = bxor.i64 v8, v10
    return v11
}

func f4 "hot_loop_kernel" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2, v0)
block1(v3: i64, v4: i64):
    v5 = icmp ult v3, v1
    brif v5, block2, block3
block2:
    v6 = call f3(v4, v3)
    v7 = iconst.i64 1
    v8 = iadd.i64 v3, v7
    jump block1(v8, v6)
block3:
    return v4
}
"""

nir_path = root / "tier.nir"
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
    assert r.returncode == 0, f"codegen failed: {r.stderr}"
    return obj, r.stderr

obj_o0, _ = compile_obj("o0", False)
obj_auto, auto_stats = compile_obj("auto", False, tier="auto")
obj_o3, _ = compile_obj("o3", True)

m = re.search(r"opt=Auto .* fast_funcs=(\d+) hot_funcs=(\d+)", auto_stats)
assert m, f"missing Auto stats: {auto_stats}"
fast_n, hot_n = int(m.group(1)), int(m.group(2))
assert fast_n == 3 and hot_n == 2, f"expected 3 fast and 2 hot, got fast={fast_n} hot={hot_n}: {auto_stats}"
print("AUTO_TIER_SPLIT_OK")

harness = root / "harness.c"
harness.write_text(r"""
#include <stdint.h>
#include <stdio.h>
extern uint64_t straight_line_setup(uint64_t, uint64_t, uint64_t);
extern uint64_t cold_error_path(uint64_t);
extern uint64_t drop_in_place_glue(uint64_t);
extern uint64_t hot_loop_kernel(uint64_t, uint64_t);
int main(void) {
    uint64_t a = straight_line_setup(19, 73, 101);
    uint64_t b = cold_error_path(a);
    uint64_t c = drop_in_place_glue(b);
    uint64_t d = hot_loop_kernel(c, 64);
    printf("%016llx %016llx %016llx %016llx\n",
           (unsigned long long)a, (unsigned long long)b,
           (unsigned long long)c, (unsigned long long)d);
    return 0;
}
""")

outs = []
for name, obj in [("o0", obj_o0), ("auto", obj_auto), ("o3", obj_o3)]:
    exe = root / f"run_{name}"
    r = subprocess.run(["cc", "-O2", str(harness), str(obj), "-o", str(exe)], capture_output=True, text=True)
    assert r.returncode == 0, f"link {name} failed: {r.stderr}"
    run = subprocess.run([str(exe)], capture_output=True, text=True)
    assert run.returncode == 0, f"exec {name} failed: {run.stderr}"
    outs.append(run.stdout.strip())

assert outs[0] == outs[1] == outs[2], f"output mismatch: {outs}"
print("AUTO_TIER_RUNTIME_PARITY_OK")
# PY_END
#endif
