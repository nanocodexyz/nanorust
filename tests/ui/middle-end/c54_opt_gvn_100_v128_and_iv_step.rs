// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust-ir "%t.dir" | %FileCheck "%s"

// CHECK: OPT_GVN_100_V128_ZERO_DUP_OK
// CHECK: OPT_IV_STEP_NO_EXTEND_OK
// CHECK: OPT_SAME_BLOCK_AND_CANCEL_OK
// CHECK: OPT_C54_PARITY_OK

#if 0
# PY_START
import pathlib
import re
import subprocess
import sys
from collections import Counter

nanorust_ir = sys.argv[2]
root = pathlib.Path(sys.argv[3])

lines = [
    'func f0 "gvn_100_v128_cse" export default c (ptr noalias(1600), ptr noalias(1600)) -> () features 0x3ffff {',
    'block0(v0: ptr, v1: ptr):',
]
vid = 2
def nv():
    global vid
    v = f"v{vid}"
    vid += 1
    return v

loaded = []
for i in range(100):
    x = nv()
    lines.append(f"    {x} = load.v128 [v0 + {i * 16}] align 8")
    loaded.append(x)
for i in range(4):
    dup = nv()
    lines.append(f"    {dup} = load.v128 [v0 + {i * 16}] align 8")
    xo = nv()
    lines.append(f"    {xo} = vxor.i64x2 {loaded[i]}, {dup}")
    lines.append(f"    store {xo}, [v1 + {i * 16}] align 8")
for i in range(4, 100):
    lines.append(f"    store {loaded[i]}, [v1 + {i * 16}] align 8")
lines.append("    return")
lines.append("}")

nir_iv = """
func f1 "iv_step_switch" export default c (ptr, i64) -> (i64) {
block0(v0: ptr, v1: i64):
    v2 = iconst.i64 0
    v3 = iconst.i64 1
    jump block1(v2, v2)
block1(v4: i64, v5: i64):
    v6 = icmp ult v4, v1
    brif v6, block2, block5
block2:
    v7 = bitcast.ptr v4
    v8 = iadd.ptr v0, v7
    v9 = load.i8 [v8 + 0] align 1
    v10 = zext.i64 v9
    v11 = iadd.i64 v4, v3
    switch v10, [0: block3, 1: block4], block5
block3:
    v12 = iconst.i64 17
    v13 = iadd.i64 v11, v12
    v14 = iadd.i64 v5, v13
    jump block1(v11, v14)
block4:
    v15 = iconst.i64 5
    v16 = bxor.i64 v5, v15
    jump block1(v11, v16)
block5:
    return v5
}

func f2 "same_block_fold_and_cancel" export default c (i64) -> (i64) {
block0(v0: i64):
    v1 = iconst.i64 1
    v2 = iconst.i64 17
    v3 = iconst.i64 -1
    v4 = iadd.i64 v0, v1
    v5 = iadd.i64 v4, v2
    v6 = iadd.i64 v4, v3
    v7 = bxor.i64 v5, v6
    return v7
}
"""

nir_path = root / "c54_opt.nir"
nir_path.write_text("\n".join(lines) + "\n" + nir_iv)

r_gvn = subprocess.run([nanorust_ir, "opt", "--pass", "gvn", str(nir_path)], capture_output=True, text=True)
assert r_gvn.returncode == 0, r_gvn.stderr
m0 = re.search(r'(func f\d+ "gvn_100_v128_cse".*?\n\})', r_gvn.stdout, re.S)
assert m0
f0_loads = [l.strip() for l in m0.group(1).splitlines() if "load.v128" in l]
dups = [(k, v) for k, v in Counter(re.search(r"load\.v128\s+\[[^\]]+\]", l).group(0) for l in f0_loads).items() if v > 1]
assert len(f0_loads) == 100 and not dups, f"expected 100 unique v128 loads, got {len(f0_loads)} dups={dups}"
print("OPT_GVN_100_V128_ZERO_DUP_OK")

r_opt = subprocess.run([nanorust_ir, "opt", str(nir_path)], capture_output=True, text=True)
assert r_opt.returncode == 0, r_opt.stderr
m1 = re.search(r'(func f\d+ "iv_step_switch".*?\n\})', r_opt.stdout, re.S)
assert m1
f1_txt = m1.group(1)
assert "iconst.i64 18" not in f1_txt, f"iv step reassociated across switch:\n{f1_txt}"
print("OPT_IV_STEP_NO_EXTEND_OK")

m2 = re.search(r'(func f\d+ "same_block_fold_and_cancel".*?\n\})', r_opt.stdout, re.S)
assert m2
f2_txt = m2.group(1)
assert "iconst.i64 18" in f2_txt, f"expected same-block (v0+1)+17 -> v0+18:\n{f2_txt}"
print("OPT_SAME_BLOCK_AND_CANCEL_OK")

obj_o0 = root / "o0.o"
obj_o3 = root / "o3.o"
for flag, out in [([], obj_o0), (["--opt"], obj_o3)]:
    rc = subprocess.run([nanorust_ir, "codegen"] + flag + ["x86_64-unknown-linux-gnu", str(nir_path), str(out)], capture_output=True, text=True)
    assert rc.returncode == 0, rc.stderr

harness = root / "h.c"
harness.write_text(r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern void gvn_100_v128_cse(const uint64_t*, uint64_t*);
extern uint64_t iv_step_switch(const uint8_t*, uint64_t);
extern uint64_t same_block_fold_and_cancel(uint64_t);
int main(void) {
    uint64_t inp[200], out[200];
    for (int i = 0; i < 200; i++) inp[i] = 0x9e3779b97f4a7c15ULL * (uint64_t)(i + 1);
    memset(out, 0, sizeof(out));
    gvn_100_v128_cse(inp, out);
    uint64_t h = 0;
    for (int i = 0; i < 200; i++) h = (h * 131ULL) ^ out[i];
    uint8_t code[32];
    for (int i = 0; i < 32; i++) code[i] = (uint8_t)(i & 1);
    h ^= iv_step_switch(code, 32);
    h ^= same_block_fold_and_cancel(0x123456789abcdef0ULL);
    printf("%016llx\n", (unsigned long long)h);
    return 0;
}
""")
outs = []
for tag, obj in [("o0", obj_o0), ("o3", obj_o3)]:
    exe = root / f"run_{tag}"
    subprocess.run(["cc", "-O2", str(harness), str(obj), "-o", str(exe)], check=True)
    outs.append(subprocess.run([str(exe)], capture_output=True, text=True, check=True).stdout.strip())
assert outs[0] == outs[1], f"O0 vs O3 mismatch: {outs}"
print("OPT_C54_PARITY_OK")
# PY_END
#endif
