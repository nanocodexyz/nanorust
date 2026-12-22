// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: C53_PAR_AUTO_O0_DET_OK
// CHECK: C53_PAR_AUTO_TIER_DET_OK
// CHECK: C53_PAR_AUTO_SPLIT_OK

#if 0
# PY_START
import hashlib
import os
import pathlib
import re
import subprocess
import sys

nanorust = pathlib.Path(sys.argv[2])
nanorust_front = str(nanorust.parent / "nanorust-front")
root = pathlib.Path(sys.argv[3])

ws = root / "ws"
(ws / "src").mkdir(parents=True)
(ws / "Cargo.toml").write_text('[package]\nname = "c53_par_det"\nversion = "0.1.0"\nedition = "2024"\n')

lines = []
for i in range(96):
    lines.append(
        f"pub fn fast_fn_{i:03d}(a: u64, b: u64) -> u64 {{\n"
        f"    let x = a.wrapping_add({i + 5});\n"
        f"    let y = b ^ {(i + 1) * 17};\n"
        f"    x.wrapping_mul(y) ^ (x >> 9)\n"
        f"}}\n"
    )
for i in range(24):
    mul = 0x9e37_79b9_7f4a_7c15 ^ (i * 0x10001)
    rot = (i % 19) + 5
    lines.append(
        f"#[inline(always)]\n"
        f"fn helper_step_{i:02d}(x: u64, k: u64) -> u64 {{\n"
        f"    x.rotate_left({rot}).wrapping_mul({mul}u64) ^ k\n"
        f"}}\n"
        f"pub fn hot_kernel_{i:02d}(mut x: u64, n: u64) -> u64 {{\n"
        f"    let mut i = 0u64;\n"
        f"    while i < n {{\n"
        f"        x = helper_step_{i:02d}(x, i);\n"
        f"        i += 1;\n"
        f"    }}\n"
        f"    x\n"
        f"}}\n"
    )
(ws / "src" / "lib.rs").write_text("\n".join(lines))

def compile_hash(label, jobs, tier=None):
    out_dir = root / f"out_{label}_j{jobs}"
    out_dir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["NANORUST_STATS"] = "1"
    if tier is not None:
        env["NANORUST_TIER"] = tier
    else:
        env.pop("NANORUST_TIER", None)
    cmd = [
        nanorust_front,
        "compile-workspace",
        str(ws),
        "--jobs",
        str(jobs),
        "--emit-dir",
        str(out_dir),
        "--emit-obj",
    ]
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    assert r.returncode == 0, f"compile {label} -j {jobs} failed: {r.stdout}\n{r.stderr}"
    objs = sorted(out_dir.glob("*.o"))
    assert objs, f"no .o produced in {out_dir}"
    h = hashlib.sha256()
    for p in objs:
        h.update(p.name.encode())
        h.update(p.read_bytes())
    return h.hexdigest(), r.stderr

o0_h = [compile_hash("o0", j)[0] for j in (1, 2, 4)]
assert o0_h[0] == o0_h[1] == o0_h[2], f"O0 nondeterministic: {o0_h}"
print("C53_PAR_AUTO_O0_DET_OK")

auto_runs = [compile_hash("auto", j, tier="auto") for j in (1, 2, 4)]
auto_h = [x[0] for x in auto_runs]
assert auto_h[0] == auto_h[1] == auto_h[2], f"Auto nondeterministic: {auto_h}"
print("C53_PAR_AUTO_TIER_DET_OK")

m = re.search(r"opt=Auto .* fast_funcs=(\d+) hot_funcs=(\d+)", auto_runs[2][1])
assert m, f"missing Auto stats: {auto_runs[2][1]}"
fast_n, hot_n = int(m.group(1)), int(m.group(2))
assert fast_n >= 96 and hot_n >= 24, f"unexpected split fast={fast_n} hot={hot_n}"
print("C53_PAR_AUTO_SPLIT_OK")
# PY_END
#endif
