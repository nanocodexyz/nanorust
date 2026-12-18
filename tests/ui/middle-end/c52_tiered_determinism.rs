// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: DETERMINISM_O0_OK
// CHECK: DETERMINISM_AUTO_OK

#if 0
# PY_START
import hashlib
import os
import pathlib
import subprocess
import sys

nanorust = pathlib.Path(sys.argv[2])
nanorust_front = str(nanorust.parent / "nanorust-front")
root = pathlib.Path(sys.argv[3])

ws = root / "ws"
(ws / "src").mkdir(parents=True)
(ws / "Cargo.toml").write_text('[package]\nname = "det_crate"\nversion = "0.1.0"\nedition = "2024"\n')

lines = []
for i in range(64):
    lines.append(
        f"pub fn f{i:02d}(a: u64, b: u64) -> u64 {{\n"
        f"    let x = a.wrapping_add({i + 1});\n"
        f"    let y = b ^ {(i + 1) * 3};\n"
        f"    x.wrapping_mul(y) ^ (x >> 7)\n"
        f"}}\n"
    )
lines.append(
    "pub fn hot_loop_a(mut x: u64, n: u64) -> u64 {\n"
    "    let mut i = 0u64;\n"
    "    while i < n {\n"
    "        x = x.wrapping_mul(3).wrapping_add(i ^ 0x9e37_79b9_7f4a_7c15);\n"
    "        i += 1;\n"
    "    }\n"
    "    x\n"
    "}\n"
    "pub fn hot_loop_b(mut x: u64, n: u64) -> u64 {\n"
    "    let mut i = 0u64;\n"
    "    while i < n {\n"
    "        x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ i;\n"
    "        i += 1;\n"
    "    }\n"
    "    x\n"
    "}\n"
)
(ws / "src" / "lib.rs").write_text("\n".join(lines))

def compile_hash(label, jobs, tier=None):
    out_dir = root / f"out_{label}_j{jobs}"
    out_dir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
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
    return h.hexdigest()

o0_hashes = [compile_hash("o0", j) for j in (1, 2, 4)]
assert o0_hashes[0] == o0_hashes[1] == o0_hashes[2], f"O0 nondeterministic: {o0_hashes}"
print("DETERMINISM_O0_OK")

auto_hashes = [compile_hash("auto", j, tier="auto") for j in (1, 2, 4)]
assert auto_hashes[0] == auto_hashes[1] == auto_hashes[2], f"Auto nondeterministic: {auto_hashes}"
print("DETERMINISM_AUTO_OK")
# PY_END
#endif
