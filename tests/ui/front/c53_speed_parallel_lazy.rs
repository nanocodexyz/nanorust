// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/ws/dead_lib/src" "%t/ws/core_lib/src" "%t/ws/mid_lib/src" "%t/ws/app_bin/src" "%t/out_e" "%t/out_j1" "%t/out_j2" "%t/out_j4"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" "%nanorust" "%t" | FileCheck "%s"
// CHECK: C53_PAR_LAZY_SKIP_OK
// CHECK: C53_PAR_LAZY_DET_J1_J2_J4_OK
// CHECK: C53_PAR_LAZY_RUNTIME_PARITY_OK

#if 0
# PY_START
import hashlib
import os
import pathlib
import re
import subprocess
import sys

test_file = pathlib.Path(sys.argv[1]).resolve()
repo_root = test_file.parents[3]
nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
bd = pathlib.Path(nanorust).parent
td = bd.parent
nf = bd / "nanorust-front"
ld_bin = bd / "nanorust-ld"

def run(cmd, env=None, check=True):
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise AssertionError(f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}")
    return r

env = os.environ.copy()
if not nf.is_file():
    run(["cargo", "build", "--release", "--locked", "-j", "1", "-p", "nanorust-front-bin", "--manifest-path", str(repo_root / "Cargo.toml"), "--target-dir", str(td)], env=env)

sysroot_nrx = ""
nr_home = env.get("NANORUST_HOME", "")
if nr_home and pathlib.Path(nr_home).is_dir():
    for p in sorted(pathlib.Path(nr_home).rglob("*.nrx")):
        sysroot_nrx = str(p.parent)
        break
if not sysroot_nrx:
    default_base = pathlib.Path(env.get("HOME", "")) / ".nanorust" / "sysroot-export"
    if default_base.is_dir():
        dirs = sorted((p for p in default_base.iterdir() if p.is_dir() and any(p.glob("*.nrx"))), key=lambda p: p.stat().st_mtime)
        if dirs:
            sysroot_nrx = str(dirs[-1])
assert sysroot_nrx, "failed to locate sysroot .nrx directory"

ws = root / "ws"
(ws / "Cargo.toml").write_text(
    '[workspace]\n'
    'members = ["dead_lib", "core_lib", "mid_lib", "app_bin"]\n'
    'resolver = "2"\n\n'
    '[workspace.package]\n'
    'edition = "2024"\n\n'
    '[workspace.dependencies]\n'
    'dead_lib = { path = "dead_lib" }\n'
    'core_lib = { path = "core_lib" }\n'
    'mid_lib = { path = "mid_lib" }\n'
)
(ws / "dead_lib" / "Cargo.toml").write_text('[package]\nname = "dead_lib"\nversion = "0.1.0"\nedition.workspace = true\n')
(ws / "core_lib" / "Cargo.toml").write_text('[package]\nname = "core_lib"\nversion = "0.1.0"\nedition.workspace = true\n')
(ws / "mid_lib" / "Cargo.toml").write_text(
    '[package]\nname = "mid_lib"\nversion = "0.1.0"\nedition.workspace = true\n\n'
    '[dependencies]\ncore_lib.workspace = true\ndead_lib.workspace = true\n'
)
(ws / "app_bin" / "Cargo.toml").write_text(
    '[package]\nname = "app_bin"\nversion = "0.1.0"\nedition.workspace = true\n\n'
    '[[bin]]\nname = "c53-speed-demo"\npath = "src/main.rs"\n\n'
    '[dependencies]\ncore_lib.workspace = true\nmid_lib.workspace = true\ndead_lib.workspace = true\n'
)

dead_types = []
for i in range(60):
    dead_types.append(
        f"pub struct DeadItem{i} {{ pub a: u64, pub b: u64 }}\n"
        f"impl DeadItem{i} {{ pub fn calc(&self, k: u64) -> u64 {{ self.a.wrapping_mul(k).wrapping_add(self.b).wrapping_add({i}) }} }}\n"
        f"pub fn dead_heavy_{i}(x: u64) -> u64 {{ let d = DeadItem{i} {{ a: x, b: {i + 5} }}; d.calc(x ^ {i + 1}) }}\n"
    )
(ws / "dead_lib" / "src" / "lib.rs").write_text("".join(dead_types))

live_fns = []
for i in range(36):
    live_fns.append(
        f"pub fn live_wave_{i}(x: u64) -> u64 {{\n"
        f"    let bump = |v: u64| v.wrapping_mul({i + 5}).wrapping_add({i * 3 + 1});\n"
        f"    bump(x)\n"
        f"}}\n"
    )
(ws / "core_lib" / "src" / "lib.rs").write_text(
    "pub struct Wrap(pub [u64; 4]);\n"
    "impl core::ops::Deref for Wrap {\n"
    "    type Target = [u64];\n"
    "    fn deref(&self) -> &[u64] { &self.0 }\n"
    "}\n"
    "pub trait Mixer { fn mix(&self, seed: u64) -> u64; }\n"
    "impl Mixer for Wrap {\n"
    "    fn mix(&self, seed: u64) -> u64 {\n"
    "        let mut acc = seed;\n"
    "        for &v in self.0.iter() { acc = acc.wrapping_mul(33).wrapping_add(v); }\n"
    "        acc\n"
    "    }\n"
    "}\n"
    "pub fn apply_mix<T: Mixer>(item: &T, seed: u64) -> u64 { item.mix(seed) }\n"
    + "".join(live_fns)
)

mid_calls = "0u64" + "".join(f".wrapping_add(core_lib::live_wave_{i}(seed.wrapping_add({i})))" for i in range(36))
mid_dead = "".join(f"pub fn unused_bridge_{i}(x: u64) -> u64 {{ dead_lib::dead_heavy_{i}(x) }}\n" for i in range(40))
(ws / "mid_lib" / "src" / "lib.rs").write_text(
    f"pub fn compute(seed: u64) -> u64 {{\n"
    f"    let w = core_lib::Wrap([seed, seed + 1, seed + 2, seed + 3]);\n"
    f"    let deref_sum: u64 = w.iter().copied().sum();\n"
    f"    let mixed = core_lib::apply_mix(&w, seed);\n"
    f"    let waves = {mid_calls};\n"
    f"    waves.wrapping_add(mixed).wrapping_add(deref_sum)\n"
    f"}}\n"
    + mid_dead
)
(ws / "app_bin" / "src" / "main.rs").write_text(
    "fn main() {\n"
    "    let r = mid_lib::compute(17);\n"
    "    assert_eq!(r, mid_lib::compute(17));\n"
    "    println!(\"C53_VAL={}\", r);\n"
    "}\n"
)

eager_out = run([
    str(nf), "compile-graph", str(ws / "Cargo.toml"),
    "--bin", "c53-speed-demo", "--strict",
    "--emit-dir", str(root / "out_e"), "--emit-obj",
    "--deps", sysroot_nrx, "--jobs", "4",
], env=env).stdout

m_e = re.search(r"bodies=(\d+) checked=(\d+) lowered=(\d+)", eager_out)
assert m_e, f"missing eager summary: {eager_out}"
e_bodies, e_checked, e_lowered = map(int, m_e.groups())

hashes = {}
lazy_stats = {}
for j in (1, 2, 4):
    out_dir = root / f"out_j{j}"
    r = run([
        str(nf), "compile-graph", str(ws / "Cargo.toml"),
        "--bin", "c53-speed-demo", "--lazy", "--strict",
        "--emit-dir", str(out_dir), "--emit-obj",
        "--deps", sysroot_nrx, "--jobs", str(j),
    ], env=env)
    m_l = re.search(r"bodies=(\d+) checked=(\d+) lowered=(\d+).*sig_err=(\d+) refused=(\d+)", r.stdout)
    assert m_l, f"missing lazy summary for j={j}: {r.stdout}"
    l_bodies, l_checked, l_lowered, sig_err, refused = map(int, m_l.groups())
    assert sig_err == 0 and refused == 0, f"j={j} had sig_err={sig_err} refused={refused}"
    lazy_stats[j] = (l_bodies, l_checked, l_lowered)
    obj = out_dir / "c53_speed_demo.o"
    assert obj.is_file(), f"missing {obj}"
    hashes[j] = hashlib.sha256(obj.read_bytes()).hexdigest()

assert lazy_stats[4][1] < e_checked // 2, f"expected lazy checked ({lazy_stats[4][1]}) < half eager ({e_checked})"
assert lazy_stats[4][2] < e_lowered // 2, f"expected lazy lowered ({lazy_stats[4][2]}) < half eager ({e_lowered})"
print("C53_PAR_LAZY_SKIP_OK")

assert hashes[1] == hashes[2] == hashes[4], f"non-deterministic lazy .o across jobs: {hashes}"
assert lazy_stats[1] == lazy_stats[2] == lazy_stats[4], f"stats differed across jobs: {lazy_stats}"
print("C53_PAR_LAZY_DET_J1_J2_J4_OK")

# Verify runtime parity against expected value computed directly
expected_waves = 0
for i in range(36):
    x = (17 + i) & 0xFFFFFFFFFFFFFFFF
    expected_waves = (expected_waves + ((x * (i + 5)) + (i * 3 + 1))) & 0xFFFFFFFFFFFFFFFF
acc = 17
for v in (17, 18, 19, 20):
    acc = (acc * 33 + v) & 0xFFFFFFFFFFFFFFFF
expected = (expected_waves + acc + (17 + 18 + 19 + 20)) & 0xFFFFFFFFFFFFFFFF

build_env = env.copy()
build_env["NANORUST_NO_RUSTC"] = "1"
build_env["NANORUST_LAZY_BIN"] = "1"
build_env["CARGO_TARGET_DIR"] = str(root / "target_lazy")
build_env["NANORUST_STORE"] = str(root / "store_lazy")
run([nanorust, "build", "--manifest-path", str(ws / "Cargo.toml"), "--bin", "c53-speed-demo"], env=build_env)
bin_out = root / "target_lazy" / "debug" / "c53-speed-demo"
out = run([str(bin_out)], env=env).stdout.strip()
assert out == f"C53_VAL={expected}", f"runtime mismatch: got {out!r}, expected C53_VAL={expected}"
print("C53_PAR_LAZY_RUNTIME_PARITY_OK")
# PY_END
#endif
