// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/home" "%t/ws/core_lib/src" "%t/ws/mid_lib/src" "%t/ws/app_bin/src" "%t/out_e" "%t/out_j1" "%t/out_j2" "%t/out_j4"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" "%nanorust" "%t" "%rustc" | FileCheck "%s"
// CHECK: PAR_LAZY_SKIP_OK
// CHECK: PAR_LAZY_DET_J1_J2_J4_OK
// CHECK: PAR_LAZY_RUNTIME_PARITY_OK

#if 0
# PY_START
import os
import pathlib
import re
import subprocess
import sys

test_file = pathlib.Path(sys.argv[1]).resolve()
repo_root = test_file.parents[3]
nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
rustc_bin = sys.argv[4]
bd = pathlib.Path(nanorust).parent
td = bd.parent
nf = bd / "nanorust-front"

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
if not sysroot_nrx:
    (root / "seed" / "Cargo.toml").write_text('[package]\nname = "seed_c52_pl"\nversion = "0.1.0"\nedition = "2024"\n')
    (root / "seed" / "src" / "main.rs").write_text('fn main() { println!("seed"); }\n')
    seed_env = env.copy()
    seed_env["NANORUST_HOME"] = str(root / "home")
    seed_env["NANORUST_BACKEND"] = str(bd / "librustc_codegen_nanorust.so")
    seed_env["NANORUST_BACKEND_BY_PATH"] = "1"
    seed_env["NANORUST_COLD_FRONT"] = "0"
    seed_env["CARGO_TARGET_DIR"] = str(root / "seed" / "target")
    seed_env["NANORUST_STORE"] = str(root / "seed" / "store")
    run([nanorust, "build", "--manifest-path", str(root / "seed" / "Cargo.toml")], env=seed_env)
    for p in sorted((root / "home").rglob("*.nrx")):
        sysroot_nrx = str(p.parent)
        break

assert sysroot_nrx, "failed to locate sysroot .nrx directory"

ws = root / "ws"
(ws / "Cargo.toml").write_text(
    '[workspace]\n'
    'members = ["core_lib", "mid_lib", "app_bin"]\n'
    'resolver = "2"\n\n'
    '[workspace.package]\n'
    'edition = "2024"\n\n'
    '[workspace.dependencies]\n'
    'core_lib = { path = "core_lib" }\n'
    'mid_lib = { path = "mid_lib" }\n'
)
(ws / "core_lib" / "Cargo.toml").write_text('[package]\nname = "core_lib"\nversion = "0.1.0"\nedition.workspace = true\n')
(ws / "mid_lib" / "Cargo.toml").write_text('[package]\nname = "mid_lib"\nversion = "0.1.0"\nedition.workspace = true\n\n[dependencies]\ncore_lib.workspace = true\n')
(ws / "app_bin" / "Cargo.toml").write_text(
    '[package]\nname = "app_bin"\nversion = "0.1.0"\nedition.workspace = true\n\n'
    '[[bin]]\nname = "par-lazy-demo"\npath = "src/main.rs"\n\n'
    '[dependencies]\ncore_lib.workspace = true\nmid_lib.workspace = true\n'
)

live_fns = []
for i in range(28):
    live_fns.append(
        f"pub fn live_leaf_{i}(x: u64) -> u64 {{ let f = |v: u64| v.wrapping_mul({i + 3}).wrapping_add({i + 7}); f(x) }}\n"
    )
dead_fns = []
for i in range(48):
    dead_fns.append(
        f"pub fn dead_fn_{i}(x: u64) -> u64 {{ x.wrapping_mul({i + 11}).wrapping_add({i * 13 + 5}) }}\n"
    )

(ws / "core_lib" / "src" / "lib.rs").write_text(
    "pub trait LocalDeserialize<'de> {\n"
    "    fn de_slice(input: &'de [u8]) -> u64;\n"
    "}\n"
    "pub struct Packet;\n"
    "impl<'de> LocalDeserialize<'de> for Packet {\n"
    "    fn de_slice(input: &'de [u8]) -> u64 {\n"
    "        let mut acc = 0u64;\n"
    "        for &b in input { acc = acc.wrapping_mul(31).wrapping_add(b as u64); }\n"
    "        acc\n"
    "    }\n"
    "}\n"
    "pub fn parse_with<'de, T: LocalDeserialize<'de>>(buf: &'de [u8]) -> u64 { T::de_slice(buf) }\n"
    + "".join(live_fns)
    + "".join(dead_fns)
)

mid_calls = "0u64" + "".join(f".wrapping_add(core_lib::live_leaf_{i}(seed.wrapping_add({i})))" for i in range(28))
mid_dead = "".join(f"pub fn mid_dead_{i}(x: u64) -> u64 {{ core_lib::dead_fn_{i}(x).wrapping_add({i}) }}\n" for i in range(24))
(ws / "mid_lib" / "src" / "lib.rs").write_text(
    f"pub fn run_all(seed: u64, buf: &[u8]) -> u64 {{\n"
    f"    let a = {mid_calls};\n"
    f"    let b = core_lib::parse_with::<core_lib::Packet>(buf);\n"
    f"    a.wrapping_add(b)\n"
    f"}}\n"
    + mid_dead
)
(ws / "app_bin" / "src" / "main.rs").write_text(
    'unsafe extern "C" { fn printf(fmt: *const u8, ...) -> i32; fn exit(code: i32) -> !; }\n'
    'fn main() {\n'
    '    let out = mid_lib::run_all(17, b"nanorust-c52-parallel-lazy");\n'
    '    unsafe { printf(b"PAR_LAZY_VAL=%llu\n\0".as_ptr(), out); exit(0); }\n'
    '}\n'
)

r_eager = run([str(nf), "compile-graph", "--manifest-path", str(ws / "Cargo.toml"), "--bin", "par-lazy-demo", "--sysroot-nrx", sysroot_nrx, "--out-dir", str(root / "out_e"), "--emit-obj", "--strict", "--jobs", "4"], env=env)
r_j1 = run([str(nf), "compile-graph", "--manifest-path", str(ws / "Cargo.toml"), "--bin", "par-lazy-demo", "--lazy", "--sysroot-nrx", sysroot_nrx, "--out-dir", str(root / "out_j1"), "--emit-obj", "--strict", "--jobs", "1"], env=env)
r_j2 = run([str(nf), "compile-graph", "--manifest-path", str(ws / "Cargo.toml"), "--bin", "par-lazy-demo", "--lazy", "--sysroot-nrx", sysroot_nrx, "--out-dir", str(root / "out_j2"), "--emit-obj", "--strict", "--jobs", "2"], env=env)
r_j4 = run([str(nf), "compile-graph", "--manifest-path", str(ws / "Cargo.toml"), "--bin", "par-lazy-demo", "--lazy", "--sysroot-nrx", sysroot_nrx, "--out-dir", str(root / "out_j4"), "--emit-obj", "--strict", "--jobs", "4"], env=env)

me = re.search(r"bodies=(\d+) checked=(\d+).*sig_err=0 refused=0", r_eager.stdout)
m4 = re.search(r"bodies=(\d+) checked=(\d+).*sig_err=0 refused=0", r_j4.stdout)
assert me and m4, f"eager={r_eager.stdout}\nj4={r_j4.stdout}"
assert int(m4.group(2)) < int(me.group(2)) // 2, f"expected >50% skipped: {m4.group(2)} vs {me.group(2)}"
print("PAR_LAZY_SKIP_OK")

o1 = (root / "out_j1" / "par_lazy_demo.o").read_bytes()
o2 = (root / "out_j2" / "par_lazy_demo.o").read_bytes()
o4 = (root / "out_j4" / "par_lazy_demo.o").read_bytes()
assert o1 == o2 == o4, f"non-deterministic lazy .o bytes across -j 1/-j 2/-j 4: lens={len(o1)},{len(o2)},{len(o4)}"
print("PAR_LAZY_DET_J1_J2_J4_OK")

exe_l = root / "exe_lazy"
run(["cc", "-o", str(exe_l), str(root / "out_j4" / "par_lazy_demo.o"), "-lm", "-ldl", "-lpthread", "-lc"], env=env)
out_l = run([str(exe_l)], env=env).stdout.strip()
mask64 = (1 << 64) - 1
expected_a = sum((((17 + i) * (i + 3) + (i + 7)) & mask64) for i in range(28)) & mask64
expected_b = 0
for byte in b"nanorust-c52-parallel-lazy":
    expected_b = (expected_b * 31 + byte) & mask64
expected = (expected_a + expected_b) & mask64
assert out_l == f"PAR_LAZY_VAL={expected}", f"unexpected lazy output: got {out_l!r}, expected PAR_LAZY_VAL={expected}"
print("PAR_LAZY_RUNTIME_PARITY_OK")
# PY_END
#endif
