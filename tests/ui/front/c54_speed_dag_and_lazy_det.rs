// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/ws/core_lib/src" "%t/ws/dyn_lib/src" "%t/ws/dead_lib/src" "%t/ws/app_bin/src" "%t/dag_j1" "%t/dag_j2" "%t/dag_j4" "%t/lazy_j1" "%t/lazy_j2" "%t/lazy_j4"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" "%nanorust" "%t" | FileCheck "%s"
// CHECK: C54_DAG_DET_J1_J2_J4_OK
// CHECK: C54_LAZY_SKIP_OK
// CHECK: C54_LAZY_DET_J1_J2_J4_OK
// CHECK: C54_RUNTIME_PARITY_OK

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
assert sysroot_nrx and pathlib.Path(sysroot_nrx).is_dir(), f"missing sysroot nrx dir: {sysroot_nrx}"

ws = root / "ws"
(ws / "Cargo.toml").write_text(
    '[workspace]\nmembers = ["core_lib", "dyn_lib", "dead_lib", "app_bin"]\nresolver = "2"\n'
)

(ws / "core_lib" / "Cargo.toml").write_text(
    '[package]\nname = "core_lib"\nversion = "0.1.0"\nedition = "2021"\n'
)
core_lines = [
    "pub trait Combiner { fn combine(&self, x: i64) -> i64; }",
    "pub struct Adder { pub bias: i64 }",
    "impl Combiner for Adder { fn combine(&self, x: i64) -> i64 { x + self.bias } }",
    "pub fn apply_generic<C: Combiner>(c: &C, xs: &[i64]) -> i64 {",
    "    let mut acc = 0i64;",
    "    for &v in xs { acc += c.combine(v); }",
    "    acc",
    "}",
]
for i in range(40):
    core_lines.append(f"pub fn unused_core_{i}(x: i64) -> i64 {{ let mut s = x; for k in 0..8 {{ s = s.wrapping_mul(3).wrapping_add(k + {i}); }} s }}")
(ws / "core_lib" / "src" / "lib.rs").write_text("\n".join(core_lines) + "\n")

(ws / "dyn_lib" / "Cargo.toml").write_text(
    '[package]\nname = "dyn_lib"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\ncore_lib = { path = "../core_lib" }\n'
)
dyn_lines = [
    "pub fn observe_steps(n: i64, observe: &mut dyn FnMut(i64) -> i64) -> i64 {",
    "    let mut sum = 0i64;",
    "    let mut i = 0i64;",
    "    while i < n {",
    "        sum += observe(i);",
    "        i += 1;",
    "    }",
    "    sum",
    "}",
    "pub fn run_dyn_pipeline(seed: i64) -> i64 {",
    "    let adder = core_lib::Adder { bias: seed };",
    "    let base = core_lib::apply_generic(&adder, &[1, 2, 3, 4]);",
    "    let mut acc = base;",
    "    let extra = observe_steps(6, &mut |k| { acc += k; k * 2 + 1 });",
    "    acc + extra",
    "}",
]
for i in range(40):
    dyn_lines.append(f"pub fn unused_dyn_{i}(x: i64) -> i64 {{ x.wrapping_mul({i + 5}) ^ ({i} * 17) }}")
(ws / "dyn_lib" / "src" / "lib.rs").write_text("\n".join(dyn_lines) + "\n")

(ws / "dead_lib" / "Cargo.toml").write_text(
    '[package]\nname = "dead_lib"\nversion = "0.1.0"\nedition = "2021"\n'
)
dead_lines = []
for i in range(120):
    dead_lines.append(f"pub fn dead_fn_{i}(x: i64) -> i64 {{ let mut v = x ^ {i}; for j in 0..4 {{ v = v.wrapping_add(j * {i + 1}); }} v }}")
(ws / "dead_lib" / "src" / "lib.rs").write_text("\n".join(dead_lines) + "\n")

(ws / "app_bin" / "Cargo.toml").write_text(
    '[package]\nname = "app_bin"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\ncore_lib = { path = "../core_lib" }\ndyn_lib = { path = "../dyn_lib" }\ndead_lib = { path = "../dead_lib" }\n'
)
(ws / "app_bin" / "src" / "main.rs").write_text(
    "fn main() {\n"
    "    let ans = dyn_lib::run_dyn_pipeline(7);\n"
    "    println!(\"ANS={ans}\");\n"
    "}\n"
)

def dir_digest(d: pathlib.Path):
    h = hashlib.sha256()
    files = sorted(p.name for p in d.iterdir() if p.suffix in (".rlib", ".nrx"))
    assert files, f"no outputs in {d}"
    for name in files:
        h.update(name.encode())
        h.update((d / name).read_bytes())
    return h.hexdigest(), files

def parse_checked(stdout: str) -> int:
    m = re.search(r"checked=(\d+)", stdout)
    assert m, f"missing checked= in: {stdout}"
    return int(m.group(1))

dag_hashes = {}
eager_checked = 0
for j in (1, 2, 4):
    out_d = root / f"dag_j{j}"
    r = run([str(nf), "compile-graph", str(ws / "Cargo.toml"), "--deps", sysroot_nrx, "--out-dir", str(out_d), "--jobs", str(j)], env=env)
    dag_hashes[j], _ = dir_digest(out_d)
    if j == 1:
        eager_checked = parse_checked(r.stdout)

assert dag_hashes[1] == dag_hashes[2] == dag_hashes[4], f"DAG nondeterminism: {dag_hashes}"
print("C54_DAG_DET_J1_J2_J4_OK")

lazy_hashes = {}
lazy_checked = 0
for j in (1, 2, 4):
    out_d = root / f"lazy_j{j}"
    r = run([str(nf), "compile-graph", str(ws / "Cargo.toml"), "--deps", sysroot_nrx, "--out-dir", str(out_d), "--jobs", str(j), "--bin", "app_bin", "--lazy"], env=env)
    lazy_hashes[j], _ = dir_digest(out_d)
    if j == 1:
        lazy_checked = parse_checked(r.stdout)

assert lazy_checked * 4 < eager_checked, f"expected lazy to skip dead bodies: lazy={lazy_checked} eager={eager_checked}"
print("C54_LAZY_SKIP_OK")
assert lazy_hashes[1] == lazy_hashes[2] == lazy_hashes[4], f"lazy nondeterminism: {lazy_hashes}"
print("C54_LAZY_DET_J1_J2_J4_OK")

def build_and_run(lazy_flag: str, tag: str) -> str:
    benv = env.copy()
    benv["NANORUST_NO_RUSTC"] = "1"
    benv["NANORUST_LAZY_BIN"] = lazy_flag
    benv["CARGO_TARGET_DIR"] = str(root / f"target_{tag}")
    benv["NANORUST_STORE"] = str(root / f"store_{tag}")
    run([nanorust, "build", "--manifest-path", str(ws / "Cargo.toml"), "--bin", "app_bin"], env=benv)
    exe = root / f"target_{tag}" / "debug" / "app_bin"
    return run([str(exe)], env=env).stdout.strip()

out_eager = build_and_run("0", "eager")
out_lazy = build_and_run("1", "lazy")
assert out_eager == "ANS=89" and out_lazy == "ANS=89", f"runtime mismatch: eager={out_eager!r} lazy={out_lazy!r}"
print("C54_RUNTIME_PARITY_OK")
# PY_END
#endif
