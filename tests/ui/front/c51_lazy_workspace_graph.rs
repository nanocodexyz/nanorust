// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/home" "%t/ws/core_lib/src" "%t/ws/mid_lib/src" "%t/ws/app_bin/src" "%t/out_eager" "%t/out_lazy" "%t/out_dag_lazy"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" "%nanorust" "%t" "%rustc" | FileCheck "%s"
// CHECK: WS_DEPS_PLAN_OK
// CHECK: WHOLE_GRAPH_LAZY_OK
// CHECK: WHOLE_GRAPH_EXEC_OK
// CHECK: DAG_LIB_LAZY_OK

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
    (root / "seed" / "Cargo.toml").write_text('[package]\nname = "seed_c51_b"\nversion = "0.1.0"\nedition = "2024"\n')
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

rustc_sysroot = run([rustc_bin, "--print", "sysroot"], env=env).stdout.strip()
std_libs = sorted((pathlib.Path(rustc_sysroot) / "lib" / "rustlib").glob("*/lib/libstd-*.so"))
assert std_libs, f"missing libstd.so under {rustc_sysroot}"
std_so = str(std_libs[0])
std_dir = str(std_libs[0].parent)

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
(ws / "core_lib" / "Cargo.toml").write_text(
    '[package]\nname = "core_lib"\nversion = "0.1.0"\nedition.workspace = true\n'
)
(ws / "mid_lib" / "Cargo.toml").write_text(
    '[package]\nname = "mid_lib"\nversion = "0.1.0"\nedition.workspace = true\n\n'
    '[dependencies]\ncore_lib.workspace = true\n'
)
(ws / "app_bin" / "Cargo.toml").write_text(
    '[package]\nname = "app_bin"\nversion = "0.1.0"\nedition.workspace = true\n\n'
    '[[bin]]\nname = "demo-app"\npath = "src/main.rs"\n\n'
    '[dependencies]\ncore_lib.workspace = true\nmid_lib.workspace = true\n'
)

(ws / "core_lib" / "src" / "lib.rs").write_text(
    'pub trait Scorer {\n'
    '    fn score(&self, v: u64) -> u64;\n'
    '}\n'
    'pub struct CoreItem { pub k: u64 }\n'
    'impl Scorer for CoreItem {\n'
    '    fn score(&self, v: u64) -> u64 { self.k * v + 1 }\n'
    '}\n'
    'pub fn live_add(a: u64, b: u64) -> u64 { a + b }\n'
    'pub fn unused_pub_1(x: u64) -> u64 { x * 3 + 1 }\n'
    'pub fn unused_pub_2(x: u64) -> u64 { unused_pub_1(x) * 5 }\n'
    'pub fn unused_pub_3(x: u64) -> u64 { unused_pub_2(x) + 7 }\n'
    'pub fn unused_pub_4(x: u64) -> u64 { unused_pub_3(x) ^ 9 }\n'
    'pub fn unused_pub_5(x: u64) -> u64 { unused_pub_4(x).wrapping_add(11) }\n'
    'fn unused_priv_1(x: u64) -> u64 { x + 10 }\n'
    'fn unused_priv_2(x: u64) -> u64 { unused_priv_1(x) + 20 }\n'
    'fn unused_priv_3(x: u64) -> u64 { unused_priv_2(x) + 30 }\n'
)
(ws / "mid_lib" / "src" / "lib.rs").write_text(
    'use core_lib::{CoreItem, Scorer, live_add};\n'
    'pub fn run_mid(x: u64) -> u64 {\n'
    '    let item = CoreItem { k: 4 };\n'
    '    let dyn_ref: &dyn Scorer = &item;\n'
    '    live_add(dyn_ref.score(x), 10)\n'
    '}\n'
    'pub fn unused_mid_a(x: u64) -> u64 { x * 11 }\n'
    'pub fn unused_mid_b(x: u64) -> u64 { unused_mid_a(x) + 12 }\n'
    'pub fn unused_mid_c(x: u64) -> u64 { unused_mid_b(x) + 13 }\n'
    'fn unused_mid_priv_1(x: u64) -> u64 { x + 100 }\n'
    'fn unused_mid_priv_2(x: u64) -> u64 { unused_mid_priv_1(x) + 200 }\n'
)
(ws / "app_bin" / "src" / "main.rs").write_text(
    'use mid_lib::run_mid;\n'
    'fn unused_bin_helper(x: u64) -> u64 { x * 99 }\n'
    'fn main() {\n'
    '    println!("WS_OUT={}", run_mid(8));\n'
    '}\n'
)

r_plan = run([str(nf), "compile-graph", "--plan", "--manifest-path", str(ws / "Cargo.toml"), "--bin", "demo-app"], env=env)
assert "crates=3 levels=3" in r_plan.stdout, r_plan.stdout
assert "mid_lib(lib)[core_lib]" in r_plan.stdout, r_plan.stdout
assert "demo_app(bin)[core_lib,mid_lib]" in r_plan.stdout, r_plan.stdout
print("WS_DEPS_PLAN_OK")

r_eager = run([str(nf), "compile-graph", "--manifest-path", str(ws / "Cargo.toml"), "--bin", "demo-app", "--sysroot-nrx", sysroot_nrx, "--out-dir", str(root / "out_eager"), "--emit-obj", "--strict", "--jobs", "2"], env=env)
r_lazy = run([str(nf), "compile-graph", "--manifest-path", str(ws / "Cargo.toml"), "--bin", "demo-app", "--lazy", "--sysroot-nrx", sysroot_nrx, "--out-dir", str(root / "out_lazy"), "--emit-obj", "--strict", "--jobs", "2"], env=env)

me = re.search(r"bodies=(\d+) checked=(\d+).*obj_bytes=(\d+)", r_eager.stdout)
ml = re.search(r"bodies=(\d+) checked=(\d+).*obj_bytes=(\d+)", r_lazy.stdout)
assert me and ml, f"eager={r_eager.stdout}\nlazy={r_lazy.stdout}"
e_bodies, e_checked, e_obj = [int(x) for x in me.groups()]
l_bodies, l_checked, l_obj = [int(x) for x in ml.groups()]
assert e_bodies == l_bodies and e_checked == e_bodies
assert l_checked <= l_bodies // 2, f"expected >=50% bodies skipped in whole-graph lazy, got {l_checked}/{l_bodies}"
assert l_obj < e_obj, f"expected smaller .o in lazy ({l_obj} vs {e_obj})"
print("WHOLE_GRAPH_LAZY_OK")

exe = root / "demo_app_lazy"
run(["cc", "-o", str(exe), str(root / "out_lazy" / "demo_app.o"), std_so, f"-Wl,-rpath,{std_dir}", "-lm", "-ldl", "-lpthread", "-lc"], env=env)
out = run([str(exe)], env=env).stdout.strip()
assert out == "WS_OUT=43", f"unexpected output: {out!r}"
print("WHOLE_GRAPH_EXEC_OK")

r_dag_lazy = run([str(nf), "compile-graph", "--manifest-path", str(ws / "Cargo.toml"), "--lazy", "--sysroot-nrx", sysroot_nrx, "--out-dir", str(root / "out_dag_lazy"), "--strict", "--jobs", "2"], env=env)
md = re.search(r"crates=3 compiled=3 failed=0.*bodies=(\d+) checked=(\d+).*sig_err=0 refused=0", r_dag_lazy.stdout)
assert md, r_dag_lazy.stdout
d_bodies, d_checked = int(md.group(1)), int(md.group(2))
assert d_checked < d_bodies, f"expected private dead helpers skipped in DAG lazy mode ({d_checked}/{d_bodies})"
print("DAG_LIB_LAZY_OK")
# PY_END
#endif
