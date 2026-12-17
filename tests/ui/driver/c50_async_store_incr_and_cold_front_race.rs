// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: SPOOL_STORE_COLD_AND_WARM_OK
// CHECK: SPOOL_VERIFY_OK
// CHECK: DIRTY_UPSTREAM_DIRECT_AND_CUTOFF_OK
// CHECK: COLD_FRONT_PIPELINE_RACE_OK

/*
# PY_START
import os, pathlib, shutil, subprocess, sys

nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
backend_so = str(pathlib.Path(nanorust).parent / "librustc_codegen_nanorust.so")

def make_env(home, target, extra=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("NANORUST_")}
    env["NANORUST_HOME"] = str(home)
    env["CARGO_TARGET_DIR"] = str(target)
    env["NANORUST_BACKEND"] = backend_so
    env["NANORUST_BACKEND_BY_PATH"] = "1"
    env["NANORUST_DEBUG"] = "1"
    env["NANORUST_MAX_THREADS"] = "2"
    if extra:
        env.update(extra)
    return env

def run(cmd, cwd, env, expect_ok=True):
    res = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if expect_ok and res.returncode != 0:
        sys.stderr.write(f"CMD FAILED ({res.returncode}): {cmd}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}\n")
        sys.exit(1)
    return res

def setup_workspace(ws):
    for d in ["base_lib/src", "mid_a/src", "mid_b/src", "app/src"]:
        (ws / d).mkdir(parents=True, exist_ok=True)
    (ws / "Cargo.toml").write_text(
        '[workspace]\nmembers = ["base_lib", "mid_a", "mid_b", "app"]\nresolver = "2"\n'
    )
    (ws / "base_lib/Cargo.toml").write_text(
        '[package]\nname = "base_lib"\nversion = "0.1.0"\nedition = "2024"\n'
    )
    (ws / "mid_a/Cargo.toml").write_text(
        '[package]\nname = "mid_a"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nbase_lib = { path = "../base_lib" }\n'
    )
    (ws / "mid_b/Cargo.toml").write_text(
        '[package]\nname = "mid_b"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nbase_lib = { path = "../base_lib" }\nmid_a = { path = "../mid_a" }\n'
    )
    (ws / "app/Cargo.toml").write_text(
        '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nmid_b = { path = "../mid_b" }\n'
    )
    (ws / "base_lib/src/lib.rs").write_text(
        """pub const FACTOR: i32 = 10;

fn helper(v: i32) -> i32 {
    v + 1
}

#[inline]
pub fn scale(x: i32) -> i32 {
    x * FACTOR
}

pub fn eval(x: i32) -> i32 {
    helper(x) + scale(x)
}
"""
    )
    (ws / "mid_a/src/lib.rs").write_text(
        """pub fn step_a(x: i32) -> i32 {
    base_lib::eval(x) + base_lib::FACTOR
}
"""
    )
    (ws / "mid_b/src/lib.rs").write_text(
        """pub fn step_b(x: i32) -> i32 {
    mid_a::step_a(x) + base_lib::scale(2)
}
"""
    )
    (ws / "app/src/main.rs").write_text(
        """fn main() {
    println!("VAL={}", mid_b::step_b(3));
}
"""
    )
    run(["cargo", "generate-lockfile"], ws, os.environ.copy())

# 1. Async spool cold +store build + immediate 100% warm restore into second checkout + store verify
ws1 = root / "ws1"
setup_workspace(ws1)
home = root / "home"
tgt1 = root / "tgt1"
env1 = make_env(home, tgt1, {"NANORUST_COLD_FRONT": "0"})
r_cold = run([nanorust, "build", "--locked", "-j", "2"], ws1, env1)
assert "store=spooled" in r_cold.stderr, f"expected spooled store recording:\n{r_cold.stderr}"
assert run([str(tgt1 / "debug/app")], ws1, os.environ.copy()).stdout.strip() == "VAL=64"

ws2 = root / "ws2"
shutil.copytree(ws1, ws2)
tgt2 = root / "tgt2"
env2 = make_env(home, tgt2, {"NANORUST_COLD_FRONT": "0"})
r_warm = run([nanorust, "build", "--locked", "-j", "2"], ws2, env2)
assert "restored from the store" in r_warm.stderr or "restored," in r_warm.stderr, f"expected warm store restore:\n{r_warm.stderr}"
assert run([str(tgt2 / "debug/app")], ws2, os.environ.copy()).stdout.strip() == "VAL=64"
print("SPOOL_STORE_COLD_AND_WARM_OK")

r_ver = run([nanorust, "store", "verify"], ws1, env1)
assert "0 problems" in r_ver.stdout, (r_ver.stdout, r_ver.stderr)
print("SPOOL_VERIFY_OK")

# 2. Direct dirty-upstream pub-const edit + incremental nrapi-cache reuse + subsequent private-fn cutoff
base_rs = ws1 / "base_lib/src/lib.rs"
base_rs.write_text(base_rs.read_text().replace("pub const FACTOR: i32 = 10;", "pub const FACTOR: i32 = 20;"))
r_pub = run([nanorust, "build", "--locked", "-j", "2"], ws1, env1)
assert "units rebuilt without cargo" in r_pub.stderr, f"expected direct rebuild:\n{r_pub.stderr}"
assert run([str(tgt1 / "debug/app")], ws1, os.environ.copy()).stdout.strip() == "VAL=124"

# Follow-up private-fn edit in base_lib MUST still cut off downstream crates via cached nrapi!
base_rs.write_text(base_rs.read_text().replace("v + 1", "v + 101"))
r_priv = run([nanorust, "build", "--locked", "-j", "2"], ws1, env1)
assert run([str(tgt1 / "debug/app")], ws1, os.environ.copy()).stdout.strip() == "VAL=224"
lines = (r_priv.stdout + "\n" + r_priv.stderr).splitlines()
rebuilt_mid = [l for l in lines if " miss mid_a " in l or " miss mid_b " in l or " uncacheable mid_a " in l or " uncacheable mid_b " in l]
assert not rebuilt_mid, f"expected mid_a/mid_b cut off after pub-const rebuild:\n{r_priv.stderr}"
print("DIRTY_UPSTREAM_DIRECT_AND_CUTOFF_OK")

# 3. Cold-front pipelined Cargo build with --cold-front --trace-rustc must not hit missing_deps race
ws_cf = root / "ws_cf"
setup_workspace(ws_cf)
tgt_cf = root / "tgt_cf"
home_cf = root / "home_cf"
env_cf = make_env(home_cf, tgt_cf)
r_cf = run([nanorust, "--no-store", "--cold-front", "--trace-rustc", "build", "--locked", "-j", "2"], ws_cf, env_cf)
assert "missing_deps=" not in r_cf.stderr, f"unexpected missing_deps pipelined race:\n{r_cf.stderr}"
assert run([str(tgt_cf / "debug/app")], ws_cf, os.environ.copy()).stdout.strip() == "VAL=64"
print("COLD_FRONT_PIPELINE_RACE_OK")
# PY_END
*/
