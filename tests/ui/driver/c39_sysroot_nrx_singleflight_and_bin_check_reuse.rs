// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust %rustc "%t.dir" | %FileCheck "%s"

// CHECK: SYSROOT_SINGLEFLIGHT_OK
// CHECK: SYSROOT_WARM_CACHE_OK
// CHECK: EXPORT_EMPTY_DISABLE_OK
// CHECK: LIB_AND_BIN_CHECK_REUSE_OK
// CHECK: BIN_EDIT_INVALIDATION_OK
// CHECK: LIB_DEP_INVALIDATION_OK

/*
# PY_START
import concurrent.futures, os, pathlib, subprocess, sys, time

nanorust = sys.argv[2]
rustc = sys.argv[3]
root = pathlib.Path(sys.argv[4])
backend_so = str(pathlib.Path(nanorust).parent / "librustc_codegen_nanorust.so")

def run(cmd, cwd, env, expect_ok=True):
    res = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if expect_ok and res.returncode != 0:
        sys.stderr.write(f"CMD FAILED ({res.returncode}): {cmd}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}\n")
        sys.exit(1)
    return res

# 1. Parallel cold sysroot export single-flight into <NANORUST_STORE>/nrx-cache
sf_root = root / "singleflight"
sf_root.mkdir(parents=True)
sf_store = sf_root / "store"
sf_store.mkdir()
sf_src = sf_root / "lib.rs"
sf_src.write_text("pub fn ping(x: i32) -> i32 { x + 1 }\n")

def worker(i):
    ex = sf_root / f"ex_{i}"
    out = sf_root / f"out_{i}"
    home = sf_root / f"home_{i}"
    ex.mkdir()
    out.mkdir()
    home.mkdir()
    env = os.environ.copy()
    env["NANORUST_STORE"] = str(sf_store)
    env["NANORUST_HOME"] = str(home)
    env["NANORUST_EXPORT"] = str(ex)
    env["NANORUST_EXPORT_EXTERN"] = "missing"
    env["NANORUST_EXPORT_TIMING"] = "1"
    if i % 2 == 0:
        env["CARGO_PKG_NAME"] = f"dep_{i}"
        env.pop("CARGO_PRIMARY_PACKAGE", None)
    else:
        env["CARGO_PKG_NAME"] = f"primary_{i}"
        env["CARGO_PRIMARY_PACKAGE"] = "1"
    r = run(
        [
            rustc,
            f"-Zcodegen-backend={backend_so}",
            "--crate-name",
            f"k{i}",
            "--crate-type",
            "lib",
            "--edition=2024",
            "--out-dir",
            str(out),
            str(sf_src),
        ],
        sf_root,
        env,
    )
    return r.stderr, sorted(p.name for p in ex.glob("*.nrx"))

t_cold0 = time.perf_counter()
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    worker_results = list(pool.map(worker, range(4)))
cold_s = time.perf_counter() - t_cold0

all_err = "\n".join(err for err, _ in worker_results)
core_exports = sum(1 for l in all_err.splitlines() if "nanorust-export: core defs=" in l)
std_exports = sum(1 for l in all_err.splitlines() if "nanorust-export: std defs=" in l)
alloc_exports = sum(1 for l in all_err.splitlines() if "nanorust-export: alloc defs=" in l)
assert core_exports == 1, f"expected core exported once, got {core_exports}\n{all_err}"
assert std_exports == 1, f"expected std exported once, got {std_exports}\n{all_err}"
assert alloc_exports == 1, f"expected alloc exported once, got {alloc_exports}\n{all_err}"
for idx, (_, names) in enumerate(worker_results):
    assert any(n.startswith("core-") for n in names), f"worker {idx} missing core.nrx: {names}"
    assert any(n.startswith("std-") for n in names), f"worker {idx} missing std.nrx: {names}"
    assert any(n.startswith("alloc-") for n in names), f"worker {idx} missing alloc.nrx: {names}"
cached_nrx = list((sf_store / "nrx-cache").rglob("*.nrx"))
assert any(p.name.startswith("core-") for p in cached_nrx), f"nrx-cache missing core: {cached_nrx}"
print("SYSROOT_SINGLEFLIGHT_OK")

# 2. Second fresh workspace reuses <NANORUST_STORE>/nrx-cache with 0 sysroot exports
ex2 = sf_root / "ex_ws2"
out2 = sf_root / "out_ws2"
home2 = sf_root / "home_ws2"
ex2.mkdir()
out2.mkdir()
home2.mkdir()
env2 = os.environ.copy()
env2["NANORUST_STORE"] = str(sf_store)
env2["NANORUST_HOME"] = str(home2)
env2["NANORUST_EXPORT"] = str(ex2)
env2["NANORUST_EXPORT_EXTERN"] = "missing"
env2["NANORUST_EXPORT_TIMING"] = "1"
env2["CARGO_PKG_NAME"] = "fresh_ws"
env2["CARGO_PRIMARY_PACKAGE"] = "1"
t_warm0 = time.perf_counter()
r_ws2 = run(
    [
        rustc,
        f"-Zcodegen-backend={backend_so}",
        "--crate-name",
        "fresh_ws",
        "--crate-type",
        "lib",
        "--edition=2024",
        "--out-dir",
        str(out2),
        str(sf_src),
    ],
    sf_root,
    env2,
)
warm_s = time.perf_counter() - t_warm0
ws2_sysroot_defs = [
    l for l in r_ws2.stderr.splitlines()
    if "nanorust-export:" in l and "defs=" in l and (" core " in l or " std " in l or " alloc " in l)
]
ws2_cached = [l for l in r_ws2.stderr.splitlines() if "nanorust-export:" in l and " cached " in l]
assert not ws2_sysroot_defs, f"expected 0 sysroot exports on 2nd workspace:\n{r_ws2.stderr}"
assert len(ws2_cached) >= 3, f"expected cached sysroot hits:\n{r_ws2.stderr}"
assert warm_s < cold_s, f"expected warm ({warm_s:.3f}s) < cold ({cold_s:.3f}s)"
print("SYSROOT_WARM_CACHE_OK")

# 3. Explicit empty NANORUST_EXPORT="" disables export even with NANORUST_FASTPATH=1
out_off = sf_root / "out_off"
out_off.mkdir()
env_off = os.environ.copy()
env_off["NANORUST_EXPORT"] = ""
env_off["NANORUST_FASTPATH"] = "1"
env_off["NANORUST_EXPORT_TIMING"] = "1"
r_off = run(
    [
        rustc,
        f"-Zcodegen-backend={backend_so}",
        "--crate-name",
        "noexp",
        "--crate-type",
        "lib",
        "--edition=2024",
        "--out-dir",
        str(out_off),
        str(sf_src),
    ],
    sf_root,
    env_off,
)
assert "nanorust-export:" not in r_off.stderr, f"expected export disabled:\n{r_off.stderr}"
print("EXPORT_EMPTY_DISABLE_OK")

# 4. Lib + Bin build -> check reuse + invalidation on bin edit and lib edit
ws = root / "ws_bin_check"
(ws / "corelib/src").mkdir(parents=True)
(ws / "app/src").mkdir(parents=True)
(ws / "Cargo.toml").write_text("""[workspace]
members = ["corelib", "app"]
resolver = "2"
""")
(ws / "corelib/Cargo.toml").write_text("""[package]
name = "corelib"
version = "0.1.0"
edition = "2024"
""")
(ws / "corelib/src/lib.rs").write_text("pub fn compute(x: i32, y: i32) -> i32 { x + y }\n")
(ws / "app/Cargo.toml").write_text("""[package]
name = "app"
version = "0.1.0"
edition = "2024"
[dependencies]
corelib = { path = "../corelib" }
""")
(ws / "app/src/main.rs").write_text("""fn main() {
    let unused_app_var = 1;
    println!("APP={}", corelib::compute(20, 22));
}
""")

ws_home = root / "ws_home"
ws_store = root / "ws_store"
ws_home.mkdir()
ws_store.mkdir()

def ws_env():
    env = os.environ.copy()
    env["NANORUST_HOME"] = str(ws_home)
    env["NANORUST_STORE"] = str(ws_store)
    env["NANORUST_BACKEND"] = backend_so
    env["NANORUST_BACKEND_BY_PATH"] = "1"
    env["NANORUST_DEBUG"] = "1"
    env["NANORUST_COLD_FRONT"] = "0"
    return env

run([nanorust, "build"], ws, ws_env())
out_bin = run([str(ws / "target/debug/app")], ws, os.environ.copy()).stdout.strip()
assert out_bin == "APP=42", out_bin

r_chk = run([nanorust, "check"], ws, ws_env())
chk_combined = r_chk.stdout + "\n" + r_chk.stderr
chk_lines = [l for l in chk_combined.splitlines() if "nanorust:" in l]
hit_lib = any(" hit corelib " in l and "check-reuse" in l for l in chk_lines)
hit_bin = any(" hit app " in l and "check-reuse" in l for l in chk_lines)
misses = [l for l in chk_lines if " miss " in l]
assert hit_lib and hit_bin and not misses, f"expected both corelib and app check-reuse with 0 misses:\n" + "\n".join(chk_lines) + "\nSTDERR:\n" + r_chk.stderr
assert "unused_app_var" in chk_combined, f"expected bin warning replayed intact:\n{chk_combined}"
# Second cargo check must also succeed cleanly (Cargo fingerprint intact)
run([nanorust, "check"], ws, ws_env())
print("LIB_AND_BIN_CHECK_REUSE_OK")

# Mutate bin source with type error -> check must invalidate and fail
(ws / "app/src/main.rs").write_text("""fn main() {
    let x: i32 = "not_an_int";
    println!("{}", x);
}
""")
r_bin_err = run([nanorust, "check"], ws, ws_env(), expect_ok=False)
assert r_bin_err.returncode != 0, "expected bin type error after bin edit"
print("BIN_EDIT_INVALIDATION_OK")

# Restore bin and break corelib signature -> check must invalidate and fail
(ws / "app/src/main.rs").write_text("""fn main() {
    println!("APP={}", corelib::compute(20, 22));
}
""")
(ws / "corelib/src/lib.rs").write_text("pub fn compute(x: i32) -> i32 { x }\n")
r_lib_err = run([nanorust, "check"], ws, ws_env(), expect_ok=False)
assert r_lib_err.returncode != 0, "expected error after lib dep signature edit"
print("LIB_DEP_INVALIDATION_OK")
# PY_END
*/

