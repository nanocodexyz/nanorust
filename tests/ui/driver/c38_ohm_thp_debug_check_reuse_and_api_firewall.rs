// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: THP_AND_DEBUG_DEFAULT_OK
// CHECK: THP_AND_DEBUG_OPTOUT_OK
// CHECK: BUILD_TO_CHECK_REUSE_OK
// CHECK: CHECK_INVALIDATION_OK
// CHECK: API_FIREWALL_SKIP_OK
// CHECK: API_FIREWALL_LAYOUT_PROPAGATE_OK

/*
# PY_START
import os, pathlib, subprocess, sys

nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
home = root / "home"
store = root / "store"
home.mkdir(parents=True, exist_ok=True)
store.mkdir(parents=True, exist_ok=True)

def base_env(log_path, extra=None):
    env = os.environ.copy()
    for k in [
        "MIMALLOC_ALLOW_THP",
        "CARGO_PROFILE_DEV_DEBUG",
        "CARGO_PROFILE_TEST_DEBUG",
        "NANORUST_ALLOW_THP",
        "NANORUST_FULL_DEBUG",
        "NANORUST_BUILD_LOG",
    ]:
        env.pop(k, None)
    env["NANORUST_HOME"] = str(home)
    env["NANORUST_STORE"] = str(store)
    env["NANORUST_DEBUG"] = "1"
    if extra:
        env.update(extra)
    return env

def run(cmd, cwd, env, expect_ok=True):
    res = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if expect_ok and res.returncode != 0:
        sys.stderr.write(f"CMD FAILED ({res.returncode}): {cmd}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}\n")
        sys.exit(1)
    return res

# 1. THP disable + line-tables-only default & opt-out verification
p1 = root / "probe"
(p1 / "src").mkdir(parents=True)
(p1 / "Cargo.toml").write_text("""[package]
name = "probe"
version = "0.1.0"
edition = "2024"
""")
(p1 / "build.rs").write_text("""use std::ffi::{c_int, c_ulong};
unsafe extern "C" {
    fn prctl(option: c_int, a2: c_ulong, a3: c_ulong, a4: c_ulong, a5: c_ulong) -> c_int;
}
fn main() {
    let thp = unsafe { prctl(42, 0, 0, 0, 0) };
    let mimalloc = std::env::var("MIMALLOC_ALLOW_THP").unwrap_or_else(|_| "UNSET".into());
    let dbg = std::env::var("CARGO_PROFILE_DEV_DEBUG").unwrap_or_else(|_| "UNSET".into());
    println!("cargo:warning=PROBE thp={thp} mimalloc={mimalloc} dbg={dbg}");
}
""")
(p1 / "src/lib.rs").write_text("pub fn ping() -> u32 { 7 }\n")

r_def = run([nanorust, "build"], p1, base_env(root / "p1_def.log"))
combined_def = r_def.stdout + r_def.stderr
assert "PROBE thp=1 mimalloc=0 dbg=line-tables-only" in combined_def, combined_def
print("THP_AND_DEBUG_DEFAULT_OK")

r_opt = run(
    [nanorust, "build"],
    p1,
    base_env(root / "p1_opt.log", {"NANORUST_ALLOW_THP": "1", "NANORUST_FULL_DEBUG": "1", "CARGO_TARGET_DIR": str(p1 / "target_opt")}),
)
combined_opt = r_opt.stdout + r_opt.stderr
assert "PROBE thp=0 mimalloc=UNSET dbg=UNSET" in combined_opt, combined_opt
print("THP_AND_DEBUG_OPTOUT_OK")

# 2. build -> check artifact reuse + invalidation on edit
w2 = root / "ws_check"
for c in ["a", "b"]:
    (w2 / c / "src").mkdir(parents=True)
(w2 / "Cargo.toml").write_text("""[workspace]
members = ["a", "b"]
resolver = "2"
""")
(w2 / "a/Cargo.toml").write_text("""[package]
name = "a"
version = "0.1.0"
edition = "2024"
""")
(w2 / "a/src/lib.rs").write_text("pub fn add(x: i32, y: i32) -> i32 { x + y }\n")
(w2 / "b/Cargo.toml").write_text("""[package]
name = "b"
version = "0.1.0"
edition = "2024"
[dependencies]
a = { path = "../a" }
""")
(w2 / "b/src/lib.rs").write_text("pub fn double_add(x: i32) -> i32 { a::add(x, x) }\n")

log_b2 = root / "w2_build.log"
run([nanorust, "build"], w2, base_env(log_b2))

log_c2 = root / "w2_check.log"
r_c2 = run([nanorust, "check"], w2, base_env(log_c2))
check_lines = [l for l in (r_c2.stdout + "\n" + r_c2.stderr).splitlines() if "nanorust:" in l]
reuse_a = any(" hit a " in l and "check-reuse" in l for l in check_lines)
reuse_b = any(" hit b " in l and "check-reuse" in l for l in check_lines)
misses = [l for l in check_lines if " miss " in l]
assert reuse_a and reuse_b and not misses, f"expected check-reuse for a and b with 0 misses:\n" + "\n".join(check_lines) + "\nSTDERR:\n" + r_c2.stderr
print("BUILD_TO_CHECK_REUSE_OK")

# Mutate a with incompatible signature -> check must invalidate and fail
(w2 / "a/src/lib.rs").write_text("pub fn add(x: i32) -> i32 { x }\n")
r_err = run([nanorust, "check"], w2, base_env(root / "w2_check_err.log"), expect_ok=False)
assert r_err.returncode != 0, "expected type error after signature change"
print("CHECK_INVALIDATION_OK")

# 3. 4-crate API firewall: a -> b -> c -> app
w3 = root / "ws_api"
for c in ["a", "b", "c", "app"]:
    (w3 / c / "src").mkdir(parents=True)
(w3 / "Cargo.toml").write_text("""[workspace]
members = ["a", "b", "c", "app"]
resolver = "2"
""")
(w3 / "a/Cargo.toml").write_text("""[package]
name = "a"
version = "0.1.0"
edition = "2024"
""")
(w3 / "a/src/lib.rs").write_text("""pub struct Boxed {
    x: i32,
}
impl Boxed {
    pub fn new(x: i32) -> Self { Self { x } }
    pub fn get(&self) -> i32 { self.x }
}
pub fn compute(v: i32) -> i32 {
    let b = Boxed::new(v);
    b.get() + 100
}
""")
(w3 / "b/Cargo.toml").write_text("""[package]
name = "b"
version = "0.1.0"
edition = "2024"
[dependencies]
a = { path = "../a" }
""")
(w3 / "b/src/lib.rs").write_text("pub fn step_b(v: i32) -> i32 { a::compute(v) + 1 }\n")
(w3 / "c/Cargo.toml").write_text("""[package]
name = "c"
version = "0.1.0"
edition = "2024"
[dependencies]
b = { path = "../b" }
""")
(w3 / "c/src/lib.rs").write_text("pub fn step_c(v: i32) -> i32 { b::step_b(v) + 2 }\n")
(w3 / "app/Cargo.toml").write_text("""[package]
name = "app"
version = "0.1.0"
edition = "2024"
[dependencies]
c = { path = "../c" }
""")
(w3 / "app/src/main.rs").write_text("""fn main() {
    println!("VAL={}", c::step_c(10));
}
""")

backend_so = str(pathlib.Path(nanorust).parent / "librustc_codegen_nanorust.so")
api_extra = {
    "NANORUST_BACKEND": backend_so,
    "NANORUST_BACKEND_BY_PATH": "1",
    "NANORUST_COLD_FRONT": "0",
}
run(["cargo", "generate-lockfile"], w3, os.environ.copy())
run([nanorust, "build"], w3, base_env(root / "w3_b1.log", api_extra))
out1 = run([str(w3 / "target/debug/app")], w3, os.environ.copy()).stdout.strip()
assert out1 == "VAL=113", out1

# Edit a: add comments, shift lines, add NEW private helper fn, change pub fn body
(w3 / "a/src/lib.rs").write_text("""
// shifted lines and comments



fn private_helper_new(n: i32) -> i32 {
    n + 50
}

pub struct Boxed {
    x: i32,
}
impl Boxed {
    pub fn new(x: i32) -> Self { Self { x } }
    pub fn get(&self) -> i32 { self.x }
}
pub fn compute(v: i32) -> i32 {
    let b = Boxed::new(v);
    private_helper_new(b.get()) + 100
}
""")
log_b3_2 = root / "w3_b2.log"
r_b3_2 = run([nanorust, "build"], w3, base_env(log_b3_2, api_extra))
out2 = run([str(w3 / "target/debug/app")], w3, os.environ.copy()).stdout.strip()
assert out2 == "VAL=163", out2
b2_lines = (r_b3_2.stdout + "\n" + r_b3_2.stderr).splitlines()
recompiled_bc = [l for l in b2_lines if (" miss b " in l or " miss c " in l or "Compiling b " in l or "Compiling c " in l)]
grafted = any("public API unchanged (rmeta grafted)" in l for l in b2_lines)
assert grafted and not recompiled_bc, f"b and c should be skipped by API firewall (grafted={grafted}):\n" + "\n".join(b2_lines)
print("API_FIREWALL_SKIP_OK")

# Now change private field of pub struct Boxed (layout changes!) -> b and c MUST recompile
(w3 / "a/src/lib.rs").write_text("""pub struct Boxed {
    x: i32,
    extra: i64,
}
impl Boxed {
    pub fn new(x: i32) -> Self { Self { x, extra: 5 } }
    pub fn get(&self) -> i32 { self.x + self.extra as i32 }
}
pub fn compute(v: i32) -> i32 {
    let b = Boxed::new(v);
    b.get() + 200
}
""")
log_b3_3 = root / "w3_b3.log"
r_b3_3 = run([nanorust, "build"], w3, base_env(log_b3_3, api_extra))
out3 = run([str(w3 / "target/debug/app")], w3, os.environ.copy()).stdout.strip()
assert out3 == "VAL=218", out3
b3_lines = (r_b3_3.stdout + "\n" + r_b3_3.stderr).splitlines()
assert not any("public API unchanged (rmeta grafted)" in l for l in b3_lines), f"layout change must propagate:\n" + "\n".join(b3_lines)
print("API_FIREWALL_LAYOUT_PROPAGATE_OK")
# PY_END
*/
