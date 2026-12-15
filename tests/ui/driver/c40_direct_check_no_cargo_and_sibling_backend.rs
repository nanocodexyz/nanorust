// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: SIBLING_BACKEND_OK
// CHECK: MODE_AND_EXPLICIT_PRECEDENCE_OK
// CHECK: DIRECT_BUILD_TO_CHECK_OK
// CHECK: DIRECT_CHECK_DETERMINISTIC_OK
// CHECK: REPEAT_CHECK_NOOP_OK
// CHECK: DIRECT_CHECK_EDIT_AND_INVALIDATION_OK
// CHECK: ENV_AND_MANIFEST_INVALIDATION_OK
// CHECK: SECOND_WORKTREE_PARALLEL_CAS_OK

/*
# PY_START
import os, pathlib, shutil, subprocess, sys

nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])

def run(cmd, cwd, env, expect_ok=True):
    res = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if expect_ok and res.returncode != 0:
        sys.stderr.write(f"CMD FAILED ({res.returncode}): {cmd}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}\n")
        sys.exit(1)
    return res

ws = root / "ws1"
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
(ws / "corelib/src/lib.rs").write_text("pub fn combine(x: i32, y: i32) -> i32 { x + y }\n")
(ws / "app/Cargo.toml").write_text("""[package]
name = "app"
version = "0.1.0"
edition = "2024"
[dependencies]
corelib = { path = "../corelib" }
""")
(ws / "app/src/main.rs").write_text("""fn main() {
    let unused_c40_var = 7;
    println!("OUT={}", corelib::combine(19, 23));
}
""")

home = root / "home"
store = root / "store"
home.mkdir()
store.mkdir()

def clean_env(extra=None):
    env = os.environ.copy()
    for k in [
        "NANORUST_BACKEND",
        "NANORUST_MODE",
        "NANORUST_DEBUG",
        "NANORUST_MAX_THREADS",
        "RUSTFLAGS",
        "CARGO_TARGET_DIR",
    ]:
        env.pop(k, None)
    env["NANORUST_HOME"] = str(home)
    env["NANORUST_STORE"] = str(store)
    env["NANORUST_BACKEND_BY_PATH"] = "1"
    env["NANORUST_COLD_FRONT"] = "0"
    env["CARGO_BUILD_JOBS"] = "2"
    if extra:
        env.update(extra)
    return env

# 1. Sibling backend auto-discovery with fresh NANORUST_HOME and unset NANORUST_BACKEND
r_build = run([nanorust, "build"], ws, clean_env())
assert "nanorust (" in r_build.stderr and "compiled: 2 nanorust" in r_build.stderr, r_build.stderr
assert not (home / "backend" / "current").exists()
out1 = run([str(ws / "target/debug/app")], ws, os.environ.copy()).stdout.strip()
assert out1 == "OUT=42", out1
print("SIBLING_BACKEND_OK")

# 2. NANORUST_MODE=llvm and explicit NANORUST_BACKEND still take precedence
r_llvm = run(
    [nanorust, "build"],
    ws,
    clean_env({"NANORUST_MODE": "llvm", "CARGO_TARGET_DIR": str(root / "td_llvm")}),
)
assert "compiled: 2 llvm" in r_llvm.stderr, r_llvm.stderr
r_bad_backend = run(
    [nanorust, "build"],
    ws,
    clean_env({
        "NANORUST_BACKEND": str(root / "does_not_exist.so"),
        "NANORUST_TELEMETRY": "1",
        "CARGO_TARGET_DIR": str(root / "td_bad"),
    }),
)
assert "why_here=no_backend" in r_bad_backend.stderr, r_bad_backend.stderr
print("MODE_AND_EXPLICIT_PRECEDENCE_OK")

# 3. Zero-cargo direct build -> check fast path (replays warnings + debug hit lines)
before_chk_journals = set(os.listdir(home / "journal"))
r_chk1 = run([nanorust, "check"], ws, clean_env({"NANORUST_DEBUG": "1", "NANORUST_MAX_THREADS": "4"}))
chk1_all = r_chk1.stdout + "\n" + r_chk1.stderr
assert "checked from store without cargo" in chk1_all, chk1_all
assert " hit corelib " in chk1_all and "check-reuse" in chk1_all, chk1_all
assert " hit app " in chk1_all and "check-reuse" in chk1_all, chk1_all
assert " miss " not in chk1_all, chk1_all
assert "unused_c40_var" in chk1_all, chk1_all
print("DIRECT_BUILD_TO_CHECK_OK")

# 4. Deterministic T=1 vs T=4 ordering on build -> check
def extract_hit_order(stderr):
    return [l.split("nanorust: debug: ")[1].split(" ")[1] for l in stderr.splitlines() if "nanorust: debug: hit " in l]

for name in set(os.listdir(home / "journal")) - before_chk_journals:
    (home / "journal" / name).unlink(missing_ok=True)
r_chk_t1 = run([nanorust, "check"], ws, clean_env({"NANORUST_DEBUG": "1", "NANORUST_MAX_THREADS": "1"}))
assert "checked from store without cargo" in r_chk_t1.stderr, r_chk_t1.stderr
assert extract_hit_order(r_chk_t1.stderr) == extract_hit_order(r_chk1.stderr), (
    extract_hit_order(r_chk_t1.stderr),
    extract_hit_order(r_chk1.stderr),
)
print("DIRECT_CHECK_DETERMINISTIC_OK")

# 5. Repeat check -> zero-cargo journal noop
r_chk2 = run([nanorust, "check"], ws, clean_env())
assert "unchanged since the last check" in r_chk2.stderr, r_chk2.stderr
print("REPEAT_CHECK_NOOP_OK")

# 6. Single-crate edit, type error, post-error recovery, and cross-crate lib invalidation
app_rs = ws / "app/src/main.rs"
core_rs = ws / "corelib/src/lib.rs"
orig_app = app_rs.read_text()
orig_core = core_rs.read_text()

app_rs.write_text("""fn main() {
    let unused_c40_var = 9;
    println!("OUT={}", corelib::combine(20, 22));
}
""")
r_edit = run([nanorust, "check"], ws, clean_env())
assert "units rebuilt without cargo" in r_edit.stderr, r_edit.stderr

app_rs.write_text("""fn main() {
    let bad: i32 = "not_an_int";
    println!("{}", bad);
}
""")
r_err = run([nanorust, "check"], ws, clean_env(), expect_ok=False)
assert r_err.returncode != 0 and "E0308" in r_err.stderr, r_err.stderr

app_rs.write_text(orig_app)
r_rec = run([nanorust, "check"], ws, clean_env())
assert ("units rebuilt without cargo" in r_rec.stderr or "checked from store without cargo" in r_rec.stderr), r_rec.stderr

core_rs.write_text("pub fn combine(x: i32) -> i32 { x }\n")
r_lib_err = run([nanorust, "check"], ws, clean_env(), expect_ok=False)
assert r_lib_err.returncode != 0, r_lib_err.stderr

core_rs.write_text(orig_core)
run([nanorust, "check"], ws, clean_env())
print("DIRECT_CHECK_EDIT_AND_INVALIDATION_OK")

# 7. Env var (RUSTFLAGS=-Dwarnings) and Cargo.toml change invalidate cleanly
r_flags = run([nanorust, "check"], ws, clean_env({"RUSTFLAGS": "-Dwarnings"}), expect_ok=False)
assert r_flags.returncode != 0, "expected RUSTFLAGS=-Dwarnings to fail on unused_c40_var"

app_toml = ws / "app/Cargo.toml"
orig_toml = app_toml.read_text()
app_toml.write_text(orig_toml + '\n[features]\nc40_extra = []\n')
r_feat = run([nanorust, "check", "--features", "c40_extra"], ws, clean_env())
assert r_feat.returncode == 0
app_toml.write_text(orig_toml)
print("ENV_AND_MANIFEST_INVALIDATION_OK")

# 8. 2nd-worktree parallel CAS restore (warm store, no cargo)
ws2 = root / "ws2"
shutil.copytree(ws, ws2, ignore=shutil.ignore_patterns("target"))
r_wt2 = run([nanorust, "build"], ws2, clean_env())
assert "outputs restored from the store" in r_wt2.stderr and "no cargo" in r_wt2.stderr, r_wt2.stderr
out2 = run([str(ws2 / "target/debug/app")], ws2, os.environ.copy()).stdout.strip()
assert out2 == "OUT=42", out2
print("SECOND_WORKTREE_PARALLEL_CAS_OK")
# PY_END
*/
