// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: LIB_PKG_WORKTREE_RESTORE_OK
// CHECK: LIB_PKG_PROC_MACRO_CHECK_OK
// CHECK: CHECK_DETERMINISM_T1_T4_OK
// CHECK: FEATURE_AND_PKG_ISOLATION_OK
// CHECK: MIXED_LIB_ONLY_TARGET_OK
// CHECK: EDIT_INVALIDATION_OK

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

template = root / "template"
for sub in ["mac/src", "liba/src", "libb/src", "binapp/src"]:
    (template / sub).mkdir(parents=True)

(template / "Cargo.toml").write_text("""[workspace]
members = ["mac", "liba", "libb", "binapp"]
resolver = "2"
""")

(template / "mac/Cargo.toml").write_text("""[package]
name = "mac"
version = "0.1.0"
edition = "2024"

[lib]
proc-macro = true
""")
(template / "mac/src/lib.rs").write_text("""use proc_macro::TokenStream;

#[proc_macro]
pub fn make_const(_input: TokenStream) -> TokenStream {
    "pub const EXTRA_VAL: i32 = 42;".parse().unwrap()
}
""")

(template / "liba/Cargo.toml").write_text("""[package]
name = "liba"
version = "0.1.0"
edition = "2024"

[features]
default = []
extra = ["dep:mac"]
broken = []

[dependencies]
mac = { path = "../mac", optional = true }
""")
(template / "liba/build.rs").write_text("""fn main() {
    println!("cargo:rerun-if-changed=build.rs");
}
""")
(template / "liba/src/lib.rs").write_text("""#[cfg(feature = "extra")]
mac::make_const!();

#[cfg(feature = "broken")]
compile_error!("broken feature enabled");

pub fn value() -> i32 {
    let unused_c41_liba = 1;
    #[cfg(feature = "extra")]
    {
        return EXTRA_VAL;
    }
    #[cfg(not(feature = "extra"))]
    {
        7
    }
}
""")

(template / "libb/Cargo.toml").write_text("""[package]
name = "libb"
version = "0.1.0"
edition = "2024"

[features]
default = []
feat_b_err = []
""")
(template / "libb/src/lib.rs").write_text("""#[cfg(feature = "feat_b_err")]
compile_error!("feat_b_err enabled");

pub fn helper() -> i32 {
    11
}
""")

(template / "binapp/Cargo.toml").write_text("""[package]
name = "binapp"
version = "0.1.0"
edition = "2024"

[dependencies]
liba = { path = "../liba" }
libb = { path = "../libb" }
""")
(template / "binapp/src/lib.rs").write_text("pub fn from_lib() -> i32 { liba::value() + libb::helper() }\n")
(template / "binapp/src/main.rs").write_text("fn main() { println!(\"{}\", binapp::from_lib()); }\n")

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

ws1 = root / "ws1"
shutil.copytree(template, ws1)

# 1. Library-only -p liba: 2nd-worktree warm CAS restore both WITH and WITHOUT Cargo.lock
r_b1 = run([nanorust, "build", "-p", "liba"], ws1, clean_env())
assert "compiled:" in r_b1.stderr, r_b1.stderr

ws2_nolock = root / "ws2_nolock"
shutil.copytree(template, ws2_nolock)
assert not (ws2_nolock / "Cargo.lock").exists()
r_wt2_nl = run([nanorust, "build", "-p", "liba"], ws2_nolock, clean_env())
assert "outputs restored from the store" in r_wt2_nl.stderr and "no cargo" in r_wt2_nl.stderr, r_wt2_nl.stderr

ws2_lock = root / "ws2_lock"
shutil.copytree(ws1, ws2_lock, ignore=shutil.ignore_patterns("target"))
assert (ws2_lock / "Cargo.lock").exists()
r_wt2_wl = run([nanorust, "build", "-p", "liba"], ws2_lock, clean_env())
assert "outputs restored from the store" in r_wt2_wl.stderr and "no cargo" in r_wt2_wl.stderr, r_wt2_wl.stderr
r_wt2_rep = run([nanorust, "build", "-p", "liba"], ws2_lock, clean_env())
assert "unchanged since the last build" in r_wt2_rep.stderr, r_wt2_rep.stderr
print("LIB_PKG_WORKTREE_RESTORE_OK")

# 2. -p liba --features extra (proc-macro + build script): direct build->check & 2nd-worktree warm CAS
run([nanorust, "build", "-p", "liba", "--features", "extra"], ws1, clean_env())
before_journals = set(os.listdir(home / "journal"))
r_chk4 = run(
    [nanorust, "check", "-p", "liba", "--features", "extra"],
    ws1,
    clean_env({"NANORUST_DEBUG": "1", "NANORUST_MAX_THREADS": "4"}),
)
chk4_all = r_chk4.stdout + "\n" + r_chk4.stderr
assert "checked from store without cargo" in chk4_all, chk4_all
assert " hit liba " in chk4_all and "check-reuse" in chk4_all, chk4_all
assert " miss " not in chk4_all, chk4_all
assert "unused_c41_liba" in chk4_all, chk4_all

r_chk_rep = run([nanorust, "check", "-p", "liba", "--features", "extra"], ws1, clean_env())
assert "unchanged since the last check" in r_chk_rep.stderr, r_chk_rep.stderr

ws2_extra = root / "ws2_extra"
shutil.copytree(ws1, ws2_extra, ignore=shutil.ignore_patterns("target"))
r_wt2_extra = run([nanorust, "build", "-p", "liba", "--features", "extra"], ws2_extra, clean_env())
assert "outputs restored from the store" in r_wt2_extra.stderr and "no cargo" in r_wt2_extra.stderr, r_wt2_extra.stderr
print("LIB_PKG_PROC_MACRO_CHECK_OK")

# 3. Deterministic T=1 vs T=4 ordering on build->check
def hit_order(stderr):
    return [l.split("nanorust: debug: ")[1].split(" ")[1] for l in stderr.splitlines() if "nanorust: debug: hit " in l]

for name in set(os.listdir(home / "journal")) - before_journals:
    (home / "journal" / name).unlink(missing_ok=True)
r_chk1 = run(
    [nanorust, "check", "-p", "liba", "--features", "extra"],
    ws1,
    clean_env({"NANORUST_DEBUG": "1", "NANORUST_MAX_THREADS": "1"}),
)
assert "checked from store without cargo" in r_chk1.stderr, r_chk1.stderr
assert hit_order(r_chk1.stderr) == hit_order(r_chk4.stderr), (hit_order(r_chk1.stderr), hit_order(r_chk4.stderr))
print("CHECK_DETERMINISM_T1_T4_OK")

# 4. Feature-toggle and package-switch soundness (must never collide or serve stale)
r_broken_b = run([nanorust, "build", "-p", "liba", "--features", "broken"], ws1, clean_env(), expect_ok=False)
assert r_broken_b.returncode != 0 and "broken feature enabled" in r_broken_b.stderr, r_broken_b.stderr

r_broken_c = run([nanorust, "check", "-p", "liba", "--features", "broken"], ws1, clean_env(), expect_ok=False)
assert r_broken_c.returncode != 0 and "broken feature enabled" in r_broken_c.stderr, r_broken_c.stderr

r_all_f = run([nanorust, "check", "-p", "liba", "--all-features"], ws1, clean_env(), expect_ok=False)
assert r_all_f.returncode != 0 and "broken feature enabled" in r_all_f.stderr, r_all_f.stderr

r_libb_ok = run([nanorust, "build", "-p", "libb"], ws1, clean_env())
assert r_libb_ok.returncode == 0
r_libb_err = run([nanorust, "build", "-p", "libb", "-F", "feat_b_err"], ws1, clean_env(), expect_ok=False)
assert r_libb_err.returncode != 0 and "feat_b_err enabled" in r_libb_err.stderr, r_libb_err.stderr

r_nodef = run([nanorust, "check", "-p", "liba", "--no-default-features"], ws1, clean_env())
assert r_nodef.returncode == 0
print("FEATURE_AND_PKG_ISOLATION_OK")

# 5. Mixed lib+bin package built with --lib records and restores cleanly in 2nd worktree
run([nanorust, "build", "-p", "binapp", "--lib"], ws1, clean_env())
ws2_lib = root / "ws2_lib"
shutil.copytree(ws1, ws2_lib, ignore=shutil.ignore_patterns("target"))
r_wt2_lib = run([nanorust, "build", "-p", "binapp", "--lib"], ws2_lib, clean_env())
assert "outputs restored from the store" in r_wt2_lib.stderr and "no cargo" in r_wt2_lib.stderr, r_wt2_lib.stderr
print("MIXED_LIB_ONLY_TARGET_OK")

# 6. Source edit after 2nd-worktree restore and after build->check invalidates soundly
liba_ws2 = ws2_lock / "liba/src/lib.rs"
liba_ws2.write_text("pub fn value() -> i32 { \"bad_type\" }\n")
r_ws2_err = run([nanorust, "build", "-p", "liba"], ws2_lock, clean_env(), expect_ok=False)
assert r_ws2_err.returncode != 0 and "E0308" in r_ws2_err.stderr, r_ws2_err.stderr

liba_ws1 = ws1 / "liba/src/lib.rs"
orig_liba = liba_ws1.read_text()
liba_ws1.write_text("pub fn value() -> i32 { \"bad_type_chk\" }\n")
r_chk_err = run([nanorust, "check", "-p", "liba", "--features", "extra"], ws1, clean_env(), expect_ok=False)
assert r_chk_err.returncode != 0 and "E0308" in r_chk_err.stderr, r_chk_err.stderr
liba_ws1.write_text(orig_liba)
r_chk_rec = run([nanorust, "check", "-p", "liba", "--features", "extra"], ws1, clean_env())
assert r_chk_rec.returncode == 0
print("EDIT_INVALIDATION_OK")
# PY_END
*/

