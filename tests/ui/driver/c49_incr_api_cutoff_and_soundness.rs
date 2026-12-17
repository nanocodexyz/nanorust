// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: NOSTORE_MACRO_CUTOFF_OK
// CHECK: STORE_MACRO_CUTOFF_OK
// CHECK: INLINE_EDIT_PROPAGATE_OK
// CHECK: CONST_EDIT_PROPAGATE_OK
// CHECK: MACRO_EDIT_PROPAGATE_OK
// CHECK: LAYOUT_EDIT_PROPAGATE_OK
// CHECK: SIG_BREAK_FAILS_OK

/*
# PY_START
import os, pathlib, subprocess, sys

nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
backend_so = str(pathlib.Path(nanorust).parent / "librustc_codegen_nanorust.so")

def make_env(home, target, extra=None):
    env = os.environ.copy()
    for k in ["NANORUST_EXPORT", "NANORUST_EXPORT_EXTERN", "NANORUST_BUILD_LOG"]:
        env.pop(k, None)
    env["NANORUST_HOME"] = str(home)
    env["CARGO_TARGET_DIR"] = str(target)
    env["NANORUST_BACKEND"] = backend_so
    env["NANORUST_BACKEND_BY_PATH"] = "1"
    env["NANORUST_COLD_FRONT"] = "0"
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
    for d in ["core_lib/src", "mid_lib/src", "top_lib/src", "app/src"]:
        (ws / d).mkdir(parents=True, exist_ok=True)
    (ws / "Cargo.toml").write_text(
        '[workspace]\nmembers = ["core_lib", "mid_lib", "top_lib", "app"]\nresolver = "2"\n'
    )
    (ws / "core_lib/Cargo.toml").write_text(
        '[package]\nname = "core_lib"\nversion = "0.1.0"\nedition = "2024"\n'
    )
    (ws / "mid_lib/Cargo.toml").write_text(
        '[package]\nname = "mid_lib"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\ncore_lib = { path = "../core_lib" }\n'
    )
    (ws / "top_lib/Cargo.toml").write_text(
        '[package]\nname = "top_lib"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nmid_lib = { path = "../mid_lib" }\n'
    )
    (ws / "app/Cargo.toml").write_text(
        '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\ntop_lib = { path = "../top_lib" }\n'
    )
    (ws / "core_lib/src/lib.rs").write_text(
        """#[macro_export]
macro_rules! make_val {
    ($e:expr) => {
        ($e) + 1
    };
}

pub const BASE: i32 = 10;

pub struct Widget {
    a: i32,
}

impl Widget {
    pub fn new(a: i32) -> Self {
        Self { a }
    }
    pub fn get(&self) -> i32 {
        self.a
    }
}

#[inline]
pub fn fast_add(x: i32) -> i32 {
    x + 5
}

pub fn compute(x: i32) -> i32 {
    let w = Widget::new(x);
    w.get() + 20
}
"""
    )
    (ws / "mid_lib/src/lib.rs").write_text(
        """pub fn mid_step(x: i32) -> i32 {
    let v = core_lib::compute(x) + core_lib::fast_add(x) + core_lib::BASE;
    core_lib::make_val!(v)
}
"""
    )
    (ws / "top_lib/src/lib.rs").write_text(
        """pub fn top_step(x: i32) -> i32 {
    mid_lib::mid_step(x) + 3
}
"""
    )
    (ws / "app/src/main.rs").write_text(
        """fn main() {
    println!("OUT={}", top_lib::top_step(7));
}
"""
    )
    run(["cargo", "generate-lockfile"], ws, os.environ.copy())

def check_cutoff(ws, home, target, extra_args):
    env = make_env(home, target)
    run([nanorust, *extra_args, "build", "-j", "2"], ws, env)
    exe = target / "debug/app"
    # 7+20 + (7+5) + 10 = 49; make_val!(49)=50; top=53
    assert run([str(exe)], ws, os.environ.copy()).stdout.strip() == "OUT=53"

    # Private helper + non-inline body change + comment/line shifts above macro_rules!
    (ws / "core_lib/src/lib.rs").write_text(
        """// comment and shifted lines above macro_rules


#[macro_export]
macro_rules! make_val {
    ($e:expr) => {
        ($e) + 1
    };
}

fn private_helper(v: i32) -> i32 {
    v + 100
}

pub const BASE: i32 = 10;

pub struct Widget {
    a: i32,
}

impl Widget {
    pub fn new(a: i32) -> Self {
        Self { a }
    }
    pub fn get(&self) -> i32 {
        self.a
    }
}

#[inline]
pub fn fast_add(x: i32) -> i32 {
    x + 5
}

pub fn compute(x: i32) -> i32 {
    let w = Widget::new(x);
    private_helper(w.get()) + 20
}
"""
    )
    r2 = run([nanorust, *extra_args, "build", "-j", "2"], ws, env)
    out2 = run([str(exe)], ws, os.environ.copy()).stdout.strip()
    assert out2 == "OUT=153", f"expected OUT=153, got {out2}"
    lines = (r2.stdout + "\n" + r2.stderr).splitlines()
    grafted = any("public API unchanged (rmeta grafted)" in l for l in lines)
    rebuilt_mid_top = [l for l in lines if (" miss mid_lib " in l or " miss top_lib " in l or "Compiling mid_lib " in l or "Compiling top_lib " in l)]
    assert grafted and not rebuilt_mid_top, f"expected mid_lib & top_lib skipped (grafted={grafted}):\n" + "\n".join(lines)

# 1. Early cutoff with --no-store on crate containing #[macro_export] macro_rules!
ws_ns = root / "ws_ns"
setup_workspace(ws_ns)
check_cutoff(ws_ns, root / "home_ns", root / "target_ns", ["--no-store"])
print("NOSTORE_MACRO_CUTOFF_OK")

# 2. Early cutoff with +store on crate containing #[macro_export] macro_rules!
ws_st = root / "ws_st"
setup_workspace(ws_st)
home_st = root / "home_st"
target_st = root / "target_st"
check_cutoff(ws_st, home_st, target_st, [])
print("STORE_MACRO_CUTOFF_OK")

# 3. Soundness tests on ws_ns (--no-store): every observable change MUST propagate
env_ns = make_env(root / "home_ns", root / "target_ns")
exe_ns = root / "target_ns/debug/app"
core_rs = ws_ns / "core_lib/src/lib.rs"

# 3a. #[inline] fn body edit
core_rs.write_text(core_rs.read_text().replace("x + 5", "x + 55"))
r_inl = run([nanorust, "--no-store", "build", "-j", "2"], ws_ns, env_ns)
assert not any("public API unchanged (rmeta grafted)" in l for l in (r_inl.stdout + "\n" + r_inl.stderr).splitlines())
out_inl = run([str(exe_ns)], ws_ns, os.environ.copy()).stdout.strip()
assert out_inl == "OUT=203", f"inline edit not propagated: {out_inl}"
print("INLINE_EDIT_PROPAGATE_OK")

# 3b. pub const edit
core_rs.write_text(core_rs.read_text().replace("pub const BASE: i32 = 10;", "pub const BASE: i32 = 110;"))
r_c = run([nanorust, "--no-store", "build", "-j", "2"], ws_ns, env_ns)
assert not any("public API unchanged (rmeta grafted)" in l for l in (r_c.stdout + "\n" + r_c.stderr).splitlines())
out_c = run([str(exe_ns)], ws_ns, os.environ.copy()).stdout.strip()
assert out_c == "OUT=303", f"const edit not propagated: {out_c}"
print("CONST_EDIT_PROPAGATE_OK")

# 3c. #[macro_export] macro_rules! body edit
core_rs.write_text(core_rs.read_text().replace("($e) + 1", "($e) + 1001"))
r_m = run([nanorust, "--no-store", "build", "-j", "2"], ws_ns, env_ns)
assert not any("public API unchanged (rmeta grafted)" in l for l in (r_m.stdout + "\n" + r_m.stderr).splitlines())
out_m = run([str(exe_ns)], ws_ns, os.environ.copy()).stdout.strip()
assert out_m == "OUT=1303", f"macro edit not propagated: {out_m}"
print("MACRO_EDIT_PROPAGATE_OK")

# 3d. private field added to pub struct (layout change)
core_rs.write_text(
    core_rs.read_text()
    .replace("pub struct Widget {\n    a: i32,\n}", "pub struct Widget {\n    a: i32,\n    extra: i64,\n}")
    .replace("Self { a }", "Self { a, extra: 7 }")
    .replace("self.a", "self.a + self.extra as i32")
)
r_l = run([nanorust, "--no-store", "build", "-j", "2"], ws_ns, env_ns)
assert not any("public API unchanged (rmeta grafted)" in l for l in (r_l.stdout + "\n" + r_l.stderr).splitlines())
out_l = run([str(exe_ns)], ws_ns, os.environ.copy()).stdout.strip()
assert out_l == "OUT=1310", f"layout edit not propagated: {out_l}"
print("LAYOUT_EDIT_PROPAGATE_OK")

# 3e. breaking public signature edit MUST fail downstream
core_rs.write_text(core_rs.read_text().replace("pub fn compute(x: i32) -> i32 {", "pub fn compute(x: i64) -> i32 {"))
r_bad = run([nanorust, "--no-store", "build", "-j", "2"], ws_ns, env_ns, expect_ok=False)
assert r_bad.returncode != 0, "breaking public signature edit must fail downstream!"
print("SIG_BREAK_FAILS_OK")
# PY_END
*/
