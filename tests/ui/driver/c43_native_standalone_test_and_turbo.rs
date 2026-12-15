// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: AUTO_NATIVE_ZERO_SYSROOT_OK
// CHECK: STANDALONE_TEST_OK
// CHECK: STANDALONE_DETERMINISTIC_OK
// CHECK: STD_TEST_OK

#if 0
# PY_START
import hashlib
import os
import pathlib
import subprocess
import sys

nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
empty_home = root / "empty_home"
empty_home.mkdir(parents=True, exist_ok=True)

def run(cmd, cwd, env, check=True):
    r = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise AssertionError(
            f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}"
        )
    return r

def isolated_env(extra=None):
    env = {"PATH": "/nonexistent", "HOME": str(empty_home)}
    if extra:
        env.update(extra)
    return env

# 1. Zero-sysroot auto-native build & run (NO --native flag, NO cargo/rustc/gcc/libc)
ws1 = root / "ws_standalone"
(ws1 / "mathlib" / "src").mkdir(parents=True)
(ws1 / "app" / "src").mkdir(parents=True)
(ws1 / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["mathlib", "app"]\n')
(ws1 / "mathlib" / "Cargo.toml").write_text(
    '[package]\nname = "mathlib"\nversion = "0.1.0"\nedition = "2024"\n'
)
(ws1 / "mathlib" / "src" / "lib.rs").write_text(
    'pub fn calc(x: i64) -> i64 { x * 6 + 6 }\n'
)
(ws1 / "app" / "Cargo.toml").write_text(
    '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n'
    '[dependencies]\nmathlib = { path = "../mathlib" }\n'
)
(ws1 / "app" / "src" / "main.rs").write_text(
    'unsafe extern "C" { fn __nanorust_write_stdout(ptr: *const u8, len: usize) -> isize; }\n'
    'fn main() -> i32 {\n'
    '    let v = mathlib::calc(6);\n'
    '    if v != 42 { return 7; }\n'
    '    let msg = b"ZERO_DEPS_ALIVE\n";\n'
    '    unsafe { __nanorust_write_stdout(&msg[0] as *const u8, 16); }\n'
    '    0\n'
    '}\n'
)

run([nanorust, "build"], ws1, isolated_env())
bin1 = ws1 / "target" / "debug" / "app"
assert bin1.exists(), "standalone binary missing"
r_run = run([str(bin1)], ws1, isolated_env())
assert r_run.stdout.strip() == "ZERO_DEPS_ALIVE", r_run.stdout
run([nanorust, "build"], ws1, isolated_env())
print("AUTO_NATIVE_ZERO_SYSROOT_OK")

# 2. Zero-sysroot standalone nanorust test (filters, --list, --ignored exit 101)
ws2 = root / "ws_sa_test"
(ws2 / "src").mkdir(parents=True)
(ws2 / "Cargo.toml").write_text(
    '[package]\nname = "satest"\nversion = "0.1.0"\nedition = "2024"\n'
)
(ws2 / "src" / "lib.rs").write_text(
    'pub fn add(a: i64, b: i64) -> i64 { a + b }\n'
    'fn fail_if(c: bool) -> u8 { if c { let a = [0u8; 1]; let idx = 1usize; a[idx] } else { 0 } }\n'
    '#[cfg(test)]\n'
    'mod tests {\n'
    '    #[test]\n'
    '    fn test_add_ok() { let _ = crate::fail_if(crate::add(20, 22) != 42); }\n'
    '    #[test]\n'
    '    fn test_add_zero() { let _ = crate::fail_if(crate::add(0, 0) != 0); }\n'
    '    #[test]\n'
    '    #[ignore]\n'
    '    fn test_should_panic() { let _ = crate::fail_if(true); }\n'
    '}\n'
)
r_t = run([nanorust, "test"], ws2, isolated_env())
assert "test tests::test_add_ok ... ok" in r_t.stdout, r_t.stdout
assert "test tests::test_add_zero ... ok" in r_t.stdout, r_t.stdout
assert "2 passed; 0 failed; 1 ignored" in r_t.stdout, r_t.stdout

r_list = run([nanorust, "test", "--", "--list"], ws2, isolated_env())
assert "tests::test_add_ok: test" in r_list.stdout, r_list.stdout
assert "tests::test_should_panic: test" not in r_list.stdout, r_list.stdout

r_filt = run([nanorust, "test", "test_add_zero"], ws2, isolated_env())
assert "1 passed; 0 failed; 0 ignored" in r_filt.stdout, r_filt.stdout

r_ign = run([nanorust, "test", "--", "--ignored"], ws2, isolated_env(), check=False)
assert r_ign.returncode == 101, f"expected 101 for panicking ignored test, got {r_ign.returncode}"
print("STANDALONE_TEST_OK")

# 3. T=1 == T=4 byte-identical standalone ELF determinism
d1 = root / "det_t1"
d4 = root / "det_t4"
run([nanorust, "build", "--standalone", "-j", "1", "--target-dir", str(d1)], ws1, isolated_env())
run([nanorust, "build", "--standalone", "-j", "4", "--target-dir", str(d4)], ws1, isolated_env())
h1 = hashlib.sha256((d1 / "debug" / "app").read_bytes()).hexdigest()
h4 = hashlib.sha256((d4 / "debug" / "app").read_bytes()).hexdigest()
assert h1 == h4, f"T=1 ({h1}) != T=4 ({h4})"
print("STANDALONE_DETERMINISTIC_OK")

# 4. std nanorust test --native (Vec, assert_eq!, #[ignore], --list)
def find_sysroot_home():
    if os.environ.get("NANORUST_HOME"):
        cand = pathlib.Path(os.environ["NANORUST_HOME"]) / "sysroot-export"
        if cand.is_dir() and any(cand.iterdir()):
            return os.environ["NANORUST_HOME"]
    base = os.environ.get("HOME")
    if base:
        for rel in (".nanorust", ".cache/nanorust"):
            cand = pathlib.Path(base) / rel / "sysroot-export"
            if cand.is_dir() and any(cand.iterdir()):
                return str(pathlib.Path(base) / rel)
    boot_home = root / "boot_home"
    boot_ws = root / "boot_ws"
    (boot_ws / "src").mkdir(parents=True, exist_ok=True)
    (boot_ws / "Cargo.toml").write_text('[package]\nname = "boot"\nversion = "0.1.0"\nedition = "2024"\n')
    (boot_ws / "src" / "lib.rs").write_text("pub fn ok() -> i32 { 1 }\n")
    benv = os.environ.copy()
    benv["NANORUST_HOME"] = str(boot_home)
    benv["NANORUST_COLD_FRONT"] = "1"
    run([nanorust, "build"], boot_ws, benv)
    return str(boot_home)

ws3 = root / "ws_std_test"
(ws3 / "src").mkdir(parents=True)
(ws3 / "Cargo.toml").write_text(
    '[package]\nname = "stdtest"\nversion = "0.1.0"\nedition = "2024"\n'
)
(ws3 / "src" / "lib.rs").write_text(
    'pub fn tri(n: i64) -> i64 {\n'
    '    let mut v: Vec<i64> = Vec::new();\n'
    '    let mut i = 1;\n'
    '    while i <= n { v.push(i); i += 1; }\n'
    '    let mut s = 0;\n'
    '    for x in &v { s += *x; }\n'
    '    s\n'
    '}\n'
    '#[cfg(test)]\n'
    'mod tests {\n'
    '    #[test]\n'
    '    fn test_tri_10() { assert_eq!(crate::tri(10), 55); }\n'
    '    #[test]\n'
    '    #[ignore]\n'
    '    fn test_ignored_std() { assert_eq!(1, 2); }\n'
    '}\n'
)
std_env = os.environ.copy()
std_env["NANORUST_HOME"] = find_sysroot_home()
r_std = run([nanorust, "test", "--native"], ws3, std_env)
assert "test tests::test_tri_10 ... ok" in r_std.stdout, r_std.stdout
assert "1 passed; 0 failed; 1 ignored" in r_std.stdout, r_std.stdout
r_std_list = run([nanorust, "test", "--native", "--", "--list"], ws3, std_env)
assert "tests::test_tri_10: test" in r_std_list.stdout, r_std_list.stdout
print("STD_TEST_OK")
# PY_END
#endif
