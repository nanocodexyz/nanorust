// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: STANDALONE_HEAP_ALLOC_OK
// CHECK: STANDALONE_JIT_TEST_OK
// CHECK: BOOTSTRAP_FIXED_POINT_VERIFIED

#if 0
# PY_START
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

def isolated_env():
    return {"PATH": "/nonexistent", "HOME": str(empty_home)}

# 1. Zero-sysroot standalone Linux mmap heap allocator + mem primitives (ZERO libc/gcc/rustc)
ws1 = root / "ws_heap"
(ws1 / "src").mkdir(parents=True)
(ws1 / "Cargo.toml").write_text('[package]\nname = "heapapp"\nversion = "0.1.0"\nedition = "2024"\n')
(ws1 / "src" / "main.rs").write_text(
    'unsafe extern "C" {\n'
    '    fn __nanorust_alloc_zeroed(size: usize, align: usize) -> *mut u8;\n'
    '    fn __nanorust_realloc(ptr: *mut u8, old_size: usize, align: usize, new_size: usize) -> *mut u8;\n'
    '    fn __nanorust_dealloc(ptr: *mut u8, size: usize, align: usize);\n'
    '    fn memmove(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;\n'
    '    fn memset(dst: *mut u8, c: i32, n: usize) -> *mut u8;\n'
    '    fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32;\n'
    '    fn strlen(s: *const u8) -> usize;\n'
    '    fn __nanorust_write_stdout(ptr: *const u8, len: usize) -> isize;\n'
    '}\n'
    'fn at(p: *mut u8, off: usize) -> *mut u8 { ((p as usize) + off) as *mut u8 }\n'
    'fn main() -> i32 {\n'
    '    unsafe {\n'
    '        let p = __nanorust_alloc_zeroed(64, 16);\n'
    '        if (p as usize) == 0 { return 1; }\n'
    '        if *p != 0 || *at(p, 63) != 0 { return 2; }\n'
    '        memset(p, 0x41, 16);\n'
    '        *at(p, 16) = 0;\n'
    '        if strlen(p) != 16 { return 3; }\n'
    '        let p2 = __nanorust_realloc(p, 64, 16, 8192);\n'
    '        if (p2 as usize) == 0 { return 4; }\n'
    '        if *p2 != 0x41 || *at(p2, 15) != 0x41 || *at(p2, 8000) != 0 { return 5; }\n'
    '        *at(p2, 0) = 10; *at(p2, 1) = 20; *at(p2, 2) = 30; *at(p2, 3) = 40;\n'
    '        memmove(at(p2, 2), p2, 4);\n'
    '        if *at(p2, 2) != 10 || *at(p2, 3) != 20 || *at(p2, 4) != 30 || *at(p2, 5) != 40 { return 6; }\n'
    '        if memcmp(at(p2, 2), at(p2, 2), 4) != 0 { return 7; }\n'
    '        __nanorust_dealloc(p2, 8192, 16);\n'
    '        let ok = b"HEAP_OK\n";\n'
    '        __nanorust_write_stdout(&ok[0] as *const u8, 8);\n'
    '    }\n'
    '    0\n'
    '}\n'
)
run([nanorust, "build"], ws1, isolated_env())
out = run([str(ws1 / "target" / "debug" / "heapapp")], ws1, isolated_env()).stdout.strip()
assert out == "HEAP_OK", out
print("STANDALONE_HEAP_ALLOC_OK")

# 2. In-memory zero-linker JIT test execution (nanorust test --standalone --jit)
ws2 = root / "ws_jit_test"
(ws2 / "src").mkdir(parents=True)
(ws2 / "Cargo.toml").write_text('[package]\nname = "jittest"\nversion = "0.1.0"\nedition = "2024"\n')
(ws2 / "src" / "lib.rs").write_text(
    'pub fn sq(x: i64) -> i64 { x * x }\n'
    '#[cfg(test)]\n'
    'mod tests {\n'
    '    #[test]\n'
    '    fn test_sq() {\n'
    '        if crate::sq(9) != 81 { let a = [0u8; 1]; let idx = 1usize; let _ = a[idx]; }\n'
    '    }\n'
    '}\n'
)
r_jit = run([nanorust, "test", "--standalone", "--jit"], ws2, isolated_env())
assert "test tests::test_sq ... ok" in r_jit.stdout, r_jit.stdout
assert "1 passed; 0 failed; 0 ignored" in r_jit.stdout, r_jit.stdout
print("STANDALONE_JIT_TEST_OK")

# 3. nanorust bootstrap --verify --jobs 4 fixed-point SHA-256 check
ws3 = root / "ws_boot"
(ws3 / "a" / "src").mkdir(parents=True)
(ws3 / "b" / "src").mkdir(parents=True)
(ws3 / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["a", "b"]\n')
(ws3 / "a" / "Cargo.toml").write_text('[package]\nname = "a"\nversion = "0.1.0"\nedition = "2024"\n')
(ws3 / "a" / "src" / "lib.rs").write_text('pub fn f(x: i64) -> i64 { x * 3 + 1 }\n')
(ws3 / "b" / "Cargo.toml").write_text('[package]\nname = "b"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\na = { path = "../a" }\n')
(ws3 / "b" / "src" / "lib.rs").write_text('pub fn g(x: i64) -> i64 { a::f(x) + 5 }\n')
r_boot = run([nanorust, "bootstrap", "--verify", "--jobs", "4", "--out-dir", str(root / "boot_out")], ws3, os.environ.copy())
assert "BOOTSTRAP_FIXED_POINT_OK" in r_boot.stdout, r_boot.stdout
print("BOOTSTRAP_FIXED_POINT_VERIFIED")
# PY_END
#endif
