// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: STANDALONE_STD_JIT_TESTS_OK
// CHECK: STANDALONE_STD_ELF_BUILD_OK
// CHECK: STANDALONE_JIT_INPROC_WORKER_OK
// CHECK: STANDALONE_ELF_DELTA_PATCH_OK

#if 0
# PY_START
import hashlib
import pathlib
import subprocess
import sys
import time

nanorust = sys.argv[2]
bin_dir = pathlib.Path(nanorust).parent
nanorust_front = str(bin_dir / "nanorust-front")
nanorust_jit = str(bin_dir / "nanorust-jit")
nanorust_ld = str(bin_dir / "nanorust-ld")
root = pathlib.Path(sys.argv[3])
empty_home = root / "empty_home"
empty_home.mkdir(parents=True, exist_ok=True)

def isolated_env():
    return {"PATH": "/nonexistent", "HOME": str(empty_home)}

def run(cmd, cwd, env=None, check=True, stdin_text=None):
    t0 = time.perf_counter()
    r = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=isolated_env() if env is None else env,
        input=stdin_text,
        capture_output=True,
        text=True,
    )
    ms = (time.perf_counter() - t0) * 1000.0
    if check and r.returncode != 0:
        raise AssertionError(
            f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}"
        )
    return r, ms

# 1. Zero-sysroot nanorust test --standalone --jit with Vec, Box, String, Option, Result, format!, println!, assert_eq!, panic!
ws1 = root / "ws_std"
(ws1 / "src").mkdir(parents=True)
(ws1 / "Cargo.toml").write_text('[package]\nname = "sa_std"\nversion = "0.1.0"\nedition = "2024"\n')
(ws1 / "src" / "lib.rs").write_text(
    "#[derive(Debug, PartialEq)]\n"
    "pub struct Item { pub id: u32, pub tag: i32 }\n"
    "pub fn summarize(n: i32) -> String {\n"
    "    let mut v: Vec<i32> = Vec::new();\n"
    "    let mut i = 1;\n"
    "    while i <= n { v.push(i); i += 1; }\n"
    "    let mut acc = 0i32;\n"
    "    let mut k = 0usize;\n"
    "    while k < v.len() { acc += v.as_slice()[k]; k += 1; }\n"
    "    let boxed = Box::new(acc);\n"
    "    let opt: Option<i32> = Some(*boxed.as_ref());\n"
    "    let res: Result<i32, &str> = opt.ok_or(\"none\");\n"
    "    let total = res.unwrap();\n"
    "    let out = format!(\"sum({})={} hex={:x} vec={:?}\", n, total, total, v);\n"
    "    v.free(); boxed.free();\n"
    "    out\n"
    "}\n"
    "#[cfg(test)]\n"
    "mod tests {\n"
    "    #[test]\n"
    "    fn test_assertions() {\n"
    "        assert!(20 + 22 == 42);\n"
    "        assert_eq!(20 + 22, 42);\n"
    "        assert_ne!(20 + 22, 0);\n"
    "    }\n"
    "    #[test]\n"
    "    fn test_collections_and_fmt() {\n"
    "        let s = crate::summarize(5);\n"
    "        assert_eq!(s, \"sum(5)=15 hex=f vec=[1, 2, 3, 4, 5]\");\n"
    "        let a = crate::Item { id: 7, tag: -3 };\n"
    "        let b = crate::Item { id: 7, tag: -3 };\n"
    "        assert_eq!(a, b);\n"
    "        let dbg_s = format!(\"{:?}\", a);\n"
    "        assert_eq!(dbg_s, \"Item { id: 7, tag: -3 }\");\n"
    "        let rep = vec![9i32; 3];\n"
    "        assert_eq!(rep, vec![9, 9, 9]);\n"
    "        println!(\"SA_PRINTLN {}\n\", s);\n"
    "        s.free(); dbg_s.free(); rep.free();\n"
    "    }\n"
    "    #[test]\n"
    "    #[ignore]\n"
    "    fn test_panic_msg() {\n"
    "        panic!(\"standalone boom {}\n\", 42);\n"
    "    }\n"
    "}\n"
)
(ws1 / "src" / "main.rs").write_text(
    "fn main() {\n"
    "    let mut v: Vec<i64> = vec![10, 20, 12];\n"
    "    v.push(99);\n"
    "    assert_eq!(v.pop().unwrap(), 99);\n"
    "    let b = Box::new(v.as_slice()[0] + v.as_slice()[1] + v.as_slice()[2]);\n"
    "    let s = format!(\"ELF_OK={} len={}\", *b.as_ref(), v.len());\n"
    "    assert_eq!(s, \"ELF_OK=42 len=3\");\n"
    "    println!(\"{}\", s);\n"
    "    s.free(); b.free(); v.free();\n"
    "}\n"
)

r_cold, _ = run([nanorust, "test", "--standalone", "--jit"], ws1)
assert "test tests::test_assertions ... ok" in r_cold.stdout, r_cold.stdout
assert "test tests::test_collections_and_fmt ... ok" in r_cold.stdout, r_cold.stdout
assert "2 passed; 0 failed; 1 ignored" in r_cold.stdout, r_cold.stdout
r_warm, _ = run([nanorust, "test", "--standalone", "--jit"], ws1)
assert "2 passed; 0 failed; 1 ignored" in r_warm.stdout, r_warm.stdout
r_ign, _ = run([nanorust, "test", "--standalone", "--jit", "--", "--ignored"], ws1, check=False)
assert r_ign.returncode == 101, f"expected exit 101, got {r_ign.returncode}"
assert "standalone boom 42" in r_ign.stdout, r_ign.stdout
print("STANDALONE_STD_JIT_TESTS_OK")

# 2. Zero-sysroot nanorust build --standalone + run ELF + T=1 == T=4 determinism
d1 = root / "det1"
d4 = root / "det4"
run([nanorust, "build", "--standalone", "-j", "1", "--target-dir", str(d1)], ws1)
run([nanorust, "build", "--standalone", "-j", "4", "--target-dir", str(d4)], ws1)
elf1 = d1 / "debug" / "sa_std"
elf4 = d4 / "debug" / "sa_std"
assert hashlib.sha256(elf1.read_bytes()).digest() == hashlib.sha256(elf4.read_bytes()).digest()
r_bin, _ = run([str(elf1)], ws1)
assert r_bin.stdout.strip() == "ELF_OK=42 len=3", r_bin.stdout
print("STANDALONE_STD_ELF_BUILD_OK")

# 3. Direct in-process zero-libc nanorust-jit run-tests + worker PATCH without crt.o/rt.o
jdir = root / "jit_inproc"
jdir.mkdir()
j_src1 = jdir / "suite.rs"
j_src2 = jdir / "suite_edit.rs"
j_obj1 = jdir / "suite.o"
j_obj2 = jdir / "suite_edit.o"
j_cache = jdir / "suite.cache"
j_src1.write_text(
    "#[unsafe(no_mangle)] pub extern \"C\" fn compute_val(x: i32) -> i32 { x + 22 }\n"
    "#[unsafe(no_mangle)] pub extern \"C\" fn test_case_vec() {\n"
    "    let mut v: Vec<i32> = vec![10, 10];\n"
    "    let b = Box::new(compute_val(v.as_slice()[0] + v.as_slice()[1]));\n"
    "    let s = format!(\"v={}\", *b.as_ref());\n"
    "    assert_eq!(s, \"v=42\");\n"
    "    s.free(); b.free(); v.free();\n"
    "}\n"
    "#[unsafe(no_mangle)] pub extern \"C\" fn test_case_other() {\n"
    "    assert_eq!(100i32, 100);\n"
    "}\n"
)
j_src2.write_text(
    "#[unsafe(no_mangle)] pub extern \"C\" fn compute_val(x: i32) -> i32 { x + 80 }\n"
    "#[unsafe(no_mangle)] pub extern \"C\" fn test_case_vec() {\n"
    "    let mut v: Vec<i32> = vec![10, 10];\n"
    "    let b = Box::new(compute_val(v.as_slice()[0] + v.as_slice()[1]));\n"
    "    let s = format!(\"v={}\", *b.as_ref());\n"
    "    assert_eq!(s, \"v=100\");\n"
    "    s.free(); b.free(); v.free();\n"
    "}\n"
    "#[unsafe(no_mangle)] pub extern \"C\" fn test_case_other() {\n"
    "    assert_eq!(100i32, 100);\n"
    "}\n"
)
run([nanorust_front, "compile-crate", str(j_src1), "--crate", "suite", "--no-sysroot", "--edition", "2024", "--emit-obj", str(j_obj1)], jdir)
run([nanorust_front, "compile-crate", str(j_src2), "--crate", "suite", "--no-sysroot", "--edition", "2024", "--emit-obj", str(j_obj2)], jdir)
r_jt1, _ = run([nanorust_jit, "run-tests", str(j_obj1), "--no-sysroot", "--cache", str(j_cache), "--json"], jdir)
assert '"passed":2' in r_jt1.stdout and '"failed":0' in r_jt1.stdout, r_jt1.stdout
r_jt2, _ = run([nanorust_jit, "run-tests", str(j_obj1), "--no-sysroot", "--cache", str(j_cache), "--json"], jdir)
assert '"selected":0' in r_jt2.stdout and '"skipped":2' in r_jt2.stdout, r_jt2.stdout
w_script = f"RUN\nPATCH {j_obj2} compute_val,test_case_vec\nQUIT\n"
r_w, _ = run([nanorust_jit, "worker", str(j_obj1), "--no-sysroot"], jdir, stdin_text=w_script)
assert "WORKER_READY" in r_w.stdout and "RUN_OK" in r_w.stdout and "PATCH_OK affected=1" in r_w.stdout and "BYE" in r_w.stdout, r_w.stdout
print("STANDALONE_JIT_INPROC_WORKER_OK")

# 4. Single-function ELF delta live-patch on standalone binary via nanorust-ld
pdir = root / "delta_patch"
pdir.mkdir()
crt_candidates = list(d1.rglob("nanorust_standalone_crt_*.o"))
rt_candidates = list(d1.rglob("nanorust_standalone_rt_*.o"))
assert crt_candidates and rt_candidates, "standalone crt/rt objects missing"
crt_o, rt_o = crt_candidates[0], rt_candidates[0]
body_v1 = [
    "#[unsafe(no_mangle)] pub extern \"C\" fn target(x: i64) -> i64 { x + 10 }\n",
] + [f"pub fn pad_{k}(x: i64) -> i64 {{ x + {k} }}\n" for k in range(40)] + [
    "#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 {\n"
    "    let mut v: Vec<i64> = vec![target(32), pad_0(0)];\n"
    "    let s = format!(\"PATCH_RES={}\", v.as_slice()[0] + v.as_slice()[1]);\n"
    "    println!(\"{}\", s);\n"
    "    s.free(); v.free();\n"
    "    0\n}\n"
]
p_src = pdir / "app.rs"
p_obj = pdir / "app.o"
p_elf = pdir / "app"
p_src.write_text("".join(body_v1))
run([nanorust_front, "compile-crate", str(p_src), "--crate", "papp", "--no-sysroot", "--edition", "2024", "--emit-obj", str(p_obj)], pdir)
ld_cmd = [nanorust_ld, "-m", "elf_x86_64", "-pie", "-nostdlib", "--gc-sections", "-e", "_start", str(crt_o), str(rt_o), str(p_obj), "-o", str(p_elf)]
run(ld_cmd, pdir)
r_e1, _ = run([str(p_elf)], pdir)
assert r_e1.stdout.strip() == "PATCH_RES=42", r_e1.stdout
body_v1[0] = "#[unsafe(no_mangle)] pub extern \"C\" fn target(x: i64) -> i64 { x + 100 }\n"
p_src.write_text("".join(body_v1))
run([nanorust_front, "compile-crate", str(p_src), "--crate", "papp", "--no-sysroot", "--edition", "2024", "--emit-obj", str(p_obj)], pdir)
run(ld_cmd, pdir)
r_e2, _ = run([str(p_elf)], pdir)
assert r_e2.stdout.strip() == "PATCH_RES=132", r_e2.stdout
print("STANDALONE_ELF_DELTA_PATCH_OK")
# PY_END
#endif
