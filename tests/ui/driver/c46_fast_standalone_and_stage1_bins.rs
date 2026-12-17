// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: STANDALONE_BOX_VEC_FAST_JIT_OK
// CHECK: NATIVE_NUM_LAYOUT_LOWERINGS_OK
// CHECK: STAGE1_EXPORT_IR_JIT_OK

#if 0
# PY_START
import os
import pathlib
import subprocess
import sys

test_file = pathlib.Path(sys.argv[1]).resolve()
repo_root = test_file.parents[3]
nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
home = os.environ.get("HOME", "")
empty_home = root / "empty_home"
empty_home.mkdir(parents=True, exist_ok=True)

def run(cmd, cwd, env, check=True):
    r = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise AssertionError(
            f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}"
        )
    return r

sa_env = {"PATH": "/nonexistent", "HOME": str(empty_home)}
no_rustc_env = {"PATH": "/usr/bin:/bin", "HOME": home}

# 1. Standalone Box deref (*b) + Vec indexing (v[i]) + fast warm in-proc JIT + cache invalidation
ws_sa = root / "ws_sa"
(ws_sa / "src").mkdir(parents=True)
(ws_sa / "Cargo.toml").write_text('[package]\nname = "c46_sa"\nversion = "0.1.0"\nedition = "2024"\n')
lib_src = (
    "pub struct Pair { pub a: i32, pub b: i32 }\n"
    "pub fn sum_box_and_vec(b: Box<i32>, mut v: Vec<i32>) -> i32 {\n"
    "    v[0] = v[0] + 10;\n"
    "    v[1] += 5;\n"
    "    let mut b2 = Box::new(Pair { a: *b, b: v[0] });\n"
    "    (*b2).b += v[1];\n"
    "    let mut bm = Box::new(1i32);\n"
    "    *bm = 7;\n"
    "    let rm = &mut *bm;\n"
    "    *rm += 3;\n"
    "    let r = &*bm;\n"
    "    let ans = (*b2).a + (*b2).b + *r + vec![100, 200][1];\n"
    "    b.free(); v.free(); b2.free(); bm.free();\n"
    "    ans\n"
    "}\n"
    "#[test]\n"
    "fn test_box_deref_and_vec_index() {\n"
    "    let b = Box::new(3i32);\n"
    "    let v = vec![1i32, 2i32, 3i32];\n"
    "    assert_eq!(sum_box_and_vec(b, v), 231);\n"
    "}\n"
    "#[test]\n"
    "fn test_vec_ref_and_mut_ref() {\n"
    "    fn read_first(v: &Vec<i64>) -> i64 { v[0] }\n"
    "    fn bump_first(v: &mut Vec<i64>) { v[0] += 40; }\n"
    "    let mut v: Vec<i64> = Vec::new();\n"
    "    v.push(2i64);\n"
    "    bump_first(&mut v);\n"
    "    assert_eq!(read_first(&v), 42);\n"
    "    v.free();\n"
    "}\n"
)
(ws_sa / "src" / "lib.rs").write_text(lib_src)
(ws_sa / "src" / "main.rs").write_text(
    "fn main() {\n"
    "    let mut v = vec![10i32, 20i32];\n"
    "    v[0] += 12;\n"
    "    let b = Box::new(v[0] + v[1]);\n"
    "    assert_eq!(*b, 42);\n"
    "    println!(\"SA_MAIN={}\", *b);\n"
    "    b.free(); v.free();\n"
    "}\n"
)

r_cold = run([nanorust, "test", "--standalone", "--jit"], ws_sa, sa_env)
assert "2 passed; 0 failed; 0 ignored" in r_cold.stdout, r_cold.stdout
assert "elf fn=main" not in r_cold.stdout, f"expected in-process JIT, got subprocess output: {r_cold.stdout}"

r_warm = run([nanorust, "test", "--standalone", "--jit"], ws_sa, sa_env)
assert "2 passed; 0 failed; 0 ignored" in r_warm.stdout, r_warm.stdout
assert "elf fn=main" not in r_warm.stdout, r_warm.stdout

# Edit source and verify fast stamp invalidation picks up the new test
(ws_sa / "src" / "lib.rs").write_text(
    lib_src + "\n#[test]\nfn test_invalidated() { assert_eq!(6 * 7, 42); }\n"
)
r_edit = run([nanorust, "test", "--standalone", "--jit"], ws_sa, sa_env)
assert "test test_invalidated ... ok" in r_edit.stdout, r_edit.stdout
assert "3 passed; 0 failed; 0 ignored" in r_edit.stdout, r_edit.stdout

# Standalone static ELF build (cold + warm no-op) + execute
run([nanorust, "build", "--standalone"], ws_sa, sa_env)
r_b_warm = run([nanorust, "build", "--standalone"], ws_sa, sa_env)
assert "0 compiled, 0 linked" in r_b_warm.stderr, r_b_warm.stderr
r_elf = run([str(ws_sa / "target" / "debug" / "c46_sa")], ws_sa, sa_env)
assert r_elf.stdout.strip() == "SA_MAIN=42", r_elf.stdout
print("STANDALONE_BOX_VEC_FAST_JIT_OK")

# 2. Native stdlib lowerings: i128/u128 overflowing_add/sub/mul, swap_bytes, reverse_bits, From, to_bits, Layout
ws_num = root / "ws_num"
(ws_num / "src").mkdir(parents=True)
(ws_num / "Cargo.toml").write_text('[package]\nname = "c46_num"\nversion = "0.1.0"\nedition = "2024"\n')
(ws_num / "src" / "lib.rs").write_text(
    "#[test]\n"
    "fn test_num_and_layout() {\n"
    "    let (s, ov) = 100u128.overflowing_add(23u128);\n"
    "    assert!(!ov && s == 123);\n"
    "    let (s2, ov2) = u128::MAX.overflowing_add(1u128);\n"
    "    assert!(ov2 && s2 == 0);\n"
    "    let (d, ov3) = 5u128.overflowing_sub(10u128);\n"
    "    assert!(ov3 && d == u128::MAX - 4);\n"
    "    let (s3, ov3b) = i128::MAX.overflowing_add(1i128);\n"
    "    assert!(ov3b && s3 == i128::MIN);\n"
    "    let (p, ov4) = 6i128.overflowing_mul(-7i128);\n"
    "    assert!(!ov4 && p == -42);\n"
    "    let (_, ov5) = (1i128 << 100).overflowing_mul(1i128 << 100);\n"
    "    assert!(ov5);\n"
    "    let (pu, ovu) = 1_000_000_000_000_000_000u128.overflowing_mul(1_000_000_000_000_000_000u128);\n"
    "    assert!(!ovu && pu == 1_000_000_000_000_000_000_000_000_000_000_000_000u128);\n"
    "    let (_, ovu2) = (1u128 << 70).overflowing_mul(1u128 << 70);\n"
    "    assert!(ovu2);\n"
    "    assert_eq!(0x01020304u32.swap_bytes(), 0x04030201u32);\n"
    "    assert_eq!(0x0102030405060708_090a0b0c0d0e0f10u128.swap_bytes(), 0x100f0e0d0c0b0a09_0807060504030201u128);\n"
    "    let b8: u8 = 0b10110000;\n"
    "    assert_eq!(b8.reverse_bits(), 0b00001101u8);\n"
    "    assert_eq!((1u128).reverse_bits(), 1u128 << 127);\n"
    "    assert_eq!(f64::from(1.5f32), 1.5f64);\n"
    "    assert_eq!(u128::from(42usize), 42u128);\n"
    "    assert_eq!(1.0f32.to_bits(), 0x3f80_0000u32);\n"
    "    assert_eq!(1.0f64.to_bits(), 0x3ff0_0000_0000_0000u64);\n"
    "    let lay = std::alloc::Layout::from_size_align(64, 16).unwrap();\n"
    "    assert_eq!(lay.size(), 64);\n"
    "    assert_eq!(lay.align(), 16);\n"
    "    assert!(std::alloc::Layout::from_size_align(64, 3).is_err());\n"
    "}\n"
)
r_num = run([nanorust, "test", "--native"], ws_num, no_rustc_env)
assert "1 passed; 0 failed" in r_num.stdout, r_num.stdout
print("NATIVE_NUM_LAYOUT_LOWERINGS_OK")

# 3. Stage-1 native builds & execution of nanorust-export, nanorust-ir, nanorust-jit
stage1_dir = root / "stage1"
for bin_name in ["nanorust-export", "nanorust-ir", "nanorust-jit"]:
    run(
        [nanorust, "build", "--native", "-j", "2", "--target-dir", str(stage1_dir), "--bin", bin_name],
        repo_root,
        no_rustc_env,
    )
    assert (stage1_dir / "debug" / bin_name).is_file(), f"missing {bin_name}"

# Warm no-op fast path on Stage-1 native build
r_s1_warm = run(
    [nanorust, "build", "--native", "-j", "2", "--target-dir", str(stage1_dir), "--bin", "nanorust-export"],
    repo_root,
    no_rustc_env,
)
assert "0 compiled, 0 linked" in r_s1_warm.stderr, r_s1_warm.stderr

# Execute Stage-1 nanorust-export on a compiled .nrx from stage1 cache
nrx_files = sorted((stage1_dir / "native" / "debug" / "cache").glob("*.nrx"))
assert nrx_files, "expected cached .nrx in stage1 target dir"
r_exp = run([str(stage1_dir / "debug" / "nanorust-export"), "stats", str(nrx_files[0])], repo_root, no_rustc_env)
assert "bytes=" in r_exp.stdout and "defs=" in r_exp.stdout, r_exp.stdout

# Execute Stage-1 nanorust-ir codegen
nir_file = repo_root / "tests" / "ui" / "codegen" / "aarch64" / "abi_i128_darwin.nir"
ir_obj = root / "stage1_ir_out.o"
run(
    [str(stage1_dir / "debug" / "nanorust-ir"), "codegen", "x86_64-unknown-linux-gnu", str(nir_file), str(ir_obj)],
    repo_root,
    no_rustc_env,
)
assert ir_obj.is_file() and ir_obj.stat().st_size > 0

# Execute Stage-1 nanorust-jit run-elf on a standalone compiled object
ans_ws = root / "ans_ws"
(ans_ws / "src").mkdir(parents=True)
(ans_ws / "Cargo.toml").write_text('[package]\nname = "ans_ws"\nversion = "0.1.0"\nedition = "2024"\n')
(ans_ws / "src" / "lib.rs").write_text('#[unsafe(no_mangle)]\npub extern "C" fn answer() -> i64 { 42 }\n')
run([nanorust, "build", "--standalone"], ans_ws, sa_env)
ans_objs = sorted((ans_ws / "target" / "native" / "debug" / "cache").glob("ans_ws-*.o"))
assert ans_objs, "expected ans_ws object file"
r_jit = run(
    [str(stage1_dir / "debug" / "nanorust-jit"), "run-elf", str(ans_objs[0]), "--fn", "answer"],
    repo_root,
    no_rustc_env,
)
assert "result=42" in r_jit.stdout, r_jit.stdout
print("STAGE1_EXPORT_IR_JIT_OK")
# PY_END
#endif
