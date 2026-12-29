// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: EDITION_2015_DEFAULT_OK
// CHECK: C_BUILD_SCRIPT_ENV_OK
// CHECK: COMPILER_FINGERPRINT_CACHE_KEY_OK
// CHECK: STANDALONE_FMT_ENDS_WITH_WRAPPING_OK

#if 0
# PY_START
import os
import pathlib
import shutil
import subprocess
import sys

nanorust = pathlib.Path(sys.argv[2]).resolve()
root = pathlib.Path(sys.argv[3]).resolve()
home = os.environ.get("HOME", "")
shared_home = root / "nr_home"
shared_home.mkdir(parents=True, exist_ok=True)
base_env = {
    "HOME": home,
    "PATH": "/usr/bin:/bin",
    "NANORUST_HOME": str(shared_home),
}

def run(cmd, cwd, env):
    r = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}")
    return r

# 1. Omitted edition in Cargo.toml defaults to Edition 2015 (fixing autocfg on reth)
ws_ed = root / "ws_ed2015"
(ws_ed / "src").mkdir(parents=True)
(ws_ed / "Cargo.toml").write_text('[package]\nname = "ed2015_probe"\nversion = "0.1.0"\n')
(ws_ed / "src" / "main.rs").write_text(
    "fn main() {\n"
    "    let async = 35i32;\n"
    "    let try = 7i32;\n"
    "    assert_eq!(async + try, 42);\n"
    "    println!(\"ED2015={}\", async + try);\n"
    "}\n"
)
store_ed = root / "store_ed"
run([str(nanorust), "build"], ws_ed, {**base_env, "NANORUST_STORE": str(store_ed)})
r_ed = run([str(ws_ed / "target" / "debug" / "ed2015_probe")], ws_ed, base_env)
assert r_ed.stdout.strip() == "ED2015=42", r_ed.stdout
print("EDITION_2015_DEFAULT_OK")

# 2. C build script under env -i HOME=... PATH=/usr/bin:/bin sees CC, AR, CARGO_CFG_*
ws_c = root / "ws_c_bs"
(ws_c / "src").mkdir(parents=True)
(ws_c / "Cargo.toml").write_text('[package]\nname = "c_bs_probe"\nversion = "0.1.0"\nedition = "2021"\n')
(ws_c / "c_add.c").write_text("int c_add(int a, int b) { return a + b; }\n")
(ws_c / "build.rs").write_text(
    "use std::env;\n"
    "use std::path::PathBuf;\n"
    "use std::process::Command;\n"
    "fn main() {\n"
    "    let cc = env::var(\"CC\").expect(\"missing CC\");\n"
    "    let ar = env::var(\"AR\").expect(\"missing AR\");\n"
    "    assert!(!cc.is_empty());\n"
    "    assert!(!ar.is_empty());\n"
    "    assert_eq!(env::var(\"CARGO_CFG_TARGET_OS\").unwrap(), \"linux\");\n"
    "    assert!(!env::var(\"CARGO_CFG_TARGET_ARCH\").unwrap().is_empty());\n"
    "    assert_eq!(env::var(\"CARGO_CFG_TARGET_POINTER_WIDTH\").unwrap(), \"64\");\n"
    "    assert_eq!(env::var(\"CARGO_CFG_TARGET_ENDIAN\").unwrap(), \"little\");\n"
    "    assert_eq!(env::var(\"CARGO_CFG_TARGET_FAMILY\").unwrap(), \"unix\");\n"
    "    assert!(env::var(\"CARGO_CFG_TARGET_FEATURE\").is_ok());\n"
    "    assert!(env::var(\"CARGO_CFG_TARGET_ABI\").is_ok());\n"
    "    let out_dir = PathBuf::from(env::var(\"OUT_DIR\").unwrap());\n"
    "    let obj = out_dir.join(\"c_add.o\");\n"
    "    let lib = out_dir.join(\"libnativec.a\");\n"
    "    let st1 = Command::new(&cc).args([\"-c\", \"-O2\", \"-fPIC\", \"c_add.c\", \"-o\"]).arg(&obj).status().unwrap();\n"
    "    assert!(st1.success(), \"cc failed\");\n"
    "    let st2 = Command::new(&ar).arg(\"rcs\").arg(&lib).arg(&obj).status().unwrap();\n"
    "    assert!(st2.success(), \"ar failed\");\n"
    "    println!(\"cargo:rustc-link-search=native={}\", out_dir.display());\n"
    "    println!(\"cargo:rustc-link-lib=static=nativec\");\n"
    "}\n"
)
(ws_c / "src" / "main.rs").write_text(
    "extern \"C\" { fn c_add(a: i32, b: i32) -> i32; }\n"
    "fn main() {\n"
    "    let sum = unsafe { c_add(19, 23) };\n"
    "    assert_eq!(sum, 42);\n"
    "    println!(\"C_SUM={}\", sum);\n"
    "}\n"
)
store_c = root / "store_c"
run([str(nanorust), "build"], ws_c, {**base_env, "NANORUST_STORE": str(store_c)})
r_c = run([str(ws_c / "target" / "debug" / "c_bs_probe")], ws_c, base_env)
assert r_c.stdout.strip() == "C_SUM=42", r_c.stdout
print("C_BUILD_SCRIPT_ENV_OK")

# 3. Store cache key includes compiler executable fingerprint
ws_fp = root / "ws_fp"
(ws_fp / "src").mkdir(parents=True)
(ws_fp / "Cargo.toml").write_text('[package]\nname = "fp_probe"\nversion = "0.1.0"\nedition = "2024"\n')
(ws_fp / "src" / "lib.rs").write_text("pub fn answer() -> i32 { 42 }\n")
store_fp = root / "store_fp"
fp_env = {**base_env, "NANORUST_STORE": str(store_fp)}

r1 = run([str(nanorust), "build", "--target-dir", str(root / "t1")], ws_fp, fp_env)
assert "0 cached, 1 compiled" in r1.stderr, r1.stderr

r2 = run([str(nanorust), "build", "--target-dir", str(root / "t2")], ws_fp, fp_env)
assert "1 cached, 0 compiled" in r2.stderr, r2.stderr

alt_bin_dir = root / "alt_bin"
alt_bin_dir.mkdir(parents=True)
alt_nanorust = alt_bin_dir / "nanorust"
shutil.copy2(nanorust, alt_nanorust)
for sib in ["nanorust-ld", "nanorust-front"]:
    src_sib = nanorust.parent / sib
    if src_sib.is_file():
        shutil.copy2(src_sib, alt_bin_dir / sib)
with open(alt_nanorust, "ab") as f:
    f.write(b"\x00")

r3 = run([str(alt_nanorust), "build", "--target-dir", str(root / "t3")], ws_fp, fp_env)
assert "0 cached, 1 compiled" in r3.stderr, r3.stderr
print("COMPILER_FINGERPRINT_CACHE_KEY_OK")

# 4. Standalone hex format flags (#010x / #010X), SaStr::ends_with, and u32/u64 wrapping_mul
ws_sa = root / "ws_sa_fmt"
(ws_sa / "src").mkdir(parents=True)
(ws_sa / "Cargo.toml").write_text('[package]\nname = "sa_fmt_probe"\nversion = "0.1.0"\nedition = "2024"\n')
(ws_sa / "src" / "main.rs").write_text("""fn main() {
    let mut h: u32 = 0x811c_9dc5;
    for b in b"djs-libm" {
        h ^= *b as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    let s = format!("{h:#010x}");
    assert!(s.len() == 10);
    assert!(s.starts_with("0x"));
    let exact: u32 = 0x6f94_7e4e;
    assert!(format!("{exact:#010x}") == "0x6f947e4e");
    let small: u32 = 0x1234;
    assert!(format!("{small:#010x}") == "0x00001234");
    assert!(format!("{small:#010X}") == "0X00001234");
    assert!(format!("{small:08x}") == "00001234");
    let p: &str = "src/sin.c";
    assert!(p.ends_with(".c"));
    assert!(!p.ends_with(".rs"));
    assert!(p.ends_with('c'));
    let big: u64 = 0xffff_ffff_ffff_ffffu64;
    assert!(big.wrapping_mul(2u64) == 0xffff_ffff_ffff_fffeu64);
    assert!(big.wrapping_add(1u64) == 0u64);
    assert!(0u64.wrapping_sub(1u64) == big);
    println!("SA_OK={}", format!("{exact:#010x}"));
}
""")
sa_env = {"PATH": "/nonexistent", "HOME": str(ws_sa), "NANORUST_REMOTE": "off"}
r_sa = run([str(nanorust), "run", "--standalone", "--jit"], ws_sa, sa_env)
assert "SA_OK=0x6f947e4e" in r_sa.stdout, r_sa.stdout
print("STANDALONE_FMT_ENDS_WITH_WRAPPING_OK")
# PY_END
#endif
