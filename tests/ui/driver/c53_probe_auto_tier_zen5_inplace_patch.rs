// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: NATIVE_RUSTC_PROBE_OK
// CHECK: INPLACE_ELF_PATCH_OK

/*
# PY_START
import os
import subprocess
import sys
from pathlib import Path

nanorust = sys.argv[2]
root = Path(sys.argv[3])
orig_home = os.environ.get("HOME", "")

def find_sysroot_home():
    if os.environ.get("NANORUST_HOME"):
        cand = Path(os.environ["NANORUST_HOME"]) / "sysroot-export"
        if cand.is_dir() and any(cand.iterdir()):
            return os.environ["NANORUST_HOME"]
    if orig_home:
        for rel in (".nanorust", ".cache/nanorust"):
            cand = Path(orig_home) / rel / "sysroot-export"
            if cand.is_dir() and any(cand.iterdir()):
                return str(Path(orig_home) / rel)
    return str(Path(orig_home) / ".nanorust")

nr_home = find_sysroot_home()
ws = root / "ws"
(ws / "libdep/src").mkdir(parents=True, exist_ok=True)
(ws / "app/src").mkdir(parents=True, exist_ok=True)
(ws / "app/build").mkdir(parents=True, exist_ok=True)

(ws / "Cargo.toml").write_text(
    '[workspace]\n'
    'members = ["libdep", "app"]\n'
)
(ws / "libdep/Cargo.toml").write_text(
    '[package]\nname = "libdep"\nversion = "0.1.0"\nedition = "2024"\n'
)
(ws / "libdep/src/lib.rs").write_text(
    'pub fn compute(n: u64) -> u64 {\n'
    '    let mut acc = 0u64;\n'
    '    for i in 0..n { acc = acc.wrapping_add(i.rotate_left(3) ^ (i * 7)); }\n'
    '    acc.wrapping_add(10)\n'
    '}\n'
)

(ws / "app/Cargo.toml").write_text(
    '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n\n'
    '[dependencies]\nlibdep = { path = "../libdep" }\n'
)
(ws / "app/build/stable_probe.rs").write_text(
    'pub type Ok128 = i128;\n'
)
(ws / "app/build/nightly_probe.rs").write_text(
    '#! [feature(error_generic_member_access)]\n'
    'pub fn bad() {}\n'
)
(ws / "app/build.rs").write_text(
    'use std::env;\n'
    'use std::fs;\n'
    'use std::path::PathBuf;\n'
    'use std::process::Command;\n'
    'fn main() {\n'
    '    let rustc = env::var_os("RUSTC").expect("RUSTC must be set");\n'
    '    let wrapper = env::var("RUSTC_WRAPPER").unwrap_or_default();\n'
    '    assert!(wrapper.is_empty(), "RUSTC_WRAPPER should be empty");\n'
    '    let ver = Command::new(&rustc).arg("--version").output().expect("version");\n'
    '    assert!(ver.status.success());\n'
    '    let ver_s = String::from_utf8_lossy(&ver.stdout);\n'
    '    assert!(ver_s.starts_with("rustc 1."), "bad version: {ver_s}");\n'
    '    let verb = Command::new(&rustc).arg("-vV").output().expect("vV");\n'
    '    assert!(verb.status.success());\n'
    '    let verb_s = String::from_utf8_lossy(&verb.stdout);\n'
    '    assert!(verb_s.contains("release: 1."), "bad -vV: {verb_s}");\n'
    '    let cfg = Command::new(&rustc).args(["--print", "cfg"]).output().expect("cfg");\n'
    '    assert!(cfg.status.success());\n'
    '    let cfg_s = String::from_utf8_lossy(&cfg.stdout);\n'
    '    assert!(cfg_s.contains("target_arch="), "bad cfg: {cfg_s}");\n'
    '    let out_dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());\n'
    '    let ok_st = Command::new(&rustc)\n'
    '        .args(["--crate-name=probe", "--crate-type=lib", "--emit=metadata", "--out-dir"])\n'
    '        .arg(&out_dir)\n'
    '        .arg("build/stable_probe.rs")\n'
    '        .status()\n'
    '        .expect("stable probe");\n'
    '    assert!(ok_st.success(), "stable probe must succeed");\n'
    '    let bad_st = Command::new(&rustc)\n'
    '        .args(["--crate-name=probe", "--crate-type=lib", "--emit=metadata", "--out-dir"])\n'
    '        .arg(&out_dir)\n'
    '        .arg("build/nightly_probe.rs")\n'
    '        .status()\n'
    '        .expect("nightly probe");\n'
    '    assert!(!bad_st.success(), "nightly #![feature] probe must fail on stable probe");\n'
    '    println!("cargo:rustc-cfg=probe_passed");\n'
    '    fs::write(out_dir.join("ver.txt"), ver_s.trim()).unwrap();\n'
    '}\n'
)
(ws / "app/src/main.rs").write_text(
    'fn main() {\n'
    '    #[cfg(probe_passed)]\n'
    '    println!("probe=ok val={}", libdep::compute(16));\n'
    '}\n'
)

ld_log = root / "ld.log"
clean_env = {
    "HOME": orig_home,
    "PATH": "/usr/bin:/bin",
    "NANORUST_HOME": nr_home,
    "NANORUST_STORE": str(root / "store"),
    "NANORUST_LD_LOG": str(ld_log),
}

r1 = subprocess.run(
    [nanorust, "build", "-j", "2", "--manifest-path", str(ws / "Cargo.toml"), "-p", "app"],
    env=clean_env,
    capture_output=True,
    text=True,
)
assert r1.returncode == 0, f"cold build failed:\n{r1.stdout}\n{r1.stderr}"

app_bin = ws / "target/debug/app"
assert app_bin.is_file(), "missing built binary"
assert (ws / "target/debug/app.nanorust-link").is_file(), "missing .nanorust-link state"
assert (ws / "target/debug/app.nanorust-image").is_file(), "missing .nanorust-image hardlink"

out1 = subprocess.check_output([str(app_bin)], text=True).strip()
assert out1.startswith("probe=ok val="), f"unexpected output 1: {out1}"
val1 = int(out1.split("val=")[1])
print("NATIVE_RUSTC_PROBE_OK")

(ws / "libdep/src/lib.rs").write_text(
    'pub fn compute(n: u64) -> u64 {\n'
    '    let mut acc = 0u64;\n'
    '    for i in 0..n { acc = acc.wrapping_add(i.rotate_left(3) ^ (i * 7)); }\n'
    '    acc.wrapping_add(99)\n'
    '}\n'
)

r2 = subprocess.run(
    [nanorust, "build", "-j", "2", "--manifest-path", str(ws / "Cargo.toml"), "-p", "app"],
    env=clean_env,
    capture_output=True,
    text=True,
)
assert r2.returncode == 0, f"incremental build failed:\n{r2.stdout}\n{r2.stderr}"

out2 = subprocess.check_output([str(app_bin)], text=True).strip()
assert out2.startswith("probe=ok val="), f"unexpected output 2: {out2}"
val2 = int(out2.split("val=")[1])
assert val2 == val1 + 89, f"expected {val1 + 89}, got {val2}"

log_text = ld_log.read_text()
assert "patched " in log_text, f"expected in-place ELF patch in ld.log, got:\n{log_text}"
print("INPLACE_ELF_PATCH_OK")
# PY_END
*/
