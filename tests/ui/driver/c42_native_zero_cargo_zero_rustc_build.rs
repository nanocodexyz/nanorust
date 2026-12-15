// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: COLD_ZERO_CARGO_OK
// CHECK: FEATURE_TOGGLE_OK
// CHECK: WARM_CACHE_OK
// CHECK: CHECK_AND_RUN_OK
// CHECK: DETERMINISTIC_ELF_OK
// CHECK: INCREMENTAL_REBUILD_OK

/*
# PY_START
import hashlib
import os
import shutil
import subprocess
import sys
from pathlib import Path

nanorust = sys.argv[2]
root = Path(sys.argv[3])

def find_sysroot_home():
    if os.environ.get("NANORUST_HOME"):
        cand = Path(os.environ["NANORUST_HOME"]) / "sysroot-export"
        if cand.is_dir() and any(cand.iterdir()):
            return os.environ["NANORUST_HOME"]
    base = os.environ.get("HOME")
    if base:
        for rel in (".nanorust", ".cache/nanorust"):
            cand = Path(base) / rel / "sysroot-export"
            if cand.is_dir() and any(cand.iterdir()):
                return str(Path(base) / rel)
    boot_home = root / "boot_home"
    boot_ws = root / "boot_ws"
    (boot_ws / "src").mkdir(parents=True, exist_ok=True)
    (boot_ws / "Cargo.toml").write_text('[package]\nname = "boot"\nversion = "0.1.0"\nedition = "2024"\n')
    (boot_ws / "src/lib.rs").write_text("pub fn ok() -> i32 { 1 }\n")
    benv = os.environ.copy()
    benv["NANORUST_HOME"] = str(boot_home)
    benv["NANORUST_COLD_FRONT"] = "1"
    subprocess.run([nanorust, "build"], cwd=boot_ws, env=benv, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return str(boot_home)

nr_home = find_sysroot_home()
sysroot_dir = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()

clean_bin = root / "empty_bin"
clean_bin.mkdir(parents=True, exist_ok=True)
sh_path = shutil.which("sh")
if sh_path:
    os.symlink(sh_path, clean_bin / "sh")

cargo_home = root / "cargo_home"
ext_dir = cargo_home / "registry" / "src" / "index.crates.io-mock" / "extmath-0.2.0"
(ext_dir / "src").mkdir(parents=True, exist_ok=True)
(ext_dir / "Cargo.toml").write_text('[package]\nname = "extmath"\nversion = "0.2.0"\nedition = "2024"\n')
(ext_dir / "src/lib.rs").write_text("pub fn scale(x: i32) -> i32 { x * 5 }\n")

def make_ws(ws):
    for d in ("corelib/src", "midlib/src", "app/src"):
        (ws / d).mkdir(parents=True, exist_ok=True)
    (ws / "Cargo.toml").write_text('[workspace]\nmembers = ["corelib", "midlib", "app"]\n')
    (ws / "Cargo.lock").write_text(
        'version = 4\n\n[[package]]\nname = "extmath"\nversion = "0.2.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\n'
    )
    (ws / "corelib/Cargo.toml").write_text(
        '[package]\nname = "corelib"\nversion = "0.1.0"\nedition = "2024"\n\n'
        '[features]\ndefault = ["boost"]\nboost = []\n\n'
        '[dependencies]\nextmath = "0.2"\n'
    )
    (ws / "corelib/src/lib.rs").write_text(
        'pub fn compute(x: i32) -> i32 {\n'
        '    #[cfg(feature = "boost")]\n'
        '    {\n'
        '        return extmath::scale(x) + 7;\n'
        '    }\n'
        '    #[cfg(not(feature = "boost"))]\n'
        '    {\n'
        '        extmath::scale(x) + 1\n'
        '    }\n'
        '}\n'
    )
    (ws / "midlib/Cargo.toml").write_text(
        '[package]\nname = "midlib"\nversion = "0.1.0"\nedition = "2024"\n\n'
        '[features]\ndefault = ["boost"]\nboost = ["corelib/boost"]\n\n'
        '[dependencies]\ncorelib = { path = "../corelib", default-features = false }\n'
    )
    (ws / "midlib/build.rs").write_text(
        'fn main() {\n'
        '    println!("cargo:rustc-cfg=native_bs_ok");\n'
        '    println!("cargo:rustc-env=NATIVE_TAG=c42");\n'
        '}\n'
    )
    (ws / "midlib/src/lib.rs").write_text(
        'pub fn wrap(x: i32) -> i32 {\n'
        '    #[cfg(native_bs_ok)]\n'
        '    {\n'
        '        return corelib::compute(x) + 100;\n'
        '    }\n'
        '    #[cfg(not(native_bs_ok))]\n'
        '    {\n'
        '        0\n'
        '    }\n'
        '}\n'
        'pub fn tag() -> &\'static str {\n'
        '    env!("NATIVE_TAG")\n'
        '}\n'
    )
    (ws / "app/Cargo.toml").write_text(
        '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n\n'
        '[features]\ndefault = ["boost"]\nboost = ["midlib/boost"]\n\n'
        '[dependencies]\nmidlib = { path = "../midlib", default-features = false }\n'
    )
    (ws / "app/src/main.rs").write_text(
        'fn main() {\n'
        '    let mut vals: Vec<i32> = Vec::new();\n'
        '    vals.push(midlib::wrap(4));\n'
        '    vals.push(midlib::wrap(6));\n'
        '    println!("VAL={} TAG={}", vals[0] + vals[1], midlib::tag());\n'
        '}\n'
    )

def clean_env(threads=None):
    env = {
        "PATH": str(clean_bin),
        "HOME": str(root / "empty_home"),
        "CARGO_HOME": str(cargo_home),
        "NANORUST_HOME": nr_home,
        "NANORUST_SYSROOT": sysroot_dir,
    }
    if threads is not None:
        env["NANORUST_MAX_THREADS"] = str(threads)
    return env

def run(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode != 0:
        raise RuntimeError(f"cmd {cmd} failed ({p.returncode}):\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
    return p

ws1 = root / "ws1"
make_ws(ws1)

p1 = run([nanorust, "build", "--native", "-v"], ws1, clean_env(threads=4))
assert "4 crates (0 cached, 4 compiled, 1 linked, 1 build-scripts)" in p1.stderr, p1.stderr
out1 = run([str(ws1 / "target/debug/app")], ws1, {"PATH": "/usr/bin:/bin"}).stdout.strip()
assert out1 == "VAL=264 TAG=c42", out1
print("COLD_ZERO_CARGO_OK")

run([nanorust, "build", "--native", "--no-default-features"], ws1, clean_env(threads=4))
out_nf = run([str(ws1 / "target/debug/app")], ws1, {"PATH": "/usr/bin:/bin"}).stdout.strip()
assert out_nf == "VAL=252 TAG=c42", out_nf
run([nanorust, "build", "--native"], ws1, clean_env(threads=4))
print("FEATURE_TOGGLE_OK")

p_warm = run([nanorust, "build", "--native", "-v"], ws1, clean_env(threads=4))
assert "4 crates (4 cached, 0 compiled, 0 linked, 0 build-scripts)" in p_warm.stderr, p_warm.stderr
print("WARM_CACHE_OK")

p_chk = run([nanorust, "check", "--native"], ws1, clean_env(threads=4))
assert "4 cached, 0 compiled, 0 linked" in p_chk.stderr, p_chk.stderr
p_run = run([nanorust, "run", "--native"], ws1, clean_env(threads=4))
assert p_run.stdout.strip() == "VAL=264 TAG=c42", p_run.stdout
print("CHECK_AND_RUN_OK")

ws_det = root / "ws_det"
make_ws(ws_det)
run([nanorust, "build", "--native", "-j", "1"], ws_det, clean_env(threads=1))
h1 = hashlib.sha256((ws_det / "target/debug/app").read_bytes()).hexdigest()
shutil.rmtree(ws_det / "target")
run([nanorust, "build", "--native", "-j", "4"], ws_det, clean_env(threads=4))
h4 = hashlib.sha256((ws_det / "target/debug/app").read_bytes()).hexdigest()
assert h1 == h4, f"non-deterministic ELF: {h1} != {h4}"
print("DETERMINISTIC_ELF_OK")

(ws1 / "corelib/src/lib.rs").write_text(
    'pub fn compute(x: i32) -> i32 {\n'
    '    #[cfg(feature = "boost")]\n'
    '    {\n'
    '        return extmath::scale(x) + 17;\n'
    '    }\n'
    '    #[cfg(not(feature = "boost"))]\n'
    '    {\n'
    '        extmath::scale(x) + 1\n'
    '    }\n'
    '}\n'
)
p_inc = run([nanorust, "build", "--native", "-v"], ws1, clean_env(threads=4))
assert "3 cached, 1 compiled, 1 linked" in p_inc.stderr, p_inc.stderr
out_inc = run([str(ws1 / "target/debug/app")], ws1, {"PATH": "/usr/bin:/bin"}).stdout.strip()
assert out_inc == "VAL=284 TAG=c42", out_inc
print("INCREMENTAL_REBUILD_OK")
# PY_END
*/
