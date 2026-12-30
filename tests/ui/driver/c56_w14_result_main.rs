// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -I -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: RESULT_MAIN_OK_EXITS_ZERO
// CHECK: RESULT_MAIN_ERR_EXITS_ONE
// CHECK: BOX_DYN_ERROR_MAIN_OK_EXITS_ZERO
// CHECK: BOX_DYN_ERROR_MAIN_ERR_EXITS_ONE
// CHECK: PAIR_AND_UNIT_RESULT_MAIN_EXIT_CODES
// CHECK: BUILD_SCRIPT_RESULT_MAIN_OK

#if 0
# PY_START
import os
import subprocess
import sys
from pathlib import Path

nanorust = Path(sys.argv[2]).resolve()
root = Path(sys.argv[3]).resolve()
home = os.environ.get("HOME", "")
env = {"HOME": home, "PATH": "/usr/bin:/bin"}
for key in ("NANORUST_HOME", "NANORUST_SYSROOT"):
    if os.environ.get(key):
        env[key] = os.environ[key]

pkg = root / "pkg"
(pkg / "src" / "bin").mkdir(parents=True)
(pkg / "Cargo.toml").write_text(
    '[package]\n'
    'name = "resmain"\n'
    'version = "0.1.0"\n'
    'edition = "2024"\n'
    'build = "build.rs"\n'
)
(pkg / "build.rs").write_text(
    'use std::env;\n'
    'use std::fs;\n'
    'use std::path::PathBuf;\n'
    '\n'
    'fn main() -> Result<(), String> {\n'
    '    let out_dir = PathBuf::from(env::var("OUT_DIR").map_err(|_| "no OUT_DIR".to_string())?);\n'
    '    fs::write(out_dir.join("gen.txt"), "37").map_err(|_| "write failed".to_string())?;\n'
    '    println!("cargo:rustc-env=RESMAIN_GEN=37");\n'
    '    Ok(())\n'
    '}\n'
)
(pkg / "src" / "main.rs").write_text(
    'fn main() -> Result<(), String> {\n'
    '    println!("ok-main gen={}", env!("RESMAIN_GEN"));\n'
    '    Ok(())\n'
    '}\n'
)
(pkg / "src" / "bin" / "errstr.rs").write_text(
    'fn main() -> Result<(), String> {\n'
    '    println!("before-err");\n'
    '    Err("fail".into())\n'
    '}\n'
)
(pkg / "src" / "bin" / "boxok.rs").write_text(
    'fn main() -> Result<(), Box<dyn std::error::Error>> {\n'
    '    println!("box-ok");\n'
    '    Ok(())\n'
    '}\n'
)
(pkg / "src" / "bin" / "boxerr.rs").write_text(
    'fn main() -> Result<(), Box<dyn std::error::Error>> {\n'
    '    println!("box-before-err");\n'
    '    Err("boom".into())\n'
    '}\n'
)

(pkg / "src" / "bin" / "pairerr.rs").write_text(
    'fn main() -> Result<(), i32> {\n'
    '    println!("pair-before-err");\n'
    '    Err(7)\n'
    '}\n'
)
(pkg / "src" / "bin" / "pairok.rs").write_text(
    'fn main() -> Result<(), i32> {\n'
    '    println!("pair-ok");\n'
    '    Ok(())\n'
    '}\n'
)
(pkg / "src" / "bin" / "unitrerr.rs").write_text(
    'fn main() -> Result<(), ()> {\n'
    '    println!("unit-before-err");\n'
    '    Err(())\n'
    '}\n'
)

build_env = {**env, "NANORUST_STORE": str(root / "store")}
r = subprocess.run(
    [str(nanorust), "build", "-j", "2"],
    cwd=str(pkg),
    env=build_env,
    capture_output=True,
    text=True,
)
if r.returncode != 0:
    raise AssertionError(f"build failed ({r.returncode}):\n{r.stdout}\n{r.stderr}")


def run_bin(name):
    return subprocess.run(
        [str(pkg / "target" / "debug" / name)],
        env={"PATH": "/usr/bin:/bin"},
        capture_output=True,
        text=True,
        timeout=20,
    )


p = run_bin("resmain")
assert p.returncode == 0, f"resmain rc={p.returncode} out={p.stdout!r} err={p.stderr!r}"
assert p.stdout.strip() == "ok-main gen=37", p.stdout
print("RESULT_MAIN_OK_EXITS_ZERO")

p = run_bin("errstr")
assert p.returncode == 1, f"errstr rc={p.returncode} out={p.stdout!r} err={p.stderr!r}"
assert p.stdout.strip() == "before-err", p.stdout
print("RESULT_MAIN_ERR_EXITS_ONE")

p = run_bin("boxok")
assert p.returncode == 0, f"boxok rc={p.returncode} out={p.stdout!r} err={p.stderr!r}"
assert p.stdout.strip() == "box-ok", p.stdout
print("BOX_DYN_ERROR_MAIN_OK_EXITS_ZERO")

p = run_bin("boxerr")
assert p.returncode == 1, f"boxerr rc={p.returncode} out={p.stdout!r} err={p.stderr!r}"
assert p.stdout.strip() == "box-before-err", p.stdout
print("BOX_DYN_ERROR_MAIN_ERR_EXITS_ONE")

p = run_bin("pairok")
assert p.returncode == 0, f"pairok rc={p.returncode} out={p.stdout!r} err={p.stderr!r}"
assert p.stdout.strip() == "pair-ok", p.stdout
p = run_bin("pairerr")
assert p.returncode == 1, f"pairerr rc={p.returncode} out={p.stdout!r} err={p.stderr!r}"
assert p.stdout.strip() == "pair-before-err", p.stdout
p = run_bin("unitrerr")
assert p.returncode == 1, f"unitrerr rc={p.returncode} out={p.stdout!r} err={p.stderr!r}"
assert p.stdout.strip() == "unit-before-err", p.stdout
print("PAIR_AND_UNIT_RESULT_MAIN_EXIT_CODES")

gen = list((pkg / "target").rglob("gen.txt"))
assert gen and gen[0].read_text() == "37", gen
print("BUILD_SCRIPT_RESULT_MAIN_OK")
# PY_END
#endif
