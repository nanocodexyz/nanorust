// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -I -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: TRY_MACRO_EXPR_OK
// CHECK: TRY_MACRO_STMT_OK
// CHECK: TRY_MACRO_CHAIN_OK
// CHECK: PROBE_VERSION_OK
// CHECK: PROBE_STDIN_OK
// CHECK: PROBE_CFG_OK
// CHECK: PROBE_FEATURE_GATE_OK
// CHECK: PROBE_FILE_NAMES_OK

#if 0
# PY_START
import os
import subprocess
import sys
from pathlib import Path

nanorust = Path(sys.argv[2]).resolve()
root = Path(sys.argv[3]).resolve()
home = os.environ.get("HOME", "")
base_env = {
    "HOME": home,
    "PATH": "/usr/bin:/bin",
}

def run(cmd, cwd=None, env=None, input_data=None):
    r = subprocess.run(
        cmd, cwd=str(cwd) if cwd else None, env=env,
        capture_output=True, text=True, input=input_data,
    )
    return r

ws = root / "ws_try"
(ws / "src").mkdir(parents=True, exist_ok=True)
store = root / "store_try"

(ws / "Cargo.toml").write_text(
    '[package]\n'
    'name = "try_probe"\n'
    'version = "0.1.0"\n'
)

(ws / "src" / "main.rs").write_text(
    'use std::io;\n'
    'fn parse_number(s: &str) -> Result<i32, io::Error> {\n'
    '    let trimmed = s.trim();\n'
    '    match trimmed.parse::<i32>() {\n'
    '        Ok(n) => Ok(n),\n'
    '        Err(_) => Err(io::Error::new(io::ErrorKind::InvalidData, "bad")),\n'
    '    }\n'
    '}\n'
    'fn add_parsed(a: &str, b: &str) -> Result<i32, io::Error> {\n'
    '    let x = try!(parse_number(a));\n'
    '    let y = try!(parse_number(b));\n'
    '    Ok(x + y)\n'
    '}\n'
    'fn stmt_try() -> Result<(), io::Error> {\n'
    '    try!(Ok::<(), io::Error>(()));\n'
    '    Ok(())\n'
    '}\n'
    'fn chain_try(s: &str) -> Result<String, io::Error> {\n'
    '    let n = try!(parse_number(s));\n'
    '    let doubled = try!(Ok::<i32, io::Error>(n * 2));\n'
    '    Ok(format!("{}",doubled))\n'
    '}\n'
    'fn main() {\n'
    '    match add_parsed("10", "32") {\n'
    '        Ok(42) => println!("TRY_EXPR=42"),\n'
    '        other => panic!("unexpected: {:?}", other),\n'
    '    }\n'
    '    match stmt_try() {\n'
    '        Ok(()) => println!("TRY_STMT=ok"),\n'
    '        other => panic!("unexpected: {:?}", other),\n'
    '    }\n'
    '    match chain_try("21") {\n'
    '        Ok(ref s) if s == "42" => println!("TRY_CHAIN=42"),\n'
    '        other => panic!("unexpected: {:?}", other),\n'
    '    }\n'
    '}\n'
)

r = run(
    [str(nanorust), "build"],
    cwd=ws,
    env={**base_env, "NANORUST_STORE": str(store)},
)
if r.returncode != 0:
    raise AssertionError(f"try build failed ({r.returncode}):\n{r.stdout}\n{r.stderr}")

r = run([str(ws / "target" / "debug" / "try_probe")], cwd=ws, env=base_env)
if r.returncode != 0:
    raise AssertionError(f"try run failed ({r.returncode}):\n{r.stdout}\n{r.stderr}")

out = r.stdout.strip()
assert "TRY_EXPR=42" in out, f"bad try expr: {out}"
print("TRY_MACRO_EXPR_OK")
assert "TRY_STMT=ok" in out, f"bad try stmt: {out}"
print("TRY_MACRO_STMT_OK")
assert "TRY_CHAIN=42" in out, f"bad try chain: {out}"
print("TRY_MACRO_CHAIN_OK")

probe_env = {**base_env, "NANORUST_PROBE_RUSTC": "1"}

r = run([str(nanorust), "-vV"], env=probe_env)
assert r.returncode == 0
lines = r.stdout.strip().splitlines()
assert any("rustc" in l and "nanorust" in l for l in lines), f"bad version: {lines}"
assert any("host:" in l for l in lines), f"no host in version: {lines}"
print("PROBE_VERSION_OK")

(root / "probe_out").mkdir(parents=True, exist_ok=True)
r = run(
    [str(nanorust), "--crate-type=lib", "--emit=llvm-ir",
     "--out-dir", str(root / "probe_out"), "-"],
    env=probe_env,
    input_data="pub fn has_i128() -> i128 { 42 }\n",
)
assert r.returncode == 0, f"stdin probe failed: {r.stderr}"
print("PROBE_STDIN_OK")

r = run([str(nanorust), "--print", "cfg"], env=probe_env)
assert r.returncode == 0
cfg_out = r.stdout
assert 'target_arch=' in cfg_out, f"bad cfg: {cfg_out}"
assert 'target_os=' in cfg_out, f"no target_os in cfg: {cfg_out}"
print("PROBE_CFG_OK")

(root / "probe_feat").mkdir(parents=True, exist_ok=True)
r = run(
    [str(nanorust), "--crate-type=lib", "--emit=llvm-ir",
     "--out-dir", str(root / "probe_feat"), "-"],
    env=probe_env,
    input_data="#![feature(test)]\nfn main() {}\n",
)
assert r.returncode != 0, "feature gate should fail on stable"
print("PROBE_FEATURE_GATE_OK")

r = run(
    [str(nanorust), "--print", "file-names", "--crate-type=lib",
     "--crate-name=test_probe"],
    env=probe_env,
)
assert r.returncode == 0
assert "libtest_probe.rlib" in r.stdout, f"bad file-names: {r.stdout}"
print("PROBE_FILE_NAMES_OK")

# PY_END
#endif
