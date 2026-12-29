// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: python3 -c "import sys; exec(open(sys.argv[1]).read().split('# PY_START\n',1)[1])" "%s" %nanorust "%t.dir" | %FileCheck "%s"
// CHECK: standalone build script environment passed

# PY_START
import pathlib
import subprocess
import sys

driver = sys.argv[2]
root = pathlib.Path(sys.argv[3]).resolve()
env = {"PATH": str(root / "empty"), "HOME": str(root), "NANORUST_REMOTE": "off",
       "TEST_KEY_MORE": "wrong", "TEST_KEY": "λ😀=value", "TEST_EMPTY": ""}
(root / "Cargo.toml").write_text('[package]\nname="env-probe"\nversion="0.1.0"\nedition="2024"\n')

def run(*cmd, **changes):
    p = subprocess.run(cmd, cwd=root, env={**env, **changes}, capture_output=True)
    assert p.returncode == 0, (cmd, p.stdout, p.stderr)
    return p.stdout

(root / "src/main.rs").write_text(r"""
use std::env;
fn main() {
    let var = |key: &str| env::var(key).unwrap_or_default();
    assert_eq!(var("TEST_KEY").as_str(), "λ😀=value");
    assert!(var("TEST_MISSING").is_empty());
    assert!(env::var("TEST").is_err());
    assert!(env::var("TEST_KEY=").is_err());
    assert!(env::var("").is_err());
    assert!(env::var("TEST_BAD").is_err());
    if var("TEST_RUNTIME") == "elf" {
        let raw = env::var_os("TEST_BAD").unwrap();
        assert!(raw.len() == 1);
        assert!(raw.as_encoded_bytes()[0] == 255);
        assert!(raw != "�");
    }
    assert!(env::var("TEST_EMPTY").unwrap().is_empty());
    assert!(env::var("TEST_KEY\0").is_err());
    let saved: Result<String, i32> = Ok(String::from("non-empty"));
    assert_eq!(saved.unwrap_or_default().as_str(), "non-empty");
    let empty: Option<&str> = None;
    assert_eq!(empty.unwrap_or_default(), "");
    let num: Result<i32, i32> = Err(123);
    assert!(num.unwrap_or_default() == 0);
    println!("{}", var("TEST_RUNTIME"));
}
""")
jit = [driver, "run", "--standalone", "--jit"]
for value in ["cold", "warm"]:
    assert run(*jit, TEST_RUNTIME=value) == (value + "\n").encode()
run(driver, "build", "--standalone")
assert run(root / "target/debug/env-probe", TEST_RUNTIME="elf", TEST_BAD=b"\xff") == b"elf\n"

(root / "build.rs").write_text("""
use std::env;
fn main() {
    let var = |key: &str| env::var(key).unwrap_or_default();
    assert!(!var("OUT_DIR").is_empty());
    assert_eq!(var("CARGO_PKG_NAME").as_str(), "env-probe");
    assert_eq!(var("TEST_KEY").as_str(), "λ😀=value");
    assert!(var("TEST_MISSING").is_empty());
    println!("cargo:rustc-cfg=env_probe_ok");
}
""")
(root / "src/main.rs").write_text("""
#[cfg(env_probe_ok)]
fn main() { println!("built"); }
#[cfg(not(env_probe_ok))]
fn main() { panic!("missing build script output"); }
""")
for mode, flags in [("implicit", []), ("explicit", ["--standalone"])]:
    target = root / mode
    run(driver, "build", "--target-dir", target, *flags)
    assert run(target / "debug/env-probe") == b"built\n"
print("standalone build script environment passed")
