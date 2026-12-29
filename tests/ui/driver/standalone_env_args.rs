// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: python3 -c "import sys; exec(open(sys.argv[1]).read().split('# PY_START\n',1)[1])" "%s" %nanorust "%t.dir" | %FileCheck "%s"
// CHECK: standalone argv passed

# PY_START
import pathlib
import subprocess
import sys

driver = sys.argv[2]
root = pathlib.Path(sys.argv[3]).resolve()
env = {"PATH": "/nonexistent", "HOME": str(root), "NANORUST_REMOTE": "off"}
(root / "Cargo.toml").write_text('[package]\nname="arg-probe"\nversion="0.1.0"\nedition="2024"\n')
source = root / "src/main.rs"

def run(*cmd, status=0):
    p = subprocess.run(cmd, cwd=root, env=env, capture_output=True)
    assert p.returncode == status, (cmd, p.returncode, p.stdout, p.stderr)
    return p.stdout

source.write_text("""
fn main() -> i32 {
    let mut args = std::env::args().skip(1);
    if args.next().is_none() { return 7; }
    if args.next().is_some() { return 8; }
    0
}
""")
jit = [driver, "run", "--standalone", "--jit", "--"]
run(*jit, "present")
run(*jit, status=7)
run(*jit, "one", "two", status=8)

source.write_text("""
use std::env;
fn main() {
    let mut all = env::args();
    assert!(all.next().unwrap().len() > 0);
    assert!(all.len() == 4);
    let mut args = env::args().skip(1);
    let mode = args.next().unwrap();
    let value = args.next().unwrap();
    assert_eq!(mode.as_str(), "--seed");
    assert!(args.next().unwrap().is_empty());
    assert_eq!(args.next().unwrap().as_str(), "λ😀");
    assert!(args.next().is_none());
    assert!(args.next().is_none());
    assert!(env::args().skip(1000).next().is_none());
    println!("{}", value);
}
""")
for value in ["42", "two words"]:
    assert run(*jit, "--seed", value, "", "λ😀") == (value + "\n").encode()
run(driver, "build", "--standalone")
binary = root / "target/debug/arg-probe"
assert run(binary, "--seed", "123", "", "λ😀") == b"123\n"
for invalid in [b"\x80", b"\xc0\x80", b"\xe0\x80\x80", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xf0\x90"]:
    assert b"argument is not valid UTF-8" in run(binary, "--seed", invalid, "", "λ😀", status=101)
print("standalone argv passed")
