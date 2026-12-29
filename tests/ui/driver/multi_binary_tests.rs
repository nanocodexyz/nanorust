// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src/bin"
// RUN: python3 -c "import sys; exec(open(sys.argv[1]).read().split('# PY_START\n',1)[1])" "%s" %nanorust "%t.dir" | %FileCheck "%s"
// CHECK: binary suite selection passed

# PY_START
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[3]).resolve()
env = {"HOME": str(root), "PATH": "/nonexistent", "NANORUST_REMOTE": "off"}
(root / "Cargo.toml").write_text('[package]\nname="multi-bin"\nversion="0.1.0"\nedition="2024"\n')

def add(path, name):
    (root / path).write_text(f"fn main() {{}}\n#[test]\nfn {name}() {{ assert!(true); }}\n")

def check(expected, *args):
    cmd = [sys.argv[2], "test", "--standalone", "--jit", *args]
    p = subprocess.run(cmd, cwd=root, env=env, text=True, capture_output=True)
    assert p.returncode == 0, (cmd, p.stdout, p.stderr)
    lines = p.stdout.splitlines()
    if "--list" in args:
        assert lines == [f"{name}: test" for name in expected], lines
    else:
        assert [line for line in lines if line.startswith("test ") and line.endswith(" ... ok")] == [
            f"test {name} ... ok" for name in expected
        ], lines

add("src/main.rs", "primary")
add("src/bin/extra.rs", "secondary")
check(["primary", "secondary"], "--list")
check(["primary", "secondary"])
check(["primary", "secondary"])
check(["secondary"], "--bin", "extra")
check(["primary"], "--bin", "multi-bin")
add("src/bin/third.rs", "third")
check(["primary", "secondary", "third"])
print("binary suite selection passed")
