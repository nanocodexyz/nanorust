// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: python3 -c "import sys; exec(open(sys.argv[1]).read().split('# PY_START\n',1)[1])" "%s" %nanorust "%t.dir" | %FileCheck "%s"
// CHECK: standalone JIT discovery passed

# PY_START
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[3]).resolve()
env = {"HOME": str(root), "PATH": "/nonexistent", "NANORUST_REMOTE": "off"}
(root / "Cargo.toml").write_text('[package]\nname="stamp"\nversion="0.1.0"\nedition="2024"\n[features]\nextra=[]\n')
lib = root / "src/lib.rs"

def run(*args, status=0):
    cmd = [sys.argv[2], "test", "--standalone", "--jit", *args]
    p = subprocess.run(cmd, cwd=root, env=env, text=True, capture_output=True)
    assert p.returncode == status, (cmd, p.returncode, p.stdout, p.stderr)
    return p.stdout.splitlines()

def check(names, *args, ignored=0):
    expected = [f"test {name} ... ok" for name in names]
    expected.append(f"test result: ok. {len(names)} passed; 0 failed; {ignored} ignored")
    for _ in range(2):
        lines = run(*args)
        assert lines == expected, (args, lines, expected)
    assert run(*args, "--list") == [f"{name}: test" for name in names]

sample = "#[test] fn stamp_test() { assert_eq!(6 * 7, 42); }\n"
for flags in [(), ("--lib",)]:
    lib.write_text(sample)
    check(["stamp_test"], *flags)
    lib.write_text(sample.replace("42", "43"))
    for _ in range(2):
        assert run(*flags, status=101) == ["assertion failed: 6 * 7 == 43"]

lib.write_text(r'''
// #[test] fn commented_out() {}
fn helper() { assert!(false); }
/* #[ignore] /* } */ #[test] */
fn text() { let _s = r#"#[test] fn fake() { }"#; }
#[cfg(any())] #[test] fn disabled() { assert!(false); }
#[cfg(not(test))] mod skipped { #[test] fn absent() { assert!(false); } }
#[cfg(test)] mod nested { #[test] /* } */ pub(crate) fn first() {} #[test] fn second() {} }
#[test]
fn separate() {}
#[ignore = "manual"] #[test] fn manual() {}
#[cfg_attr(test, test)] fn conditional() {}
#[cfg(feature = "extra")] #[test] fn extra() {}
''')
names = ["nested::first", "nested::second", "separate", "conditional"]
check(names, ignored=1)
check(["manual"], "--ignored")
check(names + ["extra"], "--features", "extra", ignored=1)
lib.write_text("""
#[cfg(feature = "extra")] fn value() -> i32 { 43 }
#[cfg(not(feature = "extra"))] fn value() -> i32 { 42 }
#[test] fn by_feature() { assert_eq!(value(), 42); }
""")
check(["by_feature"])
assert run("--features", "extra", status=101) == ["assertion failed: value() == 42"]
print("standalone JIT discovery passed")
