// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: python3 -c "import sys; exec(open(sys.argv[1]).read().split('# PY_START' + chr(10), 1)[1].split('# PY_END', 1)[0])" "%s" "%nanorust" "%t.dir"

/*
# PY_START
import os
from pathlib import Path
import subprocess
import sys

driver, root = sys.argv[2], Path(sys.argv[3])
os.chdir(root)
Path("Cargo.toml").write_text('[package]\nname="edit_text"\nversion="0.1.0"\nedition="2024"\n')
source = Path("src/main.rs")

def build(target, expected):
    log = root / (target + ".log")
    log.write_text("")
    env = dict(os.environ, PATH="/nonexistent", NANORUST_REMOTE="off", NANORUST_LD_STRICT="1",
               NANORUST_LD_INCREMENTAL="1", NANORUST_LD_LOG=str(log), NANORUST_HOME=str(root / (target + "-home")))
    subprocess.run([driver, "build", "-j", "1", "--target-dir", target], env=env, check=True)
    binary = root / target / "debug/edit_text"
    assert subprocess.check_output([binary]) == expected
    return binary.read_bytes(), binary.stat().st_ino, log.read_text()

for step, value in enumerate([22, 33, 44, 22]):
    source.write_text('fn main() { let n = ' + str(value) + 'u32; println!("value {}", n); }\n')
    expected = f"value {value}\n".encode()
    actual, inode, log = build("reused", expected)
    if step == 0:
        original, original_inode = actual, inode
        assert log.startswith("linked "), log
        continue
    clean, _, clean_log = build("clean" + str(step), expected)
    assert clean_log.startswith("linked "), clean_log
    assert log.startswith("patched ") and "objects=1 " in log, log
    assert inode == original_inode
    assert actual == clean, "patched ELF differs from clean link"
    assert "patch_text=" in log, log
assert actual == original
source.write_text('fn main() { let n = 55u32; println!("other {}", n); }\n')
_, _, log = build("reused", b"other 55\n")
assert "patch_text=" not in log, log
source.write_text('fn main() { let n = 66u32; println!("value {}", n); }\n')
_, _, log = build("reused", b"value 66\n")
assert "patch_text=" not in log, log
# PY_END
*/
