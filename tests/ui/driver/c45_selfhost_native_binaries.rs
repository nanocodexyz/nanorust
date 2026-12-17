// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: STAGE1_NANORUST_SYNTAX_EXEC_OK
// CHECK: NATIVE_SELFHOST_FEATURES_OK

#if 0
# PY_START
import os
import pathlib
import subprocess
import sys

test_file = pathlib.Path(sys.argv[1]).resolve()
repo_root = test_file.parents[3]
nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
home = os.environ.get("HOME", "")

def run(cmd, cwd, env, check=True):
    r = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise AssertionError(
            f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}"
        )
    return r

no_rustc_env = {"PATH": "/usr/bin:/bin", "HOME": home}

stage1_dir = root / "stage1"
run(
    [nanorust, "build", "--native", "-j", "2", "--target-dir", str(stage1_dir), "--bin", "nanorust-syntax"],
    repo_root,
    no_rustc_env,
)
stage1_bin = stage1_dir / "debug" / "nanorust-syntax"
assert stage1_bin.is_file(), f"missing {stage1_bin}"

r_help = run([str(stage1_bin), "--help"], repo_root, no_rustc_env, check=False)
combined = r_help.stdout + r_help.stderr
assert "usage: nanorust-syntax" in combined, combined

r_items = run([str(stage1_bin), "items", "crates/syntax/src/lib.rs", "2024"], repo_root, no_rustc_env)
assert "ItemMod mod ast" in r_items.stdout, r_items.stdout

r_diff = run([str(stage1_bin), "diff", "crates/syntax/src/lib.rs", "crates/syntax/src/lib.rs", "2024"], repo_root, no_rustc_env)
assert r_diff.returncode == 0, r_diff.stderr
print("STAGE1_NANORUST_SYNTAX_EXEC_OK")

ws = root / "ws_selfhost"
(ws / "mylib" / "src").mkdir(parents=True)
(ws / "myapp" / "src").mkdir(parents=True)
(ws / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["mylib", "myapp"]\n')
(ws / "mylib" / "Cargo.toml").write_text('[package]\nname = "mylib"\nversion = "0.1.0"\nedition = "2024"\n')
(ws / "mylib" / "src" / "lib.rs").write_text(
    'use std::cell::RefCell;\n'
    'use std::collections::HashMap;\n'
    'use std::hash::{BuildHasherDefault, Hasher};\n'
    '#[derive(Default)]\n'
    'pub struct FastH(u64);\n'
    'impl Hasher for FastH {\n'
    '    fn finish(&self) -> u64 { self.0 }\n'
    '    fn write(&mut self, bytes: &[u8]) {\n'
    '        for &b in bytes { self.0 = self.0.wrapping_mul(0x100000001b3) ^ u64::from(b); }\n'
    '    }\n'
    '}\n'
    'pub type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastH>>;\n'
    'thread_local! {\n'
    '    static TLS_ACC: RefCell<u32> = RefCell::new(7);\n'
    '}\n'
    'pub fn with_tls<R>(f: impl FnOnce(u32) -> R) -> R {\n'
    '    TLS_ACC.with(|c| { let v = *c.borrow(); f(v) })\n'
    '}\n'
    'pub struct View<\'a> { data: &\'a [u8] }\n'
    'impl<\'a> View<\'a> {\n'
    '    pub fn new(data: &\'a [u8]) -> Self { Self { data } }\n'
    '    pub fn len_u32(&self) -> u32 { self.data.len() as u32 }\n'
    '}\n'
)
(ws / "myapp" / "Cargo.toml").write_text(
    '[package]\nname = "myapp"\nversion = "0.1.0"\nedition = "2024"\n'
    '[dependencies]\nmylib = { path = "../mylib" }\n'
)
(ws / "myapp" / "src" / "main.rs").write_text(
    'use mylib::{FastMap, View, with_tls};\n'
    'fn main() {\n'
    '    let mut m: FastMap<String, u32> = FastMap::default();\n'
    '    m.insert("alpha".to_string(), 10);\n'
    '    m.insert("beta".to_string(), 20);\n'
    '    m.retain(|k, _| k.len() == 5);\n'
    '    let got = m.get("alpha").copied().unwrap_or(0);\n'
    '    let mut a = vec![1u32, 2];\n'
    '    let mut b = vec![3u32, 4];\n'
    '    a.append(&mut b);\n'
    '    let boxed: Box<str> = "ok".to_string().into();\n'
    '    let v = View::new(boxed.as_bytes());\n'
    '    let bits = u32::from_le(16u32).trailing_zeros();\n'
    '    let tls_v = with_tls(|x| x + 1);\n'
    '    let mut tmap: FastMap<(u32, u32), u32> = FastMap::default();\n'
    '    tmap.insert((1, 2), 99);\n'
    '    let tgot = tmap.get(&(1u32, 2u32)).copied().unwrap_or(0);\n'
    '    if got == 10 && a.len() == 4 && b.is_empty() && v.len_u32() == 2 && bits == 4 && tls_v == 8 && tgot == 99 {\n'
    '        println!("FEATURES_PASS");\n'
    '    }\n'
    '}\n'
)
run([nanorust, "build", "--native", "-j", "2", "--bin", "myapp"], ws, no_rustc_env)
r_app = run([str(ws / "target" / "debug" / "myapp")], ws, no_rustc_env)
assert r_app.stdout.strip() == "FEATURES_PASS", r_app.stdout
print("NATIVE_SELFHOST_FEATURES_OK")
# PY_END
#endif
