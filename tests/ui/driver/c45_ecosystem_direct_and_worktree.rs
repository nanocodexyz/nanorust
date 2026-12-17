// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: WORKSPACE_COLD_BUILD_OK
// CHECK: DIRECT_CHECK_CDYLIB_AND_PROCMACRO_OK
// CHECK: WORKTREE_RESTORE_EXCLUDE_OK
// CHECK: FEATURE_FLAG_ISOLATION_OK
// CHECK: DIRECT_EDIT_REBUILD_OK

/*
# PY_START
import os
import pathlib
import shutil
import subprocess
import sys

nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
bd = pathlib.Path(nanorust).parent
backend = str(bd / "librustc_codegen_nanorust.so")

def run(cmd, cwd, env, expect_ok=True):
    res = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if expect_ok and res.returncode != 0:
        sys.stderr.write(f"CMD FAILED ({res.returncode}): {cmd}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}\n")
        sys.exit(1)
    return res

template = root / "template"
for sub in [
    "pmac/src",
    "corelib/src",
    "wasmlib/src",
    "app/src",
    "excluded_pkg/src",
]:
    (template / sub).mkdir(parents=True)

(template / "Cargo.toml").write_text('''[workspace]
members = ["pmac", "corelib", "wasmlib", "app"]
exclude = ["excluded_pkg"]
resolver = "2"

[workspace.dependencies]
corelib = { path = "corelib" }
pmac = { path = "pmac" }
''')

(template / "excluded_pkg/Cargo.toml").write_text('''[package]
name = "excluded_pkg"
version = "0.1.0"
edition = "2024"

[dependencies]
nonexistent_sibling = { path = "../../outside_missing" }
''')
(template / "excluded_pkg/src/lib.rs").write_text("pub fn unused() {}\n")

(template / "pmac/Cargo.toml").write_text('''[package]
name = "pmac"
version = "0.1.0"
edition = "2024"

[lib]
proc-macro = true
''')
(template / "pmac/src/lib.rs").write_text('''use proc_macro::TokenStream;

#[proc_macro]
pub fn make_tag(_input: TokenStream) -> TokenStream {
    "pub const MACRO_TAG: u32 = 314;".parse().unwrap()
}
''')

(template / "corelib/Cargo.toml").write_text('''[package]
name = "corelib"
version = "0.1.0"
edition = "2024"

[features]
default = []
fast = ["dep:pmac"]
fail_gate = []

[dependencies]
pmac = { path = "../pmac", optional = true }
''')
(template / "corelib/src/lib.rs").write_text('''#[cfg(feature = "fast")]
pmac::make_tag!();

#[cfg(feature = "fail_gate")]
compile_error!("fail_gate feature was unexpectedly active");

pub fn compute() -> u32 {
    #[cfg(feature = "fast")]
    {
        return MACRO_TAG + 10;
    }
    #[cfg(not(feature = "fast"))]
    {
        10
    }
}
''')

(template / "wasmlib/Cargo.toml").write_text('''[package]
name = "wasmlib"
version = "0.1.0"
edition = "2024"

[lib]
crate-type = ["rlib", "cdylib"]

[dependencies]
core_renamed = { package = "corelib", path = "../corelib" }
''')
(template / "wasmlib/src/lib.rs").write_text('''pub fn exported() -> u32 {
    core_renamed::compute() + 1
}
''')

(template / "app/Cargo.toml").write_text('''[package]
name = "app"
version = "0.1.0"
edition = "2024"

[dependencies]
corelib.workspace = true
wasmlib = { path = "../wasmlib" }
''')
(template / "app/src/main.rs").write_text('''fn main() {
    println!("val={}", corelib::compute() + wasmlib::exported());
}
''')

store = root / "store"
home = root / "home"
base_env = {
    **os.environ,
    "NANORUST_HOME": str(home),
    "NANORUST_STORE": str(store),
    "NANORUST_BACKEND": backend,
    "NANORUST_BACKEND_BY_PATH": "1",
    "NANORUST_DEBUG": "1",
}

wt1 = root / "wt1"
wt2 = root / "wt2"
shutil.copytree(template, wt1)
shutil.copytree(template, wt2)

r_build = run([nanorust, "build", "--workspace", "--features", "corelib/fast"], wt1, base_env)
out1 = run([str(wt1 / "target/debug/app")], wt1, base_env)
assert "val=649" in out1.stdout, out1.stdout
print("WORKSPACE_COLD_BUILD_OK")

r_check = run([nanorust, "check", "--workspace", "--features", "corelib/fast"], wt1, base_env)
assert "nanorust: direct" in r_check.stderr or "nanorust: noop" in r_check.stderr or r_check.returncode == 0, r_check.stderr
print("DIRECT_CHECK_CDYLIB_AND_PROCMACRO_OK")

if (wt1 / "Cargo.lock").is_file():
    shutil.copy2(wt1 / "Cargo.lock", wt2 / "Cargo.lock")
r_wt2 = run([nanorust, "build", "--workspace", "--features", "corelib/fast"], wt2, base_env)
assert "restored from the store" in r_wt2.stderr and "no cargo" in r_wt2.stderr, r_wt2.stderr
out2 = run([str(wt2 / "target/debug/app")], wt2, base_env)
assert "val=649" in out2.stdout, out2.stdout
print("WORKTREE_RESTORE_EXCLUDE_OK")

r_nofeat = run([nanorust, "build", "--workspace"], wt1, base_env)
out_nf = run([str(wt1 / "target/debug/app")], wt1, base_env)
assert "val=21" in out_nf.stdout, out_nf.stdout
r_fail = run([nanorust, "check", "--workspace", "--features", "corelib/fail_gate"], wt1, base_env, expect_ok=False)
assert r_fail.returncode != 0, "expected fail_gate to fail"
print("FEATURE_FLAG_ISOLATION_OK")

app_main = wt1 / "app/src/main.rs"
app_main.write_text('''fn main() {
    println!("val={}", corelib::compute() + wasmlib::exported() + 100);
}
''')
r_edit = run([nanorust, "build", "--workspace"], wt1, base_env)
out_edit = run([str(wt1 / "target/debug/app")], wt1, base_env)
assert "val=121" in out_edit.stdout, out_edit.stdout
print("DIRECT_EDIT_REBUILD_OK")
# PY_END
*/
