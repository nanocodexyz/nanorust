// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: BUILDRS_FEATURE_AND_LINKS_META_OK
// CHECK: MULTICRATE_TOPO_BUILDDEP_ALIAS_OK
// CHECK: PROCMACRO_HELPER_SKIPPED_OK

/*
# PY_START
import os
import subprocess
import sys
from pathlib import Path

nanorust = sys.argv[2]
root = Path(sys.argv[3])
orig_home = os.environ.get("HOME", "")

def find_sysroot_home():
    if os.environ.get("NANORUST_HOME"):
        cand = Path(os.environ["NANORUST_HOME"]) / "sysroot-export"
        if cand.is_dir() and any(cand.iterdir()):
            return os.environ["NANORUST_HOME"]
    if orig_home:
        for rel in (".nanorust", ".cache/nanorust"):
            cand = Path(orig_home) / rel / "sysroot-export"
            if cand.is_dir() and any(cand.iterdir()):
                return str(Path(orig_home) / rel)
    return str(Path(orig_home) / ".nanorust")

nr_home = find_sysroot_home()
ws = root / "ws"
for d in [
    "crates/sys-pkg/src",
    "crates/math-pkg/src",
    "crates/btool-pkg/src",
    "crates/sys-lib/src",
    "crates/mid-lib/src",
    "crates/pm-helper/src",
    "crates/fake-derive/src",
    "crates/app/src",
]:
    (ws / d).mkdir(parents=True, exist_ok=True)

# Deliberately list sys-pkg before math-pkg so nid(sys_pkg) < nid(math_pkg)
# when btool-pkg pulls both in as transitive build-dependencies of app/build.rs.
(ws / "Cargo.toml").write_text(
    '[workspace]\n'
    'resolver = "2"\n'
    'members = [\n'
    '    "crates/sys-pkg",\n'
    '    "crates/btool-pkg",\n'
    '    "crates/math-pkg",\n'
    '    "crates/sys-lib",\n'
    '    "crates/mid-lib",\n'
    '    "crates/pm-helper",\n'
    '    "crates/fake-derive",\n'
    '    "crates/app",\n'
    ']\n'
)

# 1. Renamed transitive build-dep & runtime-dep chain: btool-pkg -> sys-pkg -> (my-math => math-pkg[real_math])
(ws / "crates/math-pkg/Cargo.toml").write_text(
    '[package]\nname = "math-pkg"\nversion = "0.1.0"\nedition = "2024"\n\n'
    '[lib]\nname = "real_math"\n'
)
(ws / "crates/math-pkg/build.rs").write_text(
    'fn main() {\n'
    '    println!("cargo:rustc-cfg=math_ready");\n'
    '}\n'
)
(ws / "crates/math-pkg/src/lib.rs").write_text(
    '#[cfg(math_ready)]\n'
    'pub fn add_mul(a: i32, b: i32) -> i32 { a * 3 + b }\n'
)

(ws / "crates/sys-pkg/Cargo.toml").write_text(
    '[package]\nname = "sys-pkg"\nversion = "0.1.0"\nedition = "2024"\n\n'
    '[dependencies]\n'
    'my-math = { package = "math-pkg", path = "../math-pkg" }\n'
)
(ws / "crates/sys-pkg/build.rs").write_text(
    'fn main() {\n'
    '    println!("cargo:rustc-cfg=sys_ready");\n'
    '}\n'
)
(ws / "crates/sys-pkg/src/lib.rs").write_text(
    '#[cfg(sys_ready)]\n'
    'pub fn calc(x: i32) -> i32 { my_math::add_mul(x, 7) }\n'
)

(ws / "crates/btool-pkg/Cargo.toml").write_text(
    '[package]\nname = "btool-pkg"\nversion = "0.1.0"\nedition = "2024"\n\n'
    '[dependencies]\n'
    'sys-pkg = { path = "../sys-pkg" }\n'
)
(ws / "crates/btool-pkg/src/lib.rs").write_text(
    'pub fn compute() -> i32 { sys_pkg::calc(5) }\n'
)

# 2. Transitive feature cfg + CARGO_FEATURE_* + links -> DEP_<LINKS>_* metadata to build.rs
(ws / "crates/sys-lib/Cargo.toml").write_text(
    '[package]\nname = "sys-lib"\nversion = "0.1.0"\nedition = "2024"\nlinks = "demo_sys_1_0"\n'
)
(ws / "crates/sys-lib/build.rs").write_text(
    'fn main() {\n'
    '    assert_eq!(std::env::var("CARGO_MANIFEST_LINKS").as_deref(), Ok("demo_sys_1_0"));\n'
    '    println!("cargo:include=/mock/demo/inc");\n'
    '    println!("cargo::metadata=ver=42");\n'
    '}\n'
)
(ws / "crates/sys-lib/src/lib.rs").write_text(
    'pub fn sys_tag() -> i32 { 100 }\n'
)

(ws / "crates/mid-lib/Cargo.toml").write_text(
    '[package]\nname = "mid-lib"\nversion = "0.1.0"\nedition = "2024"\n\n'
    '[features]\n'
    'default = ["sys-lib"]\n'
    'fips = []\n'
    'non-fips = ["sys-lib"]\n\n'
    '[dependencies]\n'
    'sys-lib = { path = "../sys-lib", optional = true, default-features = false }\n'
)
(ws / "crates/mid-lib/build.rs").write_text(
    'use std::env;\n'
    'fn main() {\n'
    '    let chosen = if cfg!(feature = "fips") {\n'
    '        "fips"\n'
    '    } else if cfg!(feature = "sys-lib") {\n'
    '        "sys-lib"\n'
    '    } else {\n'
    '        panic!("one of the following features must be specified: sys-lib, non-fips, or fips");\n'
    '    };\n'
    '    assert_eq!(chosen, "sys-lib");\n'
    '    assert_eq!(env::var("CARGO_FEATURE_SYS_LIB").as_deref(), Ok("1"));\n'
    '    assert_eq!(env::var("CARGO_FEATURE_NON_FIPS").as_deref(), Ok("1"));\n'
    '    let inc = env::var("DEP_DEMO_SYS_1_0_INCLUDE").expect("DEP_DEMO_SYS_1_0_INCLUDE");\n'
    '    assert_eq!(inc, "/mock/demo/inc");\n'
    '    let ver = env::var("DEP_DEMO_SYS_1_0_VER").expect("DEP_DEMO_SYS_1_0_VER");\n'
    '    assert_eq!(ver, "42");\n'
    '    println!("cargo:rustc-cfg=mid_bs_ok");\n'
    '    println!("cargo:rustc-env=MID_META_VER={ver}");\n'
    '}\n'
)
(ws / "crates/mid-lib/src/lib.rs").write_text(
    '#[cfg(mid_bs_ok)]\n'
    'pub fn mid_val() -> i32 {\n'
    '    let v: i32 = env!("MID_META_VER").parse().unwrap();\n'
    '    sys_lib::sys_tag() + v\n'
    '}\n'
)

# 3. Proc-macro crate + proc-macro-only helper crate (must NEVER be compiled or have build.rs run!)
(ws / "crates/pm-helper/Cargo.toml").write_text(
    '[package]\nname = "pm-helper"\nversion = "0.1.0"\nedition = "2024"\n'
)
(ws / "crates/pm-helper/build.rs").write_text(
    'fn main() { panic!("pm-helper build.rs must never run!"); }\n'
)
(ws / "crates/pm-helper/src/lib.rs").write_text(
    'compile_error!("pm-helper must never be compiled!");\n'
)

(ws / "crates/fake-derive/Cargo.toml").write_text(
    '[package]\nname = "fake-derive"\nversion = "0.1.0"\nedition = "2024"\n\n'
    '[lib]\nproc-macro = true\n\n'
    '[dependencies]\n'
    'pm-helper = { path = "../pm-helper" }\n'
)
(ws / "crates/fake-derive/src/lib.rs").write_text(
    'compile_error!("fake-derive must never be compiled!");\n'
)

# 4. Root application combining all three
(ws / "crates/app/Cargo.toml").write_text(
    '[package]\nname = "c54-app"\nversion = "0.1.0"\nedition = "2024"\n\n'
    '[dependencies]\n'
    'mid-lib = { path = "../mid-lib", default-features = false, features = ["non-fips"] }\n'
    'sys-alias = { package = "sys-pkg", path = "../sys-pkg" }\n'
    'fake-derive = { path = "../fake-derive" }\n\n'
    '[build-dependencies]\n'
    'btool-alias = { package = "btool-pkg", path = "../btool-pkg" }\n'
)
(ws / "crates/app/build.rs").write_text(
    'fn main() {\n'
    '    let v = btool_alias::compute();\n'
    '    println!("cargo:rustc-env=APP_BTOOL_VAL={v}");\n'
    '}\n'
)
(ws / "crates/app/src/main.rs").write_text(
    'fn main() {\n'
    '    let mid = mid_lib::mid_val();\n'
    '    let sys = sys_alias::calc(10);\n'
    '    let btool = env!("APP_BTOOL_VAL");\n'
    '    println!("MID={mid} SYS={sys} BTOOL={btool}");\n'
    '}\n'
)

clean_env = {
    "PATH": "/usr/bin:/bin",
    "HOME": orig_home,
    "NANORUST_HOME": nr_home,
    "NANORUST_STORE": str(root / "store"),
    "NANORUST_MAX_THREADS": "2",
}

r = subprocess.run(
    [nanorust, "build", "-v", "-j", "2", "--manifest-path", str(ws / "Cargo.toml"), "-p", "c54-app"],
    env=clean_env,
    text=True,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
)
assert r.returncode == 0, f"build failed ({r.returncode}):\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
assert "1 proc-macros" in r.stderr, f"expected 1 proc-macros in stderr:\n{r.stderr}"
assert "pm_helper" not in r.stderr and "pm-helper" not in r.stderr, f"pm-helper should be skipped:\n{r.stderr}"

out = subprocess.check_output([str(ws / "target/debug/c54-app")], env={"PATH": "/usr/bin:/bin"}, text=True).strip()
assert out == "MID=142 SYS=37 BTOOL=22", f"unexpected output: {out}"
print("BUILDRS_FEATURE_AND_LINKS_META_OK")
print("MULTICRATE_TOPO_BUILDDEP_ALIAS_OK")
print("PROCMACRO_HELPER_SKIPPED_OK")
# PY_END
*/
