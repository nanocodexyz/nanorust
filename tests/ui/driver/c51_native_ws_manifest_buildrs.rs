// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: WORKSPACE_DOTTED_PATCH_FEATURES_OK
// CHECK: NATIVE_BUILDRS_OUTDIR_CFG_ENV_OK
// CHECK: NATIVE_RELEASE_O3_OK

/*
# PY_START
import os
import shutil
import subprocess
import sys
from pathlib import Path

nanorust = sys.argv[2]
root = Path(sys.argv[3])

def find_sysroot_home():
    if os.environ.get("NANORUST_HOME"):
        cand = Path(os.environ["NANORUST_HOME"]) / "sysroot-export"
        if cand.is_dir() and any(cand.iterdir()):
            return os.environ["NANORUST_HOME"]
    base = os.environ.get("HOME")
    if base:
        for rel in (".nanorust", ".cache/nanorust"):
            cand = Path(base) / rel / "sysroot-export"
            if cand.is_dir() and any(cand.iterdir()):
                return str(Path(base) / rel)
    boot_home = root / "boot_home"
    boot_ws = root / "boot_ws"
    (boot_ws / "src").mkdir(parents=True, exist_ok=True)
    (boot_ws / "Cargo.toml").write_text('[package]\nname = "boot"\nversion = "0.1.0"\nedition = "2024"\n')
    (boot_ws / "src/lib.rs").write_text("pub fn ok() -> i32 { 1 }\n")
    benv = os.environ.copy()
    benv["NANORUST_HOME"] = str(boot_home)
    benv["NANORUST_COLD_FRONT"] = "1"
    subprocess.run([nanorust, "build"], cwd=boot_ws, env=benv, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return str(boot_home)

nr_home = find_sysroot_home()
sysroot_dir = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()

clean_bin = root / "empty_bin"
clean_bin.mkdir(parents=True, exist_ok=True)
sh_path = shutil.which("sh")
if sh_path:
    os.symlink(sh_path, clean_bin / "sh")

cargo_home = root / "cargo_home"
reg_root = cargo_home / "registry" / "src" / "index.crates.io-mock"
for name, ver, body in [
    ("patched-ext", "0.1.0", "pub fn val() -> i32 { 10 }\n"),
    ("reg-ext", "0.3.2", "pub fn add_two(x: i32) -> i32 { x + 2 }\n"),
]:
    d = reg_root / f"{name}-{ver}"
    (d / "src").mkdir(parents=True, exist_ok=True)
    (d / "Cargo.toml").write_text(f'[package]\nname = "{name}"\nversion = "{ver}"\nedition = "2024"\n')
    (d / "src/lib.rs").write_text(body)

ws = root / "ws"
for d in [
    "crates/btool/src",
    "crates/opt-extra/src",
    "crates/alpha/src",
    "crates/beta/src",
    "crates/app/src",
    "patches/patched-ext/src",
    "nested/crates/leaf/src",
    "nested/crates/wrap/src",
]:
    (ws / d).mkdir(parents=True, exist_ok=True)

(ws / "Cargo.toml").write_text(
    '[workspace]\n'
    'members = [\n'
    '    "crates/btool",\n'
    '    "crates/opt-extra",\n'
    '    "crates/alpha",\n'
    '    "crates/beta",\n'
    '    "crates/app",\n'
    ']\n'
    'exclude = ["patches", "nested"]\n\n'
    '[workspace.package]\n'
    'version = "0.5.0"\n'
    'edition = "2024"\n\n'
    '[workspace.dependencies]\n'
    'btool = { path = "crates/btool" }\n'
    'opt-extra = { path = "crates/opt-extra", default-features = false }\n'
    'alpha = { path = "crates/alpha", default-features = false, features = ["base"] }\n'
    'beta = { path = "crates/beta" }\n'
    'nested-wrap = { package = "nested-wrap-pkg", path = "nested/crates/wrap" }\n'
    'patched-ext = "0.1.0"\n'
    'reg-ext = "0.3"\n\n'
    '[patch.crates-io]\n'
    'patched-ext = { path = "patches/patched-ext" }\n'
)

(ws / "Cargo.lock").write_text(
    'version = 4\n\n'
    '[[package]]\nname = "reg-ext"\nversion = "0.3.2"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\n'
)

(ws / "patches/patched-ext/Cargo.toml").write_text(
    '[package]\nname = "patched-ext"\nversion = "0.1.0"\nedition = "2024"\n'
)
(ws / "patches/patched-ext/src/lib.rs").write_text(
    'pub fn val() -> i32 { 700 }\n'
)

(ws / "nested/Cargo.toml").write_text(
    '[workspace]\nmembers = ["crates/*"]\n\n'
    '[workspace.package]\nversion = "0.2.0"\nedition = "2024"\n\n'
    '[workspace.dependencies]\n'
    'nested-leaf = { path = "crates/leaf" }\n'
)
(ws / "nested/crates/leaf/Cargo.toml").write_text(
    '[package]\nname = "nested-leaf"\nversion.workspace = true\nedition.workspace = true\n'
)
(ws / "nested/crates/leaf/src/lib.rs").write_text(
    'pub fn leaf_num() -> i32 { 11 }\n'
)
(ws / "nested/crates/wrap/Cargo.toml").write_text(
    '[package]\nname = "nested-wrap-pkg"\nversion.workspace = true\nedition.workspace = true\n\n'
    '[lib]\nname = "nested_wrap"\n\n'
    '[dependencies]\nnested-leaf.workspace = true\n'
)
(ws / "nested/crates/wrap/src/lib.rs").write_text(
    'pub fn wrap_num() -> i32 { nested_leaf::leaf_num() + 3 }\n'
)

(ws / "crates/btool/Cargo.toml").write_text(
    '[package]\nname = "btool"\nversion.workspace = true\nedition.workspace = true\n'
)
(ws / "crates/btool/src/lib.rs").write_text(
    'pub fn magic_const() -> i32 { 42 }\n'
)

(ws / "crates/opt-extra/Cargo.toml").write_text(
    '[package]\nname = "opt-extra"\nversion.workspace = true\nedition.workspace = true\n\n'
    '[features]\ndefault = ["bonus"]\nbonus = []\n'
)
(ws / "crates/opt-extra/src/lib.rs").write_text(
    'pub fn extra_val() -> i32 {\n'
    '    #[cfg(feature = "bonus")]\n'
    '    {\n'
    '        return 50;\n'
    '    }\n'
    '    #[cfg(not(feature = "bonus"))]\n'
    '    {\n'
    '        5\n'
    '    }\n'
    '}\n'
)

(ws / "crates/alpha/Cargo.toml").write_text(
    '[package]\nname = "alpha"\nversion.workspace = true\nedition.workspace = true\n\n'
    '[features]\n'
    'base = []\n'
    'use_opt = ["dep:opt-extra"]\n'
    'weak_bonus = ["opt-extra?/bonus"]\n\n'
    '[dependencies]\n'
    'opt-extra.workspace = true\n'
    'opt-extra.optional = true\n'
    'patched-ext.workspace = true\n'
    'reg-ext.workspace = true\n\n'
    '[target.\'cfg(not(any(windows, target_family = "wasm")))\'.dependencies]\n'
    'nested-wrap.workspace = true\n\n'
    '[target.\'cfg(windows)\'.dependencies]\n'
    'nonexistent-win-only = "99.0.0"\n\n'
    '[target.\'cfg(not(any(unix, windows)))\'.dependencies]\n'
    'nonexistent-baremetal = "99.0.0"\n'
)
(ws / "crates/alpha/src/lib.rs").write_text(
    'pub fn total() -> i32 {\n'
    '    let mut sum = patched_ext::val() + reg_ext::add_two(6) + nested_wrap::wrap_num();\n'
    '    #[cfg(feature = "base")]\n'
    '    { sum += 10; }\n'
    '    #[cfg(feature = "opt-extra")]\n'
    '    { sum += 10000; }\n'
    '    #[cfg(feature = "use_opt")]\n'
    '    { sum += opt_extra::extra_val(); }\n'
    '    sum\n'
    '}\n'
)

(ws / "crates/beta/Cargo.toml").write_text(
    '[package]\nname = "beta"\nversion.workspace = true\nedition.workspace = true\n\n'
    '[dependencies]\n'
    'alpha = {\n'
    '    workspace = true,\n'
    '    features = ["weak_bonus"],\n'
    '}\n'
)
(ws / "crates/beta/src/lib.rs").write_text(
    'pub fn from_beta() -> i32 { alpha::total() }\n'
)

(ws / "crates/app/Cargo.toml").write_text(
    '[package]\nname = "ws-app"\nversion.workspace = true\nedition.workspace = true\n\n'
    '[features]\ndefault = ["enable_opt"]\nenable_opt = ["alpha/use_opt"]\n\n'
    '[dependencies]\n'
    'alpha.workspace = true\n'
    'beta.workspace = true\n\n'
    '[build-dependencies]\n'
    'btool.workspace = true\n'
)
(ws / "crates/app/build.rs").write_text(
    'use std::env;\n'
    'use std::fs;\n'
    'use std::path::PathBuf;\n\n'
    'fn main() {\n'
    '    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));\n'
    '    let profile = env::var("PROFILE").expect("PROFILE");\n'
    '    let opt_level = env::var("OPT_LEVEL").expect("OPT_LEVEL");\n'
    '    let target_os = env::var("CARGO_CFG_TARGET_OS").expect("CARGO_CFG_TARGET_OS");\n'
    '    assert_eq!(target_os, "linux");\n'
    '    let m = btool::magic_const();\n'
    '    let code = format!("{m}");\n'
    '    fs::write(out_dir.join("gen.txt"), code).expect("write gen.txt");\n'
    '    println!("cargo:rustc-cfg=ws_bs_flag");\n'
    '    println!("cargo::rustc-cfg=ws_bs_mode=\\"native\\"");\n'
    '    println!("cargo:rustc-env=WS_BS_PROFILE={profile}");\n'
    '    println!("cargo::rustc-env=WS_BS_OPT={opt_level}");\n'
    '}\n'
)
(ws / "crates/app/src/main.rs").write_text(
    'fn main() {\n'
    '    let out_dir = env!("OUT_DIR");\n'
    '    let gen_txt = std::fs::read_to_string(format!("{out_dir}/gen.txt")).expect("read OUT_DIR/gen.txt");\n'
    '    let mut tag = "bad";\n'
    '    #[cfg(all(ws_bs_flag, ws_bs_mode = "native"))]\n'
    '    { tag = "ok"; }\n'
    '    println!("SUM={} GEN={} TAG={} PROF={} OPT={}", beta::from_beta(), gen_txt.trim(), tag, env!("WS_BS_PROFILE"), env!("WS_BS_OPT"));\n'
    '}\n'
)

clean_env = {
    "PATH": str(clean_bin),
    "HOME": str(root / "empty_home"),
    "CARGO_HOME": str(cargo_home),
    "NANORUST_HOME": nr_home,
    "NANORUST_SYSROOT": sysroot_dir,
    "NANORUST_MAX_THREADS": "2",
}

def run(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode != 0:
        raise RuntimeError(f"cmd {cmd} failed ({p.returncode}):\\nSTDOUT:\\n{p.stdout}\\nSTDERR:\\n{p.stderr}")
    return p

# 1. Debug build with default features:
# patched-ext=700, reg-ext=8, nested-wrap=14, base=10, opt-extra(bonus via weak_bonus + use_opt)=50 -> 782
# Notice: dep:opt-extra must NOT activate cfg(feature="opt-extra") (+10000)!
run([nanorust, "build", "--native", "-v", "-j", "2", "--bin", "ws-app"], ws, clean_env)
out_dbg = run([str(ws / "target/debug/ws-app")], ws, {"PATH": "/usr/bin:/bin"}).stdout.strip()
assert out_dbg == "SUM=782 GEN=42 TAG=ok PROF=debug OPT=0", out_dbg

# 2. Debug build with --no-default-features:
# use_opt is off, so weak_bonus ("opt-extra?/bonus") MUST NOT pull in opt-extra!
# 700 + 8 + 14 + 10 = 732
run([nanorust, "build", "--native", "-j", "2", "--no-default-features", "--bin", "ws-app"], ws, clean_env)
out_nd = run([str(ws / "target/debug/ws-app")], ws, {"PATH": "/usr/bin:/bin"}).stdout.strip()
assert out_nd == "SUM=732 GEN=42 TAG=ok PROF=debug OPT=0", out_nd
print("WORKSPACE_DOTTED_PATCH_FEATURES_OK")
print("NATIVE_BUILDRS_OUTDIR_CFG_ENV_OK")

# 3. Release (-O3) native build with zero rustc and zero LLVM:
run([nanorust, "build", "--native", "--release", "-v", "-j", "2", "--bin", "ws-app"], ws, clean_env)
out_rel = run([str(ws / "target/release/ws-app")], ws, {"PATH": "/usr/bin:/bin"}).stdout.strip()
assert out_rel == "SUM=782 GEN=42 TAG=ok PROF=release OPT=3", out_rel
print("NATIVE_RELEASE_O3_OK")
# PY_END
*/
