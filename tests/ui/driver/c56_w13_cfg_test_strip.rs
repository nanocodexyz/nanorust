// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -I -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: LIB_BUILD_IGNORES_CFG_TEST_OK
// CHECK: TEST_MODULE_NEVER_LOWERED_OK
// CHECK: LIVE_CODE_LOWERED_OK
// CHECK: TEST_ACTION_STILL_RUNS_CFG_TEST_OK

#if 0
# PY_START
import os
import subprocess
import sys
from pathlib import Path

nanorust = Path(sys.argv[2]).resolve()
root = Path(sys.argv[3]).resolve()
home = os.environ.get("HOME", "")
env = {"HOME": home, "PATH": "/usr/bin:/bin"}
for key in ("NANORUST_HOME", "NANORUST_SYSROOT"):
    if os.environ.get(key):
        env[key] = os.environ[key]


def run(cmd, cwd, store):
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env={**env, "NANORUST_STORE": str(store)},
        capture_output=True,
        text=True,
    )


lib = root / "lib_ws"
(lib / "src").mkdir(parents=True)
(lib / "Cargo.toml").write_text(
    '[package]\n'
    'name = "cfgprobe"\n'
    'version = "0.1.0"\n'
    'edition = "2024"\n'
    '\n'
    '[lib]\n'
    'test = false\n'
)
(lib / "src" / "lib.rs").write_text(
    'mod host;\n'
    '\n'
    'pub use host::{Registry, live_total};\n'
    '\n'
    'pub fn live_entry() -> u32 {\n'
    '    live_total(&Registry::with_len(3))\n'
    '}\n'
    '\n'
    '#[cfg(test)]\n'
    'use missing_dep_alpha::Alpha;\n'
    '\n'
    '#[cfg(test)]\n'
    'fn cfg_test_only_helper() -> u32 {\n'
    '    missing_dep_alpha::unknown_fn() + 1\n'
    '}\n'
    '\n'
    '#[cfg(all(test, unix))]\n'
    'mod inline_tests {\n'
    '    use super::*;\n'
    '    use missing_dep_beta::Beta;\n'
    '\n'
    '    #[test]\n'
    '    fn cfg_test_only_inline_case() {\n'
    '        let beta: Beta = Beta::default();\n'
    '        assert_eq!(cfg_test_only_helper(), beta.value());\n'
    '    }\n'
    '}\n'
)
(lib / "src" / "host.rs").write_text(
    'pub struct Registry {\n'
    '    entries: Vec<u32>,\n'
    '}\n'
    '\n'
    'impl Registry {\n'
    '    pub fn with_len(len: u32) -> Registry {\n'
    '        Registry {\n'
    '            entries: (0..len).collect(),\n'
    '        }\n'
    '    }\n'
    '}\n'
    '\n'
    'pub fn live_total(registry: &Registry) -> u32 {\n'
    '    registry.entries.iter().sum()\n'
    '}\n'
    '\n'
    '#[cfg(test)]\n'
    'mod tests {\n'
    '    use super::*;\n'
    '    use missing_dep_gamma::Gamma;\n'
    '    use std::sync::Arc;\n'
    '\n'
    '    fn cfg_test_only_poll() -> Arc<Gamma> {\n'
    '        Arc::new(Gamma::from_registry(&Registry::with_len(1)))\n'
    '    }\n'
    '\n'
    '    #[test]\n'
    '    fn cfg_test_only_host_case() {\n'
    '        let gamma = cfg_test_only_poll();\n'
    '        assert_eq!(live_total(&Registry::with_len(2)), gamma.total(), "total={}", 1);\n'
    '        let collected: Vec<u32> = gamma.items().iter().cloned().collect();\n'
    '        assert!(collected.is_empty());\n'
    '    }\n'
    '}\n'
)

r = run([str(nanorust), "build", "--lib"], lib, root / "store_lib")
if r.returncode != 0 or "error" in (r.stdout + r.stderr).lower():
    raise AssertionError(f"lib build failed ({r.returncode}):\n{r.stdout}\n{r.stderr}")
print("LIB_BUILD_IGNORES_CFG_TEST_OK")

cache = lib / "target" / "native" / "debug" / "cache"
objs = sorted(cache.glob("*.o"))
rlibs = sorted(cache.glob("*.rlib"))
assert objs and rlibs, f"missing artifacts in {cache}"
for artifact in objs + rlibs:
    data = artifact.read_bytes()
    for marker in (b"cfg_test_only", b"missing_dep", b"inline_tests"):
        assert marker not in data, f"{marker!r} lowered into {artifact.name}"
print("TEST_MODULE_NEVER_LOWERED_OK")

for artifact in objs + rlibs:
    data = artifact.read_bytes()
    assert b"live_total" in data, f"live_total missing from {artifact.name}"
    assert b"live_entry" in data, f"live_entry missing from {artifact.name}"
print("LIVE_CODE_LOWERED_OK")

run_ws = root / "run_ws"
(run_ws / "src").mkdir(parents=True)
(run_ws / "Cargo.toml").write_text(
    '[package]\n'
    'name = "cfgrun"\n'
    'version = "0.1.0"\n'
    'edition = "2024"\n'
)
(run_ws / "src" / "lib.rs").write_text(
    'pub fn add(a: u32, b: u32) -> u32 {\n'
    '    a + b\n'
    '}\n'
    '\n'
    '#[cfg(test)]\n'
    'mod tests {\n'
    '    use super::*;\n'
    '\n'
    '    #[test]\n'
    '    fn cfg_test_only_runs_under_test() {\n'
    '        assert_eq!(add(2, 3), 5);\n'
    '    }\n'
    '}\n'
)
r = run([str(nanorust), "test"], run_ws, root / "store_run")
assert r.returncode == 0, f"test action failed ({r.returncode}):\n{r.stdout}\n{r.stderr}"
assert "tests::cfg_test_only_runs_under_test ... ok" in r.stdout, r.stdout
assert "1 passed; 0 failed" in r.stdout, r.stdout
print("TEST_ACTION_STILL_RUNS_CFG_TEST_OK")

# PY_END
#endif
