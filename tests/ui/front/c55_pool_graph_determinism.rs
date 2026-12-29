// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust "%t.dir" | %FileCheck "%s"

// CHECK: POOL_GRAPH_DET_T1_T2_T4_OK
// CHECK: LAZY_BIN_NO_NRX_DET_OK

/*
# PY_START
import hashlib
import os
from pathlib import Path
import subprocess
import sys

nanorust = Path(sys.argv[2]).resolve()
nanorust_front = nanorust.parent / "nanorust-front"
assert nanorust_front.is_file(), f"missing {nanorust_front}"
root = Path(sys.argv[3]).resolve()
home = os.environ.get("HOME", "")

ws = root / "ws"
members = ["leaf_a", "leaf_b", "mid_a", "mid_b", "top_lib", "app_bin"]
for m in members:
    (ws / m / "src").mkdir(parents=True, exist_ok=True)

(ws / "Cargo.toml").write_text(
    '[workspace]\n'
    'resolver = "2"\n'
    'members = ["leaf_a", "leaf_b", "mid_a", "mid_b", "top_lib", "app_bin"]\n'
)

def make_funcs(prefix, count):
    lines = []
    for i in range(count):
        if i == 0:
            lines.append(f"pub fn {prefix}_f0(x: u64) -> u64 {{ x.wrapping_mul(6364136223846793005).wrapping_add(1) }}")
        else:
            lines.append(
                f"pub fn {prefix}_f{i}(x: u64) -> u64 {{ "
                f"let a = {prefix}_f{i-1}(x ^ {i}u64); "
                f"let mut s = a; "
                f"for k in 0u64..4 {{ s = s.wrapping_add(a.rotate_left(((k + {i % 7}) & 31) as u32)); }} "
                f"s }}"
            )
    return "\n".join(lines) + "\n"

(ws / "leaf_a" / "Cargo.toml").write_text('[package]\nname = "leaf_a"\nversion = "0.1.0"\nedition = "2024"\n')
(ws / "leaf_a" / "src" / "m1.rs").write_text(make_funcs("la1", 24))
(ws / "leaf_a" / "src" / "m2.rs").write_text(make_funcs("la2", 24))
(ws / "leaf_a" / "src" / "m3.rs").write_text(make_funcs("la3", 24))
(ws / "leaf_a" / "src" / "m4.rs").write_text(make_funcs("la4", 24))
(ws / "leaf_a" / "src" / "lib.rs").write_text(
    "pub mod m1;\npub mod m2;\npub mod m3;\npub mod m4;\n"
    "pub fn run(x: u64) -> u64 { m1::la1_f23(x) ^ m2::la2_f23(x) ^ m3::la3_f23(x) ^ m4::la4_f23(x) }\n"
)

(ws / "leaf_b" / "Cargo.toml").write_text('[package]\nname = "leaf_b"\nversion = "0.1.0"\nedition = "2024"\n')
(ws / "leaf_b" / "src" / "m1.rs").write_text(make_funcs("lb1", 24))
(ws / "leaf_b" / "src" / "m2.rs").write_text(make_funcs("lb2", 24))
(ws / "leaf_b" / "src" / "m3.rs").write_text(make_funcs("lb3", 24))
(ws / "leaf_b" / "src" / "m4.rs").write_text(make_funcs("lb4", 24))
(ws / "leaf_b" / "src" / "lib.rs").write_text(
    "pub mod m1;\npub mod m2;\npub mod m3;\npub mod m4;\n"
    "pub fn run(x: u64) -> u64 { m1::lb1_f23(x).wrapping_add(m2::lb2_f23(x)) ^ m3::lb3_f23(x) ^ m4::lb4_f23(x) }\n"
)

(ws / "mid_a" / "Cargo.toml").write_text(
    '[package]\nname = "mid_a"\nversion = "0.1.0"\nedition = "2024"\n'
    '[dependencies]\nleaf_a = { path = "../leaf_a" }\nleaf_b = { path = "../leaf_b" }\n'
)
(ws / "mid_a" / "src" / "lib.rs").write_text(
    make_funcs("ma", 32)
    + "pub fn combine(x: u64) -> u64 { ma_f31(leaf_a::run(x) ^ leaf_b::run(x.wrapping_add(3))) }\n"
)

(ws / "mid_b" / "Cargo.toml").write_text(
    '[package]\nname = "mid_b"\nversion = "0.1.0"\nedition = "2024"\n'
    '[dependencies]\nleaf_a = { path = "../leaf_a" }\nleaf_b = { path = "../leaf_b" }\n'
)
(ws / "mid_b" / "src" / "lib.rs").write_text(
    make_funcs("mb", 32)
    + "pub fn combine(x: u64) -> u64 { mb_f31(leaf_a::run(x.wrapping_add(7)).wrapping_add(leaf_b::run(x))) }\n"
)

(ws / "top_lib" / "Cargo.toml").write_text(
    '[package]\nname = "top_lib"\nversion = "0.1.0"\nedition = "2024"\n'
    '[dependencies]\nmid_a = { path = "../mid_a" }\nmid_b = { path = "../mid_b" }\n'
)
(ws / "top_lib" / "src" / "lib.rs").write_text(
    make_funcs("tl", 32)
    + "pub fn entry_val(x: u64) -> u64 { tl_f31(mid_a::combine(x) ^ mid_b::combine(x ^ 0x55)) }\n"
)

(ws / "app_bin" / "Cargo.toml").write_text(
    '[package]\nname = "app_bin"\nversion = "0.1.0"\nedition = "2024"\n'
    '[dependencies]\ntop_lib = { path = "../top_lib" }\n'
)
(ws / "app_bin" / "src" / "main.rs").write_text(
    "fn main() { let v = top_lib::entry_val(42); if v == 0 { std::process::exit(1); } }\n"
)

def digest_dir(d: Path) -> dict[str, str]:
    out = {}
    for p in sorted(d.iterdir()):
        if p.is_file():
            out[p.name] = hashlib.sha256(p.read_bytes()).hexdigest()
    return out

env = {"HOME": home, "PATH": "/usr/bin:/bin"}
digests = {}
for jobs in (1, 2, 4):
    out_dir = root / f"graph_j{jobs}"
    r = subprocess.run(
        [str(nanorust_front), "compile-graph", str(ws), "--jobs", str(jobs), "--emit-dir", str(out_dir)],
        env=env,
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, f"compile-graph j={jobs} failed:\n{r.stdout}\n{r.stderr}"
    digests[jobs] = digest_dir(out_dir)
    assert len(digests[jobs]) == 12, f"expected 12 files (6 rlib + 6 nrx), got {len(digests[jobs])}: {sorted(digests[jobs])}"

assert digests[1] == digests[2], f"T=1 != T=2 mismatch: {digests[1]} vs {digests[2]}"
assert digests[1] == digests[4], f"T=1 != T=4 mismatch: {digests[1]} vs {digests[4]}"
print("POOL_GRAPH_DET_T1_T2_T4_OK")

lazy_digests = {}
for jobs in (1, 2, 4):
    out_dir = root / f"lazy_j{jobs}"
    r = subprocess.run(
        [
            str(nanorust_front),
            "compile-graph",
            str(ws),
            "--bin",
            "app_bin",
            "--lazy",
            "--emit-obj",
            "--jobs",
            str(jobs),
            "--emit-dir",
            str(out_dir),
        ],
        env=env,
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, f"lazy compile-graph j={jobs} failed:\n{r.stdout}\n{r.stderr}"
    lazy_digests[jobs] = digest_dir(out_dir)
    assert "app_bin.o" in lazy_digests[jobs], f"missing app_bin.o: {lazy_digests[jobs]}"

assert lazy_digests[1] == lazy_digests[2], f"lazy T=1 != T=2: {lazy_digests[1]} vs {lazy_digests[2]}"
assert lazy_digests[1] == lazy_digests[4], f"lazy T=1 != T=4: {lazy_digests[1]} vs {lazy_digests[4]}"
print("LAZY_BIN_NO_NRX_DET_OK")
# PY_END
*/
