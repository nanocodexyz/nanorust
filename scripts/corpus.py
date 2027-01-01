#!/usr/bin/env python3

import argparse
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import tomllib
from typing import Optional

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_REPOS_DIR = Path.home() / "pyramid-workspace" / "repos"
DEFAULT_CORPUS_DIR = Path.home() / "pyramid-workspace" / "corpus"
LOCAL_CARGO = Path("/opt/hand-tools/.cargo/bin/cargo")


@dataclass
class CorpusTarget:
    tier: int
    group: str
    name: str
    kind: str
    build_args: list[str]
    bin_name: Optional[str] = None
    smoke_args: Optional[list[str]] = None
    cargo_args: Optional[list[str]] = None
    crate_ver: Optional[str] = None
    lock_repo: Optional[str] = None


@dataclass
class ResultRow:
    tier: int
    group: str
    name: str
    status: str
    nr_cold_ms: Optional[float]
    nr_warm_ms: Optional[float]
    cargo_dbg_ms: Optional[float]
    cargo_rel_ms: Optional[float]
    speedup_dbg: Optional[float]
    speedup_rel: Optional[float]
    smoke_status: str
    detail: str


OSS_REPOS = {
    "ripgrep": ("https://github.com/BurntSushi/ripgrep.git", "496a9db"),
    "fd": ("https://github.com/sharkdp/fd.git", "5affead"),
    "hyperfine": ("https://github.com/sharkdp/hyperfine.git", "c516152"),
    "just": ("https://github.com/casey/just.git", "5498402"),
    "zoxide": ("https://github.com/ajeetdsouza/zoxide.git", "155acd3"),
    "tokei": ("https://github.com/XAMPPRocky/tokei.git", "c14f744"),
}

TIER3_CRATES = [
    "libc", "bitflags", "cfg-if", "once_cell", "log", "itoa", "ryu", "memchr",
    "hex", "base64", "bytes", "smallvec", "ahash", "hashbrown", "anyhow", "thiserror",
    "serde", "serde_json", "toml", "bincode", "url", "uuid", "chrono",
    "rand", "getrandom", "sha2", "blake3", "parking_lot", "crossbeam-channel", "rayon",
    "regex", "clap", "tracing", "tokio", "futures", "mio", "hyper", "axum", "reqwest",
    "rusqlite", "syn", "proc-macro2", "quote", "alloy-primitives", "k256",
]


def identify_repo(path: Path) -> Optional[str]:
    manifest = path / "Cargo.toml"
    if not manifest.is_file():
        return None
    try:
        data = tomllib.loads(manifest.read_text(encoding="utf-8", errors="ignore"))
    except Exception:
        return None
    members = data.get("workspace", {}).get("members", [])
    repo_url = data.get("workspace", {}).get("package", {}).get("repository", "")
    if (path / "bin/nanorust").is_dir():
        return "nanorust"
    if "bin/nanomanaged-dst" in members or "bin/nm" in members:
        return "nanomanaged"
    if "bin/nanocloud-dst" in members or "crates/nanocloud" in members:
        return "nanocloud"
    if "crates/nanocode" in members:
        return "nanocode"
    if "bin/tempo" in members or "tempoxyz/tempo" in repo_url:
        return "tempo"
    if "bin/reth/" in members or "bin/reth" in members or "paradigmxyz/reth" in repo_url:
        return "reth"
    return None


def discover_workspaces(repos_dir: Path, corpus_dir: Path) -> dict[str, Path]:
    found: dict[str, Path] = {"nanorust": REPO_ROOT}
    if repos_dir.is_dir():
        for child in sorted(repos_dir.iterdir()):
            if child.is_dir():
                name = identify_repo(child)
                if name and name not in found:
                    found[name] = child
    if corpus_dir.is_dir():
        for name in OSS_REPOS:
            cand = corpus_dir / name
            if (cand / "Cargo.toml").is_file():
                found[name] = cand
    return found


def ensure_oss_repos(corpus_dir: Path) -> None:
    corpus_dir.mkdir(parents=True, exist_ok=True)
    cargo_bin = str(LOCAL_CARGO) if LOCAL_CARGO.is_file() else (shutil.which("cargo") or "cargo")
    for name, (url, _pin) in OSS_REPOS.items():
        dest = corpus_dir / name
        if not (dest / ".git").is_dir():
            subprocess.run(["git", "clone", "--depth", "1", url, str(dest)], check=True)
        subprocess.run([cargo_bin, "fetch", "--locked"], cwd=dest, check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def tier1_targets() -> list[CorpusTarget]:
    selfhost_bins = [
        "--bin", "nanorust-export", "--bin", "nanorust-jit", "--bin", "nanorust-syntax",
        "--bin", "nanorust-ir", "--bin", "nanorust-ld", "--bin", "nanorust-front", "--bin", "nanorust",
    ]
    return [
        CorpusTarget(1, "nanorust", "bootstrap --verify --jobs 4", "bootstrap", ["bootstrap", "--verify", "--jobs", "4"]),
        CorpusTarget(1, "nanorust", "7 workspace bins", "bin", selfhost_bins, bin_name="nanorust", smoke_args=["--help"]),
        CorpusTarget(1, "nanomanaged", "nanomanaged-core (lib)", "lib", ["-p", "nanomanaged-core", "--lib"]),
        CorpusTarget(1, "nanomanaged", "nanomanaged-wire (lib)", "lib", ["-p", "nanomanaged-wire", "--lib"]),
        CorpusTarget(1, "nanomanaged", "nanomanaged-wg (lib)", "lib", ["-p", "nanomanaged-wg", "--lib"]),
        CorpusTarget(1, "nanomanaged", "nanomanaged-egress (lib)", "lib", ["-p", "nanomanaged-egress", "--lib"]),
        CorpusTarget(1, "nanomanaged", "nanomanaged-compute (lib)", "lib", ["-p", "nanomanaged-compute", "--lib"]),
        CorpusTarget(1, "nanomanaged", "nanomanaged-hand (lib)", "lib", ["-p", "nanomanaged-hand", "--lib"]),
        CorpusTarget(1, "nanomanaged", "nanomanaged-server (lib)", "lib", ["-p", "nanomanaged-server", "--lib"]),
        CorpusTarget(1, "nanomanaged", "nanomanaged-tui (bin)", "bin", ["--bin", "nanomanaged-tui"], bin_name="nanomanaged-tui", smoke_args=["--help"], cargo_args=["-p", "nanomanaged-tui", "--bin", "nanomanaged-tui"]),
        CorpusTarget(1, "nanomanaged", "nanomanaged-dst (bin)", "bin", ["--bin", "nanomanaged-dst"], bin_name="nanomanaged-dst", smoke_args=["--seed", "0"], cargo_args=["-p", "nanomanaged-dst", "--bin", "nanomanaged-dst"]),
        CorpusTarget(1, "nanomanaged", "nm (bin)", "bin", ["--bin", "nm"], bin_name="nm", smoke_args=["--help"], cargo_args=["-p", "nm", "--bin", "nm"]),
        CorpusTarget(1, "nanocloud", "nanocloud-dst (bin)", "bin", ["--bin", "nanocloud-dst"], bin_name="nanocloud-dst", smoke_args=["--seed", "0", "--twice"], cargo_args=["--bin", "nanocloud-dst"]),
        CorpusTarget(1, "nanocloud", "nanocloud-tui (bin)", "bin", ["--bin", "nanocloud-tui"], bin_name="nanocloud-tui", smoke_args=["--help"], cargo_args=["--bin", "nanocloud-tui"]),
        CorpusTarget(1, "nanocloud", "nanocloud (bin)", "bin", ["--bin", "nanocloud"], bin_name="nanocloud", smoke_args=["--help"], cargo_args=["--bin", "nanocloud"]),
        CorpusTarget(1, "nanocode", "nanocode-cua-driver (bin)", "bin", ["--bin", "nanocode-cua-driver"], bin_name="nanocode-cua-driver", smoke_args=["--help"], cargo_args=["-p", "nanocode-cua-driver", "--bin", "nanocode-cua-driver"]),
        CorpusTarget(1, "nanocode", "nc-build (bin)", "bin", ["--bin", "nc-build"], bin_name="nc-build", smoke_args=["--help"], cargo_args=["-p", "nc-build", "--bin", "nc-build"]),
        CorpusTarget(1, "nanocode", "nc-board (bin)", "bin", ["--bin", "nc-board"], bin_name="nc-board", smoke_args=["--help"], cargo_args=["-p", "nc-board", "--bin", "nc-board"]),
        CorpusTarget(1, "nanocode", "nanocode (bin)", "bin", ["--bin", "nanocode"], bin_name="nanocode", smoke_args=["--help"], cargo_args=["-p", "nanocode", "--bin", "nanocode"]),
        CorpusTarget(1, "tempo", "tempo-primitives (lib)", "lib", ["-p", "tempo-primitives", "--lib"]),
        CorpusTarget(1, "tempo", "tempo-precompiles (lib)", "lib", ["-p", "tempo-precompiles", "--lib"]),
        CorpusTarget(1, "tempo", "tempo (bin)", "bin", ["--bin", "tempo"], bin_name="tempo", smoke_args=["--help"]),
        CorpusTarget(1, "reth", "reth-trie-common (lib)", "lib", ["-p", "reth-trie-common", "--lib"]),
        CorpusTarget(1, "reth", "reth-trie (lib)", "lib", ["-p", "reth-trie", "--lib"]),
        CorpusTarget(1, "reth", "reth-evm-ethereum (lib)", "lib", ["-p", "reth-evm-ethereum", "--lib"]),
        CorpusTarget(1, "reth", "reth (bin)", "bin", ["--bin", "reth"], bin_name="reth", smoke_args=["--help"]),
    ]


def tier2_targets() -> list[CorpusTarget]:
    return [
        CorpusTarget(2, "ripgrep", "rg (bin)", "bin", ["--bin", "rg"], bin_name="rg", smoke_args=["--version"], cargo_args=["--bin", "rg"]),
        CorpusTarget(2, "fd", "fd (bin)", "bin", ["--bin", "fd"], bin_name="fd", smoke_args=["--version"], cargo_args=["--bin", "fd"]),
        CorpusTarget(2, "hyperfine", "hyperfine (bin)", "bin", ["--bin", "hyperfine"], bin_name="hyperfine", smoke_args=["--version"], cargo_args=["--bin", "hyperfine"]),
        CorpusTarget(2, "just", "just (bin)", "bin", ["--bin", "just"], bin_name="just", smoke_args=["--version"], cargo_args=["--bin", "just"]),
        CorpusTarget(2, "zoxide", "zoxide (bin)", "bin", ["--bin", "zoxide"], bin_name="zoxide", smoke_args=["--version"], cargo_args=["--bin", "zoxide"]),
        CorpusTarget(2, "tokei", "tokei (bin)", "bin", ["--bin", "tokei"], bin_name="tokei", smoke_args=["--version"], cargo_args=["--bin", "tokei"]),
    ]


def tier3_targets(workspaces: dict[str, Path]) -> list[CorpusTarget]:
    reg_roots = sorted((Path.home() / ".cargo/registry/src").glob("index.crates.io-*"))
    reg = reg_roots[0] if reg_roots else None
    lock_order = ["nanocode", "tempo", "reth", "ripgrep", "fd", "hyperfine", "just", "tokei"]
    found: dict[str, tuple[str, str]] = {}
    if reg is not None:
        for rname in lock_order:
            rpath = workspaces.get(rname)
            if not rpath or not (rpath / "Cargo.lock").is_file():
                continue
            data = tomllib.loads((rpath / "Cargo.lock").read_text(encoding="utf-8", errors="ignore"))
            for pkg in data.get("package", []):
                name = pkg.get("name", "")
                ver = pkg.get("version", "")
                src = pkg.get("source", "")
                if "registry+" in src and name not in found and (reg / f"{name}-{ver}").is_dir():
                    found[name] = (ver, rname)
    out = []
    for name in TIER3_CRATES:
        ver, lock_repo = found.get(name, ("?", ""))
        out.append(CorpusTarget(3, "crates.io", f"{name} {ver}", "crate", ["--lib"], crate_ver=ver, lock_repo=lock_repo))
    return out


def extract_diag(stdout: str, stderr: str) -> str:
    lines = [l.strip() for l in (stderr + "\n" + stdout).splitlines() if l.strip()]
    for line in reversed(lines):
        if any(k in line for k in ("BOOTSTRAP_FIXED_POINT_OK", "cold-front refused", "nanorust-ld", "nanorust-native:", "error:", "timed out", "cannot resolve")):
            return line[:180]
    return lines[-1][:180] if lines else ""


def run_target(
    nr: Path,
    target: CorpusTarget,
    workspaces: dict[str, Path],
    tmp_root: Path,
    jobs: int,
    cargo_jobs: int,
    compare_cargo: bool,
    clean_store: bool,
    timeout_s: int,
) -> ResultRow:
    home = str(Path.home())
    cargo_bin = str(LOCAL_CARGO) if LOCAL_CARGO.is_file() else (shutil.which("cargo") or "cargo")

    if target.kind == "bootstrap":
        rpath = workspaces["nanorust"]
        store_dir = tmp_root / "store_bootstrap"
        store_dir.mkdir(parents=True, exist_ok=True)
        env = {"HOME": home, "PATH": "/usr/bin:/bin", "NANORUST_STORE": str(store_dir)}
        t0 = time.perf_counter()
        p = subprocess.run([str(nr), *target.build_args], cwd=rpath, env=env, capture_output=True, text=True, timeout=timeout_s)
        ms = (time.perf_counter() - t0) * 1000.0
        shutil.rmtree(store_dir, ignore_errors=True)
        return ResultRow(target.tier, target.group, target.name, "PASS" if p.returncode == 0 else "FAIL", round(ms, 1), None, None, None, None, None, "verified" if p.returncode == 0 else "fail", extract_diag(p.stdout, p.stderr))

    if target.kind == "crate":
        cname = target.name.split()[0]
        if not target.lock_repo or target.lock_repo not in workspaces:
            return ResultRow(3, target.group, target.name, "SKIP", None, None, None, None, None, None, "-", "missing from local lockfiles")
        wdir = tmp_root / f"crate_{cname}"
        tdir = tmp_root / f"t_crate_{cname}"
        sdir = tmp_root / (f"s_crate_{cname}" if clean_store else "s_shared")
        for d in (wdir / "src", tdir, sdir):
            d.mkdir(parents=True, exist_ok=True)
        (wdir / "src/lib.rs").write_text("pub fn _probe() {}\n", encoding="utf-8")
        (wdir / "Cargo.toml").write_text(
            f'[package]\nname = "probe-{cname}"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\n{cname} = "={target.crate_ver}"\n',
            encoding="utf-8",
        )
        shutil.copy2(workspaces[target.lock_repo] / "Cargo.lock", wdir / "Cargo.lock")
        env = {"HOME": home, "PATH": "/usr/bin:/bin", "NANORUST_STORE": str(sdir)}
        t0 = time.perf_counter()
        try:
            p = subprocess.run([str(nr), "build", "--lib", "-j", str(jobs), "--manifest-path", str(wdir / "Cargo.toml"), "--target-dir", str(tdir)], cwd=wdir, env=env, capture_output=True, text=True, timeout=timeout_s)
            rc, out, err = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired:
            rc, out, err = 124, "", f"timed out after {timeout_s}s"
        nr_ms = (time.perf_counter() - t0) * 1000.0
        cd_ms = cr_ms = sp_d = sp_r = None
        if rc == 0 and compare_cargo:
            cd_dir, cr_dir = tmp_root / f"cd_{cname}", tmp_root / f"cr_{cname}"
            env_c = os.environ.copy()
            env_c["CARGO_INCREMENTAL"] = "0"
            env_c["CARGO_TARGET_DIR"] = str(cd_dir)
            t0 = time.perf_counter()
            pcd = subprocess.run([cargo_bin, "build", "--lib", "--offline", "-j", str(cargo_jobs), "--manifest-path", str(wdir / "Cargo.toml")], cwd=wdir, env=env_c, capture_output=True, text=True, timeout=timeout_s)
            if pcd.returncode == 0:
                cd_ms = round((time.perf_counter() - t0) * 1000.0, 1)
                sp_d = round(cd_ms / nr_ms, 2) if nr_ms > 0 else None
            env_c["CARGO_TARGET_DIR"] = str(cr_dir)
            t0 = time.perf_counter()
            pcr = subprocess.run([cargo_bin, "build", "--lib", "--offline", "--release", "-j", str(cargo_jobs), "--manifest-path", str(wdir / "Cargo.toml")], cwd=wdir, env=env_c, capture_output=True, text=True, timeout=timeout_s)
            if pcr.returncode == 0:
                cr_ms = round((time.perf_counter() - t0) * 1000.0, 1)
                sp_r = round(cr_ms / nr_ms, 2) if nr_ms > 0 else None
            shutil.rmtree(cd_dir, ignore_errors=True)
            shutil.rmtree(cr_dir, ignore_errors=True)
        shutil.rmtree(wdir, ignore_errors=True)
        shutil.rmtree(tdir, ignore_errors=True)
        if clean_store:
            shutil.rmtree(sdir, ignore_errors=True)
        return ResultRow(3, target.group, target.name, "PASS" if rc == 0 else "FAIL", round(nr_ms, 1), None, cd_ms, cr_ms, sp_d, sp_r, "-", extract_diag(out, err))

    rpath = workspaces.get(target.group)
    if not rpath:
        return ResultRow(target.tier, target.group, target.name, "SKIP", None, None, None, None, None, None, "-", f"repo '{target.group}' not found")

    slug = f"{target.group}_{target.name}".replace(" ", "_").replace("(", "").replace(")", "").replace("/", "_")
    tdir = tmp_root / f"t_{slug}"
    sdir = tmp_root / (f"s_{slug}" if clean_store else f"s_{target.group}")
    tdir.mkdir(parents=True, exist_ok=True)
    sdir.mkdir(parents=True, exist_ok=True)
    env = {"HOME": home, "PATH": "/usr/bin:/bin", "NANORUST_STORE": str(sdir)}

    t0 = time.perf_counter()
    try:
        p = subprocess.run([str(nr), "build", "-j", str(jobs), "--target-dir", str(tdir), *target.build_args], cwd=rpath, env=env, capture_output=True, text=True, timeout=timeout_s)
        rc, out, err = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        rc, out, err = 124, "", f"timed out after {timeout_s}s"
    nr_cold = (time.perf_counter() - t0) * 1000.0

    nr_warm = None
    smoke = "-"
    if rc == 0:
        t0 = time.perf_counter()
        pw = subprocess.run([str(nr), "build", "-j", str(jobs), "--target-dir", str(tdir), *target.build_args], cwd=rpath, env=env, capture_output=True, text=True, timeout=60)
        if pw.returncode == 0:
            nr_warm = round((time.perf_counter() - t0) * 1000.0, 1)
        if target.bin_name and target.smoke_args is not None:
            exe = tdir / "debug" / target.bin_name
            if exe.is_file():
                ps = subprocess.run(["env", "-i", f"HOME={home}", "PATH=/usr/bin:/bin", str(exe), *target.smoke_args], cwd=rpath, capture_output=True, text=True, timeout=30)
                smoke = f"rc={ps.returncode}"
            else:
                smoke = "missing_bin"

    cd_ms = cr_ms = sp_d = sp_r = None
    if rc == 0 and compare_cargo and target.cargo_args:
        cd_dir, cr_dir = tmp_root / f"cd_{slug}", tmp_root / f"cr_{slug}"
        env_c = os.environ.copy()
        env_c["CARGO_INCREMENTAL"] = "0"
        env_c["CARGO_TARGET_DIR"] = str(cd_dir)
        t0 = time.perf_counter()
        pcd = subprocess.run([cargo_bin, "build", "--offline", "-j", str(cargo_jobs), *target.cargo_args], cwd=rpath, env=env_c, capture_output=True, text=True, timeout=timeout_s)
        if pcd.returncode == 0:
            cd_ms = round((time.perf_counter() - t0) * 1000.0, 1)
            sp_d = round(cd_ms / nr_cold, 2) if nr_cold > 0 else None
        env_c["CARGO_TARGET_DIR"] = str(cr_dir)
        t0 = time.perf_counter()
        pcr = subprocess.run([cargo_bin, "build", "--offline", "--release", "-j", str(cargo_jobs), *target.cargo_args], cwd=rpath, env=env_c, capture_output=True, text=True, timeout=timeout_s)
        if pcr.returncode == 0:
            cr_ms = round((time.perf_counter() - t0) * 1000.0, 1)
            sp_r = round(cr_ms / nr_cold, 2) if nr_cold > 0 else None
        shutil.rmtree(cd_dir, ignore_errors=True)
        shutil.rmtree(cr_dir, ignore_errors=True)

    shutil.rmtree(tdir, ignore_errors=True)
    if clean_store:
        shutil.rmtree(sdir, ignore_errors=True)
    return ResultRow(target.tier, target.group, target.name, "PASS" if rc == 0 else "FAIL", round(nr_cold, 1), nr_warm, cd_ms, cr_ms, sp_d, sp_r, smoke, extract_diag(out, err))


def main() -> int:
    ap = argparse.ArgumentParser(description="Nanorust 3-tier corpus benchmark and verification runner")
    ap.add_argument("--nanorust", default=str(REPO_ROOT / "target/release/nanorust"))
    ap.add_argument("--repos-dir", default=str(DEFAULT_REPOS_DIR))
    ap.add_argument("--corpus-dir", default=str(DEFAULT_CORPUS_DIR))
    ap.add_argument("--tier", choices=["1", "2", "3", "all"], default="all")
    ap.add_argument("--group", default="", help="Optional comma-separated group filter (e.g. nanomanaged,ripgrep)")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--cargo-jobs", type=int, default=2)
    ap.add_argument("--compare-cargo", action="store_true")
    ap.add_argument("--clean-store", action="store_true", help="Use a fresh empty NANORUST_STORE per target")
    ap.add_argument("--clone-oss", action="store_true", help="Clone and cargo-fetch Tier 2 OSS repos if absent")
    ap.add_argument("--timeout", type=int, default=240)
    ap.add_argument("--json-out", default="")
    args = ap.parse_args()

    nr = Path(args.nanorust).resolve()
    if not nr.is_file():
        print(f"error: nanorust binary not found at {nr}", file=sys.stderr)
        return 2

    corpus_dir = Path(args.corpus_dir).resolve()
    if args.clone_oss:
        ensure_oss_repos(corpus_dir)

    workspaces = discover_workspaces(Path(args.repos_dir).resolve(), corpus_dir)
    targets: list[CorpusTarget] = []
    if args.tier in ("1", "all"):
        targets.extend(tier1_targets())
    if args.tier in ("2", "all"):
        targets.extend(tier2_targets())
    if args.tier in ("3", "all"):
        targets.extend(tier3_targets(workspaces))

    if args.group:
        allowed = {g.strip() for g in args.group.split(",") if g.strip()}
        targets = [t for t in targets if t.group in allowed]

    tmp_root = Path("/tmp/nanorust-corpus-run")
    shutil.rmtree(tmp_root, ignore_errors=True)
    tmp_root.mkdir(parents=True, exist_ok=True)

    rows: list[ResultRow] = []
    try:
        for target in targets:
            row = run_target(nr, target, workspaces, tmp_root, args.jobs, args.cargo_jobs, args.compare_cargo, args.clean_store, args.timeout)
            rows.append(row)
            sp = f" vs_dbg={row.speedup_dbg:.2f}x vs_rel={row.speedup_rel:.2f}x" if (row.speedup_dbg and row.speedup_rel) else ""
            print(f"[T{row.tier}] {row.status:4s} {row.group:12s} {row.name:28s} cold={row.nr_cold_ms or 0:7.1f}ms smoke={row.smoke_status:6s}{sp} | {row.detail}", flush=True)
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)

    passed = sum(1 for r in rows if r.status == "PASS")
    print(f"\nCORPUS SUMMARY: {passed}/{len(rows)} passed")
    if args.json_out:
        Path(args.json_out).write_text(json.dumps([asdict(r) for r in rows], indent=2) + "\n", encoding="utf-8")
    return 0 if passed == len(rows) else 1


if __name__ == "__main__":
    raise SystemExit(main())
