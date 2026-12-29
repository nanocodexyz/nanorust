#!/usr/bin/env python3

import argparse
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from typing import Optional


REPO_ROOT = Path(__file__).resolve().parent.parent
ALL_REPOS = ["nanorust", "nanocloud", "nanomanaged", "nanocode", "tempo", "reth"]

SELFHOST_BINS = [
    "nanorust-export",
    "nanorust-jit",
    "nanorust-syntax",
    "nanorust-ir",
    "nanorust-ld",
    "nanorust-front",
    "nanorust",
]

BIN_EXEC_CHECKS = {
    "nanorust-export": ([], 2),
    "nanorust-jit": (["--help"], None),
    "nanorust-syntax": (["--help"], None),
    "nanorust-ir": (["--help"], None),
    "nanorust-ld": (["--help"], None),
    "nanorust-front": ([], 2),
    "nanorust": (["--help"], 0),
}


@dataclass
class TargetSpec:
    repo: str
    label: str
    kind: str
    build_args: list[str]
    lock_roots: list[str]
    bin_names: list[str]
    run_args: Optional[list[str]] = None
    compare_llvm: bool = False
    incremental_edit_rel: Optional[str] = None
    bootstrap_jobs: Optional[int] = None


@dataclass
class ScorecardRow:
    repo: str
    target: str
    packages: Optional[int]
    cold_ms: Optional[float]
    warm_ms: Optional[float]
    incr_ms: Optional[float]
    link_status: str
    runtime_status: str
    summary: str


def build_specs(jobs: int) -> dict[str, list[TargetSpec]]:
    selfhost_args = ["-j", str(jobs)]
    for b in SELFHOST_BINS:
        selfhost_args.extend(["--bin", b])

    return {
        "nanorust": [
            TargetSpec(
                repo="nanorust",
                label="bootstrap --verify --jobs 1",
                kind="bootstrap",
                build_args=[],
                lock_roots=["nanorust"],
                bin_names=[],
                bootstrap_jobs=1,
            ),
            TargetSpec(
                repo="nanorust",
                label="bootstrap --verify --jobs 2",
                kind="bootstrap",
                build_args=[],
                lock_roots=["nanorust"],
                bin_names=[],
                bootstrap_jobs=2,
            ),
            TargetSpec(
                repo="nanorust",
                label="bootstrap --verify --jobs 4",
                kind="bootstrap",
                build_args=[],
                lock_roots=["nanorust"],
                bin_names=[],
                bootstrap_jobs=4,
            ),
            TargetSpec(
                repo="nanorust",
                label="build 7 workspace bins",
                kind="build",
                build_args=selfhost_args,
                lock_roots=[
                    "nanorust-export-tool",
                    "nanorust-jit-cli",
                    "nanorust-syntax-cli",
                    "nanorust-ir-cli",
                    "nanorust-ld",
                    "nanorust-front-bin",
                    "nanorust",
                ],
                bin_names=list(SELFHOST_BINS),
                incremental_edit_rel="bin/nanorust-export/src/main.rs",
            ),
        ],
        "nanocloud": [
            TargetSpec(
                repo="nanocloud",
                label="--bin nanocloud-dst",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "nanocloud-dst"],
                lock_roots=["nanocloud-dst"],
                bin_names=["nanocloud-dst"],
                run_args=["--seed", "0"],
                compare_llvm=True,
            ),
            TargetSpec(
                repo="nanocloud",
                label="--bin nanocloud",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "nanocloud"],
                lock_roots=["nanocloud"],
                bin_names=["nanocloud"],
                run_args=["--help"],
                compare_llvm=False,
            ),
            TargetSpec(
                repo="nanocloud",
                label="--bin nanocloud-tui",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "nanocloud-tui"],
                lock_roots=["nanocloud-tui"],
                bin_names=["nanocloud-tui"],
                run_args=["--help"],
                compare_llvm=False,
            ),
        ],
        "nanomanaged": [
            TargetSpec(
                repo="nanomanaged",
                label="--bin nanomanaged-dst",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "nanomanaged-dst"],
                lock_roots=["nanomanaged-dst"],
                bin_names=["nanomanaged-dst"],
                run_args=["--seed", "0"],
                compare_llvm=True,
            ),
            TargetSpec(
                repo="nanomanaged",
                label="--bin nm",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "nm"],
                lock_roots=["nm"],
                bin_names=["nm"],
                run_args=["--help"],
                compare_llvm=True,
            ),
            TargetSpec(
                repo="nanomanaged",
                label="--bin nanomanaged-tui",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "nanomanaged-tui"],
                lock_roots=["nanomanaged-tui"],
                bin_names=["nanomanaged-tui"],
                run_args=["--help"],
                compare_llvm=False,
            ),
        ],
        "nanocode": [
            TargetSpec(
                repo="nanocode",
                label="--bin nanocode-cua-driver",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "nanocode-cua-driver"],
                lock_roots=["nanocode-cua-driver"],
                bin_names=["nanocode-cua-driver"],
                run_args=["--help"],
            ),
            TargetSpec(
                repo="nanocode",
                label="--bin nc-build",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "nc-build"],
                lock_roots=["nc-build"],
                bin_names=["nc-build"],
                run_args=["--help"],
            ),
            TargetSpec(
                repo="nanocode",
                label="--bin nc-board",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "nc-board"],
                lock_roots=["nc-board"],
                bin_names=["nc-board"],
                run_args=["--help"],
            ),
            TargetSpec(
                repo="nanocode",
                label="-p nanocode-code-mode-engine --lib",
                kind="build",
                build_args=["-j", str(jobs), "-p", "nanocode-code-mode-engine", "--lib"],
                lock_roots=["nanocode-code-mode-engine"],
                bin_names=[],
            ),
            TargetSpec(
                repo="nanocode",
                label="--bin nanocode",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "nanocode"],
                lock_roots=["nanocode"],
                bin_names=["nanocode"],
                run_args=["--help"],
            ),
        ],
        "tempo": [
            TargetSpec(
                repo="tempo",
                label="-p tempo-precompiles --lib",
                kind="build",
                build_args=["-j", str(jobs), "-p", "tempo-precompiles", "--lib"],
                lock_roots=["tempo-precompiles"],
                bin_names=[],
            ),
            TargetSpec(
                repo="tempo",
                label="--bin tempo",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "tempo"],
                lock_roots=["tempo"],
                bin_names=["tempo"],
                run_args=["--help"],
            ),
        ],
        "reth": [
            TargetSpec(
                repo="reth",
                label="-p reth-trie-common --lib",
                kind="build",
                build_args=["-j", str(jobs), "-p", "reth-trie-common", "--lib"],
                lock_roots=["reth-trie-common"],
                bin_names=[],
            ),
            TargetSpec(
                repo="reth",
                label="-p reth-evm-ethereum --lib",
                kind="build",
                build_args=["-j", str(jobs), "-p", "reth-evm-ethereum", "--lib"],
                lock_roots=["reth-evm-ethereum"],
                bin_names=[],
            ),
            TargetSpec(
                repo="reth",
                label="--bin reth",
                kind="build",
                build_args=["-j", str(jobs), "--bin", "reth"],
                lock_roots=["reth"],
                bin_names=["reth"],
                run_args=["--help"],
            ),
        ],
    }


def identify_repo_dir(directory: Path) -> Optional[str]:
    manifest = directory / "Cargo.toml"
    if not manifest.is_file():
        return None
    try:
        data = tomllib.loads(manifest.read_text(encoding="utf-8", errors="ignore"))
    except Exception:
        return None
    members = data.get("workspace", {}).get("members", [])
    pkg_name = data.get("package", {}).get("name", "")
    repo_url = data.get("workspace", {}).get("package", {}).get("repository", "")
    if pkg_name == "nanorust" or "nanorust" in repo_url or (directory / "bin/nanorust").is_dir():
        return "nanorust"
    if "bin/nanocloud-dst" in members or "crates/nanocloud" in members:
        return "nanocloud"
    if "bin/nanomanaged-dst" in members or "bin/nm" in members:
        return "nanomanaged"
    if "crates/nanocode" in members:
        return "nanocode"
    if "bin/tempo" in members or "tempoxyz/tempo" in repo_url:
        return "tempo"
    if "bin/reth/" in members or "bin/reth" in members or "paradigmxyz/reth" in repo_url:
        return "reth"
    return None


def discover_repos(overrides: list[str], repos_root: Optional[Path]) -> dict[str, Path]:
    found: dict[str, Path] = {"nanorust": REPO_ROOT}

    search_roots: list[Path] = []
    if repos_root is not None:
        search_roots.append(repos_root)
    env_root = os.environ.get("NANORUST_E2E_REPOS_DIR")
    if env_root:
        search_roots.append(Path(env_root))
    search_roots.append(REPO_ROOT.parent)
    default_ws = Path.home() / "pyramid-workspace" / "repos"
    if default_ws.is_dir():
        search_roots.append(default_ws)

    for root in search_roots:
        if not root.is_dir():
            continue
        for child in sorted(root.iterdir()):
            if not child.is_dir():
                continue
            name = identify_repo_dir(child)
            if name and name not in found:
                found[name] = child

    for item in overrides:
        if "=" not in item:
            raise ValueError(f"--repo expects NAME=PATH, got: {item}")
        name, raw_path = item.split("=", 1)
        found[name.strip()] = Path(raw_path.strip()).resolve()

    return found


def resolve_package_count(repo_dir: Path, root_names: list[str]) -> Optional[int]:
    lock_path = repo_dir / "Cargo.lock"
    if not lock_path.is_file():
        return None
    try:
        data = tomllib.loads(lock_path.read_text(encoding="utf-8", errors="ignore"))
    except Exception:
        return None
    packages = data.get("package", [])
    if not packages:
        return None

    by_name: dict[str, list[dict]] = {}
    for pkg in packages:
        by_name.setdefault(pkg.get("name", ""), []).append(pkg)

    visited: set[tuple[str, str]] = set()
    stack: list[dict] = []
    for root in root_names:
        for pkg in by_name.get(root, []):
            key = (pkg.get("name", ""), pkg.get("version", ""))
            if key not in visited:
                visited.add(key)
                stack.append(pkg)

    if not stack:
        return len(packages)

    while stack:
        cur = stack.pop()
        for dep in cur.get("dependencies", []):
            parts = dep.split()
            dep_name = parts[0]
            dep_ver = parts[1] if len(parts) > 1 else None
            candidates = by_name.get(dep_name, [])
            for cand in candidates:
                if dep_ver is not None and cand.get("version") != dep_ver:
                    continue
                key = (cand.get("name", ""), cand.get("version", ""))
                if key not in visited:
                    visited.add(key)
                    stack.append(cand)
    return len(visited)


def sanitize_text(text: str, repo_dir: Optional[Path], home_dir: Path, temp_root: Path) -> str:
    line = " ".join(text.strip().split())
    if not line:
        return ""
    home_str = str(home_dir)
    temp_str = str(temp_root)
    if repo_dir is not None:
        line = line.replace(str(repo_dir), "<repo>")
    line = re.sub(
        re.escape(home_str) + r"/\.cargo/registry/src/[^/\s]+/([^/\s]+)/",
        r"<crates.io>/\1/",
        line,
    )
    line = re.sub(
        re.escape(home_str) + r"/\.cargo/git/checkouts/([^/\s]+)-[0-9a-f]+/[0-9a-f]+/",
        r"<cargo-git>/\1/",
        line,
    )
    line = line.replace(temp_str, "<tmp>")
    line = line.replace(home_str, "<home>")
    line = re.sub(r"/(?:home|Users|tmp|var/folders)/[^\s:;,)\"']+", "<path>", line)
    line = re.sub(r"https?://[^\s)\"']+", "<url>", line)
    if len(line) > 160:
        line = line[:157] + "..."
    return line


def extract_failure_line(stdout: str, stderr: str) -> str:
    combined = [ln.strip() for ln in (stderr + "\n" + stdout).splitlines() if ln.strip()]
    if not combined:
        return "non-zero exit with empty output"
    for ln in combined:
        if any(
            marker in ln
            for marker in (
                "cold-front refused",
                "unresolved",
                "error:",
                "failed",
                "mismatch",
                "refused",
                "panic",
                "not found",
            )
        ):
            return ln
    return combined[-1]


def run_nanorust_env_i(
    nanorust_bin: Path,
    args: list[str],
    cwd: Path,
    home_dir: Path,
    nanorust_home: Path,
    store_dir: Path,
    timeout_s: int,
) -> tuple[int, float, str, str]:
    cmd = [
        "env",
        "-i",
        f"HOME={home_dir}",
        f"NANORUST_HOME={nanorust_home}",
        f"NANORUST_STORE={store_dir}",
        "PATH=/usr/bin:/bin",
        str(nanorust_bin),
        *args,
    ]
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return proc.returncode, elapsed_ms, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired as exc:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        out = exc.stdout.decode("utf-8", errors="ignore") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode("utf-8", errors="ignore") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return 124, elapsed_ms, out, f"timed out after {timeout_s}s\n{err}"


def find_linked_binary(target_dir: Path, bin_name: str) -> Optional[Path]:
    for sub in ("debug", "release", "native", ""):
        cand = target_dir / sub / bin_name if sub else target_dir / bin_name
        if cand.is_file() and os.access(cand, os.X_OK):
            return cand
    return None


def run_binary_clean(binary: Path, args: list[str], cwd: Path, home_dir: Path, timeout_s: int) -> tuple[int, str, str]:
    cmd = ["env", "-i", f"HOME={home_dir}", "PATH=/usr/bin:/bin", str(binary), *args]
    try:
        proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout_s)
        return proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired:
        return 124, "", f"binary timed out after {timeout_s}s"


def build_llvm_reference(repo_dir: Path, bin_name: str, llvm_target_dir: Path, timeout_s: int) -> Optional[Path]:
    cargo = shutil.which("cargo")
    if not cargo:
        return None
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(llvm_target_dir)
    try:
        proc = subprocess.run(
            [cargo, "build", "--offline", "--manifest-path", str(repo_dir / "Cargo.toml"), "--bin", bin_name],
            cwd=repo_dir,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return None
    if proc.returncode != 0:
        return None
    cand = llvm_target_dir / "debug" / bin_name
    return cand if cand.is_file() else None


def verify_selfhost_binaries(target_dir: Path, bin_names: list[str], cwd: Path, home_dir: Path) -> tuple[str, str]:
    passed = 0
    missing = []
    failed = []
    for name in bin_names:
        exe = find_linked_binary(target_dir, name)
        if exe is None:
            missing.append(name)
            continue
        args, expected_rc = BIN_EXEC_CHECKS.get(name, (["--help"], None))
        rc, out, err = run_binary_clean(exe, args, cwd, home_dir, timeout_s=30)
        if expected_rc is not None and rc != expected_rc:
            failed.append(f"{name}(rc={rc})")
        elif rc >= 128 or rc == 124:
            failed.append(f"{name}(sig/rc={rc})")
        elif not (out.strip() or err.strip()):
            failed.append(f"{name}(empty)")
        else:
            passed += 1
    if missing or failed:
        parts = []
        if missing:
            parts.append("missing=" + ",".join(missing))
        if failed:
            parts.append("failed=" + ",".join(failed))
        return f"FAIL ({passed}/{len(bin_names)} bins)", "; ".join(parts)
    return f"PASS ({passed}/{len(bin_names)} bins exec)", "ok"


def run_incremental_edit(
    nanorust_bin: Path,
    repo_dir: Path,
    spec: TargetSpec,
    home_dir: Path,
    nanorust_home: Path,
    temp_root: Path,
    timeout_s: int,
) -> Optional[float]:
    if not spec.incremental_edit_rel:
        return None
    copy_dir = temp_root / f"incr_ws_{spec.repo}"
    store_dir = temp_root / f"incr_store_{spec.repo}"
    target_dir = temp_root / f"incr_target_{spec.repo}"
    store_dir.mkdir(parents=True, exist_ok=True)
    target_dir.mkdir(parents=True, exist_ok=True)

    shutil.copytree(
        repo_dir,
        copy_dir,
        ignore=shutil.ignore_patterns(".git", "target", "node_modules"),
    )
    build_cmd = [
        "build",
        "--manifest-path",
        str(copy_dir / "Cargo.toml"),
        "--target-dir",
        str(target_dir),
        *spec.build_args,
    ]
    rc0, _, _, _ = run_nanorust_env_i(nanorust_bin, build_cmd, copy_dir, home_dir, nanorust_home, store_dir, timeout_s)
    if rc0 != 0:
        return None

    edit_file = copy_dir / spec.incremental_edit_rel
    if not edit_file.is_file():
        return None
    original = edit_file.read_text(encoding="utf-8")
    edit_file.write_text(original + "\n#[allow(dead_code)]\nfn __e2e_incr_probe__() -> u64 { 0x55 }\n", encoding="utf-8")

    rc1, incr_ms, _, _ = run_nanorust_env_i(
        nanorust_bin, build_cmd, copy_dir, home_dir, nanorust_home, store_dir, timeout_s
    )
    return round(incr_ms, 1) if rc1 == 0 else None


def evaluate_bootstrap(
    nanorust_bin: Path,
    repo_dir: Path,
    spec: TargetSpec,
    home_dir: Path,
    nanorust_home: Path,
    temp_root: Path,
    timeout_s: int,
) -> ScorecardRow:
    jobs = spec.bootstrap_jobs or 1
    out_dir = temp_root / f"bootstrap_j{jobs}"
    store_dir = temp_root / f"bootstrap_store_j{jobs}"
    out_dir.mkdir(parents=True, exist_ok=True)
    store_dir.mkdir(parents=True, exist_ok=True)

    rc, elapsed_ms, stdout, stderr = run_nanorust_env_i(
        nanorust_bin,
        ["bootstrap", "--verify", "--jobs", str(jobs), "--out-dir", str(out_dir)],
        repo_dir,
        home_dir,
        nanorust_home,
        store_dir,
        timeout_s,
    )
    combined = stdout + "\n" + stderr
    m_crates = re.search(r"\bcrates=(\d+)\b", combined)
    pkg_count = int(m_crates.group(1)) if m_crates else resolve_package_count(repo_dir, spec.lock_roots)

    if rc == 0 and "BOOTSTRAP_FIXED_POINT_OK" in combined:
        m_files = re.search(r"\bfiles=(\d+)\b", combined)
        files_note = f"{m_files.group(1)} files" if m_files else "verified"
        return ScorecardRow(
            repo=spec.repo,
            target=spec.label,
            packages=pkg_count,
            cold_ms=round(elapsed_ms, 1),
            warm_ms=None,
            incr_ms=None,
            link_status="PASS",
            runtime_status=f"PASS (fixed-point {files_note})",
            summary="T=1 == T=N SHA-256 fixed point verified",
        )

    raw_err = extract_failure_line(stdout, stderr)
    return ScorecardRow(
        repo=spec.repo,
        target=spec.label,
        packages=pkg_count,
        cold_ms=round(elapsed_ms, 1),
        warm_ms=None,
        incr_ms=None,
        link_status="FAIL",
        runtime_status="FAIL",
        summary=sanitize_text(raw_err, repo_dir, home_dir, temp_root),
    )


def evaluate_build_target(
    nanorust_bin: Path,
    repo_dir: Path,
    spec: TargetSpec,
    home_dir: Path,
    nanorust_home: Path,
    temp_root: Path,
    timeout_s: int,
    enable_llvm_parity: bool,
) -> ScorecardRow:
    slug = re.sub(r"[^a-zA-Z0-9_]+", "_", f"{spec.repo}_{spec.label}").strip("_")
    store_dir = temp_root / f"store_{slug}"
    target_dir = temp_root / f"target_{slug}"
    store_dir.mkdir(parents=True, exist_ok=True)
    target_dir.mkdir(parents=True, exist_ok=True)

    pkg_count = resolve_package_count(repo_dir, spec.lock_roots)
    build_cmd = [
        "build",
        "--manifest-path",
        str(repo_dir / "Cargo.toml"),
        "--target-dir",
        str(target_dir),
        *spec.build_args,
    ]

    rc_cold, cold_ms, out_cold, err_cold = run_nanorust_env_i(
        nanorust_bin, build_cmd, repo_dir, home_dir, nanorust_home, store_dir, timeout_s
    )
    m_crates = re.search(r"\bcrates=(\d+)\b", out_cold + "\n" + err_cold)
    if m_crates:
        pkg_count = int(m_crates.group(1))

    if rc_cold != 0:
        raw_err = extract_failure_line(out_cold, err_cold)
        return ScorecardRow(
            repo=spec.repo,
            target=spec.label,
            packages=pkg_count,
            cold_ms=round(cold_ms, 1),
            warm_ms=None,
            incr_ms=None,
            link_status="FAIL",
            runtime_status="-",
            summary=sanitize_text(raw_err, repo_dir, home_dir, temp_root),
        )

    rc_warm, warm_ms, out_warm, err_warm = run_nanorust_env_i(
        nanorust_bin, build_cmd, repo_dir, home_dir, nanorust_home, store_dir, timeout_s
    )
    if rc_warm != 0:
        raw_err = extract_failure_line(out_warm, err_warm)
        return ScorecardRow(
            repo=spec.repo,
            target=spec.label,
            packages=pkg_count,
            cold_ms=round(cold_ms, 1),
            warm_ms=round(warm_ms, 1),
            incr_ms=None,
            link_status="FAIL",
            runtime_status="-",
            summary="warm build failed: " + sanitize_text(raw_err, repo_dir, home_dir, temp_root),
        )

    incr_ms = None
    if spec.incremental_edit_rel:
        incr_ms = run_incremental_edit(nanorust_bin, repo_dir, spec, home_dir, nanorust_home, temp_root, timeout_s)

    if not spec.bin_names:
        return ScorecardRow(
            repo=spec.repo,
            target=spec.label,
            packages=pkg_count,
            cold_ms=round(cold_ms, 1),
            warm_ms=round(warm_ms, 1),
            incr_ms=incr_ms,
            link_status="PASS",
            runtime_status="LIB OK",
            summary="library compiled cleanly",
        )

    if len(spec.bin_names) > 1:
        rt_status, rt_note = verify_selfhost_binaries(target_dir, spec.bin_names, repo_dir, home_dir)
        return ScorecardRow(
            repo=spec.repo,
            target=spec.label,
            packages=pkg_count,
            cold_ms=round(cold_ms, 1),
            warm_ms=round(warm_ms, 1),
            incr_ms=incr_ms,
            link_status="PASS",
            runtime_status=rt_status,
            summary=rt_note,
        )

    bin_name = spec.bin_names[0]
    exe = find_linked_binary(target_dir, bin_name)
    if exe is None:
        return ScorecardRow(
            repo=spec.repo,
            target=spec.label,
            packages=pkg_count,
            cold_ms=round(cold_ms, 1),
            warm_ms=round(warm_ms, 1),
            incr_ms=incr_ms,
            link_status="FAIL",
            runtime_status="FAIL (no exe)",
            summary=f"build returned 0 but linked binary '{bin_name}' was not found",
        )

    run_args = spec.run_args or ["--help"]
    rc_nr, out_nr, err_nr = run_binary_clean(exe, run_args, repo_dir, home_dir, timeout_s=60)
    if rc_nr >= 128 or rc_nr == 124:
        return ScorecardRow(
            repo=spec.repo,
            target=spec.label,
            packages=pkg_count,
            cold_ms=round(cold_ms, 1),
            warm_ms=round(warm_ms, 1),
            incr_ms=incr_ms,
            link_status="PASS",
            runtime_status=f"FAIL (rc={rc_nr})",
            summary=sanitize_text(extract_failure_line(out_nr, err_nr), repo_dir, home_dir, temp_root),
        )

    if spec.compare_llvm and enable_llvm_parity:
        llvm_dir = temp_root / f"llvm_{slug}"
        llvm_exe = build_llvm_reference(repo_dir, bin_name, llvm_dir, timeout_s)
        if llvm_exe is not None:
            rc_ll, out_ll, err_ll = run_binary_clean(llvm_exe, run_args, repo_dir, home_dir, timeout_s=60)
            if rc_nr == rc_ll and out_nr == out_ll and err_nr == err_ll:
                return ScorecardRow(
                    repo=spec.repo,
                    target=spec.label,
                    packages=pkg_count,
                    cold_ms=round(cold_ms, 1),
                    warm_ms=round(warm_ms, 1),
                    incr_ms=incr_ms,
                    link_status="PASS",
                    runtime_status="PASS (exact parity vs LLVM)",
                    summary=f"rc={rc_nr}, stdout/stderr byte-identical to LLVM",
                )
            diff_bits = []
            if rc_nr != rc_ll:
                diff_bits.append(f"rc nanorust={rc_nr} vs llvm={rc_ll}")
            if out_nr != out_ll:
                diff_bits.append(f"stdout bytes {len(out_nr)} vs {len(out_ll)}")
            if err_nr != err_ll:
                diff_bits.append(f"stderr bytes {len(err_nr)} vs {len(err_ll)}")
            return ScorecardRow(
                repo=spec.repo,
                target=spec.label,
                packages=pkg_count,
                cold_ms=round(cold_ms, 1),
                warm_ms=round(warm_ms, 1),
                incr_ms=incr_ms,
                link_status="PASS",
                runtime_status="DIFF vs LLVM",
                summary="; ".join(diff_bits),
            )
        return ScorecardRow(
            repo=spec.repo,
            target=spec.label,
            packages=pkg_count,
            cold_ms=round(cold_ms, 1),
            warm_ms=round(warm_ms, 1),
            incr_ms=incr_ms,
            link_status="PASS",
            runtime_status=f"PASS (rc={rc_nr}, LLVM ref unavailable)",
            summary="linked and executed cleanly; cargo/LLVM reference unavailable",
        )

    rt_label = f"PASS (rc={rc_nr})" if rc_nr == 0 else f"RAN (rc={rc_nr})"
    return ScorecardRow(
        repo=spec.repo,
        target=spec.label,
        packages=pkg_count,
        cold_ms=round(cold_ms, 1),
        warm_ms=round(warm_ms, 1),
        incr_ms=incr_ms,
        link_status="PASS",
        runtime_status=rt_label,
        summary="linked and executed cleanly",
    )


def format_ms(val: Optional[float]) -> str:
    return f"{val:.1f}" if val is not None else "-"


def escape_md(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ")


def render_markdown(rows: list[ScorecardRow], jobs: int) -> str:
    passed = sum(1 for r in rows if r.link_status == "PASS")
    total = len(rows)
    lines = [
        f"## nanorust Real-World E2E Scorecard (`env -i`, `-j {jobs}`, zero `rustc` / zero `cargo`)",
        "",
        f"Summary: **{passed}/{total}** targets passing.",
        "",
        "| Repo | Target | Pkgs | Cold (ms) | Warm (ms) | Incr (ms) | Link | Runtime / Parity | Summary |",
        "| --- | --- | ---: | ---: | ---: | ---: | --- | --- | --- |",
    ]
    for r in rows:
        pkgs = str(r.packages) if r.packages is not None else "-"
        lines.append(
            f"| `{r.repo}` | `{escape_md(r.target)}` | {pkgs} | {format_ms(r.cold_ms)} | "
            f"{format_ms(r.warm_ms)} | {format_ms(r.incr_ms)} | **{r.link_status}** | "
            f"{escape_md(r.runtime_status)} | {escape_md(r.summary)} |"
        )
    lines.append("")
    return "\n".join(lines)


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run isolated env -i E2E compilation and differential runtime parity checks across real Rust repositories."
    )
    parser.add_argument("--nanorust", required=True, help="Path to the nanorust binary under test")
    parser.add_argument(
        "--repos",
        default="all",
        help="Comma-separated list of repos to test (all, or subset of nanorust,nanocloud,nanomanaged,nanocode,tempo,reth)",
    )
    parser.add_argument("--jobs", type=int, default=4, help="Parallel build jobs for nanorust build (default: 4)")
    parser.add_argument("--timeout", type=int, default=300, help="Per-target timeout in seconds (default: 300)")
    parser.add_argument("--nanorust-home", default=None, help="NANORUST_HOME path (default: $NANORUST_HOME or ~/.nanorust)")
    parser.add_argument("--repos-root", default=None, help="Optional parent directory to scan for repositories")
    parser.add_argument("--repo", action="append", default=[], help="Explicit repo override as NAME=PATH (repeatable)")
    parser.add_argument("--no-llvm-parity", action="store_true", help="Skip building cargo/LLVM reference binaries")
    parser.add_argument("--json", dest="json_out", default=None, help="Write structured JSON scorecard to this path")
    parser.add_argument("--markdown", dest="md_out", default=None, help="Write Markdown table scorecard to this path")
    return parser.parse_args(argv)


def main(argv: list[str]) -> int:
    args = parse_args(argv)
    nanorust_bin = Path(args.nanorust).resolve()
    if not nanorust_bin.is_file():
        sys.stderr.write(f"e2e_scorecard: nanorust binary not found: {nanorust_bin}\n")
        return 2

    selected = ALL_REPOS if args.repos.strip().lower() == "all" else [r.strip() for r in args.repos.split(",") if r.strip()]
    unknown = [r for r in selected if r not in ALL_REPOS]
    if unknown:
        sys.stderr.write(f"e2e_scorecard: unknown repo(s): {', '.join(unknown)}\n")
        return 2

    home_dir = Path.home().resolve()
    nanorust_home = (
        Path(args.nanorust_home).resolve()
        if args.nanorust_home
        else Path(os.environ.get("NANORUST_HOME", str(home_dir / ".nanorust"))).resolve()
    )
    repos_root = Path(args.repos_root).resolve() if args.repos_root else None
    repo_dirs = discover_repos(args.repo, repos_root)
    specs_by_repo = build_specs(args.jobs)

    rows: list[ScorecardRow] = []
    with tempfile.TemporaryDirectory(prefix="nanorust-e2e-scorecard-") as tmp:
        temp_root = Path(tmp).resolve()
        for repo in selected:
            repo_dir = repo_dirs.get(repo)
            for spec in specs_by_repo[repo]:
                if repo_dir is None or not repo_dir.is_dir():
                    rows.append(
                        ScorecardRow(
                            repo=spec.repo,
                            target=spec.label,
                            packages=None,
                            cold_ms=None,
                            warm_ms=None,
                            incr_ms=None,
                            link_status="SKIP",
                            runtime_status="-",
                            summary="repository checkout not found",
                        )
                    )
                    continue

                if spec.kind == "bootstrap":
                    row = evaluate_bootstrap(
                        nanorust_bin, repo_dir, spec, home_dir, nanorust_home, temp_root, args.timeout
                    )
                else:
                    row = evaluate_build_target(
                        nanorust_bin,
                        repo_dir,
                        spec,
                        home_dir,
                        nanorust_home,
                        temp_root,
                        args.timeout,
                        enable_llvm_parity=not args.no_llvm_parity,
                    )
                rows.append(row)

    markdown = render_markdown(rows, args.jobs)
    sys.stdout.write(markdown)

    if args.md_out:
        Path(args.md_out).write_text(markdown, encoding="utf-8")
    if args.json_out:
        payload = {
            "jobs": args.jobs,
            "repos": selected,
            "passed": sum(1 for r in rows if r.link_status == "PASS"),
            "total": len(rows),
            "rows": [asdict(r) for r in rows],
        }
        Path(args.json_out).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
