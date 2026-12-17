#!/usr/bin/env python3
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

DEFAULT_REPOS = [
    ("ripgrep", "https://github.com/BurntSushi/ripgrep", "15.1.0", ["build"]),
    ("harnesslang", "https://github.com/nanocodexyz/harnesslang", "f99f82dbbd25d5c94cc5f9cead201b6341848296", ["build", "--workspace", "--locked"]),
    ("nanoversion", "https://github.com/nanocodexyz/nanoversion", "4e3b2cdf7ae965c31a12860b8a95ff2d2f675be6", ["build", "--workspace", "--locked"]),
    ("nanoevolve", "https://github.com/nanocodexyz/nanoevolve", "725a086f634554618d4d4b6c87c4db5bf173247c", ["build", "--workspace"]),
    ("nanograde", "https://github.com/nanocodexyz/nanograde", "a1cd46a0459ae228f0a5065cd5d0cb57e4d5bb8f", ["build", "--workspace", "--locked"]),
    ("alloy-core", "https://github.com/alloy-rs/core", "9915ff24e26ec2d72c9fcf06cce446dc09fce62e", ["build", "--workspace", "--locked"]),
]

def find_sysroot_nrx(nr_home: Path):
    base = nr_home / "sysroot-export"
    if not base.is_dir():
        return None
    for child in sorted(base.iterdir()):
        if child.is_dir() and any(child.glob("*.nrx")):
            return child
    return None

def clone_repo(dest: Path, url: str, ref: str):
    if (dest / ".git").is_dir():
        return True
    dest.mkdir(parents=True, exist_ok=True)
    r = subprocess.run(["git", "clone", "--depth", "1", "--branch", ref, url, str(dest)], capture_output=True, text=True)
    if r.returncode == 0:
        return True
    shutil.rmtree(dest, ignore_errors=True)
    dest.mkdir(parents=True, exist_ok=True)
    cmds = [
        ["git", "init", "-q"],
        ["git", "remote", "add", "origin", url],
        ["git", "fetch", "--depth", "1", "origin", ref],
        ["git", "checkout", "-q", "FETCH_HEAD"],
    ]
    for cmd in cmds:
        if subprocess.run(cmd, cwd=dest, capture_output=True, text=True).returncode != 0:
            return False
    return True

def parse_cold_front_log(text: str):
    clean = len(re.findall(r"cold-front compiled cleanly", text))
    failed = len(re.findall(r"reason=nanorust-front:", text))
    ineligible = len(re.findall(r"reason=ineligible:", text))
    missing_deps = len(re.findall(r"missing_deps=", text))
    sig_errs = sum(int(m) for m in re.findall(r"sig_err=(\d+)", text))
    refused = sum(int(m) for m in re.findall(r"refused=(\d+)", text))
    return {
        "clean_crates": clean,
        "front_failed_crates": failed,
        "ineligible_crates": ineligible,
        "missing_dep_crates": missing_deps,
        "sig_err_total": sig_errs,
        "refused_total": refused,
    }

def run_repo(name, repo_dir, build_args, nanorust, nanorust_front, backend, sysroot, work_dir, timeout_s):
    out = {"repo": name}
    if sysroot and nanorust_front.is_file():
        cg_dir = work_dir / f"cg_{name}"
        shutil.rmtree(cg_dir, ignore_errors=True)
        cg_dir.mkdir(parents=True, exist_ok=True)
        t0 = time.monotonic()
        try:
            r = subprocess.run(
                [str(nanorust_front), "compile-graph", str(repo_dir), "--emit-dir", str(cg_dir), "--jobs", "4", "--deps", str(sysroot)],
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )
            wall_ms = round((time.monotonic() - t0) * 1000.0, 1)
            summary = [l for l in (r.stdout + r.stderr).splitlines() if l.startswith("compile-graph ")]
            out["compile_graph"] = {"exit": r.returncode, "wall_ms": wall_ms, "summary": summary[-1] if summary else ""}
        except subprocess.TimeoutExpired:
            out["compile_graph"] = {"exit": 124, "wall_ms": timeout_s * 1000.0, "summary": "timeout"}

    cf_dir = work_dir / f"cf_{name}"
    shutil.rmtree(cf_dir, ignore_errors=True)
    cf_dir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env.update({
        "CARGO_TARGET_DIR": str(cf_dir / "target"),
        "NANORUST_STORE": str(cf_dir / "store"),
        "NANORUST_BACKEND": str(backend),
        "NANORUST_BACKEND_BY_PATH": "1",
        "NANORUST_COLD_FRONT": "1",
        "NANORUST_TRACE_RUSTC": "1",
    })
    t0 = time.monotonic()
    try:
        r = subprocess.run([str(nanorust), *build_args], cwd=repo_dir, env=env, capture_output=True, text=True, timeout=timeout_s)
        wall_ms = round((time.monotonic() - t0) * 1000.0, 1)
        stats = parse_cold_front_log(r.stdout + "\n" + r.stderr)
        out["cold_front"] = {"exit": r.returncode, "wall_ms": wall_ms, **stats}
    except subprocess.TimeoutExpired:
        out["cold_front"] = {"exit": 124, "wall_ms": timeout_s * 1000.0}

    nat_dir = work_dir / f"nat_{name}"
    shutil.rmtree(nat_dir, ignore_errors=True)
    nat_dir.mkdir(parents=True, exist_ok=True)
    nenv = os.environ.copy()
    nenv.update({
        "CARGO_TARGET_DIR": str(nat_dir / "target"),
        "NANORUST_STORE": str(nat_dir / "store"),
    })
    t0 = time.monotonic()
    try:
        r = subprocess.run([str(nanorust), "build", "--native", "--no-rustc"], cwd=repo_dir, env=nenv, capture_output=True, text=True, timeout=timeout_s)
        wall_ms = round((time.monotonic() - t0) * 1000.0, 1)
        last = ((r.stderr or r.stdout).strip().splitlines() or [""])[-1]
        out["native_no_rustc"] = {"exit": r.returncode, "wall_ms": wall_ms, "tail": last[:200]}
    except subprocess.TimeoutExpired:
        out["native_no_rustc"] = {"exit": 124, "wall_ms": timeout_s * 1000.0, "tail": "timeout"}

    return out

def main():
    p = argparse.ArgumentParser(description="Measure nanorust cold-front and native --no-rustc ecosystem coverage.")
    p.add_argument("--nanorust", default="target/release/nanorust")
    p.add_argument("--nanorust-front", default="target/release/nanorust-front")
    p.add_argument("--backend", default="target/release/librustc_codegen_nanorust.so")
    p.add_argument("--repos", default="ripgrep,harnesslang,nanoversion")
    p.add_argument("--work", default="")
    p.add_argument("--timeout", type=int, default=120)
    p.add_argument("--json", action="store_true")
    args = p.parse_args()

    selected = set(r.strip() for r in args.repos.split(",") if r.strip())
    nr_home = Path(os.environ.get("NANORUST_HOME", str(Path.home() / ".nanorust")))
    sysroot = find_sysroot_nrx(nr_home)
    nanorust = Path(args.nanorust).resolve()
    nanorust_front = Path(args.nanorust_front).resolve()
    backend = Path(args.backend).resolve()

    tmp_ctx = tempfile.TemporaryDirectory(prefix="nanorust-eco-") if not args.work else None
    work_dir = Path(tmp_ctx.name) if tmp_ctx else Path(args.work).resolve()
    work_dir.mkdir(parents=True, exist_ok=True)

    results = []
    for name, url, ref, build_args in DEFAULT_REPOS:
        if name not in selected:
            continue
        repo_dir = work_dir / name
        if not clone_repo(repo_dir, url, ref):
            results.append({"repo": name, "error": "clone failed"})
            continue
        subprocess.run(["cargo", "fetch"], cwd=repo_dir, capture_output=True)
        results.append(run_repo(name, repo_dir, build_args, nanorust, nanorust_front, backend, sysroot, work_dir, args.timeout))

    if args.json:
        print(json.dumps(results, indent=2))
    else:
        print("| Repo | Cold-front exit | Clean crates | Front-failed | Missing deps | sig_err | refused | Wall (ms) | Native --no-rustc |")
        print("|------|-----------------|--------------|--------------|--------------|---------|---------|-----------|-------------------|")
        for r in results:
            cf = r.get("cold_front", {})
            nat = r.get("native_no_rustc", {})
            print(
                f"| {r['repo']} | {cf.get('exit', '-')} | {cf.get('clean_crates', '-')} | "
                f"{cf.get('front_failed_crates', '-')} | {cf.get('missing_dep_crates', '-')} | "
                f"{cf.get('sig_err_total', '-')} | {cf.get('refused_total', '-')} | "
                f"{cf.get('wall_ms', '-')} | exit={nat.get('exit', '-')} |"
            )

    if tmp_ctx is not None:
        tmp_ctx.cleanup()

if __name__ == "__main__":
    main()
