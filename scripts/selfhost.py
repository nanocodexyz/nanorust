#!/usr/bin/env python3
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
BINARIES = [
    "nanorust",
    "nanorust-front",
    "nanorust-ld",
    "nanorust-export",
    "nanorust-jit",
    "nanorust-ir",
    "nanorust-syntax",
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def clean_env(home: str, store_dir: Path | None = None) -> dict[str, str]:
    env = {"HOME": home, "PATH": "/usr/bin:/bin"}
    if store_dir is not None:
        env["NANORUST_STORE"] = str(store_dir)
    return env


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, float, str, str]:
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    return proc.returncode, dt, proc.stdout, proc.stderr


def build_stage(
    stage_name: str,
    compiler: Path,
    out_dir: Path,
    build_dir: Path,
    store_dir: Path,
    bins: list[str],
    jobs: int,
    release: bool,
    home: str,
) -> dict[str, dict]:
    if out_dir.exists():
        shutil.rmtree(out_dir)
    if build_dir.exists():
        shutil.rmtree(build_dir)
    if store_dir.exists():
        shutil.rmtree(store_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    build_dir.mkdir(parents=True, exist_ok=True)
    store_dir.mkdir(parents=True, exist_ok=True)

    env = clean_env(home, store_dir)
    profile_dir = "release" if release else "debug"
    results: dict[str, dict] = {}
    stage_t0 = time.perf_counter()

    print(f"=== {stage_name}: compiler={compiler} jobs={jobs} profile={profile_dir} ===", flush=True)
    for name in bins:
        cmd = [
            "env",
            "-i",
            f"HOME={home}",
            "PATH=/usr/bin:/bin",
            f"NANORUST_STORE={store_dir}",
            str(compiler),
            "build",
            "-j",
            str(jobs),
            "--target-dir",
            str(build_dir),
            "--bin",
            name,
        ]
        if release:
            cmd.append("--release")
        rc, dt, stdout, stderr = run_cmd(cmd, ROOT, env)
        built = build_dir / profile_dir / name
        if rc == 0 and built.is_file():
            dst = out_dir / name
            shutil.copy2(built, dst)
            size = dst.stat().st_size
            digest = sha256_file(dst)
            results[name] = {
                "ok": True,
                "wall_s": dt,
                "size": size,
                "sha256": digest,
                "path": dst,
                "error": None,
            }
            print(
                f"  [ok]   {name:<16} {dt*1000:8.1f} ms  {size:10d} B  sha256={digest[:16]}...",
                flush=True,
            )
        else:
            combined = (stderr or stdout).strip()
            last_lines = "\n".join(combined.splitlines()[-8:]) if combined else f"exit code {rc}"
            results[name] = {
                "ok": False,
                "wall_s": dt,
                "size": 0,
                "sha256": None,
                "path": None,
                "error": last_lines,
            }
            print(f"  [FAIL] {name:<16} {dt*1000:8.1f} ms  rc={rc}", flush=True)
            for line in last_lines.splitlines():
                print(f"         {line}", flush=True)

    stage_dt = time.perf_counter() - stage_t0
    ok_count = sum(1 for r in results.values() if r["ok"])
    print(f"--- {stage_name} summary: {ok_count}/{len(bins)} built in {stage_dt:.2f}s ---", flush=True)
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description="True Stage-0 -> Stage-1 -> Stage-2 -> Stage-3 nanorust self-hosting verification")
    parser.add_argument("--stage0", type=Path, default=ROOT / "target/release/nanorust", help="Stage-0 nanorust binary")
    parser.add_argument("--out-dir", type=Path, default=ROOT / "target/selfhost", help="Output directory for stage artifacts")
    parser.add_argument("--jobs", "-j", type=int, default=4, help="Parallel jobs")
    parser.add_argument("--release", action="store_true", help="Pass --release to nanorust build")
    parser.add_argument("--bins", nargs="+", default=BINARIES, help="Binaries to build")
    args = parser.parse_args()

    stage0 = args.stage0.resolve()
    if not stage0.is_file():
        print(f"selfhost: missing Stage-0 binary: {stage0}", file=sys.stderr)
        return 2

    home = os.environ.get("HOME", "")
    if not home:
        print("selfhost: HOME must be set", file=sys.stderr)
        return 2

    out_root = args.out_dir.resolve()
    stage1_dir = out_root / "stage1"
    stage2_dir = out_root / "stage2"
    stage3_dir = out_root / "stage3"
    work_dir = out_root / "work"

    # Stage 0 -> Stage 1
    s1 = build_stage(
        "Stage 0 -> Stage 1",
        stage0,
        stage1_dir,
        work_dir / "stage1-build",
        work_dir / "stage1-store",
        args.bins,
        args.jobs,
        args.release,
        home,
    )

    stage1_nanorust = stage1_dir / "nanorust"
    stage1_front = stage1_dir / "nanorust-front"
    stage1_ld = stage1_dir / "nanorust-ld"
    blockers: list[str] = []
    for name, info in s1.items():
        if not info["ok"]:
            blockers.append(f"Stage 1 {name}: {info['error']}")

    if not stage1_nanorust.is_file() or not stage1_front.is_file() or not stage1_ld.is_file():
        print("=== SELFHOST BLOCKED AT STAGE 1 ===", flush=True)
        for b in blockers:
            print(f"  BLOCKER: {b}", flush=True)
        return 1

    # Stage 1 bootstrap --verify --jobs N
    print(f"=== Stage 1 bootstrap --verify --jobs {args.jobs} ===", flush=True)
    bs_out = work_dir / "stage1-bootstrap"
    if bs_out.exists():
        shutil.rmtree(bs_out)
    bs_cmd = [
        "env",
        "-i",
        f"HOME={home}",
        "PATH=/usr/bin:/bin",
        str(stage1_nanorust),
        "bootstrap",
        "--verify",
        "--jobs",
        str(args.jobs),
        "--out-dir",
        str(bs_out),
    ]
    bs_rc, bs_dt, bs_out_txt, bs_err_txt = run_cmd(bs_cmd, ROOT, clean_env(home))
    if bs_rc != 0:
        print(f"  [FAIL] stage1 bootstrap --verify ({bs_dt:.2f}s) rc={bs_rc}", flush=True)
        print((bs_err_txt or bs_out_txt).strip(), flush=True)
        return 1
    print(f"  [ok]   stage1 bootstrap --verify ({bs_dt:.2f}s): {bs_out_txt.strip()}", flush=True)

    # Stage 1 -> Stage 2
    s2 = build_stage(
        "Stage 1 -> Stage 2",
        stage1_nanorust,
        stage2_dir,
        work_dir / "stage2-build",
        work_dir / "stage2-store",
        args.bins,
        args.jobs,
        args.release,
        home,
    )
    for name, info in s2.items():
        if not info["ok"]:
            blockers.append(f"Stage 2 {name}: {info['error']}")
    stage2_nanorust = stage2_dir / "nanorust"
    if not stage2_nanorust.is_file() or any(not info["ok"] for info in s2.values()):
        print("=== SELFHOST BLOCKED AT STAGE 2 ===", flush=True)
        for b in blockers:
            print(f"  BLOCKER: {b}", flush=True)
        return 1

    # Stage 2 -> Stage 3
    s3 = build_stage(
        "Stage 2 -> Stage 3",
        stage2_nanorust,
        stage3_dir,
        work_dir / "stage3-build",
        work_dir / "stage3-store",
        args.bins,
        args.jobs,
        args.release,
        home,
    )
    for name, info in s3.items():
        if not info["ok"]:
            blockers.append(f"Stage 3 {name}: {info['error']}")
    if any(not info["ok"] for info in s3.values()):
        print("=== SELFHOST BLOCKED AT STAGE 3 ===", flush=True)
        for b in blockers:
            print(f"  BLOCKER: {b}", flush=True)
        return 1

    # Stage 2 == Stage 3 SHA-256 bit-identity check
    print("=== Stage 2 == Stage 3 Fixed-Point Verification ===", flush=True)
    mismatches = 0
    for name in args.bins:
        h2 = s2[name]["sha256"]
        h3 = s3[name]["sha256"]
        sz2 = s2[name]["size"]
        sz3 = s3[name]["size"]
        if h2 == h3 and sz2 == sz3:
            print(f"  [MATCH]    {name:<16} {sz2:10d} B  sha256={h2}", flush=True)
        else:
            mismatches += 1
            print(
                f"  [MISMATCH] {name:<16} s2={sz2}B ({h2}) != s3={sz3}B ({h3})",
                flush=True,
            )

    if mismatches > 0:
        print(f"SELFHOST_FIXED_POINT_FAILED mismatches={mismatches}", flush=True)
        return 1

    print(f"SELFHOST_FIXED_POINT_OK binaries={len(args.bins)} stage2==stage3", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
