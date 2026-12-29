"""Compile an inert standalone package outside the compiler workspace."""

from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def check(driver, package, jobs, phase, expected):
    target = package / f"target-{jobs}"
    home = package / f"home-{jobs}"
    home.mkdir(exist_ok=True)
    env = dict(PATH="/nonexistent", HOME=str(home), NANORUST_HOME=str(home),
               NANORUST_REMOTE="off", NANORUST_MAX_THREADS=str(jobs))
    result = subprocess.run(
        [driver, "check", "--standalone", "-j", str(jobs), "--target-dir", target],
        env=env, cwd=package, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, timeout=15,
    )
    log = result.stdout
    print(package.name, jobs, phase, result.returncode, log.strip())
    if expected:
        if result.returncode != 1 or expected not in log or f"crate '{package.name}'" not in log:
            raise SystemExit("unexpected standalone diagnostic")
        return log
    receipt = "0 cached, 1 compiled" if phase == "cold" else "1 cached, 0 compiled"
    if result.returncode or f"1 crates ({receipt}, 0 linked, 0 build-scripts)" not in log:
        raise SystemExit("expected one isolated compile-only target")
    obj, = target.glob("native/debug/cache/*.o")
    digest = sha256(obj.read_bytes()).hexdigest()
    print("object", digest)
    return digest


def main():
    driver, fixture = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
    source = "".join(line for line in fixture.read_text().splitlines(True) if not line.startswith("//"))
    cases = [
        ("once_path", source, ""),
        ("owned_path", source.replace("collect(&dir,", "collect(dir,"), "mismatched types"),
        ("wrong_tail", source.replace("chain(TAIL)", "chain([1u32])"), "mismatched types"),
    ]
    with tempfile.TemporaryDirectory(prefix="once-path-") as scratch:
        root = Path(scratch).resolve()
        if any((parent / "Cargo.toml").exists() for parent in root.parents):
            raise SystemExit("choose a temporary directory outside a Cargo workspace")
        for name, body, expected in cases:
            package = root / name
            (package / "src").mkdir(parents=True)
            (package / "src/main.rs").write_text(body)
            (package / "Cargo.toml").write_text(
                f'[package]\nname="{name}"\nversion="0.1.0"\nedition="2024"\nbuild=false\n')
            results = []
            for jobs in (1, 2):
                cold = check(driver, package, jobs, "cold", expected)
                if not expected and check(driver, package, jobs, "warm", expected) != cold:
                    raise SystemExit(f"{name} changed after cache reuse")
                results.append(cold)
            if results[0] != results[1]:
                raise SystemExit(f"{name} differed between thread counts")


if __name__ == "__main__":
    main()
