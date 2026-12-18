// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/pie" "%t/nopie"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" "%nanorust" "%t" | FileCheck "%s"
// CHECK: C53_PIE_OBJ_AND_RLIB_PATCH_OK
// CHECK: C53_NOPIE_OBJ_AND_RLIB_PATCH_OK
// CHECK: C53_MULTI_MEMBER_ARCHIVE_FALLBACK_OK

#if 0
# PY_START
import os
import pathlib
import re
import subprocess
import sys

nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
bd = pathlib.Path(nanorust).parent
ld_bin = bd / "nanorust-ld"
assert ld_bin.is_file(), f"missing {ld_bin}"

def run(cmd, env=None, check=True):
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise AssertionError(f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}")
    return r

cc = "cc"
crt_dir = pathlib.Path(run([cc, "-print-file-name=crt1.o"]).stdout.strip()).parent
gcc_dir = pathlib.Path(run([cc, "-print-file-name=crtbeginS.o"]).stdout.strip()).parent

main_c = r"""
#include <dlfcn.h>
#include <stdio.h>
extern int helper_tls(int x);
extern int rlib_calc(int x);
extern int pad_touch(void);
__attribute__((noinline)) int run_all(int x) {
    return helper_tls(x) + rlib_calc(x) + pad_touch();
}
int main(void) {
    void *h = dlopen(NULL, RTLD_LAZY);
    int r = run_all(5) + (h != NULL ? 1 : 0);
    if (h) dlclose(h);
    printf("OUT=%d\n", r);
    return 0;
}
"""

pad_c = """
unsigned char BIG_DATA[16 * 1024 * 1024] = { 3, 1, 4, 1 };
int pad_touch(void) { return BIG_DATA[0]; }
"""

def helper_src(mult, sq):
    return f"""
#include <math.h>
#include <pthread.h>
__thread int tls_state = 10;
int helper_tls(int x) {{
    tls_state += x * {mult};
    return tls_state + (int)sqrt({sq}.0);
}}
"""

def rlib_src(addend):
    return f"""
int rlib_calc(int x) {{ return x + {addend}; }}
"""

def run_mode(workdir, pie):
    env = os.environ.copy()
    env["NANORUST_LD_STRICT"] = "1"
    env["NANORUST_LD_STATS"] = "1"
    env["NANORUST_LD_INCREMENTAL"] = "1"
    (workdir / "main.c").write_text(main_c)
    (workdir / "pad.c").write_text(pad_c)
    (workdir / "helper.c").write_text(helper_src(1, 16))
    (workdir / "rlib_mod.c").write_text(rlib_src(100))
    cflags = ["-fPIC", "-funwind-tables", "-c"] if pie else ["-fno-pie", "-funwind-tables", "-c"]
    for name in ("main", "pad", "helper", "rlib_mod"):
        run([cc, *cflags, str(workdir / f"{name}.c"), "-o", str(workdir / f"{name}.o")])
    rlib_path = workdir / "libmod.rlib"
    if rlib_path.exists():
        rlib_path.unlink()
    run(["ar", "rcs", str(rlib_path), str(workdir / "rlib_mod.o")])

    out = workdir / "app"
    crt1 = crt_dir / ("Scrt1.o" if pie else "crt1.o")
    crtb = gcc_dir / ("crtbeginS.o" if pie else "crtbegin.o")
    crte = gcc_dir / ("crtendS.o" if pie else "crtend.o")
    ld_cmd = [
        str(ld_bin),
        "--eh-frame-hdr", "--build-id", "-m", "elf_x86_64",
        "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2",
    ]
    if pie:
        ld_cmd.append("-pie")
    ld_cmd += [
        "-o", str(out),
        str(crt1), str(crt_dir / "crti.o"), str(crtb),
        str(workdir / "main.o"), str(workdir / "helper.o"), str(workdir / "pad.o"),
        "--start-group", str(rlib_path), "--end-group",
        f"-L{gcc_dir}", f"-L{crt_dir}",
        "-lc", "-lm", "-lpthread", "-ldl", "-lgcc_s",
        str(crte), str(crt_dir / "crtn.o"),
    ]

    r0 = run(ld_cmd, env=env)
    assert out.stat().st_size >= 16 * 1024 * 1024, f"expected >=16MB binary, got {out.stat().st_size}"
    assert run([str(out)]).stdout.strip() == "OUT=128"

    (workdir / "helper.c").write_text(helper_src(3, 25))
    run([cc, *cflags, str(workdir / "helper.c"), "-o", str(workdir / "helper.o")])
    r1 = run(ld_cmd, env=env)
    m1 = re.search(r"nanorust-ld patched objects=1 total_ms=([0-9.]+)", r1.stderr)
    assert m1, f"expected in-place .o patch, stderr:\n{r1.stderr}"
    assert run([str(out)]).stdout.strip() == "OUT=139"

    (workdir / "rlib_mod.c").write_text(rlib_src(700))
    run([cc, *cflags, str(workdir / "rlib_mod.c"), "-o", str(workdir / "rlib_mod.o")])
    rlib_path.unlink()
    run(["ar", "rcs", str(rlib_path), str(workdir / "rlib_mod.o")])
    r2 = run(ld_cmd, env=env)
    m2 = re.search(r"nanorust-ld patched objects=1 total_ms=([0-9.]+)", r2.stderr)
    assert m2, f"expected in-place .rlib patch, stderr:\n{r2.stderr}"
    assert run([str(out)]).stdout.strip() == "OUT=739"
    return ld_cmd, rlib_path, cflags, out, env

run_mode(root / "pie", True)
print("C53_PIE_OBJ_AND_RLIB_PATCH_OK")

ld_cmd, rlib_path, cflags, out, env = run_mode(root / "nopie", False)
print("C53_NOPIE_OBJ_AND_RLIB_PATCH_OK")

(root / "nopie" / "extra.c").write_text("int extra_fn(void) { return 42; }\n")
(root / "nopie" / "rlib_mod.c").write_text("extern int extra_fn(void); int rlib_calc(int x) { return x + 900 + extra_fn(); }\n")
run([cc, *cflags, str(root / "nopie" / "extra.c"), "-o", str(root / "nopie" / "extra.o")])
run([cc, *cflags, str(root / "nopie" / "rlib_mod.c"), "-o", str(root / "nopie" / "rlib_mod.o")])
rlib_path.unlink()
run(["ar", "rcs", str(rlib_path), str(root / "nopie" / "rlib_mod.o"), str(root / "nopie" / "extra.o")])
r3 = run(ld_cmd, env=env)
assert "nanorust-ld full link:" in r3.stderr, f"expected full link fallback on multi-member archive, stderr:\n{r3.stderr}"
assert run([str(out)]).stdout.strip() == "OUT=981"
print("C53_MULTI_MEMBER_ARCHIVE_FALLBACK_OK")
# PY_END
#endif
