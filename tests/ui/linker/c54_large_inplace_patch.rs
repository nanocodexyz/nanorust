// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/pie" "%t/nopie"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" "%nanorust" "%t" | FileCheck "%s"
// CHECK: C54_LARGE_64MB_PATCH_OK
// CHECK: C54_EH_FRAME_HDR_SORTED_OK
// CHECK: C54_NOPIE_LARGE_PATCH_OK

#if 0
# PY_START
import os
import pathlib
import re
import struct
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
#include <stdio.h>
#include <unwind.h>
extern int obj_fn(int x);
extern int rlib_a_fn(int x);
extern int rlib_b_fn(int x);
extern int pad_fn(void);

static _Unwind_Reason_Code trace_cb(struct _Unwind_Context *ctx, void *arg) {
    int *cnt = (int *)arg;
    (*cnt)++;
    (void)_Unwind_GetIP(ctx);
    return _URC_NO_REASON;
}

__attribute__((noinline)) int do_unwind_check(void) {
    int frames = 0;
    _Unwind_Backtrace(trace_cb, &frames);
    return frames;
}

int main(void) {
    int r = obj_fn(4) + rlib_a_fn(3) + rlib_b_fn(2) + pad_fn();
    int frames = do_unwind_check();
    printf("OUT=%d FRAMES_OK=%d\n", r, frames >= 2 ? 1 : 0);
    return 0;
}
"""

pad_c = """
unsigned char BIG_PAD[64 * 1024 * 1024] = { 5, 2, 7, 9 };
int pad_fn(void) { return BIG_PAD[0] + BIG_PAD[3]; }
"""

def obj_src(val, extra_stmts):
    body = "\n".join(f"    acc += (x ^ {i}) & 7;" for i in range(extra_stmts))
    return f"""
#include <unwind.h>
extern int do_unwind_check(void);
__attribute__((noinline)) int obj_fn(int x) {{
    int acc = x * {val};
{body}
    int f = do_unwind_check();
    return acc + (f >= 2 ? 1 : 0);
}}
"""

def rlib_src(name, mult, extra_stmts):
    body = "\n".join(f"    acc += (x + {i}) & 3;" for i in range(extra_stmts))
    return f"""
__attribute__((noinline)) int {name}(int x) {{
    int acc = x * {mult};
{body}
    return acc;
}}
"""

def verify_eh_frame_hdr_sorted(exe_path: pathlib.Path):
    data = exe_path.read_bytes()
    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
    shstr_off = struct.unpack_from("<Q", data, e_shoff + e_shstrndx * e_shentsize + 24)[0]
    eh_off = eh_size = None
    for i in range(e_shnum):
        ent = e_shoff + i * e_shentsize
        sh_name = struct.unpack_from("<I", data, ent)[0]
        end = data.index(b"\x00", shstr_off + sh_name)
        name = data[shstr_off + sh_name:end].decode("ascii", errors="ignore")
        if name == ".eh_frame_hdr":
            eh_off, eh_size = struct.unpack_from("<QQ", data, ent + 24)
            break
    assert eh_off is not None and eh_size >= 12, f"missing .eh_frame_hdr in {exe_path}"
    version, eh_enc, fde_enc, tbl_enc = struct.unpack_from("<BBBB", data, eh_off)
    assert version == 1 and fde_enc == 0x03 and tbl_enc == 0x3b, f"unexpected eh_frame_hdr header: {(version, eh_enc, fde_enc, tbl_enc)}"
    fde_count = struct.unpack_from("<I", data, eh_off + 8)[0]
    assert fde_count >= 4, f"too few FDEs: {fde_count}"
    pcs = []
    for i in range(fde_count):
        pc_rel, _fde_rel = struct.unpack_from("<ii", data, eh_off + 12 + i * 8)
        pcs.append(pc_rel)
    for i in range(1, len(pcs)):
        assert pcs[i] > pcs[i - 1], f".eh_frame_hdr not strictly ascending at {i}: {pcs[i-1]} >= {pcs[i]}"
    return fde_count

def test_mode(mode_dir: pathlib.Path, pie: bool):
    env = os.environ.copy()
    env["NANORUST_LD_STRICT"] = "1"
    env["NANORUST_LD_STATS"] = "1"
    env["NANORUST_LD_INCREMENTAL"] = "1"
    cflags = ["-O1", "-funwind-tables", "-fasynchronous-unwind-tables", "-ffunction-sections", "-fdata-sections", "-c"]
    cflags.append("-fPIC" if pie else "-fno-pie")

    (mode_dir / "main.c").write_text(main_c)
    (mode_dir / "pad.c").write_text(pad_c)
    (mode_dir / "obj.c").write_text(obj_src(10, 4))
    (mode_dir / "ra.c").write_text(rlib_src("rlib_a_fn", 5, 2))
    (mode_dir / "rb.c").write_text(rlib_src("rlib_b_fn", 7, 2))

    for stem in ("main", "pad", "obj", "ra", "rb"):
        run([cc, *cflags, str(mode_dir / f"{stem}.c"), "-o", str(mode_dir / f"{stem}.o")])
    ra_rlib = mode_dir / "libra.rlib"
    rb_rlib = mode_dir / "librb.rlib"
    run(["ar", "rcs", str(ra_rlib), str(mode_dir / "ra.o")])
    run(["ar", "rcs", str(rb_rlib), str(mode_dir / "rb.o")])

    exe = mode_dir / "app"
    crt1 = crt_dir / ("Scrt1.o" if pie else "crt1.o")
    crtb = gcc_dir / ("crtbeginS.o" if pie else "crtbegin.o")
    crte = gcc_dir / ("crtendS.o" if pie else "crtend.o")
    ld_cmd = [
        str(ld_bin),
        "--eh-frame-hdr", "--build-id", "-m", "elf_x86_64",
        "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2",
        *(["-pie"] if pie else []),
        "-o", str(exe),
        str(crt1), str(crt_dir / "crti.o"), str(crtb),
        str(mode_dir / "main.o"), str(mode_dir / "pad.o"), str(mode_dir / "obj.o"),
        "--start-group", str(ra_rlib), str(rb_rlib), "--end-group",
        f"-L{gcc_dir}", f"-L{crt_dir}",
        "-lc", "-lm", "-lpthread", "-ldl", "-lgcc_s",
        str(crte), str(crt_dir / "crtn.o"),
    ]
    run(ld_cmd, env=env)
    assert exe.stat().st_size >= 64 * 1024 * 1024, f"expected >=64 MiB binary, got {exe.stat().st_size}"
    out0 = run([str(exe)]).stdout.strip()
    assert "FRAMES_OK=1" in out0, f"initial unwind failed: {out0}"
    verify_eh_frame_hdr_sorted(exe)

    (mode_dir / "obj.c").write_text(obj_src(20, 48))
    (mode_dir / "ra.c").write_text(rlib_src("rlib_a_fn", 11, 24))
    (mode_dir / "rb.c").write_text(rlib_src("rlib_b_fn", 13, 24))
    for stem in ("obj", "ra", "rb"):
        run([cc, *cflags, str(mode_dir / f"{stem}.c"), "-o", str(mode_dir / f"{stem}.o")])
    ra_rlib.unlink()
    rb_rlib.unlink()
    run(["ar", "rcs", str(ra_rlib), str(mode_dir / "ra.o")])
    run(["ar", "rcs", str(rb_rlib), str(mode_dir / "rb.o")])

    r_p1 = run(ld_cmd, env=env)
    m1 = re.search(r"nanorust-ld patched objects=3 total_ms=([0-9.]+)", r_p1.stderr)
    assert m1, f"expected simultaneous 3-object in-place patch, stderr:\n{r_p1.stderr}"
    out1 = run([str(exe)]).stdout.strip()
    assert out1 != out0 and "FRAMES_OK=1" in out1, f"patch 1 runtime mismatch: {out0} -> {out1}"
    verify_eh_frame_hdr_sorted(exe)

    prev = out1
    for rnd, (val, stmts) in enumerate([(30, 2), (40, 2), (50, 64)], start=2):
        (mode_dir / "obj.c").write_text(obj_src(val, stmts))
        run([cc, *cflags, str(mode_dir / "obj.c"), "-o", str(mode_dir / "obj.o")])
        r_pn = run(ld_cmd, env=env)
        mn = re.search(r"nanorust-ld patched objects=1 total_ms=([0-9.]+)", r_pn.stderr)
        assert mn, f"round {rnd} fell back, stderr:\n{r_pn.stderr}"
        out_n = run([str(exe)]).stdout.strip()
        assert out_n != prev and "FRAMES_OK=1" in out_n, f"round {rnd} mismatch: {prev} -> {out_n}"
        prev = out_n
        verify_eh_frame_hdr_sorted(exe)

test_mode(root / "pie", True)
print("C54_LARGE_64MB_PATCH_OK")
print("C54_EH_FRAME_HDR_SORTED_OK")
test_mode(root / "nopie", False)
print("C54_NOPIE_LARGE_PATCH_OK")
# PY_END
#endif
