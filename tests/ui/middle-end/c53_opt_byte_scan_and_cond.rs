// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust-ir %llvm-objdump "%t.dir" | %FileCheck "%s"

// CHECK: OPT_BYTE_SCAN_ZMM_OK
// CHECK: OPT_RANGE_AND_BOOL_FOLD_OK
// CHECK: OPT_CONST_SLOT_PROMOTE_OK
// CHECK: OPT_MULTI_LATCH_BCE_OK
// CHECK: OPT_RUNTIME_AND_GUARD_PAGE_OK

#if 0
# PY_START
import pathlib
import subprocess
import sys

nanorust_ir = sys.argv[2]
root = pathlib.Path(sys.argv[4])

nir = r"""
data d0 "rc_table" local default align 8 const bytes "010000000000000082800000000000008a800000000000800080008000000080"

func f0 "deflate_match" export default c (ptr noalias(256), ptr noalias(256), i64) -> (i64) features 0x3ffff {
block0(v0: ptr, v1: ptr, v2: i64):
    v3 = iconst.i64 0
    jump block1(v3)
block1(v4: i64):
    v5 = icmp ult v4, v2
    brif v5, block2, block5
block2:
    v6 = bitcast.ptr v4
    v7 = iadd.ptr v0, v6
    v8 = load.i8 [v7 + 0] align 1
    v9 = iadd.ptr v1, v6
    v10 = load.i8 [v9 + 0] align 1
    v11 = icmp eq v8, v10
    brif v11, block3, block5
block3:
    v12 = iconst.i64 1
    v13 = iadd.i64 v4, v12
    jump block1(v13)
block5:
    return v4
}

func f1 "json_scan" export default c (ptr noalias(256), i64) -> (i64) features 0x3ffff {
block0(v0: ptr, v1: i64):
    v2 = iconst.i64 0
    jump block1(v2)
block1(v3: i64):
    v4 = icmp ult v3, v1
    brif v4, block2, block6
block2:
    v5 = bitcast.ptr v3
    v6 = iadd.ptr v0, v5
    v7 = load.i8 [v6 + 0] align 1
    v8 = iconst.i8 34
    v9 = icmp eq v7, v8
    brif v9, block6, block3
block3:
    v10 = iconst.i8 92
    v11 = icmp eq v7, v10
    brif v11, block6, block4
block4:
    v12 = iconst.i8 32
    v13 = icmp ult v7, v12
    brif v13, block6, block5
block5:
    v14 = iconst.i64 1
    v15 = iadd.i64 v3, v14
    jump block1(v15)
block6:
    return v3
}

func f2 "range_and_bool" export default c (i64, i8, i8) -> (i8) {
block0(v0: i64, v1: i8, v2: i8):
    v3 = iconst.i64 10
    v4 = iconst.i64 50
    v5 = icmp uge v0, v3
    v6 = icmp ule v0, v4
    v7 = band.i8 v5, v6
    v8 = iconst.i8 1
    v9 = band.i8 v1, v8
    v10 = band.i8 v2, v8
    v11 = select.i8 v7, v8, v9
    v12 = iconst.i8 0
    v13 = select.i8 v10, v11, v12
    return v13
}

func f3 "const_slot_lookup" export default c (i64) -> (i64) {
    ss0 = slot 32 align 8
block0(v0: i64):
    v1 = stack_addr ss0 + 0
    v2 = data_addr d0 + 0
    v3 = iconst.i64 32
    memcpy v1, v2, v3
    v4 = iconst.i64 3
    v5 = band.i64 v0, v4
    v6 = iconst.i64 3
    v7 = ishl.i64 v5, v6
    v8 = bitcast.ptr v7
    v9 = iadd.ptr v1, v8
    v10 = load.i64 [v9 + 0] align 8
    return v10
}

func f4 "multi_latch_bce" export default c (ptr, i64) -> (i64) {
block0(v0: ptr, v1: i64):
    v2 = iconst.i64 0
    v3 = iconst.i64 0
    jump block1(v2, v3)
block1(v4: i64, v5: i64):
    v6 = icmp ult v4, v1
    brif v6, block2, block7
block2:
    v7 = iconst.i64 64
    v8 = icmp uge v5, v7
    brif v8, block10, block3
block3:
    v9 = iconst.i64 1
    v10 = band.i64 v4, v9
    v11 = icmp eq v10, v2
    brif v11, block4, block5
block4:
    v22 = iadd.i64 v4, v9
    v12 = iconst.i64 60
    v13 = icmp ult v5, v12
    brif v13, block8, block1(v22, v5)
block8:
    v14 = iconst.i64 3
    v15 = ishl.i64 v5, v14
    v16 = bitcast.ptr v15
    v17 = iadd.ptr v0, v16
    store v4, [v17 + 0] align 8
    v18 = iadd.i64 v5, v9
    jump block1(v22, v18)
block5:
    v23 = iadd.i64 v4, v9
    v19 = icmp ugt v5, v2
    brif v19, block9, block1(v23, v5)
block9:
    v20 = isub.i64 v5, v9
    v24 = iconst.i64 3
    v25 = ishl.i64 v20, v24
    v26 = bitcast.ptr v25
    v27 = iadd.ptr v0, v26
    v28 = load.i64 [v27 + 0] align 8
    v29 = bxor.i64 v28, v4
    store v29, [v27 + 0] align 8
    jump block1(v23, v20)
block10 cold:
    trap
block7:
    return v5
}
"""

nir_path = root / "mid.nir"
nir_path.write_text(nir)

r_opt = subprocess.run([nanorust_ir, "opt", str(nir_path)], capture_output=True, text=True)
assert r_opt.returncode == 0, f"opt failed: {r_opt.stderr}"
opt_ir = r_opt.stdout

def func_ir(name):
    i = opt_ir.find(f'"{name}"')
    assert i != -1, f"missing {name}"
    start = opt_ir.rfind("func ", 0, i)
    end = opt_ir.find("\nfunc ", i)
    return opt_ir[start:end if end != -1 else len(opt_ir)]

dm = func_ir("deflate_match")
js = func_ir("json_scan")
assert dm.count("load.v128") >= 8 and "ctz.i64" in dm, f"deflate_match not 64B ZMM vectorized:\n{dm}"
assert js.count("load.v128") >= 4 and "ctz.i64" in js, f"json_scan not 64B ZMM vectorized:\n{js}"
print("OPT_BYTE_SCAN_ZMM_OK")

rb = func_ir("range_and_bool")
assert "select.i8" not in rb, f"bool select not folded:\n{rb}"
assert rb.count("icmp ") == 1, f"unsigned range band not folded to 1 icmp:\n{rb}"
print("OPT_RANGE_AND_BOOL_FOLD_OK")

cs = func_ir("const_slot_lookup")
assert "memcpy" not in cs and "data_addr d0" in cs, f"const data slot memcpy not eliminated:\n{cs}"
print("OPT_CONST_SLOT_PROMOTE_OK")

mb = func_ir("multi_latch_bce")
assert "trap" not in mb, f"multi-latch inductive BCE failed to eliminate trap:\n{mb}"
print("OPT_MULTI_LATCH_BCE_OK")

obj_o0 = root / "mid_o0.o"
obj_o3 = root / "mid_o3.o"
for flag, out in [([], obj_o0), (["--opt"], obj_o3)]:
    r = subprocess.run([nanorust_ir, "codegen"] + flag + ["x86_64-unknown-linux-gnu", str(nir_path), str(out)], capture_output=True, text=True)
    assert r.returncode == 0, f"codegen failed: {r.stderr}"

cpuinfo = pathlib.Path("/proc/cpuinfo").read_text() if pathlib.Path("/proc/cpuinfo").exists() else ""
has_avx512 = ("avx512f" in cpuinfo) and ("avx512bw" in cpuinfo)
if has_avx512:
    harness = root / "harness.c"
    harness.write_text(r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t deflate_match(const uint8_t*, const uint8_t*, uint64_t);
extern uint64_t json_scan(const uint8_t*, uint64_t);
extern uint8_t range_and_bool(uint64_t, uint8_t, uint8_t);
extern uint64_t const_slot_lookup(uint64_t);
extern uint64_t multi_latch_bce(uint64_t*, uint64_t);

int main(void) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *p1 = mmap(NULL, ps * 2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *p2 = mmap(NULL, ps * 2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    mprotect(p1 + ps, ps, PROT_NONE);
    mprotect(p2 + ps, ps, PROT_NONE);

    uint64_t h = 0x123456789abcdef0ULL;
    for (size_t len = 0; len <= 193; len++) {
        uint8_t *a = p1 + ps - len;
        uint8_t *b = p2 + ps - len;
        for (size_t i = 0; i < len; i++) {
            uint8_t v = (uint8_t)('a' + (i % 26));
            a[i] = v;
            b[i] = v;
        }
        uint64_t m_full = deflate_match(a, b, len);
        uint64_t j_full = json_scan(a, len);
        h = (h * 1315423911ULL) ^ m_full ^ (j_full << 17);
        if (len > 0) {
            size_t pos = (len * 7) % len;
            b[pos] ^= 1;
            uint64_t m_mis = deflate_match(a, b, len);
            a[pos] = (pos % 3 == 0) ? '"' : ((pos % 3 == 1) ? '\\' : 10);
            uint64_t j_mis = json_scan(a, len);
            h = (h * 1315423911ULL) ^ m_mis ^ (j_mis << 13);
        }
    }
    for (uint64_t x = 0; x < 70; x++) {
        for (uint8_t a = 0; a < 2; a++) {
            for (uint8_t b = 0; b < 2; b++) {
                h = (h * 33ULL) ^ range_and_bool(x, a, b);
            }
        }
    }
    for (uint64_t i = 0; i < 8; i++) {
        h ^= const_slot_lookup(i) * (i + 1);
    }
    uint64_t stk[64];
    memset(stk, 0, sizeof(stk));
    uint64_t sp = multi_latch_bce(stk, 200);
    h ^= sp;
    for (int i = 0; i < 64; i++) h = (h * 131ULL) ^ stk[i];
    printf("%016llx\n", (unsigned long long)h);
    return 0;
}
""")
    outs = []
    for name, obj in [("o0", obj_o0), ("o3", obj_o3)]:
        exe = root / f"run_{name}"
        r = subprocess.run(["cc", "-O2", str(harness), str(obj), "-o", str(exe)], capture_output=True, text=True)
        assert r.returncode == 0, f"link {name} failed: {r.stderr}"
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode == 0, f"exec {name} failed: {run.stderr}"
        outs.append(run.stdout.strip())
    assert outs[0] == outs[1], f"O0 vs O3 mismatch: {outs}"

print("OPT_RUNTIME_AND_GUARD_PAGE_OK")
# PY_END
#endif
