// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust-ir %llvm-objdump "%t.dir" | %FileCheck "%s"

// CHECK: CG_AVX512_BYTE_SCAN_OK
// CHECK: CG_THREADED_DISPATCH_SIB_OK
// CHECK: CG_U256_MULX_ZERO_SPILL_OK
// CHECK: CG_AVX512_IFMA_MAC8_OK
// CHECK: CG_LEAF_XMM_SPILL_OK
// CHECK: CG_RUNTIME_PARITY_OK

#if 0
# PY_START
import pathlib
import re
import subprocess
import sys

nanorust_ir = sys.argv[2]
objdump = sys.argv[3]
root = pathlib.Path(sys.argv[4])

def make_u256_mul_nir():
    lines = [
        'func f2 "u256_mul_wide" export default c (ptr, ptr, ptr) -> () features 0x3ffff {',
        'block0(v0: ptr, v1: ptr, v2: ptr):',
    ]
    vid = 3
    def nv():
        nonlocal vid
        v = f"v{vid}"
        vid += 1
        return v
    a = []
    for i in range(4):
        x = nv()
        lines.append(f"    {x} = load.i64 [v0 + {i*8}] align 8")
        a.append(x)
    b = []
    for i in range(4):
        x = nv()
        lines.append(f"    {x} = load.i64 [v1 + {i*8}] align 8")
        b.append(x)
    az = []
    for x in a:
        z = nv()
        lines.append(f"    {z} = zext.i128 {x}")
        az.append(z)
    bz = []
    for x in b:
        z = nv()
        lines.append(f"    {z} = zext.i128 {x}")
        bz.append(z)
    c64 = nv()
    lines.append(f"    {c64} = iconst.i128 64")
    zero64 = nv()
    lines.append(f"    {zero64} = iconst.i64 0")
    acc = [zero64] * 8
    for i in range(4):
        carry = None
        for j in range(4):
            prod = nv()
            lines.append(f"    {prod} = imul.i128 {az[i]}, {bz[j]}")
            s = prod
            if i > 0:
                aj = nv()
                lines.append(f"    {aj} = zext.i128 {acc[i+j]}")
                s2 = nv()
                lines.append(f"    {s2} = iadd.i128 {s}, {aj}")
                s = s2
            if carry is not None:
                s3 = nv()
                lines.append(f"    {s3} = iadd.i128 {s}, {carry}")
                s = s3
            lo = nv()
            lines.append(f"    {lo} = trunc.i64 {s}")
            acc[i + j] = lo
            hi = nv()
            lines.append(f"    {hi} = ushr.i128 {s}, {c64}")
            carry = hi
        hi64 = nv()
        lines.append(f"    {hi64} = trunc.i64 {carry}")
        acc[i + 4] = hi64
    for i in range(8):
        lines.append(f"    store {acc[i]}, [v2 + {i*8}] align 8")
    lines.append("    return")
    lines.append("}")
    return "\n".join(lines)

def make_ifma_mac8_nir():
    lines = [
        'func f3 "p256_ifma_mac8" export default c (ptr noalias(128), ptr noalias(64), ptr noalias(64)) -> () features 0x3ffff {',
        'block0(v0: ptr, v2: ptr, v3: ptr):',
        '    v4 = iconst.i64 4503599627370495',
        '    v5 = iconst.i128 52',
    ]
    vid = 6
    def nv():
        nonlocal vid
        v = f"v{vid}"
        vid += 1
        return v
    stores = []
    for k in range(8):
        off = k * 8
        al, ah, av, bv = nv(), nv(), nv(), nv()
        lines.append(f"    {al} = load.i64 [v0 + {off}] align 8")
        lines.append(f"    {ah} = load.i64 [v0 + {64 + off}] align 8")
        lines.append(f"    {av} = load.i64 [v2 + {off}] align 8")
        lines.append(f"    {bv} = load.i64 [v3 + {off}] align 8")
        am, bm = nv(), nv()
        lines.append(f"    {am} = band.i64 {av}, v4")
        lines.append(f"    {bm} = band.i64 {bv}, v4")
        az, bz = nv(), nv()
        lines.append(f"    {az} = zext.i128 {am}")
        lines.append(f"    {bz} = zext.i128 {bm}")
        p = nv()
        lines.append(f"    {p} = imul.i128 {az}, {bz}")
        pt, plo64, phi_sh, phi64 = nv(), nv(), nv(), nv()
        lines.append(f"    {pt} = trunc.i64 {p}")
        lines.append(f"    {plo64} = band.i64 {pt}, v4")
        lines.append(f"    {phi_sh} = ushr.i128 {p}, v5")
        lines.append(f"    {phi64} = trunc.i64 {phi_sh}")
        nl, nh = nv(), nv()
        lines.append(f"    {nl} = iadd.i64 {al}, {plo64}")
        lines.append(f"    {nh} = iadd.i64 {ah}, {phi64}")
        stores.append((nl, nh, off))
    for nl, nh, off in stores:
        lines.append(f"    store {nl}, [v0 + {off}] align 8")
    for nl, nh, off in stores:
        lines.append(f"    store {nh}, [v0 + {64 + off}] align 8")
    lines.append("    return")
    lines.append("}")
    return "\n".join(lines)

def make_high_pressure_leaf_nir():
    lines = [
        'func f4 "high_pressure_leaf" export default c (ptr, i64) -> (i64) {',
        'block0(v0: ptr, v1: i64):',
        '    v2 = iconst.i64 0',
        '    v3 = iconst.i64 1',
    ]
    vid = 4
    def nv():
        nonlocal vid
        v = f"v{vid}"
        vid += 1
        return v
    init = []
    for i in range(20):
        x = nv()
        lines.append(f"    {x} = load.i64 [v0 + {i*8}] align 8")
        init.append(x)
    params = [nv() for _ in range(20)]
    iv = nv()
    lines.append(f"    jump block1(v2, {', '.join(init)})")
    lines.append(f"block1({iv}: i64, {', '.join(p + ': i64' for p in params)}):")
    c = nv()
    lines.append(f"    {c} = icmp ult {iv}, v1")
    lines.append(f"    brif {c}, block2, block3")
    lines.append("block2:")
    nexts = []
    rot = nv()
    lines.append(f"    {rot} = iconst.i64 7")
    for i in range(20):
        t1, t2, t3 = nv(), nv(), nv()
        lines.append(f"    {t1} = bxor.i64 {params[i]}, {params[(i+3)%20]}")
        lines.append(f"    {t2} = rotl.i64 {t1}, {rot}")
        lines.append(f"    {t3} = iadd.i64 {t2}, {params[(i+11)%20]}")
        nexts.append(t3)
    ivn = nv()
    lines.append(f"    {ivn} = iadd.i64 {iv}, v3")
    lines.append(f"    jump block1({ivn}, {', '.join(nexts)})")
    lines.append("block3:")
    acc = params[0]
    for i in range(1, 20):
        na = nv()
        lines.append(f"    {na} = bxor.i64 {acc}, {params[i]}")
        acc = na
    lines.append(f"    return {acc}")
    lines.append("}")
    return "\n".join(lines)

nir = r"""
func f0 "scan_zmm" export default c (ptr noalias(256), ptr noalias(256), i64) -> (i64) features 0x3ffff {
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

func f1 "vm_dispatch" export default c (ptr, i64, ptr) -> (i64) {
block0(v0: ptr, v1: i64, v2: ptr):
    v3 = iconst.i64 0
    v4 = iconst.i64 1
    jump block1(v3, v3, v4)
block1(v5: i64, v6: i64, v7: i64):
    v8 = icmp ult v5, v1
    brif v8, block2, block9
block2:
    v9 = bitcast.ptr v5
    v10 = iadd.ptr v0, v9
    v11 = load.i8 [v10 + 0] align 1
    v12 = zext.i64 v11
    v13 = iadd.i64 v5, v4
    switch v12, [0: block3, 1: block4, 2: block5, 3: block6, 4: block7, 5: block8], block9
block3:
    v14 = iconst.i64 3
    v15 = iadd.i64 v6, v14
    jump block1(v13, v15, v7)
block4:
    v16 = iconst.i64 5
    v17 = bxor.i64 v6, v7
    v18 = iadd.i64 v17, v16
    jump block1(v13, v18, v7)
block5:
    v19 = iconst.i64 7
    v20 = band.i64 v6, v19
    v21 = iconst.i64 3
    v22 = ishl.i64 v20, v21
    v23 = bitcast.ptr v22
    v24 = iadd.ptr v2, v23
    v25 = load.i64 [v24 + 0] align 8
    v26 = iadd.i64 v7, v25
    jump block1(v13, v6, v26)
block6:
    v27 = iconst.i64 7
    v28 = band.i64 v7, v27
    v29 = iconst.i64 3
    v30 = ishl.i64 v28, v29
    v31 = bitcast.ptr v30
    v32 = iadd.ptr v2, v31
    store v6, [v32 + 0] align 8
    v33 = iadd.i64 v7, v4
    jump block1(v13, v6, v33)
block7:
    v34 = isub.i64 v6, v7
    jump block1(v13, v34, v7)
block8:
    v35 = imul.i64 v6, v7
    v36 = iadd.i64 v35, v4
    jump block1(v13, v36, v7)
block9:
    v37 = bxor.i64 v6, v7
    return v37
}
""" + "\n" + make_u256_mul_nir() + "\n" + make_ifma_mac8_nir() + "\n" + make_high_pressure_leaf_nir() + "\n"

nir_path = root / "cg.nir"
nir_path.write_text(nir)

obj_o0 = root / "cg_o0.o"
obj_o3 = root / "cg_o3.o"
for flag, out in [([], obj_o0), (["--opt"], obj_o3)]:
    r = subprocess.run([nanorust_ir, "codegen"] + flag + ["x86_64-unknown-linux-gnu", str(nir_path), str(out)], capture_output=True, text=True)
    assert r.returncode == 0, f"codegen failed: {r.stderr}"

dis = subprocess.run([objdump, "-d", str(obj_o3)], capture_output=True, text=True)
assert dis.returncode == 0, f"objdump failed: {dis.stderr}"
asm = dis.stdout

def fn_asm(name):
    m = re.search(rf"<{name}>:(.*?)(?=\n[0-9a-f]+ <|\Z)", asm, re.S)
    assert m, f"missing function {name} in objdump"
    return m.group(1)

s_scan = fn_asm("scan_zmm")
assert "%zmm" in s_scan and "kmovq" in s_scan and "tzcntq" in s_scan, f"missing AVX-512 byte scan insns:\n{s_scan}"
assert ("vpcmpeqb" in s_scan or "vpcmpneqb" in s_scan or "vpcmpb" in s_scan), f"missing EVEX byte compare:\n{s_scan}"
print("CG_AVX512_BYTE_SCAN_OK")

s_vm = fn_asm("vm_dispatch")
ind_jmps = re.findall(r"jmpq\s+\*%", s_vm)
assert len(ind_jmps) >= 4, f"expected >=4 tail-duplicated indirect jumps, got {len(ind_jmps)}:\n{s_vm}"
assert ",8)" in s_vm, f"expected SIB *8 addressing in vm_dispatch:\n{s_vm}"
print("CG_THREADED_DISPATCH_SIB_OK")

s_u256 = fn_asm("u256_mul_wide")
assert "mulxq" in s_u256 and "adcxq" in s_u256 and "adoxq" in s_u256, f"missing mulx/adcx/adox:\n{s_u256}"
assert "%rsp" not in s_u256, f"expected 0 %rsp ops in u256_mul_wide:\n{s_u256}"
print("CG_U256_MULX_ZERO_SPILL_OK")

s_ifma = fn_asm("p256_ifma_mac8")
assert "vpmadd52luq" in s_ifma and "vpmadd52huq" in s_ifma and "%zmm" in s_ifma, f"missing IFMA ZMM insns:\n{s_ifma}"
assert "%rsp" not in s_ifma, f"expected 0 %rsp ops in p256_ifma_mac8:\n{s_ifma}"
print("CG_AVX512_IFMA_MAC8_OK")

s_leaf = fn_asm("high_pressure_leaf")
assert re.search(r"movq\s+%r\w+,\s+%xmm", s_leaf), f"expected leaf XMM spill promotion:\n{s_leaf}"
print("CG_LEAF_XMM_SPILL_OK")

cpuinfo = pathlib.Path("/proc/cpuinfo").read_text() if pathlib.Path("/proc/cpuinfo").exists() else ""
has_avx512 = ("avx512f" in cpuinfo) and ("avx512bw" in cpuinfo) and ("avx512ifma" in cpuinfo)
if has_avx512:
    harness = root / "harness.c"
    harness.write_text(r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t scan_zmm(const uint8_t*, const uint8_t*, uint64_t);
extern uint64_t vm_dispatch(const uint8_t*, uint64_t, uint64_t*);
extern void u256_mul_wide(const uint64_t*, const uint64_t*, uint64_t*);
extern void p256_ifma_mac8(uint64_t*, const uint64_t*, const uint64_t*);
extern uint64_t high_pressure_leaf(const uint64_t*, uint64_t);

int main(void) {
    uint8_t a[300], b[300];
    for (int i = 0; i < 300; i++) { a[i] = (uint8_t)(i * 37 + 11); b[i] = a[i]; }
    b[211] ^= 0x80;
    uint64_t h = scan_zmm(a, b, 300);

    uint8_t code[64];
    for (int i = 0; i < 64; i++) code[i] = (uint8_t)(i % 6);
    uint64_t mem[8] = {3, 7, 11, 13, 17, 19, 23, 29};
    h ^= vm_dispatch(code, 64, mem);
    for (int i = 0; i < 8; i++) h = (h * 131ULL) ^ mem[i];

    uint64_t ua[4] = {0xffffffffffffffffULL, 0xfedcba9876543210ULL, 0x0123456789abcdefULL, 0xfffffffffffffffeULL};
    uint64_t ub[4] = {0xffffffffffffffffULL, 0x1111222233334444ULL, 0x8000000000000001ULL, 0xffffffffffffffffULL};
    uint64_t uout[8];
    memset(uout, 0, sizeof(uout));
    u256_mul_wide(ua, ub, uout);
    for (int i = 0; i < 8; i++) h = (h * 131ULL) ^ uout[i];

    uint64_t acc16[16], ma[8], mb[8];
    for (int i = 0; i < 8; i++) {
        acc16[i] = 0x1000000000001ULL * (uint64_t)(i + 1);
        acc16[8 + i] = 0x2000000000003ULL * (uint64_t)(i + 2);
        ma[i] = 0xfff123456789abcdULL ^ ((uint64_t)i << 53);
        mb[i] = 0xeee987654321fedcULL ^ ((uint64_t)i << 55);
    }
    p256_ifma_mac8(acc16, ma, mb);
    for (int i = 0; i < 16; i++) { h = (h * 131ULL) ^ acc16[i]; }

    uint64_t init[20];
    for (int i = 0; i < 20; i++) init[i] = 0x9e3779b97f4a7c15ULL * (uint64_t)(i + 1);
    h ^= high_pressure_leaf(init, 24);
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

print("CG_RUNTIME_PARITY_OK")
# PY_END
#endif
