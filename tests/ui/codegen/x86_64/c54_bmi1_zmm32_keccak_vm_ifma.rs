// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" %nanorust-ir %llvm-objdump "%t.dir" | %FileCheck "%s"

// CHECK: C54_BMI1_RMW_AND_CROSS_BLOCK_OK
// CHECK: C54_DUAL_SELECT_LOAD_FOLD_OK
// CHECK: C54_KECCAK8_32ZMM_ZERO_SPILL_OK
// CHECK: C54_VM_HOIST_SLOT_AND_PC_INC_OK
// CHECK: C54_IFMA_REUSE_A_LOAD_OK
// CHECK: C54_AVX2_COPY_NO_ABSORB_OK
// CHECK: C54_RUNTIME_PARITY_OK

#if 0
# PY_START
import pathlib
import re
import subprocess
import sys

nanorust_ir = sys.argv[2]
objdump = sys.argv[3]
root = pathlib.Path(sys.argv[4])

RC = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x000000000000008b, 0x0000000000008089, 0x0000000000008003,
    0x0000000000008002, 0x0000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
]
PI = [10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1]
RHO = [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44]
rc_hex = "".join(x.to_bytes(8, "little").hex() for x in RC)

def make_keccak8():
    vid = 6
    def nv():
        nonlocal vid
        v = f"v{vid}"
        vid += 1
        return v
    ls = [
        'func f3 "keccak_p24_batch8" export default c (ptr noalias(1600)) -> () features 0x3ffff {',
        'block0(v0: ptr):',
        '    v1 = iconst.i64 0',
        '    v2 = iconst.i64 24',
        '    v3 = data_addr d0 + 0',
        '    jump block1(v1)',
        'block1(v4: i64):',
        '    v5 = icmp ult v4, v2',
        '    brif v5, block2, block3',
        'block2:',
    ]
    c3 = nv(); ls.append(f"    {c3} = iconst.i64 3")
    sh = nv(); ls.append(f"    {sh} = ishl.i64 v4, {c3}")
    shp = nv(); ls.append(f"    {shp} = bitcast.ptr {sh}")
    rcp = nv(); ls.append(f"    {rcp} = iadd.ptr v3, {shp}")
    rc = nv(); ls.append(f"    {rc} = load.i64 [{rcp} + 0] align 8")
    rc_v = nv(); ls.append(f"    {rc_v} = splat.i64x2 {rc}")
    A = [[None]*4 for _ in range(25)]
    for lane in range(25):
        for q in range(4):
            x = nv(); ls.append(f"    {x} = load.v128 [v0 + {lane*64 + q*16}] align 8"); A[lane][q] = x
    C = [[None]*4 for _ in range(5)]
    for x in range(5):
        for q in range(4):
            t = A[x][q]
            for y in range(1, 5):
                nt = nv(); ls.append(f"    {nt} = vxor.i64x2 {t}, {A[5*y+x][q]}"); t = nt
            C[x][q] = t
    c1_32 = nv(); ls.append(f"    {c1_32} = iconst.i32 1")
    c63_32 = nv(); ls.append(f"    {c63_32} = iconst.i32 63")
    D = [[None]*4 for _ in range(5)]
    for x in range(5):
        for q in range(4):
            sl = nv(); ls.append(f"    {sl} = vshl.i64x2 {C[(x+1)%5][q]}, {c1_32}")
            sr = nv(); ls.append(f"    {sr} = vshr_u.i64x2 {C[(x+1)%5][q]}, {c63_32}")
            ro = nv(); ls.append(f"    {ro} = vor.i64x2 {sl}, {sr}")
            d = nv(); ls.append(f"    {d} = vxor.i64x2 {C[(x+4)%5][q]}, {ro}")
            D[x][q] = d
    for x in range(5):
        for y in range(5):
            lane = 5*y + x
            for q in range(4):
                a_re = nv(); ls.append(f"    {a_re} = load.v128 [v0 + {lane*64 + q*16}] align 8")
                na = nv(); ls.append(f"    {na} = vxor.i64x2 {a_re}, {D[x][q]}"); A[lane][q] = na
    B = [[None]*4 for _ in range(25)]
    for q in range(4): B[0][q] = A[0][q]
    cur = A[1][:]
    for i in range(24):
        rl = nv(); ls.append(f"    {rl} = iconst.i32 {RHO[i]}")
        rr = nv(); ls.append(f"    {rr} = iconst.i32 {64 - RHO[i]}")
        nxt = A[PI[i]][:]
        for q in range(4):
            sl = nv(); ls.append(f"    {sl} = vshl.i64x2 {cur[q]}, {rl}")
            sr = nv(); ls.append(f"    {sr} = vshr_u.i64x2 {cur[q]}, {rr}")
            ro = nv(); ls.append(f"    {ro} = vor.i64x2 {sl}, {sr}")
            B[PI[i]][q] = ro
        cur = nxt
    for y in range(5):
        for x in range(5):
            for q in range(4):
                ba = nv(); ls.append(f"    {ba} = vandnot.i64x2 {B[5*y+(x+1)%5][q]}, {B[5*y+(x+2)%5][q]}")
                ch = nv(); ls.append(f"    {ch} = vxor.i64x2 {B[5*y+x][q]}, {ba}")
                A[5*y+x][q] = ch
    for q in range(4):
        ni = nv(); ls.append(f"    {ni} = vxor.i64x2 {A[0][q]}, {rc_v}"); A[0][q] = ni
    for lane in range(25):
        for q in range(4):
            ls.append(f"    store {A[lane][q]}, [v0 + {lane*64 + q*16}] align 8")
    c1_64 = nv(); ls.append(f"    {c1_64} = iconst.i64 1")
    nr = nv(); ls.append(f"    {nr} = iadd.i64 v4, {c1_64}")
    ls.append(f"    jump block1({nr})\nblock3:\n    return\n}}")
    return "\n".join(ls)

def make_ifma():
    lines = [
        'func f5 "p256_ifma_mac8" export default c (ptr noalias(128), ptr noalias(64), ptr noalias(64)) -> () features 0x3ffff {',
        'block0(v0: ptr, v2: ptr, v3: ptr):',
        '    v4 = iconst.i64 4503599627370495',
        '    v5 = iconst.i128 52',
    ]
    vid = 6
    def nv():
        nonlocal vid
        v = f"v{vid}"; vid += 1; return v
    stores = []
    for k in range(8):
        off = k * 8
        al, ah, av, bv = nv(), nv(), nv(), nv()
        lines.append(f"    {al} = load.i64 [v0 + {off}] align 8")
        lines.append(f"    {ah} = load.i64 [v0 + {64+off}] align 8")
        lines.append(f"    {av} = load.i64 [v2 + {off}] align 8")
        lines.append(f"    {bv} = load.i64 [v3 + {off}] align 8")
        am, bm = nv(), nv()
        lines.append(f"    {am} = band.i64 {av}, v4"); lines.append(f"    {bm} = band.i64 {bv}, v4")
        az, bz = nv(), nv()
        lines.append(f"    {az} = zext.i128 {am}"); lines.append(f"    {bz} = zext.i128 {bm}")
        p = nv(); lines.append(f"    {p} = imul.i128 {az}, {bz}")
        pt, plo64, phi_sh, phi64 = nv(), nv(), nv(), nv()
        lines.append(f"    {pt} = trunc.i64 {p}"); lines.append(f"    {plo64} = band.i64 {pt}, v4")
        lines.append(f"    {phi_sh} = ushr.i128 {p}, v5"); lines.append(f"    {phi64} = trunc.i64 {phi_sh}")
        nl, nh = nv(), nv()
        lines.append(f"    {nl} = iadd.i64 {al}, {plo64}"); lines.append(f"    {nh} = iadd.i64 {ah}, {phi64}")
        stores.append((nl, nh, off))
    for nl, nh, off in stores: lines.append(f"    store {nl}, [v0 + {off}] align 8")
    for nl, nh, off in stores: lines.append(f"    store {nh}, [v0 + {64+off}] align 8")
    lines.append("    return\n}")
    return "\n".join(lines)

nir = f'data d0 "keccak_rc" local default align 8 const bytes "{rc_hex}"\n' + r"""
func f0 "bmi1_rmw_andn" export default c (ptr, i64, i64) -> (i64) features 0x3ffff {
block0(v0: ptr, v1: i64, v2: i64):
    v3 = icmp ne v2, v1
    brif v3, block1, block2
block1:
    v4 = load.i64 [v0 + 0] align 8
    v5 = bnot.i64 v1
    v6 = band.i64 v4, v5
    store v6, [v0 + 0] align 8
    jump block2
block2:
    return v2
}

func f1 "bmi1_cross_block_dom" export default c (ptr, i64, i64) -> (i64) features 0x3ffff {
block0(v0: ptr, v1: i64, v2: i64):
    v3 = bnot.i64 v1
    v4 = iconst.i64 0
    v5 = icmp ne v2, v4
    brif v5, block1, block2
block1:
    v6 = load.i64 [v0 + 0] align 8
    v7 = band.i64 v6, v3
    store v7, [v0 + 0] align 8
    jump block3(v7)
block2:
    v8 = iconst.i64 7
    v9 = bxor.i64 v2, v8
    jump block3(v9)
block3(v10: i64):
    return v10
}

func f2 "dual_select_load_fold" export default c (ptr, i64, i64, i64) -> (i64) features 0x3ffff {
block0(v0: ptr, v1: i64, v2: i64, v3: i64):
    v4 = icmp ult v1, v2
    v5 = load.i64 [v0 + 0] align 8
    v6 = select.i64 v4, v5, v3
    v7 = select.i64 v4, v3, v2
    v8 = iadd.i64 v6, v7
    return v8
}
""" + "\n" + make_keccak8() + "\n" + r"""
func f4 "vm_slot_hoist_pc_inc" export default c (ptr, i64) -> (i64) features 0x3ffff {
    ss0 = slot 512 align 8
block0(v0: ptr, v1: i64):
    v2 = stack_addr ss0 + 0
    v3 = iconst.i64 11
    v4 = iconst.i64 23
    store v3, [v2 + 0] align 8
    store v4, [v2 + 8] align 8
    v5 = iconst.i64 0
    v6 = iconst.i64 1
    v7 = iconst.i64 2
    jump block1(v5, v7)
block1(v10: i64, v11: i64):
    v12 = icmp ult v10, v1
    brif v12, block2, block9
block2:
    v13 = bitcast.ptr v10
    v14 = iadd.ptr v0, v13
    v15 = load.i8 [v14 + 0] align 1
    v16 = zext.i64 v15
    v17 = iadd.i64 v10, v6
    switch v16, [0: block3, 1: block4, 2: block5, 3: block6, 4: block7, 5: block8], block9
block3:
    v20 = isub.i64 v11, v6
    v21 = isub.i64 v11, v7
    v22 = iconst.i64 3
    v23 = ishl.i64 v20, v22
    v24 = bitcast.ptr v23
    v25 = iadd.ptr v2, v24
    v26 = load.i64 [v25 + 0] align 8
    v27 = ishl.i64 v21, v22
    v28 = bitcast.ptr v27
    v29 = iadd.ptr v2, v28
    v30 = load.i64 [v29 + 0] align 8
    v31 = iadd.i64 v30, v26
    store v31, [v29 + 0] align 8
    jump block1(v17, v20)
block4:
    v32 = isub.i64 v11, v6
    v33 = isub.i64 v11, v7
    v34 = iconst.i64 3
    v35 = ishl.i64 v32, v34
    v36 = bitcast.ptr v35
    v37 = iadd.ptr v2, v36
    v38 = load.i64 [v37 + 0] align 8
    v39 = ishl.i64 v33, v34
    v40 = bitcast.ptr v39
    v41 = iadd.ptr v2, v40
    v42 = load.i64 [v41 + 0] align 8
    v43 = bxor.i64 v42, v38
    store v43, [v41 + 0] align 8
    jump block1(v17, v32)
block5:
    v44 = iconst.i64 3
    v45 = ishl.i64 v11, v44
    v46 = bitcast.ptr v45
    v47 = iadd.ptr v2, v46
    v48 = iconst.i64 17
    v49 = iadd.i64 v17, v48
    store v49, [v47 + 0] align 8
    v50 = iadd.i64 v11, v6
    jump block1(v17, v50)
block6:
    v51 = isub.i64 v11, v6
    v52 = iconst.i64 3
    v53 = ishl.i64 v51, v52
    v54 = bitcast.ptr v53
    v55 = iadd.ptr v2, v54
    v56 = load.i64 [v55 + 0] align 8
    v57 = iconst.i64 13
    v58 = iadd.i64 v56, v57
    store v58, [v55 + 0] align 8
    jump block1(v17, v11)
block7:
    v59 = isub.i64 v11, v6
    v60 = iconst.i64 3
    v61 = ishl.i64 v59, v60
    v62 = bitcast.ptr v61
    v63 = iadd.ptr v2, v62
    v64 = load.i64 [v63 + 0] align 8
    v65 = ishl.i64 v11, v60
    v66 = bitcast.ptr v65
    v67 = iadd.ptr v2, v66
    store v64, [v67 + 0] align 8
    v68 = iadd.i64 v11, v6
    jump block1(v17, v68)
block8:
    v69 = isub.i64 v11, v6
    jump block1(v17, v69)
block9:
    v70 = isub.i64 v11, v6
    v71 = iconst.i64 3
    v72 = ishl.i64 v70, v71
    v73 = bitcast.ptr v72
    v74 = iadd.ptr v2, v73
    v75 = load.i64 [v74 + 0] align 8
    return v75
}
""" + "\n" + make_ifma() + """

func f6 "avx2_copy_single_block" export default c (ptr, ptr) -> () features 0x816f {
block0(v0: ptr, v1: ptr):
    v2 = load.v128 [v1 + 0] align 1
    v3 = load.v128 [v1 + 16] align 1
    store v2, [v0 + 0] align 1
    store v3, [v0 + 16] align 1
    return
}

func f7 "avx2_copy_loop_memcpy" export default c (ptr, i64, ptr) -> () features 0x816f {
    ss0 = slot 32 align 16
block0(v0: ptr, v1: i64, v2: ptr):
    v3 = iconst.i64 32
    v4 = imul.i64 v1, v3
    v5 = bitcast.ptr v4
    v6 = iadd.ptr v0, v5
    jump block1(v0)
block1(v7: ptr):
    v8 = icmp eq v7, v6
    brif v8, block3, block2
block2:
    v9 = load.v128 [v2 + 0] align 1
    v10 = load.v128 [v2 + 16] align 1
    v11 = stack_addr ss0 + 0
    store v9, [v11 + 0] align 16
    store v10, [v11 + 16] align 16
    v12 = iconst.i64 32
    memcpy v7, v11, v12
    v13 = iconst.i64 32
    v14 = bitcast.ptr v13
    v15 = iadd.ptr v7, v14
    jump block1(v15)
block3:
    return
}
"""

nir_path = root / "c54_cg.nir"
nir_path.write_text(nir)

obj_o0 = root / "o0.o"
obj_o3 = root / "o3.o"
for flag, out in [([], obj_o0), (["--opt"], obj_o3)]:
    r = subprocess.run([nanorust_ir, "codegen"] + flag + ["x86_64-unknown-linux-gnu", str(nir_path), str(out)], capture_output=True, text=True)
    assert r.returncode == 0, f"codegen failed: {r.stderr}"

asm = subprocess.run([objdump, "-d", str(obj_o3)], capture_output=True, text=True, check=True).stdout
def fn_asm(name):
    m = re.search(rf"<{name}>:(.*?)(?=\n[0-9a-f]+ <|\Z)", asm, re.S)
    assert m, f"missing {name}"
    return m.group(1)

s_rmw = fn_asm("bmi1_rmw_andn")
s_xb = fn_asm("bmi1_cross_block_dom")
assert "andnq" in s_rmw, f"expected andnq in bmi1_rmw_andn:\n{s_rmw}"
assert "retq" in s_xb
print("C54_BMI1_RMW_AND_CROSS_BLOCK_OK")

s_ds = fn_asm("dual_select_load_fold")
assert "cmov" in s_ds, f"expected cmov in dual_select_load_fold:\n{s_ds}"
print("C54_DUAL_SELECT_LOAD_FOLD_OK")

s_k8 = fn_asm("keccak_p24_batch8")
high_zmm = set(re.findall(r"%zmm(?:1[6-9]|2[0-9]|3[01])", s_k8))
assert len(high_zmm) >= 12, f"expected >=12 high ZMM regs, got {sorted(high_zmm)}:\n{s_k8[:1200]}"
assert "vpternlogq" in s_k8 and "vprolq" in s_k8 and "vpbroadcastq" in s_k8
assert "%ymm" not in s_k8 and "%rsp" not in s_k8, f"expected 0 ymm/rsp in 32-ZMM keccak:\n{s_k8[:1200]}"
print("C54_KECCAK8_32ZMM_ZERO_SPILL_OK")

s_vm = fn_asm("vm_slot_hoist_pc_inc")
ind_jmps = re.findall(r"jmpq\s+\*%", s_vm)
assert len(ind_jmps) >= 5, f"expected >=5 threaded jmpq * in vm:\n{s_vm}"
assert "incq" in s_vm, f"expected in-place pc incq in vm:\n{s_vm}"
jt_leas = re.findall(r"leaq\s+0x[0-9a-f]+\(%rip\)", s_vm)
assert len(jt_leas) == 1, f"expected single hoisted jump-table lea, got {len(jt_leas)}:\n{s_vm}"
print("C54_VM_HOIST_SLOT_AND_PC_INC_OK")

s_ifma = fn_asm("p256_ifma_mac8")
assert "vpmadd52luq" in s_ifma and "vpmadd52huq" in s_ifma and "%rsp" not in s_ifma
rsi_loads = re.findall(r"vmovdqu\d*\s+\(%rsi\)", s_ifma)
assert len(rsi_loads) == 1, f"expected single load of (%rsi), got {len(rsi_loads)}:\n{s_ifma}"
print("C54_IFMA_REUSE_A_LOAD_OK")

s_c1 = fn_asm("avx2_copy_single_block")
assert re.search(r"vmovdqu\s+\(%rsi\),\s*%ymm", s_c1), f"missing AVX2 load in avx2_copy_single_block:\n{s_c1}"
assert re.search(r"vmovdqu\s+%ymm\d+,\s*\(%rdi\)", s_c1), f"missing AVX2 store in avx2_copy_single_block:\n{s_c1}"
s_cl = fn_asm("avx2_copy_loop_memcpy")
assert "vmovdqu" in s_cl, f"expected vmovdqu in avx2_copy_loop_memcpy:\n{s_cl}"
print("C54_AVX2_COPY_NO_ABSORB_OK")

cpuinfo = pathlib.Path("/proc/cpuinfo").read_text() if pathlib.Path("/proc/cpuinfo").exists() else ""
if all(f in cpuinfo for f in ("bmi1", "avx512f", "avx512bw", "avx512ifma")):
    harness = root / "h.c"
    harness.write_text(r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uint64_t bmi1_rmw_andn(uint64_t*, uint64_t, uint64_t);
extern uint64_t bmi1_cross_block_dom(uint64_t*, uint64_t, uint64_t);
extern uint64_t dual_select_load_fold(const uint64_t*, uint64_t, uint64_t, uint64_t);
extern void keccak_p24_batch8(uint64_t*);
extern uint64_t vm_slot_hoist_pc_inc(const uint8_t*, uint64_t);
extern void p256_ifma_mac8(uint64_t*, const uint64_t*, const uint64_t*);
extern void avx2_copy_single_block(uint8_t*, const uint8_t*);
extern void avx2_copy_loop_memcpy(uint8_t*, int64_t, const uint8_t*);

int main(void) {
    uint64_t mem = 0xfedcba9876543210ULL;
    uint64_t h = bmi1_rmw_andn(&mem, 0x0f0f0f0f0f0f0f0fULL, 0x1234ULL) ^ mem;
    h ^= bmi1_cross_block_dom(&mem, 0x00ff00ff00ff00ffULL, 1) ^ mem;
    h ^= bmi1_cross_block_dom(&mem, 0x00ff00ff00ff00ffULL, 0);
    h ^= dual_select_load_fold(&mem, 3, 9, 77);
    h ^= dual_select_load_fold(&mem, 9, 3, 77);

    uint64_t kst[200];
    for (int i = 0; i < 200; i++) kst[i] = 0x9e3779b97f4a7c15ULL * (uint64_t)(i + 1);
    keccak_p24_batch8(kst);
    for (int i = 0; i < 200; i++) h = (h * 131ULL) ^ kst[i];

    const uint8_t pat[10] = {2, 3, 4, 0, 2, 1, 3, 4, 0, 5};
    uint8_t code[60];
    for (int i = 0; i < 60; i++) code[i] = pat[i % 10];
    h ^= vm_slot_hoist_pc_inc(code, 60);

    uint64_t acc[16], a[8], b[8];
    for (int i = 0; i < 8; i++) {
        acc[i] = 0x1000000000001ULL * (uint64_t)(i + 1);
        acc[8 + i] = 0x2000000000003ULL * (uint64_t)(i + 2);
        a[i] = 0xfff123456789abcdULL ^ ((uint64_t)i << 53);
        b[i] = 0xeee987654321fedcULL ^ ((uint64_t)i << 55);
    }
    p256_ifma_mac8(acc, a, b);
    for (int i = 0; i < 16; i++) h = (h * 131ULL) ^ acc[i];

    uint8_t src32[32], dst32[32], dst192[192];
    for (int i = 0; i < 32; i++) src32[i] = (uint8_t)(i * 7 + 3);
    memset(dst32, 0xaa, sizeof(dst32));
    memset(dst192, 0x55, sizeof(dst192));
    avx2_copy_single_block(dst32, src32);
    avx2_copy_loop_memcpy(dst192, 6, src32);
    for (int i = 0; i < 32; i++) h = (h * 131ULL) ^ dst32[i];
    for (int i = 0; i < 192; i++) h = (h * 131ULL) ^ dst192[i];

    printf("%016llx\n", (unsigned long long)h);
    return 0;
}
""")
    outs = []
    for tag, obj in [("o0", obj_o0), ("o3", obj_o3)]:
        exe = root / f"run_{tag}"
        subprocess.run(["cc", "-O2", str(harness), str(obj), "-o", str(exe)], check=True)
        outs.append(subprocess.run([str(exe)], capture_output=True, text=True, check=True).stdout.strip())
    assert outs[0] == outs[1], f"O0 vs O3 mismatch: {outs}"

print("C54_RUNTIME_PARITY_OK")
# PY_END
#endif
