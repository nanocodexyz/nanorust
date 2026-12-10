// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --disassembler-options=intel "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

use core::arch::{asm, naked_asm};

// CHECK-LABEL: <evex_encoding_att>:
// CHECK: 62 51 3d 58 fe 01{{.*}}vpaddd zmm8, zmm8, dword ptr [r9]{1to16}
// CHECK: 62 c1 f5 d1 d4 41 01{{.*}}vpaddq zmm16 {k1} {z}, zmm17, qword ptr [r9 + 0x8]{1to8}
// CHECK: 62 b1 fd 40 6c c2{{.*}}vpunpcklqdq zmm0, zmm16, zmm18
#[unsafe(no_mangle)]
#[unsafe(naked)]
pub unsafe extern "C" fn evex_encoding_att() {
    naked_asm!(
        "vpaddd (%r9){{1to16}}, %zmm8, %zmm8",
        "vpaddq 8(%r9){{1to8}}, %zmm17, %zmm16{{%k1}}{{z}}",
        "vpunpcklqdq %zmm18, %zmm16, %zmm0",
        "ret",
        options(att_syntax),
    );
}

// CHECK-LABEL: <evex_encoding_intel>:
// CHECK: 62 e1 7e 48 6f 00{{.*}}vmovdqu32 zmm16, zmmword ptr [rax]
// CHECK: 62 f1 7e 48 6f 4f 01{{.*}}vmovdqu32 zmm1, zmmword ptr [rdi + 0x40]
// CHECK: 62 f1 7e 48 6f 7f 07{{.*}}vmovdqu32 zmm7, zmmword ptr [rdi + 0x1c0]
// CHECK: 62 f1 7e 48 6f bf 04 00 00 00{{.*}}vmovdqu32 zmm7, zmmword ptr [rdi + 0x4]
// CHECK: 62 f1 7e 48 7f 57 02{{.*}}vmovdqu32 zmmword ptr [rdi + 0x80], zmm2
// CHECK: 62 81 7e 48 6f c7{{.*}}vmovdqu32 zmm16, zmm31
// CHECK: 62 71 7f 28 6f 3e{{.*}}vmovdqu8 ymm15, ymmword ptr [rsi]
// CHECK: 62 b1 7d 40 62 c1{{.*}}vpunpckldq zmm0, zmm16, zmm17
// CHECK: 62 b1 fd 40 6c c2{{.*}}vpunpcklqdq zmm0, zmm16, zmm18
// CHECK: 62 93 7d 40 43 c0 44{{.*}}vshufi32x4 zmm0, zmm16, zmm24, 0x44
// CHECK: 62 51 3d 58 fe 41 01{{.*}}vpaddd zmm8, zmm8, dword ptr [r9 + 0x4]{1to16}
// CHECK: 62 b1 35 48 72 c0 11{{.*}}vprord zmm9, zmm16, 0x11
// CHECK: 62 91 0d 48 72 d6 0a{{.*}}vpsrld zmm14, zmm30, 0xa
// CHECK: 62 13 7d 40 25 cf ca{{.*}}vpternlogd zmm9, zmm16, zmm31, 0xca
// CHECK: 62 c2 7d 40 00 c7{{.*}}vpshufb zmm16, zmm16, zmm15
// CHECK: 62 a1 75 20 fe c2{{.*}}vpaddd ymm16, ymm17, ymm18
// CHECK: 62 a1 75 00 fe c2{{.*}}vpaddd xmm16, xmm17, xmm18
// CHECK: 62 a1 75 c1 fe c2{{.*}}vpaddd zmm16 {k1} {z}, zmm17, zmm18
// CHECK: 62 a1 75 40 ef c2{{.*}}vpxord zmm16, zmm17, zmm18
// CHECK: 62 a1 f5 40 ef c2{{.*}}vpxorq zmm16, zmm17, zmm18
// CHECK: 62 c2 7d 48 58 41 01{{.*}}vpbroadcastd zmm16, dword ptr [r9 + 0x4]
// CHECK: 62 e2 7d 48 7c c0{{.*}}vpbroadcastd zmm16, eax
// CHECK: 62 a2 75 40 36 c2{{.*}}vpermd zmm16, zmm17, zmm18
#[unsafe(no_mangle)]
#[unsafe(naked)]
pub unsafe extern "C" fn evex_encoding_intel() {
    naked_asm!(
        "vmovdqu32 zmm16, zmmword ptr [rax]",
        "vmovdqu32 zmm1, zmmword ptr [rdi + 64]",
        "vmovdqu32 zmm7, zmmword ptr [rdi + 448]",
        "vmovdqu32 zmm7, zmmword ptr [rdi + 4]",
        "vmovdqu32 zmmword ptr [rdi + 128], zmm2",
        "vmovdqu32 zmm16, zmm31",
        "vmovdqu8 ymm15, ymmword ptr [rsi]",
        "vpunpckldq zmm0, zmm16, zmm17",
        "vpunpcklqdq zmm0, zmm16, zmm18",
        "vshufi32x4 zmm0, zmm16, zmm24, 0x44",
        "vpaddd zmm8, zmm8, dword ptr [r9 + 4]{{1to16}}",
        "vprord zmm9, zmm16, 17",
        "vpsrld zmm14, zmm30, 10",
        "vpternlogd zmm9, zmm16, zmm31, 0xca",
        "vpshufb zmm16, zmm16, zmm15",
        "vpaddd ymm16, ymm17, ymm18",
        "vpaddd xmm16, xmm17, xmm18",
        "vpaddd zmm16{{k1}}{{z}}, zmm17, zmm18",
        "vpxord zmm16, zmm17, zmm18",
        "vpxorq zmm16, zmm17, zmm18",
        "vpbroadcastd zmm16, dword ptr [r9 + 4]",
        "vpbroadcastd zmm16, eax",
        "vpermd zmm16, zmm17, zmm18",
        "ret",
    );
}

#[repr(align(64))]
struct Align64<T>(T);

#[inline(never)]
#[target_feature(enable = "avx512f,avx512bw,avx512vl")]
unsafe fn run_evex_kernel() {
    let input = Align64([
        core::array::from_fn::<u32, 16, _>(|i| 0x1000_0001u32.wrapping_add(i as u32 * 0x0102_0304)),
        core::array::from_fn::<u32, 16, _>(|i| 0x2000_0002u32.wrapping_add(i as u32 * 0x0506_0708)),
        core::array::from_fn::<u32, 16, _>(|i| 0x3000_0003u32.wrapping_add(i as u32 * 0x090a_0b0c)),
    ]);
    let bcast_val: u32 = 0x428a_2f98;
    let bswap_mask = Align64([
        3u8, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12,
        3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12,
    ]);
    let mut out = Align64([[0u32; 16]; 4]);

    unsafe {
        asm!(
            "vmovdqu32 zmm16, zmmword ptr [{inp}]",
            "vmovdqu32 zmm17, zmmword ptr [{inp} + 64]",
            "vmovdqu32 zmm18, zmmword ptr [{inp} + 128]",
            "vpaddd zmm19, zmm16, dword ptr [{bc}]{{1to16}}",
            "vprord zmm20, zmm19, 6",
            "vpsrld zmm21, zmm17, 3",
            "vmovdqa32 zmm22, zmm20",
            "vpternlogd zmm22, zmm21, zmm18, 0x96",
            "vmovdqu32 zmmword ptr [{out}], zmm22",
            "vmovdqu8 ymm15, ymmword ptr [{mask}]",
            "vshufi32x4 zmm15, zmm15, zmm15, 0x44",
            "vpshufb zmm23, zmm16, zmm15",
            "vmovdqu32 zmmword ptr [{out} + 64], zmm23",
            "vpunpckldq zmm24, zmm16, zmm17",
            "vmovdqu32 zmmword ptr [{out} + 128], zmm24",
            "vpxord ymm25, ymm16, ymm17",
            "vmovdqu32 ymmword ptr [{out} + 192], ymm25",
            "vpxord xmm26, xmm16, xmm18",
            "vmovdqu32 xmmword ptr [{out} + 224], xmm26",
            "vzeroupper",
            inp = in(reg) input.0.as_ptr(),
            bc = in(reg) &bcast_val as *const u32,
            mask = in(reg) bswap_mask.0.as_ptr(),
            out = in(reg) out.0.as_mut_ptr(),
            out("xmm15") _,
            out("xmm16") _, out("xmm17") _, out("xmm18") _, out("xmm19") _,
            out("xmm20") _, out("xmm21") _, out("xmm22") _, out("xmm23") _,
            out("xmm24") _, out("xmm25") _, out("xmm26") _,
            options(nostack),
        );
    }

    for i in 0..16 {
        let added = input.0[0][i].wrapping_add(bcast_val);
        let rot = added.rotate_right(6);
        let shr = input.0[1][i] >> 3;
        let expected_xor3 = rot ^ shr ^ input.0[2][i];
        assert_eq!(out.0[0][i], expected_xor3);
        assert_eq!(out.0[1][i], input.0[0][i].swap_bytes());
    }
    for lane128 in 0..4 {
        let base = lane128 * 4;
        assert_eq!(out.0[2][base], input.0[0][base]);
        assert_eq!(out.0[2][base + 1], input.0[1][base]);
        assert_eq!(out.0[2][base + 2], input.0[0][base + 1]);
        assert_eq!(out.0[2][base + 3], input.0[1][base + 1]);
    }
    for i in 0..8 {
        assert_eq!(out.0[3][i], input.0[0][i] ^ input.0[1][i]);
    }
    for i in 0..4 {
        assert_eq!(out.0[3][8 + i], input.0[0][i] ^ input.0[2][i]);
    }
}

fn main() {
    if std::arch::is_x86_feature_detected!("avx512f")
        && std::arch::is_x86_feature_detected!("avx512bw")
        && std::arch::is_x86_feature_detected!("avx512vl")
    {
        unsafe { run_evex_kernel(); }
    }
}
