// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

unsafe extern "C" {
    fn fmaf(a: f32, b: f32, c: f32) -> f32;
}

// DARWIN-LABEL: <_c45_arm_binsearch>:
// DARWIN-NOT: bl
// DARWIN-NOT: cset
// DARWIN-NOT: tst
// DARWIN: csinc
// DARWIN: csel
// DARWIN-NOT: bl
// DARWIN: ret
// LINUX-LABEL: <c45_arm_binsearch>:
// LINUX-NOT: bl
// LINUX-NOT: cset
// LINUX-NOT: tst
// LINUX: csinc
// LINUX: csel
// LINUX-NOT: bl
// LINUX: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_arm_binsearch(arr: &[u64], key: u64) -> usize {
    let mut lo = 0usize;
    let mut hi = arr.len();
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        if arr[mid] < key {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

// DARWIN-LABEL: <_c45_arm_chacha>:
// DARWIN-NOT: bl
// DARWIN: ror
// DARWIN: add
// DARWIN: eor
// DARWIN: ret
// LINUX-LABEL: <c45_arm_chacha>:
// LINUX-NOT: bl
// LINUX: ror
// LINUX: add
// LINUX: eor
// LINUX: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_arm_chacha(state: &mut [u32; 16]) {
    let mut x = *state;
    for _ in 0..10 {
        let mut qr = |a: usize, b: usize, c: usize, d: usize| {
            x[a] = x[a].wrapping_add(x[b]);
            x[d] ^= x[a];
            x[d] = x[d].rotate_left(16);
            x[c] = x[c].wrapping_add(x[d]);
            x[b] ^= x[c];
            x[b] = x[b].rotate_left(12);
            x[a] = x[a].wrapping_add(x[b]);
            x[d] ^= x[a];
            x[d] = x[d].rotate_left(8);
            x[c] = x[c].wrapping_add(x[d]);
            x[b] ^= x[c];
            x[b] = x[b].rotate_left(7);
        };
        qr(0, 4, 8, 12);
        qr(1, 5, 9, 13);
        qr(2, 6, 10, 14);
        qr(3, 7, 11, 15);
        qr(0, 5, 10, 15);
        qr(1, 6, 11, 12);
        qr(2, 7, 8, 13);
        qr(3, 4, 9, 14);
    }
    for i in 0..16 {
        state[i] = state[i].wrapping_add(x[i]);
    }
}

// DARWIN-LABEL: <_c45_arm_dot_f32_8acc>:
// DARWIN: ret
// DARWIN: fmla.4s
// DARWIN: fmla.4s
// DARWIN: fmla.4s
// DARWIN: fmla.4s
// LINUX-LABEL: <c45_arm_dot_f32_8acc>:
// LINUX: ret
// LINUX: fmla v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: fmla v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: fmla v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: fmla v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe fn c45_arm_dot_f32_8acc(a: *const f32, b: *const f32, n: usize) -> f32 {
    let end = n & !7;
    let (mut s0, mut s1, mut s2, mut s3) = (0.0f32, 0.0f32, 0.0f32, 0.0f32);
    let (mut s4, mut s5, mut s6, mut s7) = (0.0f32, 0.0f32, 0.0f32, 0.0f32);
    let mut i = 0usize;
    unsafe {
        while i < end {
            s0 = fmaf(*a.add(i), *b.add(i), s0);
            s1 = fmaf(*a.add(i + 1), *b.add(i + 1), s1);
            s2 = fmaf(*a.add(i + 2), *b.add(i + 2), s2);
            s3 = fmaf(*a.add(i + 3), *b.add(i + 3), s3);
            s4 = fmaf(*a.add(i + 4), *b.add(i + 4), s4);
            s5 = fmaf(*a.add(i + 5), *b.add(i + 5), s5);
            s6 = fmaf(*a.add(i + 6), *b.add(i + 6), s6);
            s7 = fmaf(*a.add(i + 7), *b.add(i + 7), s7);
            i += 8;
        }
    }
    ((s0 + s1) + (s2 + s3)) + ((s4 + s5) + (s6 + s7))
}

// DARWIN-LABEL: <_c45_arm_json_scan_match>:
// DARWIN-NOT: #0x8f
// DARWIN-NOT: zip1
// DARWIN: ldp q{{[0-9]+}}, q{{[0-9]+}},
// DARWIN: tbl.16b
// DARWIN: tbl.16b
// DARWIN: uaddlv.16b
// DARWIN: ret
// LINUX-LABEL: <c45_arm_json_scan_match>:
// LINUX-NOT: #0x8f
// LINUX-NOT: zip1
// LINUX: ldp q{{[0-9]+}}, q{{[0-9]+}},
// LINUX: tbl v{{[0-9]+}}.16b
// LINUX: tbl v{{[0-9]+}}.16b
// LINUX: uaddlv h{{[0-9]+}}, v{{[0-9]+}}.16b
// LINUX: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_arm_json_scan_match(data: &[u8]) -> usize {
    let mut n = 0usize;
    for &b in data {
        match b {
            b' ' | b'\t' | b'\n' | b'\r' | b',' | b':' | b'{' | b'}' | b'[' | b']' => n += 1,
            _ => {}
        }
    }
    n
}

// DARWIN-LABEL: <_c45_arm_json_scan_or_chain>:
// DARWIN-NOT: #0x8f
// DARWIN-NOT: zip1
// DARWIN: ldp q{{[0-9]+}}, q{{[0-9]+}},
// DARWIN: tbl.16b
// DARWIN: tbl.16b
// DARWIN: uaddlv.16b
// DARWIN: ret
// LINUX-LABEL: <c45_arm_json_scan_or_chain>:
// LINUX-NOT: #0x8f
// LINUX-NOT: zip1
// LINUX: ldp q{{[0-9]+}}, q{{[0-9]+}},
// LINUX: tbl v{{[0-9]+}}.16b
// LINUX: tbl v{{[0-9]+}}.16b
// LINUX: uaddlv h{{[0-9]+}}, v{{[0-9]+}}.16b
// LINUX: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_arm_json_scan_or_chain(data: &[u8]) -> usize {
    let mut n = 0usize;
    for &b in data {
        if b == b' '
            || b == b'\t'
            || b == b'\n'
            || b == b'\r'
            || b == b','
            || b == b':'
            || b == b'{'
            || b == b'}'
            || b == b'['
            || b == b']'
            || b == b'"'
        {
            n += 1;
        }
    }
    n
}

// DARWIN-LABEL: <_c45_arm_slice_add_f32>:
// DARWIN: ret
// DARWIN: ldp q{{[0-9]+}}, q{{[0-9]+}},
// DARWIN: fadd.4s
// DARWIN: stp q{{[0-9]+}}, q{{[0-9]+}},
// LINUX-LABEL: <c45_arm_slice_add_f32>:
// LINUX: ret
// LINUX: ldp q{{[0-9]+}}, q{{[0-9]+}},
// LINUX: fadd v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: stp q{{[0-9]+}}, q{{[0-9]+}},
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_arm_slice_add_f32(a: &[f32], b: &[f32], out: &mut [f32]) {
    let n = a.len().min(b.len()).min(out.len());
    for i in 0..n {
        out[i] = a[i] + b[i];
    }
}
