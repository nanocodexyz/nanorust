// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-LABEL: <c50_chain_match_tzcnt>:
// CHECK-NOT: movzwl %
// CHECK-NOT: bsfq
// CHECK: tzcntq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_chain_match_tzcnt(
    window: &[u8],
    prev: &[u16],
    head_idx: usize,
    limit: u16,
    mask: usize,
    scan: u64,
    mut chain: u16,
) -> usize {
    let mut best = 0usize;
    let mut cur = prev[head_idx];
    while cur > limit && chain > 0 {
        let idx = usize::from(cur);
        let word = u64::from_le_bytes([
            window[idx],
            window[idx + 1],
            window[idx + 2],
            window[idx + 3],
            window[idx + 4],
            window[idx + 5],
            window[idx + 6],
            window[idx + 7],
        ]);
        let diff = scan ^ word;
        if diff == 0 {
            return 8;
        }
        let m = (diff.trailing_zeros() >> 3) as usize;
        if m > best {
            best = m;
        }
        chain -= 1;
        cur = prev[idx & mask];
    }
    best
}

fn main() {
    let mut window = [0u8; 256];
    for (i, b) in window.iter_mut().enumerate() {
        *b = ((i * 37 + 11) & 0xff) as u8;
    }
    window[40..44].copy_from_slice(&[0xaa, 0xbb, 0xcc, 0xdd]);
    let mut prev = [0u16; 128];
    for i in 1..128 {
        prev[i] = (i as u16).saturating_sub(3);
    }
    prev[0] = 40;
    let scan = u64::from_le_bytes([0xaa, 0xbb, 0xcc, 0xdd, 0x01, 0x02, 0x03, 0x04]);
    let r1 = c50_chain_match_tzcnt(
        black_box(&window),
        black_box(&prev),
        black_box(123),
        black_box(5),
        black_box(127),
        black_box(scan),
        black_box(50),
    );
    let r2 = c50_chain_match_tzcnt(
        black_box(&window),
        black_box(&prev),
        black_box(0),
        black_box(5),
        black_box(127),
        black_box(u64::from_le_bytes(window[40..48].try_into().unwrap())),
        black_box(10),
    );
    println!("{r1} {r2}");
}
