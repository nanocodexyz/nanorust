// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.bin" "%s"
// RUN: "%t.bin"

#[repr(C)]
union SharedSlot {
    words: [u32; 8],
    ptrs: [*mut u64; 4],
    raw: [u64; 4],
    floats: [f64; 4],
}

#[inline(never)]
fn consume_three(args: [u64; 3]) -> u64 {
    core::hint::black_box(args[0])
        .wrapping_mul(3)
        .wrapping_add(core::hint::black_box(args[1]).wrapping_mul(5))
        .wrapping_add(core::hint::black_box(args[2]).wrapping_mul(7))
}

#[inline(never)]
fn dispatch_loop(ops: &[u8], stack: &[u64]) -> u64 {
    let mut acc = 0u64;
    let mut slot = SharedSlot { words: [0x1111_2222; 8] };
    for &op in ops {
        match op {
            0 => unsafe {
                slot.words[0] = 0xfff8_0004;
                slot.words[1] = 0xfff8_0004;
                slot.words[2] = 0xfff8_0004;
                slot.words[3] = 0xfff8_0004;
                acc = acc.wrapping_add(u64::from(slot.words[0]) ^ u64::from(slot.words[2]));
            },
            1 => {
                let mut a = [0xfff8_0001_0000_0000u64; 3];
                let argc = core::hint::black_box(2u32);
                for (k, x) in a.iter_mut().enumerate().take(argc.min(3) as usize) {
                    *x = stack[k];
                }
                acc = acc.wrapping_add(consume_three(a));
            }
            2 => unsafe {
                let mut a = [10u64, 20, 30];
                let ptr = a.as_mut_ptr();
                let end = ptr.add(3);
                slot.ptrs[0] = ptr;
                slot.ptrs[1] = end;
                let cur_raw = slot.raw[0];
                let lim_raw = slot.raw[1];
                let mut cur = cur_raw as *mut u64;
                let lim = lim_raw as *mut u64;
                let mut k = 0usize;
                while cur != lim {
                    *cur = stack[k];
                    cur = cur.add(1);
                    k += 1;
                }
                acc = acc.wrapping_add(consume_three(a));
            },
            _ => unsafe {
                let mut tmp = SharedSlot { words: [0; 8] };
                tmp.floats[0] = 1.5f64;
                tmp.words[2] = 7;
                tmp.words[3] = 9;
                let copy: [u32; 8] = tmp.words;
                slot.words = copy;
                let f = slot.floats[0];
                acc = acc.wrapping_add(f.to_bits() ^ u64::from(slot.words[2]));
            }
        }
    }
    acc
}

fn main() {
    let stack = [100u64, 200, 300, 400];
    let ops = [0u8, 1, 0, 2, 3, 1, 2];
    let got = dispatch_loop(&ops, &stack);
    let expected = {
        let mut acc = 0u64;
        let c1 = consume_three([100, 200, 0xfff8_0001_0000_0000]);
        let c2 = consume_three([100, 200, 300]);
        acc = acc.wrapping_add(c1);
        acc = acc.wrapping_add(c2);
        acc = acc.wrapping_add(1.5f64.to_bits() ^ 7);
        acc = acc.wrapping_add(c1);
        acc = acc.wrapping_add(c2);
        acc
    };
    assert_eq!(got, expected);
}
