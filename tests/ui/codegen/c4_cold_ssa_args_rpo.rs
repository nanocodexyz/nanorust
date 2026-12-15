// RUN: %rustc --edition=2024 -C opt-level=0 %backend -o "%t.dbg.bin" "%s"
// RUN: "%t.dbg.bin" | %FileCheck "%s"
// RUN: %rustc --edition=2024 -O %backend -o "%t.opt.bin" "%s"
// RUN: "%t.opt.bin" | %FileCheck "%s"

#[derive(Clone, Copy)]
struct Big {
    a: u64,
    b: u64,
    c: u64,
    d: u64,
}

#[inline(never)]
fn nested_loops_ssa_args(data: &[u64], scale: u64, bias: &u64, mut acc: u64, limit: usize) -> u64 {
    let mut i = 0;
    while i < limit && i < data.len() {
        let mut j = 0;
        let row = data[i];
        while j < 3 {
            let step = if (i + j) % 2 == 0 {
                row.wrapping_mul(scale).wrapping_add(*bias)
            } else {
                row.wrapping_add(scale).wrapping_add(*bias)
            };
            acc = acc.wrapping_add(step);
            j += 1;
        }
        i += 1;
    }
    acc
}

#[inline(never)]
fn deref_and_index_args(slice: &[Big], idx: usize, extra: &Big) -> u64 {
    let item = slice[idx];
    let mut tmp = item;
    if idx % 2 == 0 {
        tmp.a = tmp.a.wrapping_add(extra.a);
        tmp.d = tmp.d.wrapping_add(extra.d);
    } else {
        tmp.b = tmp.b.wrapping_add(extra.b);
        tmp.c = tmp.c.wrapping_add(extra.c);
    }
    let copied = tmp;
    copied.a ^ copied.b.wrapping_add(copied.c) ^ copied.d
}

fn main() {
    let arr = [3u64, 7, 11, 19];
    let bias = 5u64;
    let r1 = nested_loops_ssa_args(&arr, 4, &bias, 100, 4);
    let bigs = [
        Big { a: 1, b: 2, c: 3, d: 4 },
        Big { a: 10, b: 20, c: 30, d: 40 },
    ];
    let extra = Big { a: 7, b: 8, c: 9, d: 10 };
    let r2 = deref_and_index_args(&bigs, 0, &extra);
    let r3 = deref_and_index_args(&bigs, 1, &extra);
    println!("{r1} {r2} {r3}");
}

// CHECK: 466 3 97
