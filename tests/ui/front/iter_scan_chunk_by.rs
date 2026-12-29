// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_scan_chunk_by"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/iter_scan_chunk_by" | %FileCheck "%s" --match-full-lines
// CHECK: scan 11 0 16 0 3
// CHECK-NEXT: any true 2
// CHECK-NEXT: chunks 3 2 1 0 5
// CHECK-NEXT: groups 321 0 3
// CHECK-NEXT: map 1 2 0
// CHECK-NEXT: state 5 7 11 22 33
// CHECK-NEXT: pairs 12 23 32

fn ascending(a: &u32, b: &u32) -> bool {
    *a < *b
}

fn increment(sum: &mut u32, x: &u32) -> Option<u32> {
    *sum += *x;
    Some(*sum)
}

fn main() {
    let xs = [1u32, 2, 3];
    let mut calls = 0u32;
    let mut scan = xs.iter().scan(10u32, |sum, x| {
        calls += 1;
        *sum += *x;
        if *x == 2 { None } else { Some(*sum) }
    });
    let a = scan.next().unwrap_or(0);
    let b = scan.next().unwrap_or(0);
    let c = scan.next().unwrap_or(0);
    let d = scan.next().unwrap_or(0);
    println!("scan {} {} {} {} {}", a, b, c, d, calls);

    let mut visits = 0u32;
    let flags = xs.iter().scan(0usize, |cursor, value| {
        visits += 1;
        *cursor += *value as usize;
        Some(*cursor >= 3)
    });
    let reached = flags.into_iter().any(|flag| flag);
    println!("any {} {}", reached, visits);

    let values = [1u32, 2, 3, 0, 0, 4];
    let mut comparisons = 0u32;
    let mut chunks = values.chunk_by(|x, y| {
        comparisons += 1;
        *x < *y
    });
    let first = chunks.next().unwrap().len();
    let last = chunks.next_back().unwrap().len();
    let middle = chunks.next().unwrap().len();
    let end = chunks.next_back().is_some() as usize;
    println!("chunks {} {} {} {} {}", first, last, middle, end, comparisons);

    let mut lengths = 0usize;
    for group in [1u32, 2, 3, 1, 2, 1].chunk_by(ascending) {
        lengths = lengths * 10 + group.len();
    }
    let empty = values[..0].chunk_by(ascending).next().is_some() as usize;
    let units = [(), (), ()].chunk_by(|_, _| true).next().unwrap().len();
    println!("groups {} {} {}", lengths, empty, units);

    let mut mapped = xs.iter().map_while(|x| if *x < 3 { Some(*x) } else { None });
    let m = mapped.next().unwrap_or(0);
    let n = mapped.next().unwrap_or(0);
    let p = mapped.next().unwrap_or(0);
    println!("map {} {} {}", m, n, p);

    let f: fn(&mut u32, &u32) -> Option<u32> = increment;
    let mut totals = xs.iter().scan(4u32, f);
    let first = totals.next().unwrap();
    let second = totals.next().unwrap();
    let mut offset = 0u32;
    let mut captured = xs.iter().scan((), move |_, x| {
        offset += 10;
        Some(offset + *x)
    });
    let a = captured.next().unwrap();
    let b = captured.next().unwrap();
    let c = captured.next().unwrap();
    println!("state {} {} {} {} {}", first, second, a, b, c);

    let pairs = [(1u32, 2u32), (1, 3), (2, 3), (3, 2)];
    let mut groups = pairs.chunk_by(|x, y| x.0 == y.0);
    let left = groups.next().unwrap()[0];
    let right = groups.next_back().unwrap()[0];
    let mid = groups.next().unwrap()[0];
    println!("pairs {}{} {}{} {}{}", left.0, left.1, mid.0, mid.1, right.0, right.1);
}
