// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/stub/src"
// RUN: printf '[package]\nname="slice_ptr_range"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nrenamed={package="inert_stub",path="stub"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="inert_stub"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/stub/Cargo.toml"
// RUN: printf 'pub fn empty() {}\n' > "%t.dir/stub/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/slice_ptr_range" | %FileCheck "%s"
// CHECK: true 3
// CHECK-NEXT: true 0
// CHECK-NEXT: true 0
// CHECK-NEXT: true 8
// RUN: sed -i 's/Range<\*const T>/Range<*mut T>/' "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: cold-front refused

use core::ops::Range;

fn bounds<T>(s: &[T]) -> Range<*const T> {
    s.as_ptr_range()
}

fn show<T>(s: &[T]) {
    let r = bounds(s);
    println!("{} {}", r.start == s.as_ptr(), r.end as usize - r.start as usize);
}

fn words(s: &mut [u32]) {
    let r = s.as_mut_ptr_range();
    println!("{} {}", r.start == s.as_mut_ptr(), r.end as usize - r.start as usize);
}

fn main() {
    show(&[1u8, 2, 3]);
    show(&[0u8; 0]);
    show(&[(); 5]);
    words(&mut [3, 5]);
}
