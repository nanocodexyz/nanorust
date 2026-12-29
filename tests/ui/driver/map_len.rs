// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/stub/src"
// RUN: printf '[package]\nname="map_len"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nrenamed={package="inert_stub",path="stub"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="inert_stub"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/stub/Cargo.toml"
// RUN: printf 'pub fn empty() {}\n' > "%t.dir/stub/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/map_len" | %FileCheck "%s"
// CHECK: 2 2 0
// CHECK-NEXT: Some(8) 1 1
// CHECK-NEXT: Some(7) 0 2
// CHECK-NEXT: None 0 2
// CHECK-NEXT: empty 0
// RUN: sed -i '/^impl ExactSizeIterator for Count/d' "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: ExactSizeIterator
struct Count(usize);

impl Iterator for Count {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        self.0 -= 1;
        Some(self.0)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.0, Some(self.0))
    }
}

impl ExactSizeIterator for Count {}

fn remaining<I: ExactSizeIterator>(it: &I) -> usize {
    it.len()
}

fn main() {
    let calls = std::cell::Cell::new(0);
    let mut it = Count(2).map(|x| {
        calls.set(calls.get() + 1);
        x + 7
    });
    println!("{} {} {}", it.len(), ExactSizeIterator::len(&it), calls.get());
    println!("{:?} {} {}", it.next(), remaining(&it), calls.get());
    println!("{:?} {} {}", it.next(), it.len(), calls.get());
    println!("{:?} {} {}", it.next(), it.len(), calls.get());
    println!("empty {}", Count(0).map(|_| 1).len());
}
