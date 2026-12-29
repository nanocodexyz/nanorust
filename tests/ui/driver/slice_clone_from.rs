// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/stub/src"
// RUN: printf '[package]\nname="slice_clone_from"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nrenamed={package="inert_stub",path="stub"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="inert_stub"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/stub/Cargo.toml"
// RUN: printf 'pub fn empty() {}\n' > "%t.dir/stub/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/slice_clone_from" | %FileCheck "%s"
// CHECK: 1 2 3
// CHECK-NEXT: hit 4
// CHECK-NEXT: hit 5
// CHECK-NEXT: 11 13
// CHECK-NEXT: hit 2
// CHECK-NEXT: 5 14 true
// RUN: sed -i 's/update(&mut items, .*/update(\&mut items, \&[Item(7)]);/' "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: not sh -c 'timeout 10 "%t.dir/target/debug/slice_clone_from"; exit $?' 2>&1 | %FileCheck "%s" --check-prefix=MISMATCH
// MISMATCH-NOT: hit
// MISMATCH: length
// MISMATCH-NOT: hit
// RUN: printf 'struct N; fn f(d: &mut [N], s: &[N]) { d.clone_from_slice(s) } fn main() { f(&mut [], &[]); }\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: cold-front refused

struct Item(u32);

impl Clone for Item {
    fn clone(&self) -> Self {
        Item(self.0 + 10)
    }

    fn clone_from(&mut self, other: &Self) {
        println!("hit {}", self.0);
        self.0 += other.0;
    }
}

fn update<T: Clone>(dst: &mut [T], src: &[T]) {
    dst.clone_from_slice(src);
}

fn main() {
    let mut bytes = [0u8; 3];
    <[u8]>::clone_from_slice(&mut bytes, &[1, 2, 3]);
    println!("{} {} {}", bytes[0], bytes[1], bytes[2]);
    update::<Item>(&mut [], &[]);
    let mut items = [Item(4), Item(5)];
    update(&mut items, &[Item(7), Item(8)]);
    println!("{} {}", items[0].0, items[1].0);
    let mut options = [Some(Item(2)), None, Some(Item(5))];
    update(&mut options, &[Some(Item(3)), Some(Item(4)), None]);
    println!("{} {} {}", options[0].as_ref().unwrap().0, options[1].as_ref().unwrap().0, options[2].is_none());
}
