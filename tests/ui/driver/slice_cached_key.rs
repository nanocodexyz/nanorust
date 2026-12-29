// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/stub/src"
// RUN: printf '[package]\nname="slice_cached_key"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nrenamed={package="inert_stub",path="stub"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="inert_stub"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/stub/Cargo.toml"
// RUN: printf 'pub fn empty() {}\n' > "%t.dir/stub/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/slice_cached_key" | %FileCheck "%s"
// CHECK: key 1
// CHECK-NEXT: key 1
// CHECK-NEXT: key 2
// CHECK-NEXT: key 2
// CHECK-NEXT: calls 4
// CHECK-NEXT: 11 21 22 12
// CHECK-NEXT: row 11
// CHECK-NEXT: row 21
// CHECK-NEXT: row 22
// CHECK-NEXT: row 12
// RUN: printf 'fn main(){let mut a=[String::from("a")];a.sort_by_cached_key(|x| *x);}\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: cannot move out of a shared reference

struct Row(u32);

impl Drop for Row {
    fn drop(&mut self) {
        println!("row {}", self.0);
    }
}

#[derive(Eq, PartialEq, Ord, PartialOrd)]
struct Key(u32);

impl Drop for Key {
    fn drop(&mut self) {
        println!("key {}", self.0);
    }
}

fn order<T, K: Ord, F: FnMut(&T) -> K>(a: &mut [T], f: F) {
    a.sort_by_cached_key(f);
}

fn main() {
    let mut rows = [Row(22), Row(11), Row(21), Row(12)];
    let mut calls = 0u32;
    order(&mut rows, |r| {
        calls += 1;
        Key(r.0 % 10)
    });
    println!("calls {}", calls);
    println!("{} {} {} {}", rows[0].0, rows[1].0, rows[2].0, rows[3].0);
}
