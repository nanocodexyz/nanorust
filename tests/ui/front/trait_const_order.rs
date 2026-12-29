// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="trait_const_order"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/trait_const_order" | %FileCheck "%s" --match-full-lines
// CHECK: 412 235 4 2 5

trait Pick: Copy {
    fn choose<A: Copy, const I: usize, const J: usize>(a: &[A; 4]) -> (A, A);
    fn at<const K: usize>(&self, values: &[u32; 4]) -> u32;
}

impl Pick for u32 {
    fn choose<A: Copy, const I: usize, const J: usize>(a: &[A; 4]) -> (A, A) {
        (a[I], a[J])
    }

    fn at<const K: usize>(&self, values: &[u32; 4]) -> u32 {
        values[K] + *self
    }
}

fn pick<T: Pick, const X: usize, const Y: usize>(v: T, a: &[u32; 4]) -> u32 {
    let (first, second) = T::choose::<u32, Y, { X }>(a);
    let extra = v.at::<X>(a);
    first * 100 + second * 10 + extra
}

fn main() {
    let a = [1u32, 2, 3, 4];
    let left = pick::<u32, 0, 3>(1, &a);
    let right = pick::<u32, 2, 1>(2, &a);
    let (x, y) = <u32 as Pick>::choose::<u32, 3, 1>(&a);
    let extra = 3u32.at::<1>(&a);
    println!("{} {} {} {} {}", left, right, x, y, extra);
}
