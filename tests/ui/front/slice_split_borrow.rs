// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="slice_split_borrow"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/left\[0\] +=/buf[0] = 9; left[0] +=/' "%t.dir/good.rs" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed 's/right\[0\] +=/buf[1] = 9; right[0] +=/' "%t.dir/good.rs" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed 's/tail\[0\] =/buf[1] = 9; tail[0] =/' "%t.dir/good.rs" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cannot assign to `buf` because it is borrowed

fn split(buf: &mut [u32]) {
    let (left, right) = buf.split_at_mut(buf.len() / 2);
    left[0] += right[0];
    buf[0] = 1;
}

fn checked(buf: &mut [u32]) {
    match buf.split_at_mut_checked(1) {
        Some((_, right)) => {
            right[0] += 1;
            buf[1] = 2;
        }
        None => buf[0] = 0,
    }
}

fn main() {
    let mut buf = [1u32, 2];
    split(&mut buf);
    checked(&mut buf);
    let (head, tail) = buf.split_at_mut_checked(1).unwrap();
    tail[0] = head[0];
    buf[1] = 3;
}
