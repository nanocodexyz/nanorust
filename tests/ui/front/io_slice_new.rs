// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="io_slice_new"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/io_slice_new" > "%t.out" && printf "abcde\n" | cmp - "%t.out"

use std::io::IoSlice;

unsafe extern "C" {
    fn writev(fd: i32, bufs: *const IoSlice<'_>, count: i32) -> isize;
}

fn send(head: &[u8], body: &[u8], offset: usize) {
    let slices = [IoSlice::new(&head[offset..]), IoSlice::new(&body[..0]), IoSlice::new(&body[1..])];
    let written = unsafe { writev(1, slices.as_ptr(), 3) };
    assert!(written == 6);
}

fn main() {
    send(b"_abc", b"_de\n", 1);
}
