// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="file_read_exact_at_retry"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/file_read_exact_at_retry"

use std::fs::File;
use std::io::Read;
use std::os::unix::fs::FileExt;

const EINTR: i32 = 4;
static mut COUNT: usize = 0;

unsafe extern "C" {
    fn __errno_location() -> *mut i32;
    fn pread(fd: i32, buf: *mut u8, len: usize, at: i64) -> isize;
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn pread64(fd: i32, buf: *mut u8, len: usize, at: i64) -> isize {
    unsafe {
        COUNT += 1;
        if COUNT == 2 {
            *__errno_location() = EINTR;
            return -1;
        }
        pread(fd, buf, len.min(1), at)
    }
}

fn main() {
    let mut file = File::open("Cargo.toml").unwrap();
    let mut bytes = [0u8; 3];
    file.read_exact_at(&mut bytes, 2).unwrap();
    assert!(bytes == [b'a', b'c', b'k']);
    assert!(unsafe { COUNT } == 4);
    file.read_exact(&mut bytes).unwrap();
    assert!(bytes == [b'[', b'p', b'a']);
}
