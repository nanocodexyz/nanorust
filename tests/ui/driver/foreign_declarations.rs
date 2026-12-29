// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="consumer"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nprovider={path="provider"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/provider/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/provider/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: nm -u "%t.dir"/target/native/debug/cache/consumer-*.o | %FileCheck "%s"
// CHECK-DAG: U read{{$}}
// CHECK-DAG: U getsockopt
// CHECK-DAG: U setsockopt
// CHECK-DAG: U ioctl

pub mod unix {
    unsafe extern "C" {
        pub fn read(fd: i32, buf: *mut u8, count: usize) -> isize;
        #[link_name = "read"]
        pub fn read_bytes(fd: i32, buf: *mut u8, count: usize) -> isize;
        pub fn getsockopt(fd: i32, level: i32, name: i32, buf: *mut u8, len: *mut u32) -> i32;
        pub fn setsockopt(fd: i32, level: i32, name: i32, buf: *const u8, len: u32) -> i32;
        pub fn ioctl(fd: i32, request: u64, ...) -> i32;
    }
}

// client
use provider::unix;

pub unsafe fn probe(fd: i32, buf: *mut u8, len: *mut u32) -> isize {
    unsafe {
        unix::getsockopt(fd, 1, 2, buf, len);
        unix::setsockopt(fd, 1, 2, buf, *len);
        unix::ioctl(fd, 3, buf);
        unix::read(fd, buf, *len as usize);
        unix::read_bytes(fd, buf, *len as usize)
    }
}
