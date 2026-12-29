// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="slice_read"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/slice_read" | %FileCheck "%s"
// CHECK: 2 3 10 20 30
// CHECK-NEXT: 0 3
// CHECK-NEXT: 3 0 30 40 50 99
// CHECK-NEXT: 0 30 99
// RUN: printf 'use std::io::Read; fn main() {let mut x: &[u16] = &[1]; let _ = Read::read(&mut x, &mut [0u8]);}\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: cold-front refused

use std::io::{self, Read};

fn copy(input: &mut &[u8], out: &mut [u8]) -> io::Result<usize> {
    Read::read(input, out)
}

fn main() {
    let mut bytes: &[u8] = &[10, 20, 30, 40, 50];
    let mut first = [0u8; 2];
    let n = copy(&mut bytes, &mut first).unwrap();
    println!("{} {} {} {} {}", n, bytes.len(), first[0], first[1], bytes[0]);
    let n = bytes.read(&mut []).unwrap();
    println!("{} {}", n, bytes.len());
    let mut out = [99u8; 4];
    let n = <&[u8] as Read>::read(&mut bytes, &mut out).unwrap();
    println!("{} {} {} {} {} {}", n, bytes.len(), out[0], out[1], out[2], out[3]);
    let n = bytes.read(&mut out).unwrap();
    println!("{} {} {}", n, out[0], out[3]);
}
