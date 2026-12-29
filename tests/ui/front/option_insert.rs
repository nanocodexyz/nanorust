// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="option_insert"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && ./target/debug/option_insert

use std::fs::File;
use std::io::Read;
use std::os::fd::AsRawFd;

unsafe extern "C" {
    fn dup(fd: i32) -> i32;
}

fn install(slot: &mut Option<File>, file: File) -> &mut File {
    slot.insert(file)
}

fn main() {
    let mut slot = None;
    let first = File::open("Cargo.toml").unwrap();
    let second = File::open("Cargo.toml").unwrap();
    let a = first.as_raw_fd();
    let b = second.as_raw_fd();
    assert!(a != b);
    assert!(install(&mut slot, first).as_raw_fd() == a);
    let current = install(&mut slot, second);
    assert!(current.as_raw_fd() == b);
    assert!(unsafe { dup(a) } == -1);
    let mut buf = [0u8];
    assert!(current.read(&mut buf).unwrap() == 1 && buf[0] == b'[');
    assert!(slot.as_mut().unwrap().read(&mut buf).unwrap() == 1 && buf[0] == b'p');
    drop(slot);
    assert!(unsafe { dup(b) } == -1);

    let mut number = Some(3u32);
    *number.insert(7) += 4;
    assert!(number == Some(11));
    let mut text = Some(String::from("old"));
    text.insert(String::from("new")).push('!');
    assert!(text.unwrap() == "new!");
}
